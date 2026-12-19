use super::*;
use super::regcache::{alloca_elem_ty, compute_block_layout, optimize_reg_cache, compact_frame};
use super::peephole::optimize_fn_asm;

impl<'a> FnGen<'a> {
    pub(super) fn new(ctx: &'a ModCtx<'a>, func_idx: usize, func: &'a IrFunction) -> Self {
        let is64 = ctx.model.is64();
        let ptr_sz = ctx.model.ptr_size;
        let (ret_ty, _params, variadic) = func.ty.func_parts().map(|(r, p, v)| (r.clone(), p.to_vec(), v)).unwrap_or_else(|| (Type::void(), Vec::new(), false));
        let param_tys: Vec<Type> = func.params.iter().map(|p| p.ty.clone()).collect();
        let has_vastart = func.blocks.iter().any(|b| b.instrs.iter().any(|i| matches!(i.kind, InstrKind::VaStart { .. })));
        let hidden_needed = return_needs_hidden(&ret_ty, ctx.target, ctx.structs, ctx.model);
        let mut g = FnGen {
            ctx, func, func_idx, items: Vec::new(),
            symbol: AsmSymbol {
                name: func.name.clone(),
                section: func.section.clone().or_else(|| Some(".text".to_string())),
                bind: bind_of(func.weak, func.is_static), ty: STT_FUNC, weak: func.weak,
                size: 0, common_align: None, alias: None, hidden: false, abs: None,
            },
            homes: std::collections::HashMap::new(),
            alloca_storage: std::collections::HashMap::new(),
            over_aligned: std::collections::HashMap::new(),
            val_ty: std::collections::HashMap::new(),
            instr_pos: std::collections::HashMap::new(),
            block_labels: std::collections::HashMap::new(),
            frame_size: 0,
            frame_align: 16,
            frame_objs: Vec::new(),
            canary_disp: None, hidden_disp: None, regsave_disp: None, saved_ebx_disp: None,
            hidden_needed, is_variadic: variadic, ret_ty, param_tys,
            counter: 0, scope_counter: 0, cur_section: ".text".to_string(),
            cur_span: crate::token::Span::dummy(),
            is64, ptr_sz,
            branch_fusions: std::collections::HashMap::new(),
            skip_ids: std::collections::HashSet::new(),
            trampolines: Vec::new(),
            known_addr: std::collections::HashMap::new(),
            fold_ptr_ids: std::collections::HashSet::new(),
            phi_homes: std::collections::HashSet::new(),
            shared_homes: std::collections::HashSet::new(),
        };
        // value types + blocks
        for (i, p) in func.params.iter().enumerate() {
            g.val_ty.insert(i as u32, p.ty.clone());
        }
        for (bi, b) in func.blocks.iter().enumerate() {
            g.block_labels.insert(b.id.0, block_label_name(func_idx, b.id.0, b.label.as_deref()));
            for (ii, ins) in b.instrs.iter().enumerate() {
                g.val_ty.insert(ins.id.0, ins.ty.clone());
                g.instr_pos.insert(ins.id.0, (bi, ii));
            }
        }
        // Single-use comparison results consumed by CondBr: suppress their
        // materialization and branch directly on the comparison flags.
        {
            let mut uses: std::collections::HashMap<u32, usize> = std::collections::HashMap::new();
            for b in &func.blocks {
                for ins in &b.instrs {
                    count_instr_operands(&ins.kind, &mut |v| {
                        *uses.entry(v.0).or_insert(0) += 1;
                    });
                }
                match &b.term {
                    Terminator::CondBr { cond, .. } => { *uses.entry(cond.0).or_insert(0) += 1; }
                    Terminator::Switch { val, .. } => { *uses.entry(val.0).or_insert(0) += 1; }
                    Terminator::Ret(Some(v)) => { *uses.entry(v.0).or_insert(0) += 1; }
                    _ => {}
                }
            }
            for (bi, b) in func.blocks.iter().enumerate() {
                let Terminator::CondBr { cond, .. } = &b.term else { continue };
                if uses.get(&cond.0).copied().unwrap_or(0) != 1 { continue; }
                let Some(&(dbi, dii)) = g.instr_pos.get(&cond.0) else { continue };
                if dbi != bi { continue; }
                let def = &func.blocks[dbi].instrs[dii];
                match &def.kind {
                    InstrKind::BinOp(op @ (BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne), a, bb) => {
                        let aty = g.val_ty_of(*a);
                        let bty = g.val_ty_of(*bb);
                        if float_bits(&aty).is_some() || float_bits(&bty).is_some() { continue; }
                        if !(aty.is_integer() || aty.is_pointer()) || !(bty.is_integer() || bty.is_pointer()) { continue; }
                        let asize = ty_size(&aty, ctx.model, ctx.structs);
                        let bsize = ty_size(&bty, ctx.model, ctx.structs);
                        let wide = (is64 && asize == 16 && bsize == 16) || (!is64 && asize == 8 && bsize == 8);
                        if wide { continue; }
                        let cw: u8 = opsize_ty(&aty, ctx.model, ctx.structs)
                            .max(opsize_ty(&bty, ctx.model, ctx.structs))
                            .max(4)
                            .min(ptr_sz as u8);
                        let signed = signed_of(&aty, ctx.structs);
                        g.skip_ids.insert(cond.0);
                        g.branch_fusions.insert(b.id.0, FusedCond::Cmp { op: *op, a: *a, b: *bb, signed, cw });
                    }
                    InstrKind::BinOp(op @ (BinOp::Add | BinOp::Sub | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor), a, bb) => {
                        let aty = g.val_ty_of(*a);
                        let bty = g.val_ty_of(*bb);
                        if float_bits(&aty).is_some() || float_bits(&bty).is_some() { continue; }
                        if !(aty.is_integer() || aty.is_pointer()) || !(bty.is_integer() || bty.is_pointer()) { continue; }
                        let rty = def.ty.clone();
                        if rty.is_float() || rty.is_void() { continue; }
                        let rsize = ty_size(&rty, ctx.model, ctx.structs);
                        if rsize == 0 || rsize > ptr_sz || is_aggregate(&rty) { continue; }
                        let rw = opsize_ty(&rty, ctx.model, ctx.structs);
                        let _ = rw;
                        g.skip_ids.insert(cond.0);
                        g.branch_fusions.insert(b.id.0, FusedCond::Alu { op: *op, a: *a, b: *bb, rty });
                    }
                    InstrKind::Load { ptr } => {
                        // Fusing a load into the terminator re-reads memory at the
                        // branch. Only safe when nothing later in the block can
                        // alias-write that memory (e.g. `v = *p; *p = 0; if (v)`).
                        if dii + 1 != func.blocks[dbi].instrs.len() { continue; }
                        let ty = &def.ty;
                        if ty.is_float() || ty.is_void() || is_aggregate(ty) || float_bits(ty).is_some() { continue; }
                        if !(ty.is_integer() || ty.is_pointer()) { continue; }
                        let w = opsize_ty(ty, ctx.model, ctx.structs);
                        if w == 0 || w > 4 { continue; }
                        g.skip_ids.insert(cond.0);
                        g.branch_fusions.insert(b.id.0, FusedCond::Load { ptr: *ptr, width: w });
                    }
                    _ => {}
                }
            }
            // Direct calls emit their symbol in the call instruction; a
            // ConstGlobal value used only as that callee never needs a home.
            for b in &func.blocks {
                for ins in &b.instrs {
                    if let InstrKind::Call { callee, .. } = &ins.kind {
                        if uses.get(&callee.0).copied().unwrap_or(0) != 1 { continue; }
                        if let Some(def) = g.find_instr(*callee) {
                            match &def.kind {
                                InstrKind::ConstGlobal(name, _) if !name.starts_with("@builtin.") => {
                                    g.skip_ids.insert(callee.0);
                                }
                                InstrKind::Load { ptr } => {
                                    let mut direct = false;
                                    if let Some(pdef) = g.find_instr(*ptr) {
                                        if let InstrKind::ConstGlobal(pn, pa) = &pdef.kind {
                                            direct = g.direct_mem_for_symbol(pn, *pa).is_some();
                                        }
                                    }
                                    if direct {
                                        g.skip_ids.insert(callee.0);
                                        if uses.get(&ptr.0).copied().unwrap_or(0) == 1 {
                                            if let Some(pdef) = g.find_instr(*ptr) {
                                                if matches!(&pdef.kind, InstrKind::ConstGlobal(..)) {
                                                    g.skip_ids.insert(ptr.0);
                                                }
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
        // i386/m16 stack-passed scalar arguments can be read directly from
        // their incoming stack slots (positive rbp offsets) instead of being
        // copied into a frame home in the prologue. Parameters are SSA values
        // (never written after entry), so a positive home is read-only.
        let mut i386_stack_params: std::collections::HashMap<u32, i64> = std::collections::HashMap::new();
        if !is64 {
            let use_reg = !variadic && ctx.opts.regparm > 0;
            let regparm = if use_reg { (ctx.opts.regparm as usize).min(3) } else { 0 };
            let hidden_on_stack = hidden_needed && !use_reg;
            let gp_start = if hidden_needed && use_reg { 1 } else { 0 };
            let ptys: Vec<Type> = func.params.iter().map(|p| p.ty.clone()).collect();
            let locs = classify_args_i386(&ptys, ctx.model, ctx.structs, regparm, gp_start);
            let mut off: i64 = if hidden_on_stack { 12 } else { 8 };
            for (i, loc) in locs.iter().enumerate() {
                if let ArgLocI386::Stack { size } = loc {
                    i386_stack_params.insert(i as u32, off);
                    off += *size as i64;
                }
            }
        }
        // Bit-preserving scalar casts can share their source's home slot;
        // their codegen is skipped and both values read/write the same bytes.
        let mut noop_cast_alias: std::collections::HashMap<u32, u32> = std::collections::HashMap::new();
        {
            let scalar = |t: &Type| matches!(t.kind,
                TypeKind::Int { .. } | TypeKind::Enum(_) | TypeKind::Pointer(_) | TypeKind::Float { .. });
            for b in &func.blocks {
                for ins in &b.instrs {
                    let InstrKind::Cast(ck, a) = &ins.kind else { continue };
                    let ok_kind = matches!(ck,
                        CastKind::BitCast | CastKind::PtrToInt | CastKind::IntToPtr
                        | CastKind::Trunc | CastKind::ExtS | CastKind::ExtU | CastKind::FPToFP);
                    if !ok_kind { continue; }
                    let sty = g.val_ty_of(*a);
                    if !scalar(&sty) || !scalar(&ins.ty) { continue; }
                    if matches!(ck, CastKind::FPToFP) && !(sty.is_float() && ins.ty.is_float()) { continue; }
                    if !matches!(ck, CastKind::BitCast | CastKind::FPToFP) && (sty.is_float() || ins.ty.is_float()) { continue; }
                    let ss = ty_size(&sty, ctx.model, ctx.structs);
                    let ds = ty_size(&ins.ty, ctx.model, ctx.structs);
                    if ss == 0 || ss != ds { continue; }
                    noop_cast_alias.insert(ins.id.0, a.0);
                }
            }
        }
        // Resolve a value to the root whose home slot it shares through
        // skipped bit-preserving casts.
        let cast_root = |v: u32| -> u32 {
            let mut cur = v;
            let mut guard = 0;
            while let Some(&nx) = noop_cast_alias.get(&cur) {
                if nx == cur || guard > 32 { break; }
                cur = nx;
                guard += 1;
            }
            cur
        };
        // Phi coalescing: when a phi's incoming value is a non-phi value used
        // only by that phi, give the phi the same home slot. The defining edge
        // then needs no copy; other incoming edges copy into that slot.
        let mut phi_alias: std::collections::HashMap<u32, u32> = std::collections::HashMap::new();
        {
            let mut phi_ids: std::collections::HashSet<u32> = std::collections::HashSet::new();
            for b in &func.blocks {
                for ins in &b.instrs {
                    if matches!(ins.kind, InstrKind::Phi { .. }) {
                        phi_ids.insert(ins.id.0);
                    }
                }
            }
            let mut uses: std::collections::HashMap<u32, usize> = std::collections::HashMap::new();
            for b in &func.blocks {
                for ins in &b.instrs {
                    count_instr_operands(&ins.kind, &mut |v| { *uses.entry(v.0).or_insert(0) += 1; });
                }
                match &b.term {
                    Terminator::CondBr { cond, .. } => { *uses.entry(cond.0).or_insert(0) += 1; }
                    Terminator::Switch { val, .. } => { *uses.entry(val.0).or_insert(0) += 1; }
                    Terminator::Ret(Some(v)) => { *uses.entry(v.0).or_insert(0) += 1; }
                    _ => {}
                }
            }
            let mut block_idx: std::collections::HashMap<u32, usize> = std::collections::HashMap::new();
            for (bi, b) in func.blocks.iter().enumerate() {
                block_idx.insert(b.id.0, bi);
            }
            let entry_id = func.blocks.first().map(|b| b.id.0).unwrap_or(0);
            let mut used_srcs: std::collections::HashSet<u32> = std::collections::HashSet::new();
            for b in &func.blocks {
                for ins in &b.instrs {
                    if let InstrKind::Phi { incoming } = &ins.kind {
                        let sz_phi = ty_size(&ins.ty, ctx.model, ctx.structs);
                        if sz_phi == 0 { continue; }
                        for (val, pred) in incoming {
                            if *val == ins.id || phi_ids.contains(&val.0) || used_srcs.contains(&val.0) {
                                continue;
                            }
                            if uses.get(&val.0).copied().unwrap_or(0) != 1 { continue; }
                            if (val.0 as usize) < func.params.len() && i386_stack_params.contains_key(&val.0) {
                                continue;
                            }
                            let sty = g.val_ty_of(*val);
                            let sz_src = ty_size(&sty, ctx.model, ctx.structs);
                            if sz_src != sz_phi { continue; }
                            // Safety: the source value must either be a parameter
                            // entering from the entry block, or be defined in the
                            // predecessor block itself after the last use of the
                            // phi's old value, with an unconditional branch to
                            // this phi block. This guarantees overwriting the
                            // shared home at the source definition cannot
                            // clobber the old phi value.
                            let is_param = (val.0 as usize) < func.params.len();
                            if is_param {
                                if pred.0 != entry_id { continue; }
                            } else {
                                let Some(&(dbi, dii)) = g.instr_pos.get(&val.0) else { continue; };
                                let Some(&pbi) = block_idx.get(&pred.0) else { continue; };
                                if dbi != pbi { continue; }
                                let pb = &func.blocks[pbi];
                                if !matches!(&pb.term, Terminator::Br(t) if t.0 == b.id.0) { continue; }
                                let mut old_use_after = false;
                                for (ii, pins) in pb.instrs.iter().enumerate() {
                                    if ii <= dii { continue; }
                                    let mut hit = false;
                                    count_instr_operands(&pins.kind, &mut |v| {
                                        if cast_root(v.0) == ins.id.0 { hit = true; }
                                    });
                                    if hit { old_use_after = true; break; }
                                }
                                if old_use_after { continue; }
                                // Other phis read their incoming values on the edge,
                                // after every instruction in the predecessor.
                                let edge_use = b.instrs.iter().any(|other| match &other.kind {
                                    InstrKind::Phi { incoming } => incoming.iter().any(|(v, from)| {
                                        from == pred && cast_root(v.0) == ins.id.0
                                    }),
                                    _ => false,
                                });
                                if edge_use { continue; }
                            }
                            phi_alias.insert(ins.id.0, val.0);
                            used_srcs.insert(val.0);
                            break;
                        }
                    }
                }
            }
        }
        // Frame-slot coloring: scalar values whose live ranges do not overlap
        // can share stack slots. Without this every SSA temporary reserves a
        // permanent frame slot, producing multi-KB frames in large functions
        // and overflowing small/recursive stacks.
        let entry_idx = func.blocks.iter().position(|b| b.id.0 == 0).unwrap_or(0);
        let color_slot = if is64 { 8usize } else { ptr_sz.max(2) };
        let color_align = color_slot;
        let mut locked: HashSet<u32> = HashSet::new();
        for (&k, &v) in &noop_cast_alias {
            locked.insert(k);
            locked.insert(v);
        }
        for (&k, &v) in &phi_alias {
            locked.insert(k);
            locked.insert(v);
        }
        let mut colorable: Vec<u32> = Vec::new();
        let mut def_block_of: HashMap<u32, usize> = HashMap::new();
        let mut entry_defs: HashSet<u32> = HashSet::new();
        let is_color_candidate = |vid: u32, ty: &Type| -> bool {
            // The 16-bit register cache tracks values by home address. Keep distinct
            // homes until it has eliminated spills; compact_frame packs them afterward.
            if ctx.target.arch == Arch::X86_16 { return false; }
            if locked.contains(&vid) || ty.is_void() || is_aggregate(ty) || ty.is_vector {
                return false;
            }
            let raw = ty_size(ty, ctx.model, ctx.structs).max(1);
            let al = align_of(ty, ctx.model, ctx.structs).min(16).max(1);
            raw <= color_slot && al <= color_align
        };
        for (i, p) in func.params.iter().enumerate() {
            if i386_stack_params.contains_key(&(i as u32)) {
                continue;
            }
            if is_color_candidate(i as u32, &p.ty) {
                colorable.push(i as u32);
                def_block_of.insert(i as u32, entry_idx);
                entry_defs.insert(i as u32);
            }
        }
        // setjmp/longjmp: longjmp re-enters the setjmp point along a path the
        // CFG does not model, so a value live across the setjmp call can be
        // clobbered by a later definition if their slots are shared. Leave
        // every home dedicated in functions that use setjmp.
        let has_setjmp = func.blocks.iter().any(|b| {
            b.instrs.iter().any(|i| {
                matches!(&i.kind, InstrKind::ConstGlobal(n, _)
                    if matches!(n.as_str(), "setjmp" | "_setjmp" | "sigsetjmp" | "__sigsetjmp" | "__builtin_setjmp"))
            })
        });
        for (bi, b) in func.blocks.iter().enumerate() {
            for ins in &b.instrs {
                if !has_setjmp && is_color_candidate(ins.id.0, &ins.ty) {
                    colorable.push(ins.id.0);
                    if matches!(ins.kind, InstrKind::Alloca { count: None }) {
                        def_block_of.insert(ins.id.0, entry_idx);
                        entry_defs.insert(ins.id.0);
                    } else {
                        def_block_of.insert(ins.id.0, bi);
                    }
                }
            }
        }
        // Debug escape hatch: keep every home dedicated.
        if std::env::var_os("RCC_NO_COLOR").is_some() {
            colorable.clear();
        }
        let mut term_extra_uses: HashMap<u32, Vec<ValueId>> = HashMap::new();
        for (&bid, plan) in &g.branch_fusions {
            let vs = match plan {
                FusedCond::Cmp { a, b, .. } => vec![*a, *b],
                FusedCond::Load { ptr, .. } => vec![*ptr],
                FusedCond::Alu { a, b, .. } => vec![*a, *b],
            };
            term_extra_uses.insert(bid, vs);
        }
        let mut returns_twice_calls = HashSet::new();
        for b in &func.blocks {
            for ins in &b.instrs {
                if let InstrKind::Call { callee, .. } = &ins.kind {
                    if g.val_ty_of(*callee).is_returns_twice_func() {
                        returns_twice_calls.insert(ins.id.0);
                    }
                }
            }
        }
        let colors = super::color::color_value_homes(
            &func.blocks,
            &colorable,
            &def_block_of,
            &entry_defs,
            entry_idx,
            &term_extra_uses,
            &returns_twice_calls,
        );
        let colorable_set: HashSet<u32> = colorable.iter().copied().collect();
        let is_colorable = |vid: u32| -> bool { colorable_set.contains(&vid) };
        // frame layout
        let mut used: usize = 0;
        let mut objs: Vec<(i64, usize, usize)> = Vec::new();
        let alloc = |used: &mut usize, sz: usize, al: usize| -> i64 {
            *used = align_up(*used + sz, al.max(1));
            -(*used as i64)
        };
        if ctx.opts.stack_protector {
            let d = alloc(&mut used, ptr_sz, ptr_sz);
            g.canary_disp = Some(d);
            objs.push((d, ptr_sz, ptr_sz));
        }
        if hidden_needed {
            let d = alloc(&mut used, ptr_sz, ptr_sz);
            g.hidden_disp = Some(d);
            objs.push((d, ptr_sz, ptr_sz));
        }
        if is64 && (variadic || has_vastart) {
            let d = alloc(&mut used, 184, 16);
            g.regsave_disp = Some(d);
            objs.push((d, 184, 16));
        }
        if !is64 && ctx.opts.pic {
            let d = alloc(&mut used, 4, 4);
            g.saved_ebx_disp = Some(d);
            objs.push((d, 4, 4));
        }
        let alloc_val = |used: &mut usize, homes: &mut std::collections::HashMap<u32, i64>, objs: &mut Vec<(i64, usize, usize)>, vid: u32, ty: &Type| {
            if homes.contains_key(&vid) { return; }
            let raw = ty_size(ty, ctx.model, ctx.structs).max(1);
            let sz = if ty.is_void() || is_aggregate(ty) || ty.is_vector { align_up(raw, ptr_sz) } else { raw };
            let al = align_of(ty, ctx.model, ctx.structs).min(16).max(1);
            *used = align_up(*used + sz, al);
            let d = -(*used as i64);
            objs.push((d, sz, al));
            homes.insert(vid, d);
        };
        for (i, p) in func.params.iter().enumerate() {
            if let Some(&off) = i386_stack_params.get(&(i as u32)) {
                g.homes.insert(i as u32, off);
                continue;
            }
            if is_colorable(i as u32) { continue; }
            alloc_val(&mut used, &mut g.homes, &mut objs, i as u32, &p.ty);
        }
        for b in &func.blocks {
            for ins in &b.instrs {
                if matches!(ins.kind, InstrKind::Phi { .. }) { continue; }
                if noop_cast_alias.contains_key(&ins.id.0) { continue; }
                if is_colorable(ins.id.0) { continue; }
                alloc_val(&mut used, &mut g.homes, &mut objs, ins.id.0, &ins.ty);
            }
        }
        // Allocate phi homes after all non-phi values so coalesced phis can
        // share their incoming source's home slot.
        for b in &func.blocks {
            for ins in &b.instrs {
                if !matches!(ins.kind, InstrKind::Phi { .. }) { continue; }
                if let Some(&src_id) = phi_alias.get(&ins.id.0) {
                    if let Some(&d) = g.homes.get(&src_id) {
                        if d < 0 {
                            g.homes.insert(ins.id.0, d);
                            continue;
                        }
                    }
                }
                if is_colorable(ins.id.0) { continue; }
                alloc_val(&mut used, &mut g.homes, &mut objs, ins.id.0, &ins.ty);
            }
        }
        if !colorable.is_empty() {
            let num_colors = colors.iter().copied().max().unwrap_or(0) + 1;
            let total = num_colors * color_slot;
            let base = alloc(&mut used, total, color_align);
            for c in 0..num_colors {
                objs.push((base + (c * color_slot) as i64, color_slot, color_align));
            }
            for (i, &vid) in colorable.iter().enumerate() {
                let d = base + (colors[i] * color_slot) as i64;
                g.homes.insert(vid, d);
            }
        }
        // static alloca storage
        for b in &func.blocks {
            for ins in &b.instrs {
                if let InstrKind::Alloca { count: None } = &ins.kind {
                    if g.alloca_storage.contains_key(&ins.id.0) { continue; }
                    let elem = alloca_elem_ty(&ins.ty);
                    let esz = ty_size(&elem, ctx.model, ctx.structs).max(1);
                    let sz = align_up(esz, ptr_sz);
                    let al_raw = align_of(&elem, ctx.model, ctx.structs).max(1);
                    let al = al_raw.min(16);
                    // Objects aligned beyond the frame's 16-byte guarantee
                    // get slop and a runtime-aligned address (`lea; and`).
                    let pad = if al_raw > 16 { al_raw - 1 } else { 0 };
                    let d = alloc(&mut used, sz + pad, al);
                    objs.push((d, sz + pad, al));
                    if al_raw > 16 {
                        g.over_aligned.insert(ins.id.0, (d, al_raw));
                    } else {
                        g.alloca_storage.insert(ins.id.0, d);
                    }
                }
            }
        }
        if !noop_cast_alias.is_empty() {
            let pairs: Vec<(u32, u32)> = noop_cast_alias.iter().map(|(&k, &v)| (k, v)).collect();
            for (id, src0) in pairs {
                let mut cur = src0;
                let mut guard = 0;
                while let Some(&nx) = noop_cast_alias.get(&cur) {
                    if nx == cur || guard > 32 { break; }
                    cur = nx; guard += 1;
                }
                if let Some(&d) = g.homes.get(&cur) {
                    g.homes.insert(id, d);
                    g.skip_ids.insert(id);
                } else {
                    let ty = g.val_ty.get(&id).cloned().unwrap_or_else(|| Type::int(32, true));
                    let ty = if ty.is_void() { Type::int(32, true) } else { ty };
                    alloc_val(&mut used, &mut g.homes, &mut objs, id, &ty);
                }
            }
        }
        let frame_align = if is64 { 16 } else { ctx.opts.stack_boundary.max(4) };
        g.frame_size = align_up(used, frame_align);
        g.frame_align = frame_align;
        g.frame_objs = objs;
        for b in &func.blocks {
            for ins in &b.instrs {
                if matches!(ins.kind, InstrKind::Phi { .. }) {
                    if let Some(&d) = g.homes.get(&ins.id.0) {
                        g.phi_homes.insert(d);
                    }
                }
            }
        }
        {
            let mut counts: HashMap<i64, usize> = HashMap::new();
            for &d in g.homes.values() {
                if d < 0 { *counts.entry(d).or_insert(0) += 1; }
            }
            for (d, c) in counts {
                if c > 1 { g.shared_homes.insert(d); }
            }
        }
        if std::env::var("RCC_DBG_FN").map(|n| n == func.name).unwrap_or(false) {
            let mut vh: Vec<(i64, u32)> = g.homes.iter().map(|(&v, &h)| (h, v)).collect();
            vh.sort();
            for (h, v) in vh { eprintln!("DBGHOME v={} h={}", v, h); }
            for (&k, &v) in &phi_alias { eprintln!("DBGPHI {} -> {}", k, v); }
            for (&k, &v) in &noop_cast_alias { eprintln!("DBGCAST {} -> {}", k, v); }
        }
        g.build_known_addrs();
        g.build_fold_ptr_ids();
        g
    }

    pub(super) fn generate(&mut self) -> Result<(), String> {
        let sect_name = self.func.section.clone().unwrap_or_else(|| {
            if self.ctx.opts.function_sections {
                format!(".text.{}", self.func.name)
            } else {
                ".text".to_string()
            }
        });
        self.cur_section = sect_name.clone();
        self.items.push(AsmItem::Section { name: sect_name, flags: SHF_ALLOC | SHF_EXECINSTR, entsize: 0 });
        self.items.push(AsmItem::Label(self.func.name.clone()));
        self.prologue();
        // Weighted trace layout: fallthrough removes an unconditional jump per edge.
        let layout = compute_block_layout(self.func);
        let mut idx_of: HashMap<u32, usize> = HashMap::new();
        for (i, b) in self.func.blocks.iter().enumerate() {
            idx_of.insert(b.id.0, i);
        }
        let order: Vec<usize> = layout.iter().filter_map(|id| idx_of.get(&id.0).copied()).collect();
        for (pos, &bi) in order.iter().enumerate() {
            let block = self.func.blocks[bi].clone();
            let next_bid = order.get(pos + 1).map(|&ni| self.func.blocks[ni].id);
            if let Some(first) = block.instrs.first() {
                self.cur_span = first.span;
                self.emit_switch_line(first.span);
            }
            let lbl = self.block_label(block.id);
            self.items.push(AsmItem::Label(lbl));
            if bi == 0 {
                self.emit_static_allocas();
            }
            for ins in &block.instrs {
                if self.skip_ids.contains(&ins.id.0) {
                    continue;
                }
                self.cur_span = ins.span;
                self.emit_switch_line(ins.span);
                self.gen_instr(ins)?;
            }
            if let Some(last) = block.instrs.last() { self.cur_span = last.span; }
            self.gen_term(&block, next_bid)?;
        }
        self.items.extend(self.trampolines.drain(..));
        self.items.push(AsmItem::SymbolSize { name: self.func.name.clone(), size: -1 });
        if self.ctx.opts.opt_level != OptLevel::O0 && std::env::var_os("RCC_NO_ASMOPT").is_none() {
            let homes_set: HashSet<i64> = self.homes.values().copied().collect();
            let mut home_map: HashMap<i64, i64> = HashMap::new();
            for &d in &homes_set {
                if d >= 0 {
                    home_map.insert(d, d);
                    continue;
                }
                let sz = self.frame_objs.iter()
                    .filter(|&&(od, _, _)| od == d)
                    .map(|&(_, sz, _)| sz)
                    .max()
                    .unwrap_or(1);
                for off in 0..sz as i64 {
                    home_map.insert(d + off, d);
                }
            }
            optimize_fn_asm(&mut self.items, &home_map, self.is64, self.ctx.opts.pic);
            if !self.is64 && !self.ctx.opts.pic && std::env::var_os("RCC_NO_REGCACHE").is_none() {
                let has_inline_asm = self.func.blocks.iter().any(|b| b.instrs.iter().any(|i| matches!(i.kind, InstrKind::InlineAsm { .. })));
                optimize_reg_cache(
                    &mut self.items,
                    &home_map,
                    &mut self.frame_objs,
                    &mut self.frame_size,
                    self.frame_align,
                    has_inline_asm,
                    self.ctx.target.arch == Arch::X86_16,
                );
            }
            if std::env::var_os("RCC_NO_COMPACT").is_none() {
                compact_frame(&mut self.items, &self.frame_objs, self.frame_size, self.frame_align);
            }
        }
        Ok(())
    }

    pub(super) fn block_label(&self, id: BlockId) -> String {
        self.block_labels.get(&id.0).cloned().unwrap_or_else(|| block_label_name(self.func_idx, id.0, None))
    }

    pub(super) fn new_label(&mut self, prefix: &str) -> String {
        let n = self.counter;
        self.counter += 1;
        format!(".Lrcc{}_{}{}", self.func_idx, prefix, n)
    }

    pub(super) fn emit_switch_line(&mut self, span: crate::token::Span) {
        if self.ctx.opts.debug {
            self.items.push(AsmItem::SwitchLine { file: span.file, line: span.line });
        }
    }

    pub(super) fn emit(&mut self, op: &str, size: u8, args: Vec<Operand>) {
        self.items.push(AsmItem::Instr(Insn { op: op.to_string(), prefixes: Vec::new(), size, args, line: self.cur_span.line, file: self.cur_span.file }));
    }

    pub(super) fn emitp(&mut self, op: &str, prefixes: Vec<String>, size: u8, args: Vec<Operand>) {
        self.items.push(AsmItem::Instr(Insn { op: op.to_string(), prefixes, size, args, line: self.cur_span.line, file: self.cur_span.file }));
    }

    pub(super) fn mov_rr(&mut self, dst: Reg, src: Reg, width: u8) {
        if dst != src { self.emit("mov", width, vec![Operand::Reg(src), Operand::Reg(dst)]); }
    }

    pub(super) fn jmp(&mut self, label: &str) {
        self.emit("jmp", 0, vec![Operand::Label(label.to_string())]);
    }

    pub(super) fn jcc(&mut self, cc: &str, label: &str) {
        self.emit(cc, 0, vec![Operand::Label(label.to_string())]);
    }

    pub(super) fn val_ty_of(&self, v: ValueId) -> Type {
        self.val_ty.get(&v.0).cloned().unwrap_or_else(|| if self.is64 { Type::int(64, true) } else { Type::int(32, true) })
    }

    pub(super) fn home_disp(&self, v: ValueId) -> i64 {
        self.homes.get(&v.0).copied().unwrap_or(-(self.ptr_sz as i64))
    }

    pub(super) fn home_op(&self, v: ValueId) -> Operand { mem_rbp(self.home_disp(v)) }

    pub(super) fn home_off_op(&self, v: ValueId, off: i64) -> Operand { mem_rbp(self.home_disp(v) + off) }

    pub(super) fn find_instr(&self, v: ValueId) -> Option<&'a Instr> {
        self.instr_pos.get(&v.0).map(|&(b, i)| &self.func.blocks[b].instrs[i])
    }

    // ---- load/store helpers ----
    pub(super) fn load_val_internal(&mut self, vid: ValueId, dst: Reg, width: u8, ext_signed: Option<bool>) {
        if self.try_load_const_int(vid, dst, width, ext_signed) {
            return;
        }
        if width as usize == self.ptr_sz {
            if let Some(a) = self.known_addr.get(&vid.0).cloned() {
                match a {
                    KnownAddr::Frame(base, off) => {
                        if let Some(op) = self.addr_mem(&KnownAddr::Frame(base, 0), 0) {
                            self.emit("lea", width, vec![op, Operand::Reg(dst)]);
                            if off != 0 {
                                self.emit("add", width, vec![Operand::Imm(off), Operand::Reg(dst)]);
                            }
                            return;
                        }
                    }
                    KnownAddr::Sym(name, add) => {
                        self.load_global_addr(&name, add, dst);
                        return;
                    }
                }
            }
        }
        let ty = self.val_ty_of(vid);
        let src_sz = opsize_ty(&ty, self.ctx.model, self.ctx.structs);
        if src_sz >= width {
            self.emit("mov", width, vec![self.home_op(vid), Operand::Reg(dst)]);
            return;
        }
        let signed = ext_signed.unwrap_or_else(|| signed_of(&ty, self.ctx.structs));
        // Narrow-to-32-bit extension from a home slot can be a single
        // movsx/movzx instruction instead of mov + shift/xor sequences.
        if width == 4 && (src_sz == 1 || src_sz == 2) {
            let op = match (signed, src_sz) {
                (true, 1) => "movsbl",
                (true, 2) => "movswl",
                (false, 1) => "movzbl",
                _ => "movzwl",
            };
            let mut ins = Insn::new(op, vec![self.home_op(vid), Operand::Reg(dst)]);
            ins.size = 4;
            ins.line = self.cur_span.line;
            ins.file = self.cur_span.file;
            self.items.push(AsmItem::Instr(ins));
            return;
        }
        if signed {
            self.emit("mov", src_sz, vec![self.home_op(vid), Operand::Reg(dst)]);
            let shift = ((width - src_sz) * 8) as i64;
            if width >= 2 {
                self.emit("shl", width, vec![Operand::Imm(shift), Operand::Reg(dst)]);
                self.emit("sar", width, vec![Operand::Imm(shift), Operand::Reg(dst)]);
            }
        } else {
            self.emit("xor", width, vec![Operand::Reg(dst), Operand::Reg(dst)]);
            self.emit("mov", src_sz, vec![self.home_op(vid), Operand::Reg(dst)]);
        }
    }

    pub(super) fn load_val(&mut self, vid: ValueId, dst: Reg, width: u8) {
        self.load_val_internal(vid, dst, width, None);
    }

    pub(super) fn load_val_trunc(&mut self, vid: ValueId, dst: Reg, width: u8) {
        if self.try_load_const_int(vid, dst, width, None) { return; }
        self.emit("mov", width, vec![self.home_op(vid), Operand::Reg(dst)]);
    }

    pub(super) fn test_val_flags(&mut self, vid: ValueId) {
        let ty = self.val_ty_of(vid);
        let sz = ty_size(&ty, self.ctx.model, self.ctx.structs);
        if sz <= self.ptr_sz {
            let w = opsize_ty(&ty, self.ctx.model, self.ctx.structs);
            if w <= 4 && !is_float_scalar(&ty) && !ty.is_float() && self.homes.contains_key(&vid.0) {
                // cmp $0, home sets ZF iff the value is zero without needing
                // a scratch register or a separate test.
                self.emit("cmp", w, vec![Operand::Imm(0), self.home_op(vid)]);
                return;
            }
            self.load_val(vid, Reg::RAX, w);
            self.emit("test", w, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
            return;
        }
        let done = self.new_label("testnz");
        let chunks = chunks_of(sz, self.ptr_sz);
        for (off, w) in chunks.iter() {
            let is_first = *off == 0;
            if is_first {
                self.emit("mov", *w, vec![self.home_op(vid), Operand::Reg(Reg::RAX)]);
            } else {
                self.emit("mov", *w, vec![self.home_off_op(vid, *off), Operand::Reg(Reg::RAX)]);
            }
            self.emit("test", *w, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
            self.jcc("jne", &done);
        }
        self.items.push(AsmItem::Label(done));
    }

    pub(super) fn store_val(&mut self, vid: ValueId, src: Reg, width: u8) {
        self.emit("mov", width, vec![Operand::Reg(src), self.home_op(vid)]);
    }

    pub(super) fn const_imm(&self, v: ValueId, width: u8) -> Option<i64> {
        let ins = self.find_instr(v)?;
        let InstrKind::ConstInt(c) = &ins.kind else { return None };
        let ty = &ins.ty;
        let src_sz = opsize_ty(ty, self.ctx.model, self.ctx.structs).min(8);
        let w = width as usize;
        let signed = signed_of(ty, self.ctx.structs);
        let val = if usize::from(src_sz) < w {
            crate::ast::truncate_int((*c as i128) as u128, (src_sz as u32) * 8, signed)
        } else {
            *c
        };
        Some(trunc_imm(val, width))
    }

    pub(super) fn imm_fits(&self, imm: i64, width: u8) -> bool {
        width <= 4 || (imm >= i32::MIN as i64 && imm <= i32::MAX as i64)
    }

}

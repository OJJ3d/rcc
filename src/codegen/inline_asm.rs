use super::*;
use super::emit::{template_max_index, substitute_template};

impl<'a> FnGen<'a> {
    pub(super) fn gen_inline_asm(&mut self, template: &str, outputs: &[crate::ir::AsmOut], inputs: &[(String, Option<String>, ValueId)], clobbers: &[String], targets: &[(String, crate::ir::BlockId)]) {
        // Split real inputs from output-temp aux inputs. Lowering prepends one
        // alloca temp per output (constraint augmented with 'm', name None) before
        // the real inputs; that structural rule is authoritative. The template
        // index heuristic is only a fallback (templates may skip operand indices).
        let mut aux_temps: Vec<ValueId> = Vec::new();
        let mut real_inputs: Vec<(String, Option<String>, ValueId)> = inputs.to_vec();
        if !outputs.is_empty() && !inputs.is_empty() {
            let k = outputs.len();
            let first_k_alloca = inputs.len() >= k
                && inputs[..k].iter().all(|x| matches!(self.find_instr(x.2).map(|i| &i.kind), Some(InstrKind::Alloca { .. })));
            let first_k_m = inputs.len() >= k && inputs[..k].iter().all(|x| x.0.contains('m'));
            if first_k_alloca || first_k_m {
                aux_temps = inputs[..k].iter().map(|x| x.2).collect();
                real_inputs = inputs[k..].to_vec();
            } else if let Some(u) = template_max_index(template) {
                let real_est = u.saturating_sub(outputs.len());
                if inputs.len() > real_est && real_est > 0 {
                    aux_temps = inputs[real_est..].iter().map(|x| x.2).collect();
                    real_inputs = inputs[..real_est].to_vec();
                }
            }
        }
        #[derive(Clone, Copy, PartialEq)]
        enum Kind { Gp, Xmm, Mem, Specific(Reg), Imm, St }
        #[derive(Clone)]
        struct OpDesc {
            constraint: String,
            name: Option<String>,
            val: Option<ValueId>,
            temp_ptr: Option<ValueId>,
            is_output: UnifiedIsOutput,
            kind: Kind,
            reg: Option<Reg>,
            base_reg: Option<Reg>,
            mem_text: Option<String>,
            early_clobber: bool,
            plus: bool,
        }
        type UnifiedIsOutput = bool;
        let mut descs: Vec<OpDesc> = Vec::new();
        for (i, o) in outputs.iter().enumerate() {
            descs.push(OpDesc {
                constraint: o.constraint.clone(), name: o.name.clone(), val: None,
                temp_ptr: aux_temps.get(i).copied(), is_output: true, kind: Kind::Gp, reg: None, base_reg: None, mem_text: None,
                early_clobber: o.constraint.contains('&'), plus: o.constraint.contains('+'),
            });
        }
        for (c, n, v) in &real_inputs {
            descs.push(OpDesc {
                constraint: c.clone(), name: n.clone(), val: Some(*v), temp_ptr: None, is_output: false, kind: Kind::Gp, reg: None, base_reg: None, mem_text: None,
                early_clobber: c.contains('&'), plus: c.contains('+'),
            });
        }
        let n_out = outputs.len();
        // clobbered regs
        let mut clobbered: Vec<Reg> = Vec::new();
        for c in clobbers {
            if let Some(r) = Reg::from_name(c) { clobbered.push(r); }
        }
        // Caller-saved regs first, then callee-saved ones (saved/restored around
        // the asm below). A template may clobber every caller-saved register,
        // as the kernel's call_on_irqstack inline asm does; its "r" operands
        // then have to land in rbx/r12-r15.
        let gp_pool: Vec<Reg> = if self.is64 {
            vec![Reg::RAX, Reg::RCX, Reg::RDX, Reg::RSI, Reg::RDI, Reg::R8, Reg::R9, Reg::R10, Reg::R11,
                 Reg::RBX, Reg::R12, Reg::R13, Reg::R14, Reg::R15]
        } else {
            vec![Reg::RAX, Reg::RCX, Reg::RDX, Reg::RBX, Reg::RSI, Reg::RDI]
        };
        let value_ty_for = |d: &OpDesc, this: &Self| -> Type {
            if let Some(v) = d.val { return this.val_ty_of(v); }
            if let Some(tp) = d.temp_ptr {
                if let Some(p) = this.pointee_ty(tp) { return p; }
            }
            if this.is64 { Type::int(64, true) } else { Type::int(32, true) }
        };
        // choose kinds
        for d in descs.iter_mut() {
            let c = d.constraint.split(':').next().unwrap().to_owned();
            let vty = value_ty_for(d, self);
            if let Some((_, rest)) = c.split_once('{') {
                if let Some(reg) = rest.split_once('}').and_then(|(name, _)| Reg::from_name(name)) {
                    d.kind = Kind::Specific(reg);
                    continue;
                }
            }
            let mut specific: Option<Reg> = None;
            for ch in c.chars() {
                specific = match ch {
                    'a' => Some(Reg::RAX), 'b' => Some(Reg::RBX), 'c' => Some(Reg::RCX), 'd' => Some(Reg::RDX),
                    'S' => Some(Reg::RSI), 'D' => Some(Reg::RDI), _ => specific,
                };
                if specific.is_some() { break; }
            }
            if let Some(r) = specific {
                d.kind = Kind::Specific(r);
            } else if c.contains('f') || c.contains('t') || c.contains('u') {
                d.kind = Kind::St;
            } else if c.contains('x') || c.contains('v') || c.contains('w') {
                d.kind = Kind::Xmm;
            } else if c.contains('r') || c.contains('q') || c.contains('l') {
                d.kind = Kind::Gp;
            } else if c.contains('m') || c.contains('o') || c.contains('V') || c.contains('s') {
                if d.is_output && d.temp_ptr.is_none() { d.kind = Kind::Gp; } else { d.kind = Kind::Mem; }
            } else if c.contains('i') || c.contains('n') {
                // PIC: an "i" operand bound to a global/label address
                // (e.g. percpu_stable_op's &pcpu_hot, computed-goto labels
                // in vdso) cannot be an absolute immediate (R_X86_64_32S
                // is rejected by ld in ET_DYN); route it through the
                // GOT/lea-loaded memory operand path instead.
                let pic_indirect = self.ctx.opts.pic && d.val.map(|v| {
                    matches!(self.find_instr(v).map(|i| &i.kind),
                        Some(InstrKind::ConstGlobal(..)) | Some(InstrKind::ConstBlockAddr(..)))
                }).unwrap_or(false);
                d.kind = if pic_indirect { Kind::Mem } else { Kind::Imm };
            } else if vty.is_float() {
                d.kind = Kind::Xmm;
            } else {
                d.kind = Kind::Gp;
            }
        }
        let mut used_gp: Vec<Reg> = Vec::new();
        let mut used_xmm: Vec<usize> = Vec::new();
        let mut used_st: Vec<usize> = Vec::new();
        let alloc_gp = |used: &mut Vec<Reg>, avoid: &[Reg]| -> Option<Reg> {
            for r in &gp_pool {
                if !used.contains(r) && !avoid.contains(r) && !clobbered.contains(r) { return Some(*r); }
            }
            None
        };
        // Reserve outputs with explicit register constraints (e.g. "=&c")
        // before allocating inputs. Tied inputs ("0", "1", ...) may allocate
        // their referenced output early; without this the output's specific
        // register would be lost and implicit-register templates such as
        // `rep movsq` would read the wrong registers.
        for idx in 0..n_out {
            if descs[idx].reg.is_some() { continue; }
            if let Kind::Specific(r) = descs[idx].kind {
                descs[idx].reg = Some(r);
                if !used_gp.contains(&r) { used_gp.push(r); }
            }
        }
        // allocate inputs first (indices >= n_out)
        let mut input_gp_regs: Vec<Reg> = Vec::new();
        for idx in n_out..descs.len() {
            // Digit constraint ("0".."9"): this input must share the register of
            // output operand N. Allocate that output's register now and tie.
            let cons = descs[idx].constraint.clone();
            if cons.len() == 1 && cons.chars().next().is_some_and(|c| c.is_ascii_digit()) {
                let d = cons.chars().next().unwrap().to_digit(10).unwrap() as usize;
                if d < n_out && descs[d].reg.is_none() {
                    if descs[d].kind == Kind::St {
                        let oc = descs[d].constraint.clone();
                        let want = if oc.contains('u') { Some(1usize) } else if oc.contains('t') { Some(0) } else { None };
                        let si = match want { Some(n) => n, None => (0..8).find(|x| !used_st.contains(x)).unwrap_or(0) };
                        descs[d].reg = Some(st_reg(si));
                        if !used_st.contains(&si) { used_st.push(si); }
                    } else if let Some(r) = alloc_gp(&mut used_gp, &[]) {
                        // allocate output d now (GP pool), skipping early-clobber avoid logic
                        descs[d].reg = Some(r);
                        used_gp.push(r);
                    }
                }
                if d < n_out {
                    if let Some(r) = descs[d].reg {
                        if descs[d].kind == Kind::St {
                            descs[idx].reg = Some(r);
                            descs[idx].kind = Kind::St;
                            continue;
                        }
                        descs[idx].reg = Some(r);
                        descs[idx].kind = Kind::Gp;
                        input_gp_regs.push(r);
                        continue;
                    }
                }
            }
            let kind = descs[idx].kind.clone();
            match kind {
                Kind::Specific(r) => { descs[idx].reg = Some(r); if !used_gp.contains(&r) { used_gp.push(r); } input_gp_regs.push(r); }
                Kind::Gp => {
                    if let Some(r) = alloc_gp(&mut used_gp, &[]) { descs[idx].reg = Some(r); used_gp.push(r); input_gp_regs.push(r); }
                }
                Kind::Xmm => {
                    for i in 0..16usize { if !used_xmm.contains(&i) { descs[idx].reg = Some(xmm_reg(i)); used_xmm.push(i); break; } }
                }
                Kind::St => {
                    let c = descs[idx].constraint.clone();
                    let want = if c.contains('u') { Some(1usize) } else if c.contains('t') { Some(0) } else { None };
                    let si = match want { Some(n) => n, None => (0..8).find(|x| !used_st.contains(x)).unwrap_or(0) };
                    descs[idx].reg = Some(st_reg(si));
                    if !used_st.contains(&si) { used_st.push(si); }
                }
                Kind::Imm => {}
                Kind::Mem => {}
            }
        }
        // outputs
        for idx in 0..n_out {
            if descs[idx].reg.is_some() { continue; }
            let dkind = descs[idx].kind.clone();
            let early = descs[idx].early_clobber;
            let plus = descs[idx].plus;
            // '+' reuse matching input reg by name
            if plus {
                let oname = descs[idx].name.clone();
                let mut reused: Option<Reg> = None;
                for j in n_out..descs.len() {
                    if descs[j].name.is_some() && descs[j].name == oname { reused = descs[j].reg; break; }
                }
                if reused.is_some() && matches!(dkind, Kind::Gp | Kind::Specific(_)) && !early {
                    descs[idx].reg = reused;
                    continue;
                }
            }
            match dkind {
                Kind::Specific(r) => { descs[idx].reg = Some(r); if !used_gp.contains(&r) { used_gp.push(r); } }
                Kind::Gp => {
                    let avoid: Vec<Reg> = if early { let mut v = input_gp_regs.clone(); v.extend(clobbered.iter().copied()); v } else { Vec::new() };
                    if let Some(r) = alloc_gp(&mut used_gp, &avoid) { descs[idx].reg = Some(r); used_gp.push(r); }
                    else if let Some(r) = alloc_gp(&mut used_gp, &[]) { descs[idx].reg = Some(r); used_gp.push(r); }
                    else if !input_gp_regs.is_empty() { descs[idx].reg = Some(input_gp_regs[0]); }
                    else { descs[idx].kind = Kind::Mem; }
                }
                Kind::Xmm => {
                    for i in 0..16usize { if !used_xmm.contains(&i) { descs[idx].reg = Some(xmm_reg(i)); used_xmm.push(i); break; } }
                }
                Kind::St => {
                    let c = descs[idx].constraint.clone();
                    let want = if c.contains('u') { Some(1usize) } else if c.contains('t') { Some(0) } else { None };
                    let si = match want { Some(n) => n, None => (0..8).find(|x| !used_st.contains(x)).unwrap_or(0) };
                    descs[idx].reg = Some(st_reg(si));
                    if !used_st.contains(&si) { used_st.push(si); }
                }
                Kind::Imm => { descs[idx].kind = Kind::Mem; }
                Kind::Mem => {}
            }
        }
        // memory operand texts + base regs
        let rbp_name = if self.is64 { "%rbp" } else { "%ebp" };
        let mut used_base: Vec<Reg> = Vec::new();
        let allocated_regs: Vec<Reg> = descs.iter().filter_map(|x| x.reg).collect();
        for d in descs.iter_mut() {
            if d.kind != Kind::Mem { continue; }
            let v = if d.is_output { d.temp_ptr } else { d.val };
            let vid = match v { Some(x) => x, None => { d.kind = Kind::Gp; continue; } };
            if let Some(disp) = self.alloca_storage.get(&vid.0).copied() {
                d.mem_text = Some(format!("{}({})", disp, rbp_name));
            } else {
                // pick a base scratch not used as allocated reg
                let mut chosen: Option<Reg> = None;
                for r in gp_pool.iter().chain(std::iter::once(&Reg::R10)).chain(std::iter::once(&Reg::R11)) {
                    let allocated = allocated_regs.contains(r);
                    if !allocated && !used_base.contains(r) && !clobbered.contains(r) { chosen = Some(*r); break; }
                }
                if chosen.is_none() {
                    for r in gp_pool.iter() { if !allocated_regs.contains(r) { chosen = Some(*r); break; } }
                }
                let br = chosen.unwrap_or(Reg::RAX);
                used_base.push(br);
                d.base_reg = Some(br);
                d.mem_text = Some(format!("({})", br.name(self.ptr_sz as u8)));
            }
            if let Some((_, seg @ ("gs" | "fs"))) = d.constraint.split_once(':') {
                d.mem_text = d.mem_text.take().map(|mem| format!("%{}:{}", seg, mem));
            }
        }
        // operand text fn
        let operand_text = |d: &OpDesc, this: &Self| -> String {
            match d.kind {
                Kind::Mem => d.mem_text.clone().unwrap_or_else(|| "0(%rbp)".to_string()),
                Kind::Imm => {
                    let v = d.val.and_then(|vid| this.find_instr(vid));
                    match v.map(|ins| &ins.kind) {
                        Some(InstrKind::ConstInt(v)) => format!("${}", v),
                        Some(InstrKind::ConstGlobal(sym, add)) => {
                            if *add == 0 { format!("${}", sym) }
                            else if *add > 0 { format!("${}+{}", sym, add) }
                            else { format!("${}-{}", sym, -add) }
                        }
                        Some(InstrKind::ConstBlockAddr(fname, label)) => {
                            format!("${}", resolve_block_addr(this.ctx.funcs, fname, label))
                        }
                        _ => "$0".to_string(),
                    }
                }
                Kind::Xmm => d.reg.map(|r| r.name(0)).unwrap_or_else(|| "%xmm0".to_string()),
                Kind::St => d.reg.map(|r| r.name(0)).unwrap_or_else(|| "%st(0)".to_string()),
                _ => {
                    let r = d.reg.unwrap_or(Reg::RAX);
                    let vty = value_ty_for(d, this);
                    let sz = if r.is_xmm() { 0 } else { opsize_ty(&vty, this.ctx.model, this.ctx.structs) };
                    r.name(sz)
                }
            }
        };
        // substitution
        let const_texts: Vec<Option<String>> = descs.iter().map(|d| {
            d.val.and_then(|vid| self.find_instr(vid)).and_then(|ins| match &ins.kind {
                InstrKind::ConstInt(v) => Some(v.to_string()),
                _ => None,
            })
        }).collect();
        let sized_texts: Vec<Option<[String; 5]>> = descs.iter().map(|d| {
            match d.reg {
                Some(r) if !r.is_xmm() && !r.is_st() => {
                    let hi = match r {
                        Reg::RAX => "%ah".to_string(), Reg::RBX => "%bh".to_string(),
                        Reg::RCX => "%ch".to_string(), Reg::RDX => "%dh".to_string(),
                        _ => r.name(1),
                    };
                    Some([r.name(1), r.name(2), r.name(4), r.name(8), hi])
                }
                _ => None,
            }
        }).collect();
        let label_texts: Vec<(String, String)> = targets.iter().map(|(n, b)| (n.clone(), self.block_label(*b))).collect();
        let substituted = substitute_template(template, &descs.iter().map(|d| operand_text(d, self)).collect::<Vec<_>>(), &descs.iter().map(|d| d.name.clone()).collect::<Vec<_>>(), &const_texts, &label_texts, &sized_texts);
        // saved callee regs among allocated
        let mut saved_callee: Vec<Reg> = Vec::new();
        for d in &descs {
            if let Some(r) = d.reg {
                let callee_saved = if self.is64 {
                    matches!(r, Reg::RBX | Reg::R12 | Reg::R13 | Reg::R14 | Reg::R15)
                } else {
                    matches!(r, Reg::RBX | Reg::RSI | Reg::RDI)
                };
                if callee_saved && !saved_callee.contains(&r) { saved_callee.push(r); }
            }
        }
        for r in &saved_callee {
            self.emit("push", self.ptr_sz as u8, vec![Operand::Reg(*r)]);
        }
        // load memory bases
        for d in descs.clone() {
            if d.kind == Kind::Mem {
                if let (Some(br), Some(vid)) = (d.base_reg, if d.is_output { d.temp_ptr } else { d.val }) {
                    self.load_val(vid, br, self.ptr_sz as u8);
                }
            }
        }
        // load register inputs
        for idx in n_out..descs.len() {
            let d = descs[idx].clone();
            if let (Some(vid), Some(r)) = (d.val, d.reg) {
                match d.kind {
                    Kind::Xmm => {
                        let vty = self.val_ty_of(vid);
                        let vsz = ty_size(&vty, self.ctx.model, self.ctx.structs);
                        if vsz == 16 {
                            self.emit("movups", 0, vec![self.home_op(vid), Operand::Reg(r)]);
                        } else if vty.is_float() {
                            self.load_float_val(vid, r);
                        } else {
                            let w = opsize_ty(&vty, self.ctx.model, self.ctx.structs);
                            self.load_val(vid, Reg::RAX, w);
                            if w == 4 { self.emit("movd", 0, vec![Operand::Reg(Reg::RAX), Operand::Reg(r)]); }
                            else { self.emit("movq", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(r)]); }
                        }
                    }
                    Kind::Mem => {}
                    Kind::St => {
                        // loaded in stack-slot order below
                    }
                    Kind::Imm => {}
                    _ => {
                        let vty = self.val_ty_of(vid);
                        let w = opsize_ty(&vty, self.ctx.model, self.ctx.structs);
                        self.load_val(vid, r, w);
                    }
                }
            }
        }
        // x87 inputs: fld pushes onto st(0), so load operands from the highest
        // target stack slot downward to finish with each value in its slot.
        let mut st_inputs: Vec<usize> = (n_out..descs.len())
            .filter(|&i| descs[i].kind == Kind::St && descs[i].val.is_some())
            .collect();
        st_inputs.sort_by_key(|&i| std::cmp::Reverse(descs[i].reg.map(|r| r.num()).unwrap_or(0)));
        for idx in st_inputs {
            let d = descs[idx].clone();
            if let Some(vid) = d.val {
                let vty = self.val_ty_of(vid);
                let (op, sz) = match float_bits(&vty) { Some(32) => ("fld", 4u8), Some(80) => ("fldt", 0u8), _ => ("fld", 8u8) };
                self.emit(op, sz, vec![self.home_op(vid)]);
            }
        }
        // load '+' output initial values (from same-named input, or from temp memory)
        for idx in 0..n_out {
            let d = descs[idx].clone();
            if !d.plus { continue; }
            let target_reg = match d.reg { Some(r) => r, None => continue };
            let mut init_val: Option<ValueId> = None;
            for j in n_out..descs.len() {
                if d.name.is_some() && descs[j].name == d.name { init_val = descs[j].val; break; }
            }
            if descs[idx].reg.is_some() && init_val.is_some() {
                // if reg was reused from that input, already loaded
                let reused = (n_out..descs.len()).any(|j| descs[j].reg == d.reg && descs[j].val == init_val);
                if reused { continue; }
            }
            if let Some(vid) = init_val {
                match d.kind {
                    Kind::Xmm => {
                        let vty = self.val_ty_of(vid);
                        let vsz = ty_size(&vty, self.ctx.model, self.ctx.structs);
                        if vsz == 16 {
                            self.emit("movups", 0, vec![self.home_op(vid), Operand::Reg(target_reg)]);
                        } else if vty.is_float() {
                            self.load_float_val(vid, target_reg);
                        } else {
                            self.load_val(vid, target_reg, opsize_ty(&vty, self.ctx.model, self.ctx.structs));
                        }
                    }
                    Kind::St => { let vty = self.val_ty_of(vid); let (op, sz) = match float_bits(&vty) { Some(32) => ("fld", 4u8), Some(80) => ("fldt", 0u8), _ => ("fld", 8u8) }; self.emit(op, sz, vec![self.home_op(vid)]); }
                    Kind::Imm => {}
                    Kind::Mem => {}
                    _ => { let vty = self.val_ty_of(vid); self.load_val(vid, target_reg, opsize_ty(&vty, self.ctx.model, self.ctx.structs)); }
                }
            } else if let Some(tp) = d.temp_ptr {
                // initial value lives in temp memory
                match d.kind {
                    Kind::Mem => {}
                    Kind::Xmm => {
                        let pty = self.pointee_ty(tp).unwrap_or_else(|| Type::float_ty(64));
                        let psz = ty_size(&pty, self.ctx.model, self.ctx.structs);
                        if let Some(disp) = self.alloca_storage.get(&tp.0).copied() {
                            if psz == 16 {
                                self.emit("movups", 0, vec![mem_rbp(disp), Operand::Reg(target_reg)]);
                            } else {
                                let op = if float_bits(&pty) == Some(32) { "movss" } else { "movsd" };
                                self.emit(op, 0, vec![mem_rbp(disp), Operand::Reg(target_reg)]);
                            }
                        } else {
                            self.load_val(tp, Reg::RAX, self.ptr_sz as u8);
                            if psz == 16 {
                                self.emit("movups", 0, vec![mem_reg(Reg::RAX, 0), Operand::Reg(target_reg)]);
                            } else {
                                let op = if float_bits(&pty) == Some(32) { "movss" } else { "movsd" };
                                self.emit(op, 0, vec![mem_reg(Reg::RAX, 0), Operand::Reg(target_reg)]);
                            }
                        }
                    }
                    _ => {
                        let w = opsize_ty(&value_ty_for(&d, self), self.ctx.model, self.ctx.structs);
                        if let Some(disp) = self.alloca_storage.get(&tp.0).copied() {
                            self.emit("mov", w, vec![mem_rbp(disp), Operand::Reg(target_reg)]);
                        } else {
                            self.load_val(tp, Reg::RAX, self.ptr_sz as u8);
                            self.emit("mov", w, vec![mem_reg(Reg::RAX, 0), Operand::Reg(target_reg)]);
                        }
                    }
                }
            }
        }
        self.scope_counter += 1;
        let scope = self.func_idx as u32 * 100000 + self.scope_counter;
        match parse_raw_text(&substituted, self.ctx.target.arch, scope, &self.cur_section.clone()) {
            Ok(items) => {
                for it in &items {
                    if let AsmItem::Section { name, .. } = it { self.cur_section = name.clone(); }
                }
                self.items.extend(items);
            }
            Err(e) => {
                if std::env::var_os("RCC_DEBUG_ASM").is_some() {
                    eprintln!("asm fragment parse failed: {} | template={:?}", e, substituted);
                }
                for line in substituted.lines() {
                    if !line.trim().is_empty() {
                        self.items.push(AsmItem::RawText(line.to_string()));
                    }
                }
            }
        }
        // store register outputs to temps
        for idx in 0..n_out {
            let d = descs[idx].clone();
            if d.kind == Kind::Mem { continue; }
            let (tp, r) = match (d.temp_ptr, d.reg) { (Some(tp), Some(r)) => (tp, r), _ => continue };
            let oty = value_ty_for(&d, self);
            if d.kind == Kind::St {
                let (op, sz) = match float_bits(&oty) { Some(32) => ("fstp", 4u8), Some(80) => ("fstpt", 0u8), _ => ("fstp", 8u8) };
                if let Some(disp) = self.alloca_storage.get(&tp.0).copied() {
                    self.emit(op, sz, vec![mem_rbp(disp)]);
                } else {
                    let scratch = if r == Reg::RAX { Reg::RCX } else { Reg::RAX };
                    self.load_val(tp, scratch, self.ptr_sz as u8);
                    self.emit(op, sz, vec![mem_reg(scratch, 0)]);
                }
            } else if d.kind == Kind::Xmm {
                let osz = ty_size(&oty, self.ctx.model, self.ctx.structs);
                if let Some(disp) = self.alloca_storage.get(&tp.0).copied() {
                    if osz == 16 {
                        self.emit("movups", 0, vec![Operand::Reg(r), mem_rbp(disp)]);
                    } else {
                        let op = if float_bits(&oty) == Some(32) { "movss" } else { "movsd" };
                        self.emit(op, 0, vec![Operand::Reg(r), mem_rbp(disp)]);
                    }
                } else {
                    let scratch = if r == Reg::RAX { Reg::RCX } else { Reg::RAX };
                    self.load_val(tp, scratch, self.ptr_sz as u8);
                    if osz == 16 {
                        self.emit("movups", 0, vec![Operand::Reg(r), mem_reg(scratch, 0)]);
                    } else {
                        let op = if float_bits(&oty) == Some(32) { "movss" } else { "movsd" };
                        self.emit(op, 0, vec![Operand::Reg(r), mem_reg(scratch, 0)]);
                    }
                }
            } else {
                let w = opsize_ty(&oty, self.ctx.model, self.ctx.structs);
                if let Some(disp) = self.alloca_storage.get(&tp.0).copied() {
                    self.emit("mov", w, vec![Operand::Reg(r), mem_rbp(disp)]);
                } else {
                    let scratch = if r == Reg::RAX { Reg::RCX } else { Reg::RAX };
                    // if scratch equals another allocated reg with pending output, pick R10/R8 fallback
                    let scratch = if descs.iter().take(n_out).any(|x| x.reg == Some(scratch) && x.reg != Some(r)) {
                        if self.is64 { Reg::R10 } else { scratch }
                    } else { scratch };
                    self.load_val(tp, scratch, self.ptr_sz as u8);
                    self.emit("mov", w, vec![Operand::Reg(r), mem_reg(scratch, 0)]);
                }
            }
        }
        for r in saved_callee.iter().rev() {
            self.emit("pop", self.ptr_sz as u8, vec![Operand::Reg(*r)]);
        }
    }
}

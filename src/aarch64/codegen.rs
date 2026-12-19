//! IR -> GNU AArch64 assembly code generator (AAPCS64).
//!
//! Values live in frame slots (simple, correct stack-based lowering). Phis are
//! resolved with edge trampolines and a per-block staging area so parallel
//! copies are preserved.

use std::collections::{HashMap, HashSet, VecDeque};

use crate::ast::{ArrayLen, BinOp, DataModel, StructTable, Type, TypeKind, UnOp};
use crate::codegen::CodeGenOpts;
use crate::ir::{
    AtomicOrder, AtomicRmwOp, Block, BlockId, CastKind, Instr, InstrKind, IrConst, IrFunction,
    IrGlobal, IrModule, Terminator, ValueId,
};
use crate::target::TargetInfo;

/// The shared driver currently drops `-mgeneral-regs-only` for AArch64, so
/// detect it from the process arguments as well as `CodeGenOpts::no_sse`.
/// Kernel C is compiled with this flag; FP/SIMD is disabled at EL1, so saving
/// q0-q7 in variadic prologues would trap (EC=0x07).
fn general_regs_only() -> bool {
    use std::sync::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| std::env::args_os().any(|a| a == "-mgeneral-regs-only"))
}

pub fn compile(
    ir: &IrModule,
    tgt: &TargetInfo,
    structs: &StructTable,
    model: &DataModel,
    opts: &CodeGenOpts,
) -> Result<String, String> {
    let mut out = String::new();
    for raw in &ir.top_asm {
        out.push_str(raw);
        out.push('\n');
    }
    out.push_str(".text\n");
    let ctx = ModCtx { ir, tgt, structs, model, opts };
    // Emit only reachable static inline functions (GCC never emits unused
    // header inlines; some contain asm "i" constraints that are only valid
    // after inlining at constant call sites).
    fn seed_fn(
        name: &str,
        fn_indices: &HashMap<&str, Vec<usize>>,
        keep_fn: &mut HashSet<usize>,
        work: &mut Vec<usize>,
    ) {
        if let Some(indices) = fn_indices.get(name) {
            for &idx in indices {
                if keep_fn.insert(idx) {
                    work.push(idx);
                }
            }
        }
    }
    let mut fn_indices: HashMap<&str, Vec<usize>> = HashMap::new();
    for (idx, f) in ir.functions.iter().enumerate() {
        fn_indices.entry(f.name.as_str()).or_default().push(idx);
    }
    let mut keep_fn: HashSet<usize> = HashSet::new();
    let mut work: Vec<usize> = Vec::new();
    for (idx, f) in ir.functions.iter().enumerate() {
        let is_static_inline = f.is_static && f.is_inline;
        if !is_static_inline || f.used || f.weak {
            if keep_fn.insert(idx) {
                work.push(idx);
            }
        }
    }
    // Globals may take the address of static inline functions.
    fn collect_const_refs(c: &IrConst, out: &mut Vec<String>) {
        match c {
            IrConst::Global(n, _) => out.push(n.clone()),
            IrConst::BlockAddr(f, _) => out.push(f.clone()),
            IrConst::Array(v) | IrConst::Struct(v) => {
                for e in v {
                    collect_const_refs(e, out);
                }
            }
            _ => {}
        }
    }
    let mut global_refs: Vec<String> = Vec::new();
    for g in &ir.globals {
        if let Some(init) = &g.init {
            collect_const_refs(init, &mut global_refs);
        }
        if let Some(a) = &g.alias {
            global_refs.push(a.clone());
        }
    }
    for name in &global_refs {
        seed_fn(name, &fn_indices, &mut keep_fn, &mut work);
    }
    // Also keep functions named in raw top-asms conservatively? Names only
    // matter if symbol exists; skip unknown.
    let fn_names: Vec<&str> = ir.functions.iter().map(|f| f.name.as_str()).collect();
    while let Some(idx) = work.pop() {
        let f = &ir.functions[idx];
        let mut refs: Vec<String> = Vec::new();
        for b in &f.blocks {
            for ins in &b.instrs {
                match &ins.kind {
                    InstrKind::ConstGlobal(n, _) if !n.starts_with('@') => refs.push(n.clone()),
                    InstrKind::ConstBlockAddr(n, _) => refs.push(n.clone()),
                    InstrKind::InlineAsm { template, .. } => {
                        for cand in &fn_names {
                            if template.contains(*cand) {
                                refs.push((*cand).to_string());
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if let Some(a) = &f.alias {
            refs.push(a.clone());
        }
        for r in &refs {
            seed_fn(r, &fn_indices, &mut keep_fn, &mut work);
        }
    }
    // Emit kept functions in original order, preserving function indices for
    // block labels (index = original position in ir.functions).
    for (idx, f) in ir.functions.iter().enumerate() {
        if !keep_fn.contains(&idx) {
            continue;
        }
        emit_function(&mut out, &ctx, idx, f)?;
    }
    for g in &ir.globals {
        emit_global(&mut out, &ctx, g)?;
    }
    out.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    Ok(out)
}

struct ModCtx<'a> {
    ir: &'a IrModule,
    tgt: &'a TargetInfo,
    structs: &'a StructTable,
    model: &'a DataModel,
    opts: &'a CodeGenOpts,
}

fn sanitize_label(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

fn block_label_name(fn_idx: usize, block_id: u32, label: Option<&str>) -> String {
    match label {
        Some(l) => format!(".L{}.__rcc{}_{}", sanitize_label(l), fn_idx, block_id),
        None => format!(".Lfn{}_b{}", fn_idx, block_id),
    }
}

fn resolve_block_addr(ir: &IrModule, fname: &str, label: &str) -> String {
    for (idx, f) in ir.functions.iter().enumerate() {
        if f.name == fname {
            for b in &f.blocks {
                if b.label.as_deref() == Some(label) {
                    return block_label_name(idx, b.id.0, Some(label));
                }
            }
            return block_label_name(idx, 0, Some(label));
        }
    }
    format!(".L{}.__rcc0_0", sanitize_label(label))
}

fn type_size(ty: &Type, model: &DataModel, structs: &StructTable) -> usize {
    crate::ast::size_of(ty, model, structs).unwrap_or(0)
}

fn type_align(ty: &Type, model: &DataModel, structs: &StructTable) -> usize {
    crate::ast::align_of(ty, model, structs).max(1)
}

fn is_agg(ty: &Type) -> bool {
    matches!(
        ty.kind,
        TypeKind::Struct(_) | TypeKind::Union(_) | TypeKind::Array { .. }
    )
}

fn is_wide_int(ty: &Type, structs: &StructTable) -> bool {
    matches!(int_kind(ty, structs), Some((bits, _)) if bits > 64)
}

fn int_kind(ty: &Type, structs: &StructTable) -> Option<(u32, bool)> {
    match &ty.kind {
        TypeKind::Bool => Some((8, false)),
        TypeKind::Int { bits, signed, .. } => Some((*bits, *signed)),
        TypeKind::Enum(id) => {
            let en = structs.enums.get(*id as usize)?;
            int_kind(&en.underlying, structs).or(Some((32, true)))
        }
        TypeKind::Pointer(_) => Some((64, false)),
        _ => None,
    }
}

fn float_bits_of(ty: &Type) -> Option<u32> {
    match &ty.kind {
        TypeKind::Float { bits } if *bits == 32 || *bits == 64 => Some(*bits),
        _ => None,
    }
}

fn canonical_bits(v: i128, bits: u32, signed: bool) -> u64 {
    if bits >= 64 {
        return v as u64;
    }
    let mask = (1u64 << bits) - 1;
    let low = (v as u128 as u64) & mask;
    if signed && ((low >> (bits - 1)) & 1) != 0 {
        low | !mask
    } else {
        low
    }
}

fn round_up(v: u64, a: u64) -> u64 {
    if a <= 1 {
        v
    } else {
        ((v + a - 1) / a) * a
    }
}

fn slot_size_for(ty: &Type, model: &DataModel, structs: &StructTable) -> u64 {
    if is_agg(ty) {
        round_up(type_size(ty, model, structs).max(1) as u64, 8)
    } else if matches!(int_kind(ty, structs), Some((bits, _)) if bits > 64) {
        16
    } else {
        8
    }
}

fn slot_align_for(ty: &Type, model: &DataModel, structs: &StructTable) -> u64 {
    if is_agg(ty) {
        let a = type_align(ty, model, structs) as u64;
        round_up(a.max(8), 8).min(16)
    } else if matches!(int_kind(ty, structs), Some((bits, _)) if bits > 64) {
        8
    } else {
        8
    }
}

// ---------------------------------------------------------------------------
// ABI classification (AAPCS64)
// ---------------------------------------------------------------------------

fn flatten_hfa(
    ty: &Type,
    base: usize,
    structs: &StructTable,
    model: &DataModel,
    out: &mut Vec<(usize, u32)>,
) -> bool {
    match &ty.kind {
        TypeKind::Float { bits } if *bits == 32 || *bits == 64 => {
            out.push((base, *bits));
            true
        }
        TypeKind::Struct(id) => {
            let Some(info) = structs.structs.get(*id as usize) else {
                return false;
            };
            if info.is_union || info.incomplete {
                return false;
            }
            for f in &info.fields {
                if f.bitfield.is_some() {
                    return false;
                }
                if !flatten_hfa(&f.ty, base + f.offset, structs, model, out) {
                    return false;
                }
            }
            true
        }
        TypeKind::Array { elem, len } => {
            let ArrayLen::Const(n) = len else {
                return false;
            };
            let esz = type_size(elem, model, structs);
            for i in 0..*n {
                if !flatten_hfa(elem, base + i * esz, structs, model, out) {
                    return false;
                }
            }
            true
        }
        _ => false,
    }
}

/// Returns (element bits, members with byte offsets) for a homogeneous float
/// aggregate (up to 4 members, no padding).
fn hfa_info(ty: &Type, structs: &StructTable, model: &DataModel) -> Option<(u32, Vec<(usize, u32)>)> {
    if !is_agg(ty) || matches!(ty.kind, TypeKind::Union(_)) {
        return None;
    }
    let mut leaves = Vec::new();
    if !flatten_hfa(ty, 0, structs, model, &mut leaves) {
        return None;
    }
    if leaves.is_empty() || leaves.len() > 4 {
        return None;
    }
    let bits = leaves[0].1;
    if leaves.iter().any(|(_, b)| *b != bits) {
        return None;
    }
    let esz = (bits / 8) as usize;
    if type_size(ty, model, structs) != leaves.len() * esz {
        return None;
    }
    for (i, (off, _)) in leaves.iter().enumerate() {
        if *off != i * esz {
            return None;
        }
    }
    Some((bits, leaves))
}

#[derive(Clone, Copy, Debug)]
enum Loc {
    Gp(usize, usize),
    Fp(usize, usize),
    Stack(usize, usize),
    /// Composite larger than 16 bytes (non-HFA): passed by reference in a GP reg.
    RefGp(usize),
    /// Composite larger than 16 bytes passed by reference via a stack slot.
    RefStack(usize),
    None,
}

#[derive(Clone, Copy, Debug, Default)]
struct ArgState {
    ngrn: usize,
    nsrn: usize,
    nsaa: usize,
}

fn classify_args(p_tys: &[Type], structs: &StructTable, model: &DataModel) -> (Vec<Loc>, ArgState) {
    let mut st = ArgState::default();
    let mut locs = Vec::with_capacity(p_tys.len());
    let ahead = |v: usize, a: usize| -> usize {
        let a = if a == 0 { 1 } else { a };
        ((v + a - 1) / a) * a
    };
    for ty in p_tys {
        let sz = type_size(ty, model, structs);
        if ty.is_void() || (is_agg(ty) && sz == 0) {
            locs.push(Loc::None);
            continue;
        }
        if is_agg(ty) {
            if let Some((_, members)) = hfa_info(ty, structs, model) {
                let n = members.len();
                if st.nsrn + n <= 8 {
                    locs.push(Loc::Fp(st.nsrn, n));
                    st.nsrn += n;
                } else {
                    st.nsrn = 8;
                    let al = type_align(ty, model, structs).max(8);
                    let off = ahead(st.nsaa, al);
                    let sz8 = ((sz + 7) / 8) * 8;
                    locs.push(Loc::Stack(off, sz8));
                    st.nsaa = off + sz8;
                }
                continue;
            }
            if sz <= 16 {
                let n = (sz + 7) / 8;
                if st.ngrn + n <= 8 {
                    locs.push(Loc::Gp(st.ngrn, n));
                    st.ngrn += n;
                } else {
                    st.ngrn = 8;
                    let al = type_align(ty, model, structs).max(8);
                    let off = ahead(st.nsaa, al);
                    let sz8 = ((sz + 7) / 8) * 8;
                    locs.push(Loc::Stack(off, sz8));
                    st.nsaa = off + sz8;
                }
            } else {
                // AAPCS64: composites larger than 16 bytes (non-HFA) are
                // replaced by a pointer to a caller-allocated copy and passed
                // like a pointer (GP register, or stack slot when NGRN is full).
                if st.ngrn < 8 {
                    locs.push(Loc::RefGp(st.ngrn));
                    st.ngrn += 1;
                } else {
                    let off = ahead(st.nsaa, 8);
                    locs.push(Loc::RefStack(off));
                    st.nsaa = off + 8;
                }
            }
        } else if matches!(int_kind(ty, structs), Some((bits, _)) if bits > 64) {
            if st.ngrn + 2 <= 8 {
                locs.push(Loc::Gp(st.ngrn, 2));
                st.ngrn += 2;
            } else {
                st.ngrn = 8;
                let al = type_align(ty, model, structs).max(8);
                let off = ahead(st.nsaa, al);
                locs.push(Loc::Stack(off, 16));
                st.nsaa = off + 16;
            }
        } else if ty.is_float() {
            if st.nsrn < 8 {
                locs.push(Loc::Fp(st.nsrn, 1));
                st.nsrn += 1;
            } else {
                let off = ahead(st.nsaa, 8);
                locs.push(Loc::Stack(off, 8));
                st.nsaa = off + 8;
            }
        } else {
            if st.ngrn < 8 {
                locs.push(Loc::Gp(st.ngrn, 1));
                st.ngrn += 1;
            } else {
                let off = ahead(st.nsaa, 8);
                locs.push(Loc::Stack(off, 8));
                st.nsaa = off + 8;
            }
        }
    }
    (locs, st)
}

#[derive(Clone, Debug)]
enum RetClass {
    Void,
    Int(u32, bool),
    Float(u32),
    Hfa(u32, usize),
    Agg(usize),
    Hidden(usize),
}

fn classify_ret(ty: &Type, structs: &StructTable, model: &DataModel) -> RetClass {
    if ty.is_void() {
        return RetClass::Void;
    }
    if is_agg(ty) {
        let sz = type_size(ty, model, structs);
        if sz == 0 {
            return RetClass::Void;
        }
        if let Some((bits, members)) = hfa_info(ty, structs, model) {
            return RetClass::Hfa(bits, members.len());
        }
        if sz <= 16 {
            return RetClass::Agg(sz);
        }
        return RetClass::Hidden(sz);
    }
    if let Some(bits) = float_bits_of(ty) {
        return RetClass::Float(bits);
    }
    if let Some((bits, signed)) = int_kind(ty, structs) {
        if bits > 64 {
            return RetClass::Agg((bits / 8) as usize);
        }
        return RetClass::Int(bits, signed);
    }
    RetClass::Void
}

// ---------------------------------------------------------------------------
// Per-function generator
// ---------------------------------------------------------------------------

struct FnGen<'a> {
    ctx: &'a ModCtx<'a>,
    func: &'a IrFunction,
    idx: usize,
    out: String,

    val_ty: HashMap<u32, Type>,
    defs: HashMap<u32, (usize, usize)>,
    asm_mem_addr: HashMap<(u32, usize), ValueId>,
    skip_ids: HashSet<u32>,

    value_disp: HashMap<u32, i64>,
    alloca_disp: HashMap<u32, i64>,
    ref_arg_temp: HashMap<(u32, usize), i64>,
    hidden_disp: Option<i64>,
    va_save_disp: Option<i64>,
    phi_stage: HashMap<u32, (i64, u64)>,
    frame_size: u64,

    ret_ty: Type,
    ret_class: RetClass,
    param_tys: Vec<Type>,
    param_locs: Vec<Loc>,
    param_state: ArgState,
    is_variadic: bool,
    has_vastart: bool,

    label_counter: usize,
    edge_labels: HashMap<(u32, u32), String>,
    edge_trampolines: Vec<(u32, u32)>,
}

impl<'a> FnGen<'a> {
    fn new(ctx: &'a ModCtx<'a>, idx: usize, func: &'a IrFunction) -> Result<Self, String> {
        let (ret_ty, is_variadic) = match &func.ty.kind {
            TypeKind::Func { ret, variadic, .. } => ((**ret).clone(), *variadic),
            _ => (Type::void(), false),
        };
        let param_tys: Vec<Type> = func.params.iter().map(|p| p.ty.clone()).collect();
        let mut val_ty = HashMap::new();
        let mut defs = HashMap::new();
        for (i, p) in func.params.iter().enumerate() {
            val_ty.insert(i as u32, p.ty.clone());
        }
        let mut has_vastart = false;
        for (bi, b) in func.blocks.iter().enumerate() {
            for (ii, ins) in b.instrs.iter().enumerate() {
                val_ty.insert(ins.id.0, ins.ty.clone());
                defs.insert(ins.id.0, (bi, ii));
                if matches!(ins.kind, InstrKind::VaStart { .. }) {
                    has_vastart = true;
                }
            }
        }
        let ret_class = classify_ret(&ret_ty, ctx.structs, ctx.model);
        let (param_locs, param_state) = classify_args(&param_tys, ctx.structs, ctx.model);
        // Memory-constraint recovery for "Q" inputs: the shared lowering
        // currently evaluates `"Q" (*(volatile T *)p)` as a value Load instead
        // of an lvalue address. Recover the address from the Load's pointer and
        // drop the spurious load when it has no other users.
        let mut asm_mem_addr: HashMap<(u32, usize), ValueId> = HashMap::new();
        let mut skip_ids: HashSet<u32> = HashSet::new();
        {
            let uses = count_value_uses(func);
            for b in &func.blocks {
                for ins in &b.instrs {
                    if let InstrKind::InlineAsm { inputs, outputs, .. } = &ins.kind {
                        let n_out = outputs.len();
                        for (ri, (c, _, v)) in inputs[n_out..].iter().enumerate() {
                            let core: String = c
                                .chars()
                                .filter(|ch| !matches!(ch, '=' | '+' | '&' | '%' | '*' | '?'))
                                .collect();
                            if core == "Q" {
                                if let Some(&(bi, ii)) = defs.get(&v.0) {
                                    if let InstrKind::Load { ptr } = &func.blocks[bi].instrs[ii].kind {
                                        asm_mem_addr.insert((ins.id.0, n_out + ri), *ptr);
                                        if uses.get(&v.0).copied().unwrap_or(0) == 1 {
                                            skip_ids.insert(v.0);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let mut g = FnGen {
            ctx,
            func,
            idx,
            out: String::new(),
            val_ty,
            defs,
            asm_mem_addr,
            skip_ids,
            value_disp: HashMap::new(),
            alloca_disp: HashMap::new(),
            ref_arg_temp: HashMap::new(),
            hidden_disp: None,
            va_save_disp: None,
            phi_stage: HashMap::new(),
            frame_size: 0,
            ret_ty,
            ret_class,
            param_tys,
            param_locs,
            param_state,
            is_variadic,
            has_vastart,
            label_counter: 0,
            edge_labels: HashMap::new(),
            edge_trampolines: Vec::new(),
        };
        g.layout()?;
        Ok(g)
    }

    fn err(&self, msg: impl Into<String>) -> String {
        format!(
            "rcc: error: aarch64 codegen in function '{}': {}",
            self.func.name,
            msg.into()
        )
    }

    fn line(&mut self, s: &str) {
        self.out.push_str("    ");
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn label(&mut self, s: &str) {
        self.out.push_str(s);
        self.out.push_str(":\n");
    }

    fn new_label(&mut self, tag: &str) -> String {
        self.label_counter += 1;
        format!(".Lfn{}_L{}_{}", self.idx, tag, self.label_counter)
    }

    // -- frame layout ------------------------------------------------------

    fn alloc_obj(&mut self, cursor: &mut u64, size: u64, align: u64) -> i64 {
        let a = align.max(1);
        *cursor = round_up(*cursor, a);
        *cursor += size.max(1);
        let end = *cursor;
        -(end as i64)
    }

    fn layout(&mut self) -> Result<(), String> {
        let ctx = self.ctx;
        let mut cursor: u64 = 0;

        // Allocate slots for params and instruction results. Values that fit
        // an 8-byte home are colored by liveness so non-overlapping
        // temporaries share stack slots; without this, large functions get
        // tens-of-KB frames and overflow the 16 KiB kernel stacks.
        let func = self.func;
        let blocks = &func.blocks;
        let entry_idx = blocks.iter().position(|b| b.id.0 == 0).unwrap_or(0);
        let mut ids: Vec<(u32, Type)> = Vec::new();
        let mut def_block_of: HashMap<u32, usize> = HashMap::new();
        let mut entry_defs: HashSet<u32> = HashSet::new();
        for (i, p) in func.params.iter().enumerate() {
            ids.push((i as u32, p.ty.clone()));
            def_block_of.insert(i as u32, entry_idx);
            entry_defs.insert(i as u32);
        }
        for (bi, b) in blocks.iter().enumerate() {
            for ins in &b.instrs {
                // A fixed local's address is always x29 + offset. Keeping an
                // extra pointer live from entry inflates deep kernel stacks.
                if !matches!(ins.kind, InstrKind::Alloca { count: None }) {
                    ids.push((ins.id.0, ins.ty.clone()));
                    def_block_of.insert(ins.id.0, bi);
                }
            }
        }
        let mut extra_uses: HashMap<u32, Vec<ValueId>> = HashMap::new();
        for (&(iid, _), ptr) in &self.asm_mem_addr {
            extra_uses.entry(iid).or_default().push(*ptr);
        }
        let mut colorable: Vec<u32> = Vec::new();
        let mut noncolorable: Vec<(u32, u64, u64)> = Vec::new();
        for (id, ty) in &ids {
            let sz = slot_size_for(ty, ctx.model, ctx.structs);
            let al = slot_align_for(ty, ctx.model, ctx.structs);
            if sz == 8 && al <= 8 && def_block_of.contains_key(id) {
                colorable.push(*id);
            } else {
                noncolorable.push((*id, sz, al));
            }
        }
        let mut returns_twice_calls = HashSet::new();
        for b in blocks {
            for ins in &b.instrs {
                if let InstrKind::Call { callee, .. } = &ins.kind {
                    if self.val_ty(*callee).is_returns_twice_func() {
                        returns_twice_calls.insert(ins.id.0);
                    }
                }
            }
        }
        let colors = color_value_homes(
            blocks,
            &colorable,
            &def_block_of,
            &extra_uses,
            &entry_defs,
            entry_idx,
            &returns_twice_calls,
        );
        if !colorable.is_empty() {
            let num_colors = colors.iter().copied().max().unwrap_or(0) + 1;
            let base = self.alloc_obj(&mut cursor, (num_colors * 8) as u64, 8);
            for (i, &vid) in colorable.iter().enumerate() {
                self.value_disp.insert(vid, base + (colors[i] * 8) as i64);
            }
        }
        for (id, sz, al) in noncolorable {
            let d = self.alloc_obj(&mut cursor, sz, al);
            self.value_disp.insert(id, d);
        }
        // Static allocas.
        for b in &self.func.blocks {
            for ins in &b.instrs {
                if let InstrKind::Alloca { count: None } = &ins.kind {
                    let elem = match &ins.ty.kind {
                        TypeKind::Pointer(p) => (**p).clone(),
                        _ => Type::int(8, false),
                    };
                    let sz = type_size(&elem, ctx.model, ctx.structs).max(1) as u64;
                    let al = type_align(&elem, ctx.model, ctx.structs).min(16).max(1) as u64;
                    let d = self.alloc_obj(&mut cursor, sz, al);
                    self.alloca_disp.insert(ins.id.0, d);
                }
            }
        }
        // Caller-side temporaries for composites passed by reference (>16B).
        {
            let func = self.func;
            let mut temps: Vec<(u32, usize, u64, u64)> = Vec::new();
            for b in &func.blocks {
                for ins in &b.instrs {
                    if let InstrKind::Call { args, sizes, .. } = &ins.kind {
                        for (ai, a) in args.iter().enumerate() {
                            if sizes.get(ai).map(|s| s.is_some()).unwrap_or(false) {
                                continue;
                            }
                            let Some(ty) = self.val_ty.get(&a.0).cloned() else { continue };
                            if is_agg(&ty) && hfa_info(&ty, ctx.structs, ctx.model).is_none() {
                                let sz = type_size(&ty, ctx.model, ctx.structs);
                                if sz > 16 {
                                    let al = (type_align(&ty, ctx.model, ctx.structs) as u64).min(16).max(8);
                                    temps.push((ins.id.0, ai, round_up(sz as u64, 8), al));
                                }
                            }
                        }
                    }
                }
            }
            for (cid, ai, sz, al) in temps {
                let d = self.alloc_obj(&mut cursor, sz, al);
                self.ref_arg_temp.insert((cid, ai), d);
            }
        }
        // Hidden sret pointer slot.
        if matches!(self.ret_class, RetClass::Hidden(_)) {
            let d = self.alloc_obj(&mut cursor, 8, 8);
            self.hidden_disp = Some(d);
        }
        // Varargs register save area: 8 GP (64B) + 8 FP (128B) = 192B.
        if self.has_vastart {
            let d = self.alloc_obj(&mut cursor, 192, 16);
            self.va_save_disp = Some(d);
        }
        // Phi staging area: one slot per phi of the block with the largest
        // total phi bytes (edges into different blocks never execute together).
        let mut max_phi_bytes: u64 = 0;
        for b in &self.func.blocks {
            let mut tot = 0u64;
            for ins in &b.instrs {
                if matches!(ins.kind, InstrKind::Phi { .. }) {
                    tot += slot_size_for(&ins.ty, ctx.model, ctx.structs);
                }
            }
            max_phi_bytes = max_phi_bytes.max(tot);
        }
        if max_phi_bytes > 0 {
            let base = self.alloc_obj(&mut cursor, max_phi_bytes, 8);
            for b in &self.func.blocks {
                let mut off = 0u64;
                for ins in &b.instrs {
                    if matches!(ins.kind, InstrKind::Phi { .. }) {
                        let len = slot_size_for(&ins.ty, ctx.model, ctx.structs);
                        self.phi_stage.insert(ins.id.0, (base + off as i64, len));
                        off += len;
                    }
                }
            }
        }
        self.frame_size = round_up(cursor, 16);
        Ok(())
    }

    // -- simple helpers ----------------------------------------------------

    fn val_ty(&self, id: ValueId) -> Type {
        self.val_ty
            .get(&id.0)
            .cloned()
            .unwrap_or_else(|| Type::int(32, true))
    }

    fn disp_of(&self, id: ValueId) -> Result<i64, String> {
        if let Some(&d) = self.alloca_disp.get(&id.0) {
            return Ok(d);
        }
        self.value_disp
            .get(&id.0)
            .copied()
            .ok_or_else(|| self.err(format!("no home slot for value %{}", id.0)))
    }

    fn block_label(&self, id: u32) -> String {
        let label = self
            .func
            .blocks
            .iter()
            .find(|b| b.id.0 == id)
            .and_then(|b| b.label.as_deref());
        block_label_name(self.idx, id, label)
    }

    fn wreg(x: &str) -> String {
        if let Some(rest) = x.strip_prefix('x') {
            format!("w{}", rest)
        } else {
            x.to_string()
        }
    }

    fn emit_mov_imm(&mut self, reg: &str, val: u64) {
        if val == 0 {
            self.line(&format!("movz {}, #0", reg));
            return;
        }
        // Optionally use movn when the value is mostly ones.
        let mut chunks = [0u16; 4];
        for i in 0..4 {
            chunks[i] = ((val >> (16 * i)) & 0xffff) as u16;
        }
        let ffff_count = chunks.iter().filter(|&&c| c == 0xffff).count();
        if ffff_count >= 3 {
            if ffff_count == 4 {
                self.line(&format!("movn {}, #0", reg));
                return;
            }
            let hw = chunks.iter().position(|&c| c != 0xffff).unwrap();
            let imm = (!chunks[hw]) & 0xffff;
            if hw == 0 {
                self.line(&format!("movn {}, #{}", reg, imm));
            } else {
                self.line(&format!("movn {}, #{}, lsl #{}", reg, imm, 16 * hw));
            }
            for i in 0..4 {
                if i != hw && chunks[i] != 0xffff {
                    self.line(&format!("movk {}, #{}, lsl #{}", reg, chunks[i], 16 * i));
                }
            }
            return;
        }
        self.emit_movz_movk(reg, val);
    }

    fn emit_movz_movk(&mut self, reg: &str, val: u64) {
        let mut first = true;
        for i in 0..4 {
            let chunk = ((val >> (16 * i)) & 0xffff) as u32;
            if chunk == 0 {
                continue;
            }
            if first {
                if i == 0 {
                    self.line(&format!("movz {}, #{}", reg, chunk));
                } else {
                    self.line(&format!("movz {}, #{}, lsl #{}", reg, chunk, 16 * i));
                }
                first = false;
            } else {
                self.line(&format!("movk {}, #{}, lsl #{}", reg, chunk, 16 * i));
            }
        }
        if first {
            self.line(&format!("movz {}, #0", reg));
        }
    }

    fn emit_slot_addr(&mut self, reg: &str, disp: i64) {
        if disp == 0 {
            self.line(&format!("mov {}, x29", reg));
        } else if disp < 0 {
            let off = (-disp) as u64;
            if off <= 4095 {
                self.line(&format!("sub {}, x29, #{}", reg, off));
            } else {
                self.emit_mov_imm(reg, off);
                self.line(&format!("sub {}, x29, {}", reg, reg));
            }
        } else {
            let off = disp as u64;
            if off <= 4095 {
                self.line(&format!("add {}, x29, #{}", reg, off));
            } else {
                self.emit_mov_imm(reg, off);
                self.line(&format!("add {}, x29, {}", reg, reg));
            }
        }
    }

    fn load_raw_x(&mut self, id: ValueId, reg: &str) -> Result<(), String> {
        if let Some(&offset) = self.alloca_disp.get(&id.0) {
            self.emit_slot_addr(reg, offset);
            return Ok(());
        }
        let disp = self.disp_of(id)?;
        self.load_raw_at(disp, 0, reg)
    }

    fn load_raw_at(&mut self, disp: i64, extra: i64, reg: &str) -> Result<(), String> {
        let d = disp + extra;
        let off = -d;
        if d < 0 && off > 0 && off <= 256 && off % 8 == 0 {
            self.line(&format!("ldur {}, [x29, #-{}]", reg, off));
        } else {
            let tmp = if reg == "x16" { "x17" } else { "x16" };
            self.emit_slot_addr(tmp, d);
            self.line(&format!("ldr {}, [{}]", reg, tmp));
        }
        Ok(())
    }

    fn store_raw_x(&mut self, id: ValueId, reg: &str) -> Result<(), String> {
        let disp = self.disp_of(id)?;
        self.store_raw_at(disp, 0, reg)
    }

    fn store_raw_at(&mut self, disp: i64, extra: i64, reg: &str) -> Result<(), String> {
        let d = disp + extra;
        let off = -d;
        if d < 0 && off > 0 && off <= 256 && off % 8 == 0 {
            self.line(&format!("stur {}, [x29, #-{}]", reg, off));
        } else {
            let tmp = if reg == "x16" { "x17" } else { "x16" };
            self.emit_slot_addr(tmp, d);
            self.line(&format!("str {}, [{}]", reg, tmp));
        }
        Ok(())
    }

    /// Store sub-register bytes (1/2/4/8) to a slot offset.
    fn store_bytes_at(&mut self, disp: i64, extra: i64, size: usize, reg: &str) -> Result<(), String> {
        let tmp = if reg == "x16" { "x17" } else { "x16" };
        self.emit_slot_addr(tmp, disp + extra);
        let w = Self::wreg(reg);
        let ins = match size {
            1 => format!("strb {}, [{}]", w, tmp),
            2 => format!("strh {}, [{}]", w, tmp),
            4 => format!("str {}, [{}]", w, tmp),
            8 => format!("str {}, [{}]", reg, tmp),
            _ => return Err(self.err("bad store size")),
        };
        self.line(&ins);
        Ok(())
    }

    /// Load sub-register bytes (1/2/4/8) from a slot offset, zero-extending
    /// into the low bits of `reg`.
    fn load_bytes_at(&mut self, disp: i64, extra: i64, size: usize, reg: &str) -> Result<(), String> {
        let tmp = if reg == "x16" { "x17" } else { "x16" };
        self.emit_slot_addr(tmp, disp + extra);
        let w = Self::wreg(reg);
        let ins = match size {
            1 => format!("ldrb {}, [{}]", w, tmp),
            2 => format!("ldrh {}, [{}]", w, tmp),
            4 => format!("ldr {}, [{}]", w, tmp),
            8 => format!("ldr {}, [{}]", reg, tmp),
            _ => return Err(self.err("bad load size")),
        };
        self.line(&ins);
        Ok(())
    }

    /// Canonicalize `reg` (x register) to a value of `bits`/`signed` held
    /// fully extended in 64 bits.
    fn emit_canon(&mut self, reg: &str, bits: u32, signed: bool) {
        let w = Self::wreg(reg);
        match bits {
            64 => {}
            32 => {
                if signed {
                    self.line(&format!("sxtw {}, {}", reg, w));
                } else {
                    self.line(&format!("mov {}, {}", w, w));
                }
            }
            16 => {
                if signed {
                    self.line(&format!("sxth {}, {}", reg, w));
                } else {
                    self.line(&format!("uxth {}, {}", w, w));
                }
            }
            8 => {
                if signed {
                    self.line(&format!("sxtb {}, {}", reg, w));
                } else {
                    self.line(&format!("uxtb {}, {}", w, w));
                }
            }
            _ => {}
        }
    }

    fn emit_load_mem(&mut self, addr: &str, ty: &Type, dst: &str) -> Result<(), String> {
        if let Some(bits) = float_bits_of(ty) {
            let w = Self::wreg(dst);
            if bits == 64 {
                self.line(&format!("ldr {}, [{}]", dst, addr));
            } else {
                self.line(&format!("ldr {}, [{}]", w, addr));
            }
            return Ok(());
        }
        if let Some((bits, signed)) = int_kind(ty, self.ctx.structs) {
            let w = Self::wreg(dst);
            match (bits, signed) {
                (64, _) => self.line(&format!("ldr {}, [{}]", dst, addr)),
                (32, true) => self.line(&format!("ldrsw {}, [{}]", dst, addr)),
                (32, false) => self.line(&format!("ldr {}, [{}]", w, addr)),
                (16, true) => self.line(&format!("ldrsh {}, [{}]", dst, addr)),
                (16, false) => self.line(&format!("ldrh {}, [{}]", w, addr)),
                (8, true) => self.line(&format!("ldrsb {}, [{}]", dst, addr)),
                (8, false) => self.line(&format!("ldrb {}, [{}]", w, addr)),
                _ => return Err(self.err(format!("load of {}-bit type unsupported", bits))),
            }
            return Ok(());
        }
        Err(self.err("load of unsupported type"))
    }

    fn emit_store_mem(&mut self, addr: &str, ty: &Type, src: &str) -> Result<(), String> {
        let w = Self::wreg(src);
        if let Some(bits) = float_bits_of(ty) {
            if bits == 64 {
                self.line(&format!("str {}, [{}]", src, addr));
            } else {
                self.line(&format!("str {}, [{}]", w, addr));
            }
            return Ok(());
        }
        if let Some((bits, _)) = int_kind(ty, self.ctx.structs) {
            match bits {
                64 => self.line(&format!("str {}, [{}]", src, addr)),
                32 => self.line(&format!("str {}, [{}]", w, addr)),
                16 => self.line(&format!("strh {}, [{}]", w, addr)),
                8 => self.line(&format!("strb {}, [{}]", w, addr)),
                _ => return Err(self.err(format!("store of {}-bit type unsupported", bits))),
            }
            return Ok(());
        }
        Err(self.err("store of unsupported type"))
    }

    fn emit_mov_imm_str(&mut self, reg: &str, val: u64) {
        self.emit_mov_imm(reg, val);
    }

    /// Copy `len` bytes from [src] to [dst]. For small constants this uses
    /// chunk loads/stores; larger or runtime lengths use a byte loop.
    /// Clobbers x12 and label temps; loop form also advances dst/src/len.
    fn emit_memcpy_const(&mut self, dst: &str, src: &str, len: u64) {
        if len == 0 {
            return;
        }
        if len > 256 {
            self.emit_mov_imm("x11", len);
            self.emit_memcpy_loop(dst, src, "x11");
            return;
        }
        let mut off = 0u64;
        let mut rem = len;
        while rem >= 8 {
            self.line(&format!("ldr x12, [{}, #{}]", src, off));
            self.line(&format!("str x12, [{}, #{}]", dst, off));
            off += 8;
            rem -= 8;
        }
        if rem >= 4 {
            self.line(&format!("ldr w12, [{}, #{}]", src, off));
            self.line(&format!("str w12, [{}, #{}]", dst, off));
            off += 4;
            rem -= 4;
        }
        if rem >= 2 {
            self.line(&format!("ldrh w12, [{}, #{}]", src, off));
            self.line(&format!("strh w12, [{}, #{}]", dst, off));
            off += 2;
            rem -= 2;
        }
        if rem >= 1 {
            self.line(&format!("ldrb w12, [{}, #{}]", src, off));
            self.line(&format!("strb w12, [{}, #{}]", dst, off));
        }
    }

    fn emit_memcpy_loop(&mut self, dst: &str, src: &str, len_reg: &str) {
        let wlen = Self::wreg(len_reg);
        let l_loop = self.new_label("mc");
        let l_done = self.new_label("mcdone");
        self.line(&format!("cbz {}, {}", len_reg, l_done));
        self.label(&l_loop);
        self.line(&format!("ldrb w12, [{}]", src));
        self.line(&format!("strb w12, [{}]", dst));
        self.line(&format!("add {}, {}, #1", dst, dst));
        self.line(&format!("add {}, {}, #1", src, src));
        self.line(&format!("subs {}, {}, #1", len_reg, len_reg));
        self.line(&format!("b.ne {}", l_loop));
        let _ = wlen;
        self.label(&l_done);
    }

    fn copy_slot_to_slot(&mut self, src: ValueId, dst: ValueId) -> Result<(), String> {
        let sty = self.val_ty(src);
        let sl = slot_size_for(&sty, self.ctx.model, self.ctx.structs);
        if sl == 8 {
            self.load_raw_x(src, "x9")?;
            self.store_raw_x(dst, "x9")?;
            return Ok(());
        }
        let sdisp = self.disp_of(src)?;
        let ddisp = self.disp_of(dst)?;
        self.emit_slot_addr("x10", sdisp);
        self.emit_slot_addr("x9", ddisp);
        self.emit_memcpy_const("x9", "x10", sl);
        Ok(())
    }

    fn copy_slot_pair(&mut self, src_disp: i64, dst_disp: i64, len: u64) {
        if len == 8 {
            self.load_raw_at(src_disp, 0, "x9").ok();
            self.store_raw_at(dst_disp, 0, "x9").ok();
            return;
        }
        self.emit_slot_addr("x10", src_disp);
        self.emit_slot_addr("x9", dst_disp);
        self.emit_memcpy_const("x9", "x10", len);
    }

    // -- function emission -------------------------------------------------

    fn emit(mut self) -> Result<String, String> {
        let section = self
            .func
            .section
            .clone()
            .or_else(|| {
                if self.ctx.opts.function_sections {
                    Some(format!(".text.{}", self.func.name))
                } else {
                    None
                }
            })
            .unwrap_or_else(|| ".text".to_string());
        if self.func.alias.is_some() {
            let target = self.func.alias.clone().unwrap();
            if self.func.weak {
                self.out.push_str(&format!(".weak {}\n", self.func.name));
            } else if !self.func.is_static {
                self.out.push_str(&format!(".globl {}\n", self.func.name));
            }
            self.out.push_str(&format!(".type {}, %function\n", self.func.name));
            self.out.push_str(&format!(".set {}, {}\n", self.func.name, target));
            return Ok(self.out);
        }
        if section == ".text" {
            self.out.push_str(".text\n");
        } else {
            self.out.push_str(&format!(".section {}, \"ax\", %progbits\n", section));
        }
        if self.func.weak {
            self.out.push_str(&format!(".weak {}\n", self.func.name));
        } else if !self.func.is_static {
            self.out.push_str(&format!(".globl {}\n", self.func.name));
        }
        self.out.push_str(&format!(".type {}, %function\n", self.func.name));
        self.out.push_str(".p2align 2\n");
        self.label(&self.func.name.clone());

        // Prologue
        self.line("stp x29, x30, [sp, #-16]!");
        self.line("mov x29, sp");
        if self.frame_size > 0 {
            if self.frame_size <= 4095 {
                self.line(&format!("sub sp, sp, #{}", self.frame_size));
            } else {
                self.emit_mov_imm("x16", self.frame_size);
                self.line("sub sp, sp, x16");
            }
        }
        // Save incoming argument registers before clobbering them if va_start.
        if let Some(vdisp) = self.va_save_disp {
            self.emit_slot_addr("x16", vdisp);
            for i in 0..4 {
                self.line(&format!(
                    "stp x{}, x{}, [x16, #{}]",
                    2 * i,
                    2 * i + 1,
                    16 * i
                ));
            }
            if !(self.ctx.opts.no_sse || general_regs_only()) {
                for i in 0..4 {
                    self.line(&format!(
                        "stp q{}, q{}, [x16, #{}]",
                        2 * i,
                        2 * i + 1,
                        64 + 32 * i
                    ));
                }
            }
        }
        if let Some(hdisp) = self.hidden_disp {
            self.store_bytes_at(hdisp, 0, 8, "x8")?;
        }
        // Copy named params from ABI locations into their slots.
        self.emit_param_moves()?;

        // Blocks.
        let func = self.func;
        for bi in 0..func.blocks.len() {
            let block = &func.blocks[bi];
            let primary = format!(".Lfn{}_b{}", self.idx, block.id.0);
            self.label(&primary);
            if let Some(l) = block.label.as_deref() {
                let lbl = block_label_name(self.idx, block.id.0, Some(l));
                if lbl != primary {
                    self.label(&lbl);
                }
            }
            for ins in &block.instrs {
                self.emit_instr(ins)?;
            }
            self.emit_terminator(block)?;
        }
        // Edge trampolines.
        let tramps = std::mem::take(&mut self.edge_trampolines);
        for (from, to) in tramps {
            let lbl = self
                .edge_labels
                .get(&(from, to))
                .cloned()
                .unwrap_or_else(|| format!(".Lfn{}_e{}_{}", self.idx, from, to));
            self.label(&lbl);
            self.emit_phi_copies(from, to)?;
            let tgt = self.block_label(to);
            self.line(&format!("b {}", tgt));
        }
        self.out
            .push_str(&format!(".size {}, .-{}\n", self.func.name, self.func.name));
        Ok(self.out)
    }

    fn emit_param_moves(&mut self) -> Result<(), String> {
        let func = self.func;
        for (i, loc) in self.param_locs.clone().iter().enumerate() {
            let ty = &func.params[i].ty;
            let id = ValueId(i as u32);
            let disp = self.disp_of(id)?;
            match *loc {
                Loc::None => {}
                Loc::Gp(r, cnt) => {
                    if is_agg(ty) || is_wide_int(ty, self.ctx.structs) {
                        let tmp = "x16";
                        self.emit_slot_addr(tmp, disp);
                        self.line(&format!("str x{}, [{}]", r, tmp));
                        if cnt == 2 {
                            self.line(&format!("str x{}, [x16, #8]", r + 1));
                        }
                    } else {
                        let src = format!("x{}", r);
                        let wsrc = format!("w{}", r);
                        match int_kind(ty, self.ctx.structs) {
                            Some((64, _)) => {
                                self.line(&format!("mov x9, {}", src));
                            }
                            Some((32, signed)) => {
                                if signed {
                                    self.line(&format!("sxtw x9, {}", wsrc));
                                } else {
                                    self.line(&format!("mov w9, {}", wsrc));
                                }
                            }
                            Some((16, signed)) => {
                                if signed {
                                    self.line(&format!("sxth x9, {}", wsrc));
                                } else {
                                    self.line(&format!("uxth w9, {}", wsrc));
                                }
                            }
                            Some((8, signed)) => {
                                if signed {
                                    self.line(&format!("sxtb x9, {}", wsrc));
                                } else {
                                    self.line(&format!("uxtb w9, {}", wsrc));
                                }
                            }
                            Some((bits, _)) => {
                                return Err(self.err(format!("parameter type {}-bit unsupported", bits)));
                            }
                            None => {
                                // float passed in GP? shouldn't happen
                                self.line(&format!("mov x9, {}", src));
                            }
                        }
                        self.store_raw_x(id, "x9")?;
                    }
                }
                Loc::Fp(r, cnt) => {
                    if is_agg(ty) {
                        let Some((bits, members)) = hfa_info(ty, self.ctx.structs, self.ctx.model) else {
                            return Err(self.err("FP-class parameter is not an HFA"));
                        };
                        for (k, (off, _)) in members.iter().enumerate() {
                            if bits == 64 {
                                self.line(&format!("fmov x9, d{}", r + k));
                                self.store_bytes_at(disp, *off as i64, 8, "x9")?;
                            } else {
                                self.line(&format!("fmov w9, s{}", r + k));
                                self.store_bytes_at(disp, *off as i64, 4, "x9")?;
                            }
                        }
                    } else {
                        match float_bits_of(ty) {
                            Some(64) => {
                                self.line(&format!("fmov x9, d{}", r));
                                self.store_raw_x(id, "x9")?;
                            }
                            Some(32) => {
                                self.line(&format!("fmov w9, s{}", r));
                                self.store_raw_x(id, "x9")?;
                            }
                            _ => return Err(self.err("unsupported FP parameter type")),
                        }
                    }
                }
                Loc::Stack(off, _sz) => {
                    let src_off = 16 + off as i64; // positive from x29
                    if is_agg(ty) || is_wide_int(ty, self.ctx.structs) {
                        let sz = type_size(ty, self.ctx.model, self.ctx.structs) as u64;
                        self.emit_slot_addr("x9", disp);
                        // source address
                        if src_off <= 4095 {
                            self.line(&format!("add x10, x29, #{}", src_off));
                        } else {
                            self.emit_mov_imm("x10", src_off as u64);
                            self.line("add x10, x29, x10");
                        }
                        self.emit_memcpy_const("x9", "x10", sz);
                    } else {
                        if src_off <= 4095 {
                            self.line(&format!("add x16, x29, #{}", src_off));
                        } else {
                            self.emit_mov_imm("x16", src_off as u64);
                            self.line("add x16, x29, x16");
                        }
                        self.emit_load_mem("x16", ty, "x9")?;
                        self.store_raw_x(id, "x9")?;
                    }
                }
                Loc::RefGp(r) => {
                    let sz = type_size(ty, self.ctx.model, self.ctx.structs) as u64;
                    self.line(&format!("mov x9, x{}", r));
                    self.emit_slot_addr("x10", disp);
                    self.emit_memcpy_const("x10", "x9", sz);
                }
                Loc::RefStack(off) => {
                    let sz = type_size(ty, self.ctx.model, self.ctx.structs) as u64;
                    let src_off = 16 + off as i64;
                    if src_off <= 4095 {
                        self.line(&format!("add x16, x29, #{}", src_off));
                    } else {
                        self.emit_mov_imm("x16", src_off as u64);
                        self.line("add x16, x29, x16");
                    }
                    self.line("ldr x9, [x16]");
                    self.emit_slot_addr("x10", disp);
                    self.emit_memcpy_const("x10", "x9", sz);
                }
            }
        }
        Ok(())
    }

    fn epilogue(&mut self) {
        self.line("mov sp, x29");
        self.line("ldp x29, x30, [sp], #16");
        self.line("ret");
    }

    // -- phis / edges ------------------------------------------------------

    fn has_phi_copies(&self, from: u32, to: u32) -> bool {
        let Some(tb) = self.func.blocks.iter().find(|b| b.id.0 == to) else {
            return false;
        };
        for ins in &tb.instrs {
            if let InstrKind::Phi { incoming } = &ins.kind {
                if incoming.iter().any(|(_, p)| p.0 == from) {
                    return true;
                }
            }
        }
        false
    }

    fn edge_target(&mut self, from: u32, to: u32) -> String {
        if self.has_phi_copies(from, to) {
            if let Some(l) = self.edge_labels.get(&(from, to)) {
                return l.clone();
            }
            let l = format!(".Lfn{}_e{}_{}", self.idx, from, to);
            self.edge_labels.insert((from, to), l.clone());
            self.edge_trampolines.push((from, to));
            l
        } else {
            self.block_label(to)
        }
    }

    fn emit_phi_copies(&mut self, from: u32, to: u32) -> Result<(), String> {
        let Some(tb) = self.func.blocks.iter().find(|b| b.id.0 == to) else {
            return Ok(());
        };
        let mut entries: Vec<(u32, ValueId, i64, u64)> = Vec::new();
        for ins in &tb.instrs {
            if let InstrKind::Phi { incoming } = &ins.kind {
                if let Some((v, _)) = incoming.iter().find(|(_, p)| p.0 == from) {
                    let (stage_disp, len) = self
                        .phi_stage
                        .get(&ins.id.0)
                        .copied()
                        .ok_or_else(|| self.err("missing phi staging slot"))?;
                    entries.push((ins.id.0, *v, stage_disp, len));
                }
            }
        }
        if entries.is_empty() {
            return Ok(());
        }
        // Stage all sources first for parallel-copy correctness.
        for (_phi, src, stage_disp, len) in &entries {
            if *len == 8 {
                self.load_raw_x(*src, "x9")?;
                self.store_raw_at(*stage_disp, 0, "x9")?;
            } else {
                self.emit_slot_addr("x10", self.disp_of(*src)?);
                self.emit_slot_addr("x9", *stage_disp);
                self.emit_memcpy_const("x9", "x10", *len);
            }
        }
        for (phi, _src, stage_disp, len) in &entries {
            let ddisp = self.disp_of(ValueId(*phi))?;
            if *len == 8 {
                self.load_raw_at(*stage_disp, 0, "x9")?;
                self.store_raw_at(ddisp, 0, "x9")?;
            } else {
                self.emit_slot_addr("x10", *stage_disp);
                self.emit_slot_addr("x9", ddisp);
                self.emit_memcpy_const("x9", "x10", *len);
            }
        }
        Ok(())
    }

    // -- terminators -------------------------------------------------------

    fn emit_terminator(&mut self, block: &Block) -> Result<(), String> {
        match &block.term {
            Terminator::Br(t) => {
                let lbl = self.edge_target(block.id.0, t.0);
                self.line(&format!("b {}", lbl));
            }
            Terminator::CondBr { cond, t, f } => {
                self.load_raw_x(*cond, "x9")?;
                let lt = self.edge_target(block.id.0, t.0);
                let lf = self.edge_target(block.id.0, f.0);
                self.line(&format!("cbz x9, {}", lf));
                self.line(&format!("b {}", lt));
            }
            Terminator::Switch { val, default, cases } => {
                let vty = self.val_ty(*val);
                let (bits, signed) = int_kind(&vty, self.ctx.structs).unwrap_or((32, true));
                self.load_raw_x(*val, "x9")?;
                let dl = self.edge_target(block.id.0, default.0);
                for (cv, tgt) in cases {
                    let c = canonical_bits(*cv, bits.min(64), signed);
                    self.emit_mov_imm("x10", c);
                    self.line("cmp x9, x10");
                    let l = self.edge_target(block.id.0, tgt.0);
                    self.line(&format!("b.eq {}", l));
                }
                self.line(&format!("b {}", dl));
            }
            Terminator::Ret(v) => {
                self.emit_ret(*v)?;
                self.epilogue();
            }
            Terminator::Unreachable => {
                self.line("brk #0");
            }
        }
        Ok(())
    }

    fn emit_ret(&mut self, v: Option<ValueId>) -> Result<(), String> {
        let rc = self.ret_class.clone();
        match rc {
            RetClass::Void => {}
            RetClass::Int(bits, signed) => {
                let Some(id) = v else { return Ok(()) };
                self.load_raw_x(id, "x9")?;
                if bits < 64 {
                    self.emit_canon("x9", bits, signed);
                }
                self.line("mov x0, x9");
            }
            RetClass::Float(bits) => {
                let Some(id) = v else { return Ok(()) };
                self.load_raw_x(id, "x9")?;
                if bits == 64 {
                    self.line("fmov d0, x9");
                } else {
                    self.line("fmov s0, w9");
                }
            }
            RetClass::Hfa(bits, count) => {
                let Some(id) = v else { return Ok(()) };
                let ty = self.val_ty(id);
                let Some((_b, members)) = hfa_info(&ty, self.ctx.structs, self.ctx.model) else {
                    return Err(self.err("HFA return without HFA type"));
                };
                let disp = self.disp_of(id)?;
                self.emit_slot_addr("x16", disp);
                for k in 0..count {
                    let off = members[k].0;
                    if bits == 64 {
                        self.line(&format!("ldr x9, [x16, #{}]", off));
                        self.line(&format!("fmov d{}, x9", k));
                    } else {
                        self.line(&format!("ldr w9, [x16, #{}]", off));
                        self.line(&format!("fmov s{}, w9", k));
                    }
                }
            }
            RetClass::Agg(sz) => {
                let Some(id) = v else { return Ok(()) };
                let disp = self.disp_of(id)?;
                self.emit_slot_addr("x16", disp);
                self.line("ldr x0, [x16]");
                if sz > 8 {
                    self.line("ldr x1, [x16, #8]");
                }
            }
            RetClass::Hidden(sz) => {
                let Some(id) = v else { return Ok(()) };
                let hidden = self.hidden_disp.ok_or_else(|| self.err("missing hidden sret slot"))?;
                let disp = self.disp_of(id)?;
                // dst = *hidden (x9), src = slot (x10)
                self.load_raw_at(hidden, 0, "x9")?;
                self.emit_slot_addr("x10", disp);
                self.emit_memcpy_const("x9", "x10", sz as u64);
                self.load_raw_at(hidden, 0, "x9")?;
                self.line("mov x0, x9");
            }
        }
        Ok(())
    }

    // -- instructions ------------------------------------------------------

    fn emit_instr(&mut self, ins: &Instr) -> Result<(), String> {
        let id = ins.id;
        let ty = ins.ty.clone();
        if self.skip_ids.contains(&id.0) {
            if matches!(ins.kind, InstrKind::Load { .. }) {
                return Ok(());
            }
        }
        match &ins.kind {
            InstrKind::ConstInt(v) => {
                if let Some(bits) = float_bits_of(&ty) {
                    let raw = if bits == 32 {
                        (*v as f32).to_bits() as u64
                    } else {
                        (*v as f64).to_bits()
                    };
                    self.emit_mov_imm("x9", raw);
                } else if let Some((bits, signed)) = int_kind(&ty, self.ctx.structs) {
                    if bits > 64 {
                        // 128-bit constant: store low 64 bits, zero high (M2).
                        self.emit_mov_imm("x9", *v as u64);
                        self.store_raw_x(id, "x9")?;
                        let hi = (*v as u128 >> 64) as u64;
                        self.emit_mov_imm("x9", hi);
                        self.store_bytes_at(self.disp_of(id)?, 8, 8, "x9")?;
                        return Ok(());
                    }
                    let c = canonical_bits(*v, bits, signed);
                    self.emit_mov_imm("x9", c);
                } else {
                    self.emit_mov_imm("x9", *v as u64);
                }
                self.store_raw_x(id, "x9")?;
            }
            InstrKind::ConstLongDouble(text) => {
                let bytes = crate::fpconst::binary128_bytes(text).unwrap_or_else(|| {
                    crate::fpconst::f64_to_binary128(text.parse::<f64>().unwrap_or(f64::NAN))
                });
                let lo = u64::from_le_bytes(bytes[..8].try_into().unwrap());
                let hi = u64::from_le_bytes(bytes[8..].try_into().unwrap());
                self.emit_mov_imm("x9", lo);
                self.store_raw_x(id, "x9")?;
                self.emit_mov_imm("x9", hi);
                self.store_bytes_at(self.disp_of(id)?, 8, 8, "x9")?;
            }
            InstrKind::ConstFloat(f) => {
                let bits = float_bits_of(&ty).unwrap_or(64);
                let raw = if bits == 32 {
                    (*f as f32).to_bits() as u64
                } else {
                    f.to_bits()
                };
                self.emit_mov_imm("x9", raw);
                self.store_raw_x(id, "x9")?;
            }
            InstrKind::ConstGlobal(name, add) => {
                self.load_global_addr(name, *add, "x9");
                self.store_raw_x(id, "x9")?;
            }
            InstrKind::ConstReg(name) => {
                let reg = map_const_reg(name)?;
                if let Some(r) = reg {
                    self.line(&format!("mov x9, {}", r));
                } else {
                    self.emit_mov_imm("x9", 0);
                }
                self.store_raw_x(id, "x9")?;
            }
            InstrKind::ConstBlockAddr(fname, label) => {
                let sym = resolve_block_addr(self.ctx.ir, fname, label);
                self.line(&format!("adrp x9, {}", sym));
                self.line(&format!("add x9, x9, :lo12:{}", sym));
                self.store_raw_x(id, "x9")?;
            }
            InstrKind::Undef => {
                self.emit_mov_imm("x9", 0);
                self.store_raw_x(id, "x9")?;
            }
            InstrKind::BinOp(op, a, b) => self.emit_binop(ins, *op, *a, *b)?,
            InstrKind::UnOp(op, a) => self.emit_unop(ins, *op, *a)?,
            InstrKind::Cast(kind, a) => self.emit_cast(ins, *kind, *a)?,
            InstrKind::Load { ptr } => {
                self.load_raw_x(*ptr, "x9")?;
                if is_agg(&ty) || is_wide_int(&ty, self.ctx.structs) {
                    let sz = type_size(&ty, self.ctx.model, self.ctx.structs) as u64;
                    let disp = self.disp_of(id)?;
                    self.emit_slot_addr("x10", disp);
                    // dst x10, src x9
                    self.emit_memcpy_const("x10", "x9", sz);
                } else {
                    self.emit_load_mem("x9", &ty, "x9")?;
                    self.store_raw_x(id, "x9")?;
                }
            }
            InstrKind::Store { ptr, val } => {
                self.load_raw_x(*ptr, "x9")?;
                if is_agg(&ty) || is_wide_int(&ty, self.ctx.structs) {
                    let sz = type_size(&ty, self.ctx.model, self.ctx.structs) as u64;
                    let sdisp = self.disp_of(*val)?;
                    self.emit_slot_addr("x10", sdisp);
                    self.emit_memcpy_const("x9", "x10", sz);
                } else {
                    self.load_raw_x(*val, "x10")?;
                    self.emit_store_mem("x9", &ty, "x10")?;
                }
            }
            InstrKind::PtrAdd(a, b) => {
                self.load_raw_x(*a, "x9")?;
                self.load_raw_x(*b, "x10")?;
                self.line("add x9, x9, x10");
                self.store_raw_x(id, "x9")?;
            }
            InstrKind::Call { callee, args, sizes, tail, chain: _ } => {
                self.emit_call(ins, *callee, args, sizes, *tail)?;
            }
            InstrKind::Phi { .. } => {}
            InstrKind::Alloca { count } => match count {
                None => {
                    // Address already stored by the prologue initializer.
                }
                Some(c) => {
                    let elem = match &ty.kind {
                        TypeKind::Pointer(p) => (**p).clone(),
                        _ => Type::int(8, false),
                    };
                    let esz = type_size(&elem, self.ctx.model, self.ctx.structs).max(1) as u64;
                    let align = (type_align(&elem, self.ctx.model, self.ctx.structs) as u64).max(16);
                    self.load_raw_x(*c, "x9")?;
                    if esz != 1 {
                        self.emit_mov_imm("x10", esz);
                        self.line("mul x9, x9, x10");
                    }
                    // round up to 16 (or larger alignment)
                    self.emit_mov_imm("x10", align - 1);
                    self.line("add x9, x9, x10");
                    self.emit_mov_imm("x10", !(align - 1));
                    self.line("and x9, x9, x10");
                    self.line("sub sp, sp, x9");
                    self.line("mov x9, sp");
                    self.store_raw_x(id, "x9")?;
                }
            },
            InstrKind::Select { cond, a, b } => {
                self.load_raw_x(*cond, "x9")?;
                let l_else = self.new_label("sel");
                let l_end = self.new_label("selend");
                self.line(&format!("cbz x9, {}", l_else));
                self.copy_slot_to_slot(*a, id)?;
                self.line(&format!("b {}", l_end));
                self.label(&l_else);
                self.copy_slot_to_slot(*b, id)?;
                self.label(&l_end);
            }
            InstrKind::VaStart { ap, last_param: _ } => self.emit_vastart(*ap)?,
            InstrKind::VaCopy { dst, src } => {
                self.load_raw_x(*dst, "x9")?;
                self.load_raw_x(*src, "x10")?;
                for off in [0i64, 8, 16, 24] {
                    self.line(&format!("ldr x11, [x10, #{}]", off));
                    self.line(&format!("str x11, [x9, #{}]", off));
                }
            }
            InstrKind::VaEnd { .. } => {}
            InstrKind::VaArg { ap, size: _ } => self.emit_vaarg(ins, *ap)?,
            InstrKind::AggCopyFromValue { dst, src, size } => {
                self.load_raw_x(*dst, "x9")?;
                let sdisp = self.disp_of(*src)?;
                self.emit_slot_addr("x10", sdisp);
                match size {
                    Some(sv) => {
                        self.load_raw_x(*sv, "x11")?;
                        self.emit_memcpy_loop("x9", "x10", "x11");
                    }
                    None => {
                        let sz = type_size(&ty, self.ctx.model, self.ctx.structs) as u64;
                        self.emit_memcpy_const("x9", "x10", sz);
                    }
                }
            }
            InstrKind::SaveRsp { slot } => {
                self.load_raw_x(*slot, "x9")?;
                self.line("mov x10, sp");
                self.line("str x10, [x9]");
            }
            InstrKind::RestoreRsp { slot } => {
                self.load_raw_x(*slot, "x9")?;
                self.line("ldr x10, [x9]");
                let l_skip = self.new_label("nosp");
                self.line(&format!("cbz x10, {}", l_skip));
                self.line("mov sp, x10");
                self.label(&l_skip);
            }
            InstrKind::AtomicLoad { ptr, order } => self.emit_atomic_load(ins, *ptr, *order)?,
            InstrKind::AtomicStore { ptr, val, order } => {
                self.emit_atomic_store(ins, *ptr, *val, *order)?
            }
            InstrKind::AtomicRmw { op, ptr, val, order } => {
                self.emit_atomic_rmw(ins, *op, *ptr, *val, *order)?
            }
            InstrKind::AtomicCmpXchg { ptr, expected_ptr, new_val, order } => {
                self.emit_atomic_cmpxchg(ins, *ptr, *expected_ptr, *new_val, *order)?
            }
            InstrKind::Fence { order } => match order {
                AtomicOrder::Relaxed => {}
                AtomicOrder::Acquire => self.line("dmb ishld"),
                AtomicOrder::Release => self.line("dmb ishst"),
                AtomicOrder::AcqRel | AtomicOrder::SeqCst => self.line("dmb ish"),
            },
            InstrKind::InlineAsm { template, outputs, inputs, clobbers, volatile_, targets } => {
                // Empty-template asm can still have output operands (e.g. the
                // `asm("" : "=r"(p) : "0"(q))` tied-register idiom used by
                // __percpu / this_cpu_read); only skip pure barriers.
                if template.trim().is_empty() && targets.is_empty() && outputs.is_empty() {
                    return Ok(());
                }
                let _ = volatile_;
                self.emit_inline_asm(ins, template, outputs, inputs, clobbers, targets)?;
            }
        }
        Ok(())
    }

    fn load_global_addr(&mut self, name: &str, add: i64, reg: &str) {
        if name.starts_with("@builtin.") || name.is_empty() {
            self.emit_mov_imm(reg, add as u64);
            return;
        }
        self.line(&format!("adrp {}, {}", reg, name));
        self.line(&format!("add {}, {}, :lo12:{}", reg, reg, name));
        if add != 0 {
            self.emit_mov_imm("x15", add as u64);
            self.line(&format!("add {}, {}, x15", reg, reg));
        }
    }

    // -- binops / unops / casts -------------------------------------------

    fn emit_binop(&mut self, ins: &Instr, op: BinOp, a: ValueId, b: ValueId) -> Result<(), String> {
        let aty = self.val_ty(a);
        let bty = self.val_ty(b);
        let rty = ins.ty.clone();
        let id = ins.id;
        if float_bits_of(&aty).is_some() || float_bits_of(&bty).is_some() {
            return self.emit_fbinop(ins, op, a, b);
        }
        let (abits, asigned) = int_kind(&aty, self.ctx.structs).unwrap_or((32, false));
        let (bbits, bsigned) = int_kind(&bty, self.ctx.structs).unwrap_or((32, false));
        let signed = asigned && bsigned;
        let wide = abits > 64
            || bbits > 64
            || matches!(int_kind(&rty, self.ctx.structs), Some((rb, _)) if rb > 64);
        if wide {
            return self.emit_binop_wide(ins, op, a, b);
        }
        let width = abits.max(bbits).max(32).min(64);
        let is64 = width == 64;
        let (x, w) = if is64 { ("x", "x") } else { ("w", "w") };
        self.load_raw_x(a, "x9")?;
        self.load_raw_x(b, "x10")?;
        match op {
            BinOp::Add => self.line(&format!("add {}9, {}9, {}10", x, x, w)),
            BinOp::Sub => self.line(&format!("sub {}9, {}9, {}10", x, x, w)),
            BinOp::Mul => self.line(&format!("mul {}9, {}9, {}10", x, x, w)),
            BinOp::Div => {
                let opn = if signed { "sdiv" } else { "udiv" };
                self.line(&format!("{} {}9, {}9, {}10", opn, x, x, w));
            }
            BinOp::Mod => {
                let opn = if signed { "sdiv" } else { "udiv" };
                self.line(&format!("{} {}11, {}9, {}10", opn, x, x, w));
                self.line(&format!("msub {}9, {}11, {}10, {}9", x, x, x, x));
            }
            BinOp::Shl => self.line(&format!("lsl {}9, {}9, {}10", x, w, w)),
            BinOp::Shr => {
                let opn = if asigned { "asr" } else { "lsr" };
                self.line(&format!("{} {}9, {}9, {}10", opn, x, w, w));
            }
            BinOp::BitAnd => self.line("and x9, x9, x10"),
            BinOp::BitOr => self.line("orr x9, x9, x10"),
            BinOp::BitXor => self.line("eor x9, x9, x10"),
            BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne => {
                self.line("cmp x9, x10");
                let cond = match (op, signed) {
                    (BinOp::Lt, true) => "lt",
                    (BinOp::Lt, false) => "lo",
                    (BinOp::Gt, true) => "gt",
                    (BinOp::Gt, false) => "hi",
                    (BinOp::Le, true) => "le",
                    (BinOp::Le, false) => "ls",
                    (BinOp::Ge, true) => "ge",
                    (BinOp::Ge, false) => "hs",
                    (BinOp::Eq, _) => "eq",
                    _ => "ne",
                };
                self.line(&format!("cset x9, {}", cond));
                self.store_raw_x(id, "x9")?;
                return Ok(());
            }
            BinOp::LogAnd | BinOp::LogOr => {
                self.line("cmp x9, #0");
                self.line("cset x9, ne");
                self.line("cmp x10, #0");
                self.line("cset x10, ne");
                if op == BinOp::LogAnd {
                    self.line("and w9, w9, w10");
                } else {
                    self.line("orr w9, w9, w10");
                }
                self.store_raw_x(id, "x9")?;
                return Ok(());
            }
        }
        // Canonicalize according to result type.
        if let Some((rbits, rsigned)) = int_kind(&rty, self.ctx.structs) {
            if rbits > 64 {
                return Err(self.err("128-bit binop unsupported"));
            }
            self.emit_canon("x9", rbits, rsigned);
        }
        self.store_raw_x(id, "x9")?;
        Ok(())
    }

    fn load_wide_halves(&mut self, id: ValueId, lo: &str, hi: &str) -> Result<(), String> {
        let ty = self.val_ty(id);
        let (bits, signed) = int_kind(&ty, self.ctx.structs).unwrap_or((64, false));
        self.load_raw_x(id, lo)?;
        if bits > 64 {
            let disp = self.disp_of(id)?;
            self.load_raw_at(disp, 8, hi)?;
        } else if signed {
            self.line(&format!("asr {}, {}, #63", hi, lo));
        } else {
            self.line(&format!("movz {}, #0", hi));
        }
        Ok(())
    }

    fn emit_shl128(&mut self) {
        let l_done = self.new_label("shl128d");
        let l_ge = self.new_label("shl128g");
        let l_zero = self.new_label("shl128z");
        self.line(&format!("cbz x11, {}", l_done));
        self.line("cmp x11, #128");
        self.line(&format!("b.hs {}", l_zero));
        self.line("cmp x11, #64");
        self.line(&format!("b.hs {}", l_ge));
        self.line("neg x13, x11");
        self.line("lsr x14, x9, x13");
        self.line("lsl x10, x10, x11");
        self.line("orr x10, x10, x14");
        self.line("lsl x9, x9, x11");
        self.line(&format!("b {}", l_done));
        self.label(&l_ge);
        self.line("sub x13, x11, #64");
        self.line("lsl x10, x9, x13");
        self.line("movz x9, #0");
        self.line(&format!("b {}", l_done));
        self.label(&l_zero);
        self.line("movz x9, #0");
        self.line("movz x10, #0");
        self.label(&l_done);
    }

    fn emit_shr128(&mut self, signed: bool) {
        let l_done = self.new_label("shr128d");
        let l_ge = self.new_label("shr128g");
        let l_big = self.new_label("shr128b");
        let shr = if signed { "asr" } else { "lsr" };
        self.line(&format!("cbz x11, {}", l_done));
        self.line("cmp x11, #128");
        self.line(&format!("b.hs {}", l_big));
        self.line("cmp x11, #64");
        self.line(&format!("b.hs {}", l_ge));
        self.line("neg x13, x11");
        self.line("lsl x14, x10, x13");
        self.line("lsr x9, x9, x11");
        self.line("orr x9, x9, x14");
        self.line(&format!("{} x10, x10, x11", shr));
        self.line(&format!("b {}", l_done));
        self.label(&l_ge);
        self.line("sub x13, x11, #64");
        self.line(&format!("{} x9, x10, x13", shr));
        if signed {
            self.line("asr x10, x10, #63");
        } else {
            self.line("movz x10, #0");
        }
        self.line(&format!("b {}", l_done));
        self.label(&l_big);
        if signed {
            self.line("asr x9, x10, #63");
            self.line("asr x10, x10, #63");
        } else {
            self.line("movz x9, #0");
            self.line("movz x10, #0");
        }
        self.label(&l_done);
    }

    fn emit_binop_wide(&mut self, ins: &Instr, op: BinOp, a: ValueId, b: ValueId) -> Result<(), String> {
        let id = ins.id;
        let aty = self.val_ty(a);
        let bty = self.val_ty(b);
        let (_, asigned) = int_kind(&aty, self.ctx.structs).unwrap_or((128, false));
        let (_, bsigned) = int_kind(&bty, self.ctx.structs).unwrap_or((128, false));
        let signed = asigned && bsigned;
        self.load_wide_halves(a, "x9", "x10")?;
        self.load_wide_halves(b, "x11", "x12")?;
        match op {
            BinOp::Add => {
                self.line("adds x9, x9, x11");
                self.line("adc x10, x10, x12");
            }
            BinOp::Sub => {
                self.line("subs x9, x9, x11");
                self.line("sbc x10, x10, x12");
            }
            BinOp::Mul => {
                self.line("mul x13, x9, x11");
                self.line("umulh x14, x9, x11");
                self.line("madd x14, x9, x12, x14");
                self.line("madd x14, x10, x11, x14");
                self.line("mov x9, x13");
                self.line("mov x10, x14");
            }
            BinOp::BitAnd => {
                self.line("and x9, x9, x11");
                self.line("and x10, x10, x12");
            }
            BinOp::BitOr => {
                self.line("orr x9, x9, x11");
                self.line("orr x10, x10, x12");
            }
            BinOp::BitXor => {
                self.line("eor x9, x9, x11");
                self.line("eor x10, x10, x12");
            }
            BinOp::Shl => self.emit_shl128(),
            BinOp::Shr => self.emit_shr128(asigned),
            BinOp::Eq | BinOp::Ne => {
                self.line("cmp x10, x12");
                self.line("ccmp x9, x11, #0, eq");
                let cond = if op == BinOp::Eq { "eq" } else { "ne" };
                self.line(&format!("cset x9, {}", cond));
                self.store_raw_x(id, "x9")?;
                return Ok(());
            }
            BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge => {
                let (hi_cond, lo_cond) = match (op, signed) {
                    (BinOp::Lt, true) => ("lt", "lt"),
                    (BinOp::Lt, false) => ("lo", "lo"),
                    (BinOp::Le, true) => ("lt", "le"),
                    (BinOp::Le, false) => ("lo", "ls"),
                    (BinOp::Gt, true) => ("gt", "gt"),
                    (BinOp::Gt, false) => ("hi", "hi"),
                    (BinOp::Ge, true) => ("gt", "ge"),
                    (BinOp::Ge, false) => ("hi", "hs"),
                    _ => unreachable!(),
                };
                self.line("cmp x10, x12");
                self.line(&format!("cset x13, {}", hi_cond));
                self.line("cset x14, eq");
                self.line("cmp x9, x11");
                self.line(&format!("cset x15, {}", lo_cond));
                self.line("and x14, x14, x15");
                self.line("orr x9, x13, x14");
                self.store_raw_x(id, "x9")?;
                return Ok(());
            }
            BinOp::LogAnd | BinOp::LogOr => {
                self.line("orr x13, x9, x10");
                self.line("cmp x13, #0");
                self.line("cset x13, ne");
                self.line("orr x14, x11, x12");
                self.line("cmp x14, #0");
                self.line("cset x14, ne");
                if op == BinOp::LogAnd {
                    self.line("and w9, w13, w14");
                } else {
                    self.line("orr w9, w13, w14");
                }
                self.store_raw_x(id, "x9")?;
                return Ok(());
            }
            _ => return Err(self.err("128-bit binop unsupported")),
        }
        let disp = self.disp_of(id)?;
        self.store_raw_at(disp, 0, "x9")?;
        self.store_raw_at(disp, 8, "x10")?;
        Ok(())
    }

    fn emit_fbinop(&mut self, ins: &Instr, op: BinOp, a: ValueId, b: ValueId) -> Result<(), String> {
        let aty = self.val_ty(a);
        let bty = self.val_ty(b);
        let rty = ins.ty.clone();
        let id = ins.id;
        let bits = float_bits_of(&aty).or_else(|| float_bits_of(&bty)).unwrap_or(64);
        let rbits = float_bits_of(&rty).unwrap_or(bits);
        let is64 = bits == 64;
        let s16 = if is64 { "d16" } else { "s16" };
        let s17 = if is64 { "d17" } else { "s17" };
        let s18 = if is64 { "d18" } else { "s18" };
        let r16 = if rbits == 64 { "d16" } else { "s16" };
        let r18 = if rbits == 64 { "d18" } else { "s18" };
        self.load_fp_from_slot(a, s16)?;
        self.load_fp_from_slot(b, s17)?;
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                // Convert inputs to result precision (in place) when needed.
                let a_final = if bits != rbits {
                    self.line(&format!("fcvt {}, {}", r16, s16));
                    r16
                } else {
                    s16
                };
                // b lives in register 17; convert same register number to target width.
                let b_dst = if rbits == 64 { "d17" } else { "s17" };
                let b_final = if bits != rbits {
                    self.line(&format!("fcvt {}, {}", b_dst, s17));
                    b_dst
                } else {
                    s17
                };
                let insn = match op {
                    BinOp::Add => "fadd",
                    BinOp::Sub => "fsub",
                    BinOp::Mul => "fmul",
                    _ => "fdiv",
                };
                self.line(&format!("{} {}, {}, {}", insn, r18, a_final, b_final));
                let _ = s18;
                self.store_fp_to_slot(id, r18, rbits)?;
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let cmp = match op {
                    BinOp::Eq | BinOp::Ne => "fcmp",
                    _ => "fcmpe",
                };
                self.line(&format!("{} {}, {}", cmp, s16, s17));
                let cond = match op {
                    BinOp::Eq => "eq",
                    BinOp::Ne => "ne",
                    BinOp::Lt => "mi",
                    BinOp::Le => "ls",
                    BinOp::Gt => "gt",
                    _ => "ge",
                };
                self.line(&format!("cset x9, {}", cond));
                self.store_raw_x(id, "x9")?;
            }
            _ => return Err(self.err("unsupported float binop")),
        }
        Ok(())
    }

    fn load_fp_from_slot(&mut self, id: ValueId, fp_reg: &str) -> Result<(), String> {
        let ty = self.val_ty(id);
        let bits = float_bits_of(&ty).unwrap_or(64);
        self.load_raw_x(id, "x9")?;
        if bits == 64 {
            self.line(&format!("fmov {}, x9", fp_reg));
        } else {
            self.line(&format!("fmov {}, w9", fp_reg));
        }
        Ok(())
    }

    fn store_fp_to_slot(&mut self, id: ValueId, fp_reg: &str, bits: u32) -> Result<(), String> {
        if bits == 64 {
            self.line(&format!("fmov x9, {}", fp_reg));
        } else {
            self.line(&format!("fmov w9, {}", fp_reg));
        }
        self.store_raw_x(id, "x9")
    }

    fn emit_unop(&mut self, ins: &Instr, op: UnOp, a: ValueId) -> Result<(), String> {
        let id = ins.id;
        let ty = ins.ty.clone();
        let aty = self.val_ty(a);
        let wide = is_wide_int(&aty, self.ctx.structs)
            || is_wide_int(&ty, self.ctx.structs);
        if wide {
            match op {
                UnOp::Neg => {
                    self.load_wide_halves(a, "x9", "x10")?;
                    self.line("mvn x9, x9");
                    self.line("mvn x10, x10");
                    self.line("adds x9, x9, #1");
                    self.line("adc x10, x10, xzr");
                    if is_wide_int(&ty, self.ctx.structs) {
                        let disp = self.disp_of(id)?;
                        self.store_raw_at(disp, 0, "x9")?;
                        self.store_raw_at(disp, 8, "x10")?;
                    } else {
                        self.store_raw_x(id, "x9")?;
                    }
                    return Ok(());
                }
                UnOp::Pos => {
                    self.copy_slot_to_slot(a, id)?;
                    return Ok(());
                }
                UnOp::Not => {
                    self.load_wide_halves(a, "x9", "x10")?;
                    self.line("orr x11, x9, x10");
                    self.line("cmp x11, #0");
                    self.line("cset x9, eq");
                    self.store_raw_x(id, "x9")?;
                    return Ok(());
                }
                UnOp::BitNot => {
                    self.load_wide_halves(a, "x9", "x10")?;
                    self.line("mvn x9, x9");
                    self.line("mvn x10, x10");
                    if is_wide_int(&ty, self.ctx.structs) {
                        let disp = self.disp_of(id)?;
                        self.store_raw_at(disp, 0, "x9")?;
                        self.store_raw_at(disp, 8, "x10")?;
                    } else {
                        self.store_raw_x(id, "x9")?;
                    }
                    return Ok(());
                }
                _ => {}
            }
        }
        match op {
            UnOp::Neg => {
                if let Some(bits) = float_bits_of(&aty) {
                    let f = if bits == 64 { "d16" } else { "s16" };
                    self.load_fp_from_slot(a, f)?;
                    self.line(&format!("fneg {}, {}", f, f));
                    self.store_fp_to_slot(id, f, bits)?;
                } else {
                    let (abits, asigned) = int_kind(&aty, self.ctx.structs).unwrap_or((32, true));
                    let is64 = abits >= 64;
                    self.load_raw_x(a, "x9")?;
                    if is64 {
                        self.line("neg x9, x9");
                    } else {
                        self.line("neg w9, w9");
                    }
                    if let Some((rbits, rsigned)) = int_kind(&ty, self.ctx.structs) {
                        self.emit_canon("x9", rbits, rsigned);
                    }
                    let _ = asigned;
                    self.store_raw_x(id, "x9")?;
                }
            }
            UnOp::Pos => {
                self.copy_slot_to_slot(a, id)?;
            }
            UnOp::Not => {
                self.load_raw_x(a, "x9")?;
                self.line("cmp x9, #0");
                self.line("cset x9, eq");
                self.store_raw_x(id, "x9")?;
            }
            UnOp::BitNot => {
                let (abits, _asigned) = int_kind(&aty, self.ctx.structs).unwrap_or((32, true));
                self.load_raw_x(a, "x9")?;
                if abits >= 64 {
                    self.line("mvn x9, x9");
                } else {
                    self.line("mvn w9, w9");
                }
                if let Some((rbits, rsigned)) = int_kind(&ty, self.ctx.structs) {
                    self.emit_canon("x9", rbits, rsigned);
                }
                self.store_raw_x(id, "x9")?;
            }
            other => return Err(self.err(format!("unsupported UnOp {:?}", other))),
        }
        Ok(())
    }

    fn emit_cast(&mut self, ins: &Instr, kind: CastKind, a: ValueId) -> Result<(), String> {
        let id = ins.id;
        let sty = self.val_ty(a);
        let dty = ins.ty.clone();
        let sfloat = float_bits_of(&sty);
        let dfloat = float_bits_of(&dty);
        match kind {
            CastKind::BitCast | CastKind::PtrToInt | CastKind::IntToPtr => {
                if is_agg(&sty)
                    || is_agg(&dty)
                    || is_wide_int(&sty, self.ctx.structs)
                    || is_wide_int(&dty, self.ctx.structs)
                {
                    let ssz = slot_size_for(&sty, self.ctx.model, self.ctx.structs) as u64;
                    let dsz = slot_size_for(&dty, self.ctx.model, self.ctx.structs) as u64;
                    let n = ssz.min(dsz);
                    let ddisp = self.disp_of(id)?;
                    if n == 8 {
                        self.load_raw_x(a, "x9")?;
                        self.store_raw_at(ddisp, 0, "x9")?;
                        if dsz > 8 && ssz <= 8 && is_wide_int(&dty, self.ctx.structs) {
                            self.line("movz x10, #0");
                            self.store_raw_at(ddisp, 8, "x10")?;
                        }
                    } else if n == 16 {
                        self.load_raw_x(a, "x9")?;
                        self.load_raw_at(self.disp_of(a)?, 8, "x10")?;
                        self.store_raw_at(ddisp, 0, "x9")?;
                        self.store_raw_at(ddisp, 8, "x10")?;
                    } else {
                        self.emit_slot_addr("x10", self.disp_of(a)?);
                        self.emit_slot_addr("x9", ddisp);
                        self.emit_memcpy_const("x9", "x10", n);
                    }
                    return Ok(());
                }
                self.load_raw_x(a, "x9")?;
                if let Some((bits, signed)) = int_kind(&dty, self.ctx.structs) {
                    if bits <= 64 {
                        self.emit_canon("x9", bits, signed);
                    }
                } else if let Some(fb) = dfloat {
                    if fb == 32 {
                        self.line("mov w9, w9");
                    }
                }
                self.store_raw_x(id, "x9")?;
            }
            CastKind::Trunc => {
                if dfloat.is_some() {
                    // float-to-float narrowing handled under FPToFP in practice
                    return self.emit_fp_convert(ins, a, &sty, &dty);
                }
                if sfloat.is_some() {
                    return self.emit_fp_convert(ins, a, &sty, &dty);
                }
                if matches!(dty.kind, TypeKind::Bool) {
                    self.load_raw_x(a, "x9")?;
                    self.line("cmp x9, #0");
                    self.line("cset x9, ne");
                    self.store_raw_x(id, "x9")?;
                    return Ok(());
                }
                let (dbits, dsigned) = int_kind(&dty, self.ctx.structs).unwrap_or((32, true));
                if dbits > 64 {
                    let sdisp = self.disp_of(a)?;
                    let ddisp = self.disp_of(id)?;
                    self.load_raw_at(sdisp, 0, "x9")?;
                    self.load_raw_at(sdisp, 8, "x10")?;
                    self.store_raw_at(ddisp, 0, "x9")?;
                    self.store_raw_at(ddisp, 8, "x10")?;
                    return Ok(());
                }
                self.load_raw_x(a, "x9")?;
                self.emit_canon("x9", dbits.min(64), dsigned);
                self.store_raw_x(id, "x9")?;
            }
            CastKind::ExtS | CastKind::ExtU => {
                if sfloat.is_some() || dfloat.is_some() {
                    return self.emit_fp_convert(ins, a, &sty, &dty);
                }
                let (sbits, _) = int_kind(&sty, self.ctx.structs).unwrap_or((32, true));
                let (dbits, dsigned) = int_kind(&dty, self.ctx.structs).unwrap_or((64, true));
                if dbits > 64 {
                    if sbits > 64 {
                        let sdisp = self.disp_of(a)?;
                        self.load_raw_at(sdisp, 0, "x9")?;
                        self.load_raw_at(sdisp, 8, "x10")?;
                    } else {
                        self.load_raw_x(a, "x9")?;
                        if kind == CastKind::ExtS {
                            self.emit_canon("x9", sbits.min(64), true);
                            self.line("asr x10, x9, #63");
                        } else {
                            self.emit_canon("x9", sbits.min(64), false);
                            self.line("movz x10, #0");
                        }
                    }
                    let ddisp = self.disp_of(id)?;
                    self.store_raw_at(ddisp, 0, "x9")?;
                    self.store_raw_at(ddisp, 8, "x10")?;
                    return Ok(());
                }
                self.load_raw_x(a, "x9")?;
                let signext = kind == CastKind::ExtS;
                self.emit_canon("x9", sbits.min(64), signext);
                if dbits < 64 {
                    self.emit_canon("x9", dbits, dsigned);
                }
                self.store_raw_x(id, "x9")?;
            }
            CastKind::FPToInt | CastKind::IntToFP | CastKind::FPToFP => {
                return self.emit_fp_convert(ins, a, &sty, &dty);
            }
        }
        Ok(())
    }

    fn emit_fp_convert(&mut self, ins: &Instr, a: ValueId, sty: &Type, dty: &Type) -> Result<(), String> {
        let id = ins.id;
        let sfloat = float_bits_of(sty);
        let dfloat = float_bits_of(dty);
        match (sfloat, dfloat) {
            (Some(sb), Some(db)) => {
                if sb == db {
                    self.load_raw_x(a, "x9")?;
                    self.store_raw_x(id, "x9")?;
                } else {
                    let sreg = if sb == 64 { "d16" } else { "s16" };
                    let dreg = if db == 64 { "d16" } else { "s16" };
                    self.load_fp_from_slot(a, sreg)?;
                    self.line(&format!("fcvt {}, {}", dreg, sreg));
                    self.store_fp_to_slot(id, dreg, db)?;
                }
            }
            (Some(sb), None) => {
                // float -> int/ptr/bool
                let sreg = if sb == 64 { "d16" } else { "s16" };
                self.load_fp_from_slot(a, sreg)?;
                if matches!(dty.kind, TypeKind::Bool) {
                    if sb == 64 {
                        self.line("fcmp d16, #0.0");
                    } else {
                        self.line("fcmp s16, #0.0");
                    }
                    self.line("cset x9, ne");
                    self.store_raw_x(id, "x9")?;
                    return Ok(());
                }
                let (dbits, dsigned) = int_kind(dty, self.ctx.structs).unwrap_or((32, true));
                let xd = if dbits >= 64 { "x9" } else { "w9" };
                let conv = if dsigned { "fcvtzs" } else { "fcvtzu" };
                self.line(&format!("{} {}, {}", conv, xd, sreg));
                if dbits < 64 {
                    self.emit_canon("x9", dbits, dsigned);
                }
                self.store_raw_x(id, "x9")?;
            }
            (None, Some(db)) => {
                // int -> float
                let (sbits, ssigned) = int_kind(sty, self.ctx.structs).unwrap_or((32, true));
                let dreg = if db == 64 { "d16" } else { "s16" };
                self.load_raw_x(a, "x9")?;
                let conv = if ssigned { "scvtf" } else { "ucvtf" };
                let src = if sbits >= 64 { "x9" } else { "w9" };
                self.line(&format!("{} {}, {}", conv, dreg, src));
                self.store_fp_to_slot(id, dreg, db)?;
            }
            (None, None) => {
                self.load_raw_x(a, "x9")?;
                if let Some((dbits, dsigned)) = int_kind(dty, self.ctx.structs) {
                    self.emit_canon("x9", dbits.min(64), dsigned);
                }
                self.store_raw_x(id, "x9")?;
            }
        }
        Ok(())
    }

    // -- calls / builtins --------------------------------------------------

    fn const_global_of(&self, v: ValueId) -> Option<(String, i64)> {
        let &(bi, ii) = self.defs.get(&v.0)?;
        match &self.func.blocks[bi].instrs[ii].kind {
            InstrKind::ConstGlobal(name, add) => Some((name.clone(), *add)),
            _ => None,
        }
    }

    fn pointee_size(&self, ptr_val: ValueId, fallback_ty: &Type) -> usize {
        let ty = self.val_ty(ptr_val);
        if let TypeKind::Pointer(p) = &ty.kind {
            let s = type_size(p, self.ctx.model, self.ctx.structs);
            if s > 0 {
                return s;
            }
        }
        type_size(fallback_ty, self.ctx.model, self.ctx.structs).max(1)
    }

    fn emit_call(
        &mut self,
        ins: &Instr,
        callee: ValueId,
        args: &[ValueId],
        sizes: &[Option<ValueId>],
        _tail: bool,
    ) -> Result<(), String> {
        let id = ins.id;
        let rty = ins.ty.clone();

        // Builtins
        if let Some((name, 0)) = self.const_global_of(callee) {
            if let Some(key) = name.strip_prefix("@builtin.") {
                return self.emit_builtin(key, ins, args);
            }
        }
        if sizes.iter().any(|s| s.is_some()) {
            return Err(self.err("dynamic aggregate call arguments not supported yet"));
        }
        let arg_tys: Vec<Type> = args.iter().map(|a| self.val_ty(*a)).collect();
        for t in &arg_tys {
            if let Some(bits) = float_bits_of(t) {
                let _ = bits;
            } else if let Some((bits, _)) = int_kind(t, self.ctx.structs) {
                if bits > 64 {
                    // 128-bit integer arguments use a pair of GPRs.
                }
            } else if is_agg(t) {
                // ok
            } else {
                return Err(self.err("unsupported call argument type"));
            }
        }
        let (locs, st) = classify_args(&arg_tys, self.ctx.structs, self.ctx.model);
        let stack_bytes = round_up(st.nsaa as u64, 16);
        // Copy by-reference composite arguments (>16B non-HFA) into their
        // caller-side temporaries before touching the outgoing stack area.
        for (i, loc) in locs.iter().enumerate() {
            if matches!(loc, Loc::RefGp(_) | Loc::RefStack(_)) {
                let Some(disp) = self.ref_arg_temp.get(&(id.0, i)).copied() else {
                    return Err(self.err("missing by-ref argument temp"));
                };
                let sz = type_size(&arg_tys[i], self.ctx.model, self.ctx.structs) as u64;
                let sdisp = self.disp_of(args[i])?;
                self.emit_slot_addr("x10", sdisp);
                self.emit_slot_addr("x9", disp);
                self.emit_memcpy_const("x9", "x10", sz);
            }
        }
        if stack_bytes > 0 {
            if stack_bytes <= 4095 {
                self.line(&format!("sub sp, sp, #{}", stack_bytes));
            } else {
                self.emit_mov_imm("x16", stack_bytes);
                self.line("sub sp, sp, x16");
            }
        }
        // Fill stack args.
        for (i, loc) in locs.iter().enumerate() {
            match *loc {
                Loc::Stack(off, _sz) => {
                    let ty = &arg_tys[i];
                    let arg = args[i];
                    // Keep the outgoing stack address in x17: load_raw_x and
                    // emit_slot_addr use x16 as an address scratch register,
                    // which would clobber an x16-based destination address
                    // before the store/memcpy (e.g. 9th+ call arguments).
                    if off == 0 {
                        self.line("mov x17, sp");
                    } else if off <= 4095 {
                        self.line(&format!("add x17, sp, #{}", off));
                    } else {
                        self.emit_mov_imm("x17", off as u64);
                        self.line("add x17, sp, x17");
                    }
                    if is_agg(ty) || is_wide_int(ty, self.ctx.structs) {
                        let sz = type_size(ty, self.ctx.model, self.ctx.structs) as u64;
                        let sdisp = self.disp_of(arg)?;
                        self.emit_slot_addr("x10", sdisp);
                        self.emit_memcpy_const("x17", "x10", sz);
                    } else {
                        self.load_raw_x(arg, "x9")?;
                        self.emit_store_mem("x17", ty, "x9")?;
                    }
                }
                Loc::RefStack(off) => {
                    let Some(disp) = self.ref_arg_temp.get(&(id.0, i)).copied() else {
                        return Err(self.err("missing by-ref argument temp"));
                    };
                    if off == 0 {
                        self.line("mov x16, sp");
                    } else if off <= 4095 {
                        self.line(&format!("add x16, sp, #{}", off));
                    } else {
                        self.emit_mov_imm("x16", off as u64);
                        self.line("add x16, sp, x16");
                    }
                    self.emit_slot_addr("x9", disp);
                    self.line("str x9, [x16]");
                }
                _ => {}
            }
        }
        // Load register args.
        for (i, loc) in locs.iter().enumerate() {
            match *loc {
                Loc::RefGp(r) => {
                    let Some(disp) = self.ref_arg_temp.get(&(id.0, i)).copied() else {
                        return Err(self.err("missing by-ref argument temp"));
                    };
                    self.emit_slot_addr(&format!("x{}", r), disp);
                }
                Loc::Gp(r, cnt) => {
                    let ty = &arg_tys[i];
                    let arg = args[i];
                    if is_agg(ty) || is_wide_int(ty, self.ctx.structs) {
                        let disp = self.disp_of(arg)?;
                        self.emit_slot_addr("x16", disp);
                        self.line(&format!("ldr x{}, [x16]", r));
                        if cnt == 2 {
                            self.line(&format!("ldr x{}, [x16, #8]", r + 1));
                        }
                    } else {
                        let reg = format!("x{}", r);
                        self.load_raw_x(arg, &reg)?;
                    }
                }
                Loc::Fp(r, cnt) => {
                    let ty = &arg_tys[i];
                    let arg = args[i];
                    if is_agg(ty) {
                        let Some((bits, members)) = hfa_info(ty, self.ctx.structs, self.ctx.model) else {
                            return Err(self.err("FP-class arg is not HFA"));
                        };
                        let disp = self.disp_of(arg)?;
                        self.emit_slot_addr("x16", disp);
                        for (k, (off, _)) in members.iter().enumerate() {
                            if bits == 64 {
                                self.line(&format!("ldr x9, [x16, #{}]", off));
                                self.line(&format!("fmov d{}, x9", r + k));
                            } else {
                                self.line(&format!("ldr w9, [x16, #{}]", off));
                                self.line(&format!("fmov s{}, w9", r + k));
                            }
                        }
                    } else {
                        let bits = float_bits_of(ty).unwrap_or(64);
                        self.load_raw_x(arg, "x9")?;
                        if bits == 64 {
                            self.line(&format!("fmov d{}, x9", r));
                        } else {
                            self.line(&format!("fmov s{}, w9", r));
                        }
                    }
                }
                _ => {}
            }
        }
        // Hidden sret pointer in x8.
        if matches!(self.ret_class_of(rty.clone()), RetClass::Hidden(_)) {
            let disp = self.disp_of(id)?;
            self.emit_slot_addr("x8", disp);
        }
        // Call.
        let mut did_direct = false;
        if let Some((name, add)) = self.const_global_of(callee) {
            if !name.starts_with('@') && add == 0 {
                self.line(&format!("bl {}", name));
                did_direct = true;
            } else if !name.starts_with('@') {
                self.load_global_addr(&name, add, "x9");
                self.line("blr x9");
                did_direct = true;
            }
        }
        if !did_direct {
            self.load_raw_x(callee, "x9")?;
            self.line("blr x9");
        }
        if stack_bytes > 0 {
            if stack_bytes <= 4095 {
                self.line(&format!("add sp, sp, #{}", stack_bytes));
            } else {
                self.emit_mov_imm("x16", stack_bytes);
                self.line("add sp, sp, x16");
            }
        }
        // Store result.
        let rc = self.ret_class_of(rty.clone());
        match rc {
            RetClass::Void => {}
            RetClass::Int(bits, signed) => {
                if bits >= 64 {
                    self.line("mov x9, x0");
                } else {
                    self.line("mov w9, w0");
                    self.emit_canon("x9", bits, signed);
                }
                self.store_raw_x(id, "x9")?;
            }
            RetClass::Float(bits) => {
                if bits == 64 {
                    self.line("fmov x9, d0");
                } else {
                    self.line("fmov w9, s0");
                }
                self.store_raw_x(id, "x9")?;
            }
            RetClass::Hfa(bits, count) => {
                let ty = rty;
                let Some((_b, members)) = hfa_info(&ty, self.ctx.structs, self.ctx.model) else {
                    return Err(self.err("HFA call result without HFA type"));
                };
                let disp = self.disp_of(id)?;
                self.emit_slot_addr("x16", disp);
                for k in 0..count {
                    let off = members[k].0;
                    if bits == 64 {
                        self.line(&format!("fmov x9, d{}", k));
                        self.line(&format!("str x9, [x16, #{}]", off));
                    } else {
                        self.line(&format!("fmov w9, s{}", k));
                        self.line(&format!("str w9, [x16, #{}]", off));
                    }
                }
            }
            RetClass::Agg(sz) => {
                let disp = self.disp_of(id)?;
                self.emit_slot_addr("x16", disp);
                self.line("str x0, [x16]");
                if sz > 8 {
                    self.line("str x1, [x16, #8]");
                }
            }
            RetClass::Hidden(_) => {}
        }
        Ok(())
    }

    fn ret_class_of(&self, ty: Type) -> RetClass {
        classify_ret(&ty, self.ctx.structs, self.ctx.model)
    }

    // -- inline asm --------------------------------------------------------

    fn load_slot_to_reg_self(&mut self, id: ValueId, reg: &str) -> Result<(), String> {
        if let Some(&offset) = self.alloca_disp.get(&id.0) {
            self.emit_slot_addr(reg, offset);
            return Ok(());
        }
        let disp = self.disp_of(id)?;
        let off = -disp;
        if disp < 0 && off > 0 && off <= 256 && off % 8 == 0 {
            self.line(&format!("ldur {}, [x29, #-{}]", reg, off));
        } else {
            self.emit_slot_addr(reg, disp);
            self.line(&format!("ldr {}, [{}]", reg, reg));
        }
        Ok(())
    }

    fn pointee_type_of_value(&self, id: ValueId) -> Type {
        let t = self.val_ty(id);
        if let TypeKind::Pointer(p) = &t.kind {
            (**p).clone()
        } else {
            Type::int(64, true)
        }
    }

    fn asm_const_value(&self, v: ValueId, depth: usize) -> Option<AsmConstVal> {
        if depth > 16 {
            return None;
        }
        let &(bi, ii) = self.defs.get(&v.0)?;
        let ins = &self.func.blocks[bi].instrs[ii];
        match &ins.kind {
            InstrKind::ConstInt(x) => Some(AsmConstVal::Int(*x)),
            InstrKind::ConstGlobal(n, a) => Some(AsmConstVal::Sym(n.clone(), *a)),
            InstrKind::ConstBlockAddr(f, l) => {
                Some(AsmConstVal::Sym(resolve_block_addr(self.ctx.ir, f, l), 0))
            }
            InstrKind::Cast(kind, x) => {
                let cv = self.asm_const_value(*x, depth + 1)?;
                if let AsmConstVal::Int(val) = cv {
                    if let Some((bits, signed)) = int_kind(&ins.ty, self.ctx.structs) {
                        if bits <= 64 {
                            let mask = if bits >= 64 { u64::MAX } else { (1u64 << bits) - 1 };
                            let low = (val as u128 as u64) & mask;
                            let out = if signed && bits < 64 && ((low >> (bits - 1)) & 1) != 0 {
                                low | !mask
                            } else {
                                low
                            };
                            let out = match kind {
                                CastKind::Trunc => out,
                                CastKind::ExtS => {
                                    let (sbits, _) = int_kind(&self.val_ty(*x), self.ctx.structs).unwrap_or((bits, true));
                                    let sb = sbits.min(64);
                                    let smask = if sb >= 64 { u64::MAX } else { (1u64 << sb) - 1 };
                                    let s = (val as u128 as u64) & smask;
                                    let ext = if sb < 64 && ((s >> (sb - 1)) & 1) != 0 { s | !smask } else { s };
                                    ext & mask
                                }
                                CastKind::ExtU => {
                                    let (sbits, _) = int_kind(&self.val_ty(*x), self.ctx.structs).unwrap_or((bits, false));
                                    let sb = sbits.min(64);
                                    let smask = if sb >= 64 { u64::MAX } else { (1u64 << sb) - 1 };
                                    ((val as u128 as u64) & smask) & mask
                                }
                                _ => out,
                            };
                            return Some(AsmConstVal::Int(out as i64 as i128));
                        }
                    }
                    return Some(AsmConstVal::Int(val));
                }
                Some(cv)
            }
            InstrKind::UnOp(UnOp::Pos, x) => self.asm_const_value(*x, depth + 1),
            InstrKind::UnOp(UnOp::Neg, x) => {
                if let AsmConstVal::Int(a) = self.asm_const_value(*x, depth + 1)? {
                    return Some(AsmConstVal::Int(a.wrapping_neg()));
                }
                None
            }
            InstrKind::UnOp(UnOp::BitNot, x) => {
                if let AsmConstVal::Int(a) = self.asm_const_value(*x, depth + 1)? {
                    return Some(AsmConstVal::Int(!a));
                }
                None
            }
            InstrKind::UnOp(UnOp::Not, x) => {
                if let AsmConstVal::Int(a) = self.asm_const_value(*x, depth + 1)? {
                    return Some(AsmConstVal::Int(if a == 0 { 1 } else { 0 }));
                }
                None
            }
            InstrKind::PtrAdd(a, b) | InstrKind::BinOp(BinOp::Add, a, b) => {
                match (self.asm_const_value(*a, depth + 1)?, self.asm_const_value(*b, depth + 1)?) {
                    (AsmConstVal::Sym(n, ad), AsmConstVal::Int(k)) => {
                        Some(AsmConstVal::Sym(n, ad.wrapping_add(k as i64)))
                    }
                    (AsmConstVal::Int(k), AsmConstVal::Sym(n, ad)) => {
                        Some(AsmConstVal::Sym(n, ad.wrapping_add(k as i64)))
                    }
                    (AsmConstVal::Int(x), AsmConstVal::Int(y)) => {
                        Some(AsmConstVal::Int(x.wrapping_add(y)))
                    }
                    _ => None,
                }
            }
            InstrKind::BinOp(op, a, b) => {
                let av = self.asm_const_value(*a, depth + 1)?;
                let bv = self.asm_const_value(*b, depth + 1)?;
                match (av, bv) {
                    (AsmConstVal::Int(x), AsmConstVal::Int(y)) => {
                        let (bits, signed) = int_kind(&ins.ty, self.ctx.structs).unwrap_or((64, true));
                        eval_const_binop(*op, x, y, bits.min(64), signed)
                            .map(AsmConstVal::Int)
                    }
                    (AsmConstVal::Sym(n, ad), AsmConstVal::Int(k)) if *op == BinOp::Sub => {
                        Some(AsmConstVal::Sym(n, ad.wrapping_sub(k as i64)))
                    }
                    (AsmConstVal::Sym(n, ad), AsmConstVal::Int(k)) if *op == BinOp::Add => {
                        Some(AsmConstVal::Sym(n, ad.wrapping_add(k as i64)))
                    }
                    _ => None,
                }
            }
            InstrKind::Call { callee, args, .. } => {
                let (name, 0) = self.const_global_of(*callee)? else {
                    return None;
                };
                let key = name.strip_prefix("@builtin.")?;
                if args.len() != 1 {
                    return None;
                }
                let AsmConstVal::Int(v0) = self.asm_const_value(args[0], depth + 1)? else {
                    return None;
                };
                let aty = self.val_ty(args[0]);
                let bits = int_kind(&aty, self.ctx.structs).map(|(b, _)| b).unwrap_or(64).min(64);
                let mask = if bits >= 64 { u64::MAX } else { (1u64 << bits) - 1 };
                let u = (v0 as u64) & mask;
                let base = key.strip_suffix("ll").unwrap_or(key);
                let base = base.strip_suffix('l').unwrap_or(base);
                let r: u64 = match base {
                    "clz" => {
                        if u == 0 {
                            bits as u64
                        } else {
                            (u.leading_zeros() as u64).saturating_sub(64 - bits as u64)
                        }
                    }
                    "ctz" => {
                        if u == 0 {
                            bits as u64
                        } else {
                            u.trailing_zeros() as u64
                        }
                    }
                    "ffs" => {
                        if u == 0 {
                            0
                        } else {
                            u.trailing_zeros() as u64 + 1
                        }
                    }
                    "popcount" => u.count_ones() as u64,
                    "parity" => (u.count_ones() & 1) as u64,
                    "bswap" => match bits {
                        64 => u64::from(u).swap_bytes(),
                        32 => (u as u32).swap_bytes() as u64,
                        16 => (u as u16).swap_bytes() as u64,
                        _ => ((u as u8).swap_bytes()) as u64,
                    },
                    "expect" | "launder" | "assume_aligned" => u,
                    "object_size" => u64::MAX,
                    _ => return None,
                };
                Some(AsmConstVal::Int(r as i64 as i128))
            }
            _ => None,
        }
    }

    fn emit_inline_asm(
        &mut self,
        _ins: &Instr,
        template: &str,
        outputs: &[crate::ir::AsmOut],
        inputs: &[(String, Option<String>, ValueId)],
        clobbers: &[String],
        targets: &[(String, BlockId)],
    ) -> Result<(), String> {
        let n_out = outputs.len();
        if n_out > inputs.len() {
            return Err(self.err("inline asm output temps missing"));
        }
        let aux_temps: Vec<ValueId> = inputs[..n_out].iter().map(|x| x.2).collect();
        let real_inputs: &[(String, Option<String>, ValueId)] = &inputs[n_out..];

        // Clobbered register sets.
        let mut gp_clob = [false; 32];
        let mut simd_clob = [false; 32];
        for c in clobbers {
            if let Some((is_simd, num)) = parse_asm_clobber(c) {
                if num < 32 {
                    if is_simd {
                        simd_clob[num] = true;
                    } else {
                        gp_clob[num] = true;
                    }
                }
            }
        }

        struct Op {
            is_out: bool,
            constraint: String,
            name: Option<String>,
            val: Option<ValueId>,
            ty: Type,
            kind: K,
            tie: Option<usize>,
            reg: Option<usize>,
            base: Option<usize>,
            imm: Option<String>,
            plus: bool,
        }
        let mut ops: Vec<Op> = Vec::new();
        for (i, o) in outputs.iter().enumerate() {
            let tmp = aux_temps[i];
            let ty = self.pointee_type_of_value(tmp);
            let (kind, tie) = classify_asm_constraint(&o.constraint);
            ops.push(Op {
                is_out: true,
                constraint: o.constraint.clone(),
                name: o.name.clone(),
                val: Some(tmp),
                ty,
                kind,
                tie,
                reg: None,
                base: None,
                imm: None,
                plus: o.constraint.contains('+'),
            });
        }
        for (c, n, v) in real_inputs.iter() {
            let ty = self.val_ty(*v);
            let (mut kind, tie) = classify_asm_constraint(c);
            if let Some(d) = tie {
                if d < n_out {
                    kind = ops[d].kind;
                }
            }
            let plus = c.contains('+');
            ops.push(Op {
                is_out: false,
                constraint: c.clone(),
                name: n.clone(),
                val: Some(*v),
                ty,
                kind,
                tie,
                reg: None,
                base: None,
                imm: None,
                plus,
            });
        }
        // Immediate operands needing literal text. For mixed constraints
        // like "Ir", prefer the immediate alternative when the operand is a
        // constant that fits (matching GCC; also required when the template
        // compares against a 64-bit register without width modifiers).
        for i in n_out..ops.len() {
            if ops[i].tie.is_some() {
                continue;
            }
            let c = ops[i].constraint.clone();
            let has_r = c.contains('r') || c.contains('k');
            let has_mem = c.chars().any(|ch| matches!(ch, 'm' | 'o' | 'V' | 'Q' | 'p'));
            let has_imm = c
                .chars()
                .any(|ch| matches!(ch, 'i' | 'n' | 'I' | 'J' | 'K' | 'L' | 'M' | 'N' | 'S'));
            if ops[i].kind == K::Imm || (has_r && has_imm && !c.contains('w') && !has_mem) {
                let v = ops[i].val.unwrap();
                let cv = self.asm_const_value(v, 0);
                if let Some(cv) = cv {
                    if asm_imm_constraint_ok(&c, &cv) {
                        let txt = match cv {
                            AsmConstVal::Int(x) => format!("{}", x),
                            AsmConstVal::Sym(n, a) => {
                                if a == 0 {
                                    n
                                } else if a > 0 {
                                    format!("{}+{}", n, a)
                                } else {
                                    format!("{}{}", n, a)
                                }
                            }
                        };
                        ops[i].kind = K::Imm;
                        ops[i].imm = Some(txt);
                        continue;
                    }
                }
                if ops[i].kind == K::Imm {
                    if has_r {
                        ops[i].kind = K::Gp;
                    } else {
                        return Err(self.err(format!(
                            "inline asm immediate constraint '{}' requires a constant operand",
                            ops[i].constraint
                        )));
                    }
                }
            }
        }
        // Allocate GP / SIMD registers.
        let mut gp_used = [false; 32];
        let mut simd_used = [false; 32];
        for i in 0..ops.len() {
            // tied input to an output register / class
            if !ops[i].is_out {
                if let Some(d) = ops[i].tie {
                    if d < n_out {
                        ops[i].reg = ops[d].reg;
                        ops[i].kind = ops[d].kind;
                        if ops[i].reg.is_some() {
                            continue;
                        }
                    }
                }
            }
            match ops[i].kind {
                K::Gp => {
                    let mut chosen = None;
                    for r in (0..=15usize).chain(19..=28usize) {
                        if !gp_used[r] && !gp_clob[r] {
                            chosen = Some(r);
                            break;
                        }
                    }
                    // Prefer caller-saved even if it means overlapping nothing.
                    let r = chosen.ok_or_else(|| self.err("inline asm: out of GP registers"))?;
                    if r >= 19 {
                        return Err(self.err("inline asm: needs callee-saved GP register (unsupported)"));
                    }
                    gp_used[r] = true;
                    ops[i].reg = Some(r);
                }
                K::Simd => {
                    let mut chosen = None;
                    for r in (0..=7usize).chain(16..=31usize) {
                        if !simd_used[r] && !simd_clob[r] {
                            chosen = Some(r);
                            break;
                        }
                    }
                    let r = chosen.ok_or_else(|| self.err("inline asm: out of SIMD registers"))?;
                    simd_used[r] = true;
                    ops[i].reg = Some(r);
                }
                _ => {}
            }
        }
        // Allocate base registers for memory/address operands.
        let mut base_used = [false; 32];
        for b in [16usize, 17] {
            if gp_clob[b] {
                base_used[b] = true;
            }
        }
        for i in 0..ops.len() {
            if ops[i].kind != K::Mem {
                continue;
            }
            let mut chosen = None;
            for r in [16usize, 17] {
                if !gp_clob[r] && !base_used[r] && !gp_used[r] {
                    chosen = Some(r);
                    break;
                }
            }
            if chosen.is_none() {
                for r in 0..=15usize {
                    if !gp_clob[r] && !gp_used[r] && !base_used[r] {
                        chosen = Some(r);
                        break;
                    }
                }
            }
            let r = chosen.ok_or_else(|| self.err("inline asm: out of base registers"))?;
            base_used[r] = true;
            ops[i].base = Some(r);
        }

        // Load register input operands.
        for i in n_out..ops.len() {
            let kind = ops[i].kind;
            let Some(v) = ops[i].val else { continue };
            match kind {
                K::Gp => {
                    if let Some(r) = ops[i].reg {
                        // Skip loading if this input shares a register with a
                        // '+' output whose initial value is loaded from the temp.
                        let tied_to_plus = ops[i]
                            .tie
                            .map(|d| d < n_out && ops[d].plus)
                            .unwrap_or(false);
                        if !tied_to_plus {
                            self.load_slot_to_reg_self(v, &format!("x{}", r))?;
                        }
                    }
                }
                K::Simd => {
                    if let Some(r) = ops[i].reg {
                        let sz = asm_simd_size(&ops[i].ty, self.ctx.model, self.ctx.structs);
                        let disp = self.disp_of(v)?;
                        self.emit_slot_addr("x16", disp);
                        let op = match sz {
                            4 => "ldr s",
                            8 => "ldr d",
                            16 => "ldr q",
                            _ => return Err(self.err("inline asm: unsupported SIMD operand size")),
                        };
                        self.line(&format!("{}{}, [x16]", op, r));
                    }
                }
                _ => {}
            }
        }
        // Load '+' output initial values from their temp storage.
        for i in 0..n_out {
            if !ops[i].plus || ops[i].kind == K::Mem || ops[i].kind == K::Imm {
                continue;
            }
            let Some(aux) = ops[i].val else { continue };
            let Some(r) = ops[i].reg else { continue };
            self.load_slot_to_reg_self(aux, "x16")?;
            match ops[i].kind {
                K::Gp => {
                    let w = asm_scalar_width(&ops[i].ty, self.ctx.model, self.ctx.structs);
                    match w {
                        1 => self.line(&format!("ldrb w{}, [x16]", r)),
                        2 => self.line(&format!("ldrh w{}, [x16]", r)),
                        4 => self.line(&format!("ldr w{}, [x16]", r)),
                        _ => self.line(&format!("ldr x{}, [x16]", r)),
                    }
                }
                K::Simd => {
                    let sz = asm_simd_size(&ops[i].ty, self.ctx.model, self.ctx.structs);
                    let op = match sz {
                        4 => "ldr s",
                        8 => "ldr d",
                        16 => "ldr q",
                        _ => return Err(self.err("inline asm: unsupported SIMD output size")),
                    };
                    self.line(&format!("{}{}, [x16]", op, r));
                }
                _ => {}
            }
        }
        // Load memory operand base addresses last (they must survive the template).
        for i in 0..ops.len() {
            if ops[i].kind != K::Mem {
                continue;
            }
            let v = self
                .asm_mem_addr
                .get(&(_ins.id.0, i))
                .copied()
                .or(ops[i].val)
                .ok_or_else(|| self.err("inline asm: memory operand without address"))?;
            let Some(b) = ops[i].base else {
                return Err(self.err("inline asm: memory operand without base"));
            };
            self.load_slot_to_reg_self(v, &format!("x{}", b))?;
        }

        // Substitute template.
        let label_map: Vec<(String, String)> = targets
            .iter()
            .map(|(n, b)| (n.clone(), self.block_label(b.0)))
            .collect();
        let mut texts: Vec<AsmOpText> = Vec::with_capacity(ops.len());
        for op in &ops {
            let mut t = AsmOpText::default();
            match op.kind {
                K::Gp => {
                    let r = op.reg.unwrap_or(0);
                    let is_x = gp_default_x(&op.ty, self.ctx.structs);
                    t.x = format!("x{}", r);
                    t.w = format!("w{}", r);
                    t.plain = if is_x { t.x.clone() } else { t.w.clone() };
                    t.c = t.plain.clone();
                    t.a = format!("[x{}]", r);
                }
                K::Simd => {
                    let r = op.reg.unwrap_or(0);
                    let ty = &op.ty;
                    let plain = if is_agg(ty) {
                        format!("v{}", r)
                    } else if float_bits_of(ty) == Some(32) {
                        format!("s{}", r)
                    } else if float_bits_of(ty) == Some(64) {
                        format!("d{}", r)
                    } else {
                        format!("v{}", r)
                    };
                    t.plain = plain.clone();
                    t.w = plain.clone();
                    t.x = plain.clone();
                    t.c = plain.clone();
                    t.a = plain;
                }
                K::Mem => {
                    let b = op.base.unwrap_or(16);
                    let s = format!("[x{}]", b);
                    t.plain = s.clone();
                    t.a = s.clone();
                    t.w = s.clone();
                    t.x = s;
                    t.c = String::new();
                }
                K::Imm => {
                    let s = op.imm.clone().unwrap_or_default();
                    t.plain = s.clone();
                    t.c = s.clone();
                    t.w = s.clone();
                    t.x = s.clone();
                    t.a = s;
                }
            }
            texts.push(t);
        }
        let names: Vec<Option<String>> = ops.iter().map(|o| o.name.clone()).collect();
        let substituted = substitute_asm_template(
            template,
            &texts,
            &names,
            &label_map,
            n_out + real_inputs.len(),
            &mut self.label_counter,
        )?;
        for line in substituted.lines() {
            self.out.push_str(line);
            self.out.push('\n');
        }
        if !substituted.ends_with('\n') {
            self.out.push('\n');
        }

        // Store register outputs back into their temp memory.
        for i in 0..n_out {
            if ops[i].plus && ops[i].kind == K::Mem {
                continue;
            }
            match ops[i].kind {
                K::Gp => {
                    let Some(aux) = ops[i].val else { continue };
                    let Some(r) = ops[i].reg else { continue };
                    self.load_slot_to_reg_self(aux, "x16")?;
                    let w = asm_scalar_width(&ops[i].ty, self.ctx.model, self.ctx.structs);
                    match w {
                        1 => self.line(&format!("strb w{}, [x16]", r)),
                        2 => self.line(&format!("strh w{}, [x16]", r)),
                        4 => self.line(&format!("str w{}, [x16]", r)),
                        _ => self.line(&format!("str x{}, [x16]", r)),
                    }
                }
                K::Simd => {
                    let Some(aux) = ops[i].val else { continue };
                    let Some(r) = ops[i].reg else { continue };
                    self.load_slot_to_reg_self(aux, "x16")?;
                    let sz = asm_simd_size(&ops[i].ty, self.ctx.model, self.ctx.structs);
                    let op = match sz {
                        4 => "str s",
                        8 => "str d",
                        16 => "str q",
                        _ => return Err(self.err("inline asm: unsupported SIMD output size")),
                    };
                    self.line(&format!("{}{}, [x16]", op, r));
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn emit_builtin(&mut self, key: &str, ins: &Instr, args: &[ValueId]) -> Result<(), String> {
        let id = ins.id;
        let rty = ins.ty.clone();
        let base = key.strip_suffix("ll").unwrap_or(key);
        let base = base.strip_suffix('l').unwrap_or(base);
        let arg0 = args.first().copied();
        match base {
            "ctz" => {
                let aty = arg0.map(|a| self.val_ty(a)).unwrap_or_else(|| Type::int(32, false));
                let bits = int_kind(&aty, self.ctx.structs).map(|(b, _)| b).unwrap_or(32).min(64);
                self.load_raw_x(arg0.unwrap(), "x9")?;
                if bits == 64 {
                    self.line("rbit x9, x9");
                    self.line("clz x9, x9");
                } else {
                    self.line("mov w9, w9");
                    self.line("rbit w9, w9");
                    self.line("clz w9, w9");
                }
                self.store_raw_x(id, "x9")?;
            }
            "clz" => {
                let aty = arg0.map(|a| self.val_ty(a)).unwrap_or_else(|| Type::int(32, false));
                let bits = int_kind(&aty, self.ctx.structs).map(|(b, _)| b).unwrap_or(32).min(64);
                self.load_raw_x(arg0.unwrap(), "x9")?;
                if bits == 64 {
                    self.line("clz x9, x9");
                } else {
                    self.line("clz w9, w9");
                }
                self.store_raw_x(id, "x9")?;
            }
            "ffs" => {
                let aty = arg0.map(|a| self.val_ty(a)).unwrap_or_else(|| Type::int(32, true));
                let bits = int_kind(&aty, self.ctx.structs).map(|(b, _)| b).unwrap_or(32).min(64);
                self.load_raw_x(arg0.unwrap(), "x9")?;
                let l_nonzero = self.new_label("ffs");
                let l_done = self.new_label("ffsdone");
                if bits == 64 {
                    self.line(&format!("cbnz x9, {}", l_nonzero));
                    self.line("movz x9, #0");
                    self.line(&format!("b {}", l_done));
                    self.label(&l_nonzero);
                    self.line("rbit x9, x9");
                    self.line("clz x9, x9");
                    self.line("add x9, x9, #1");
                    self.label(&l_done);
                } else {
                    self.line(&format!("cbnz w9, {}", l_nonzero));
                    self.line("movz x9, #0");
                    self.line(&format!("b {}", l_done));
                    self.label(&l_nonzero);
                    self.line("rbit w9, w9");
                    self.line("clz w9, w9");
                    self.line("add w9, w9, #1");
                    self.label(&l_done);
                }
                self.store_raw_x(id, "x9")?;
            }
            "popcount" => {
                let aty = arg0.map(|a| self.val_ty(a)).unwrap_or_else(|| Type::int(32, false));
                let bits = int_kind(&aty, self.ctx.structs).map(|(b, _)| b).unwrap_or(32).min(64);
                self.load_raw_x(arg0.unwrap(), "x9")?;
                if bits < 64 {
                    self.line("mov w9, w9");
                }
                // SWAR popcount (64-bit)
                self.emit_mov_imm("x10", 0x5555_5555_5555_5555);
                self.line("lsr x11, x9, #1");
                self.line("and x11, x11, x10");
                self.line("sub x9, x9, x11");
                self.emit_mov_imm("x10", 0x3333_3333_3333_3333);
                self.line("and x11, x9, x10");
                self.line("lsr x12, x9, #2");
                self.line("and x12, x12, x10");
                self.line("add x9, x11, x12");
                self.line("add x11, x9, x9, lsr #4");
                self.emit_mov_imm("x10", 0x0f0f_0f0f_0f0f_0f0f);
                self.line("and x9, x11, x10");
                self.emit_mov_imm("x10", 0x0101_0101_0101_0101);
                self.line("mul x9, x9, x10");
                self.line("lsr x9, x9, #56");
                self.store_raw_x(id, "x9")?;
            }
            "parity" => {
                let aty = arg0.map(|a| self.val_ty(a)).unwrap_or_else(|| Type::int(32, false));
                let bits = int_kind(&aty, self.ctx.structs).map(|(b, _)| b).unwrap_or(32).min(64);
                self.load_raw_x(arg0.unwrap(), "x9")?;
                if bits < 64 {
                    self.line("mov w9, w9");
                }
                self.emit_mov_imm("x10", 0x5555_5555_5555_5555);
                self.line("lsr x11, x9, #1");
                self.line("and x11, x11, x10");
                self.line("sub x9, x9, x11");
                self.emit_mov_imm("x10", 0x3333_3333_3333_3333);
                self.line("and x11, x9, x10");
                self.line("lsr x12, x9, #2");
                self.line("and x12, x12, x10");
                self.line("add x9, x11, x12");
                self.line("add x11, x9, x9, lsr #4");
                self.emit_mov_imm("x10", 0x0f0f_0f0f_0f0f_0f0f);
                self.line("and x9, x11, x10");
                self.emit_mov_imm("x10", 0x0101_0101_0101_0101);
                self.line("mul x9, x9, x10");
                self.line("lsr x9, x9, #56");
                self.line("and x9, x9, #1");
                self.store_raw_x(id, "x9")?;
            }
            "bswap" => {
                let aty = arg0.map(|a| self.val_ty(a)).unwrap_or_else(|| Type::int(32, false));
                let bits = int_kind(&aty, self.ctx.structs).map(|(b, _)| b).unwrap_or(32).min(64);
                self.load_raw_x(arg0.unwrap(), "x9")?;
                match bits {
                    64 => self.line("rev x9, x9"),
                    32 => self.line("rev w9, w9"),
                    16 => {
                        self.line("rev16 w9, w9");
                        self.line("uxth w9, w9");
                    }
                    _ => {
                        self.line("rev16 w9, w9");
                        self.line("uxtb w9, w9");
                    }
                }
                if let Some((rbits, rsigned)) = int_kind(&rty, self.ctx.structs) {
                    self.emit_canon("x9", rbits.min(64), rsigned);
                }
                self.store_raw_x(id, "x9")?;
            }
            "expect" | "launder" | "assume_aligned" => {
                if let Some(a) = arg0 {
                    self.copy_slot_to_slot(a, id)?;
                } else {
                    self.emit_mov_imm("x9", 0);
                    self.store_raw_x(id, "x9")?;
                }
            }
            "object_size" => {
                self.emit_mov_imm("x9", u64::MAX);
                self.store_raw_x(id, "x9")?;
            }
            "trap" | "unreachable" => {
                self.line("brk #0");
            }
            "frame_address" | "return_address" => {
                let lvl = arg0.ok_or_else(|| self.err("frame_address without argument"))?;
                self.load_raw_x(lvl, "x10")?;
                self.line("mov x9, x29");
                let l_loop = self.new_label("fr");
                let l_done = self.new_label("frdone");
                self.label(&l_loop);
                self.line(&format!("cbz x10, {}", l_done));
                self.line("ldr x9, [x9]");
                self.line("sub x10, x10, #1");
                self.line(&format!("b {}", l_loop));
                self.label(&l_done);
                if base == "return_address" {
                    self.line("ldr x9, [x9, #8]");
                }
                self.store_raw_x(id, "x9")?;
            }
            _ => return Err(self.err(format!("unsupported builtin '@builtin.{}'", key))),
        }
        Ok(())
    }

    // -- varargs -----------------------------------------------------------

    fn emit_vastart(&mut self, ap: ValueId) -> Result<(), String> {
        let save_disp = self
            .va_save_disp
            .ok_or_else(|| self.err("va_start in function without varargs save area"))?;
        self.load_raw_x(ap, "x9")?;
        // __stack = x29 + 16 + named_stack_bytes
        let stack_off = 16 + self.param_state.nsaa as u64;
        if stack_off <= 4095 {
            self.line(&format!("add x10, x29, #{}", stack_off));
        } else {
            self.emit_mov_imm("x10", stack_off);
            self.line("add x10, x29, x10");
        }
        self.line("str x10, [x9]");
        // __gr_top = save + 64, __vr_top = save + 192
        self.emit_slot_addr("x10", save_disp);
        self.line("add x10, x10, #64");
        self.line("str x10, [x9, #8]");
        self.line("add x10, x10, #128");
        self.line("str x10, [x9, #16]");
        let gp_offs = -(((8usize.saturating_sub(self.param_state.ngrn)) as i64) * 8) as u64;
        let vr_offs = -(((8usize.saturating_sub(self.param_state.nsrn)) as i64) * 16) as u64;
        self.emit_mov_imm("x10", gp_offs);
        self.line("str w10, [x9, #24]");
        self.emit_mov_imm("x10", vr_offs);
        self.line("str w10, [x9, #28]");
        Ok(())
    }

    fn emit_vaarg(&mut self, ins: &Instr, ap: ValueId) -> Result<(), String> {
        let id = ins.id;
        let ty = ins.ty.clone();
        self.load_raw_x(ap, "x9")?;
        if let Some(fb) = float_bits_of(&ty) {
            let l_stack = self.new_label("vastk");
            let l_end = self.new_label("vaend");
            // if vr_offs < 0 use register save area
            self.line("ldrsw x10, [x9, #28]");
            self.line("cmp x10, #0");
            self.line(&format!("b.ge {}", l_stack));
            // register path
            self.line("ldr x11, [x9, #16]");
            self.line("add x11, x11, x10");
            if fb == 64 {
                self.line("ldr x12, [x11]");
            } else {
                self.line("ldr w12, [x11]");
            }
            self.line("add x10, x10, #16");
            self.line("str w10, [x9, #28]");
            self.line(&format!("b {}", l_end));
            self.label(&l_stack);
            self.line("ldr x11, [x9]");
            if fb == 64 {
                self.line("ldr x12, [x11]");
            } else {
                self.line("ldr w12, [x11]");
            }
            self.line("add x11, x11, #8");
            self.line("str x11, [x9]");
            self.label(&l_end);
            self.store_raw_x(id, "x12")?;
            return Ok(());
        }
        if is_agg(&ty) {
            return Err(self.err("struct va_arg not implemented yet"));
        }
        let l_stack = self.new_label("vastk");
        let l_end = self.new_label("vaend");
        self.line("ldrsw x10, [x9, #24]");
        self.line("cmp x10, #0");
        self.line(&format!("b.ge {}", l_stack));
        // register path
        self.line("ldr x11, [x9, #8]");
        self.line("add x11, x11, x10");
        self.emit_load_mem("x11", &ty, "x12")?;
        self.line("add x10, x10, #8");
        self.line("str w10, [x9, #24]");
        self.line(&format!("b {}", l_end));
        self.label(&l_stack);
        self.line("ldr x11, [x9]");
        self.emit_load_mem("x11", &ty, "x12")?;
        self.line("add x11, x11, #8");
        self.line("str x11, [x9]");
        self.label(&l_end);
        self.store_raw_x(id, "x12")?;
        Ok(())
    }

    // -- atomics -----------------------------------------------------------

    fn atomic_size(&self, ins: &Instr, ptr: ValueId, fallback_val: Option<ValueId>) -> usize {
        let s = self.pointee_size(ptr, &Type::int(32, true));
        if matches!(s, 1 | 2 | 4 | 8) {
            return s;
        }
        if let Some(v) = fallback_val {
            if let Some((bits, _)) = int_kind(&self.val_ty(v), self.ctx.structs) {
                if matches!(bits, 8 | 16 | 32 | 64) {
                    return (bits / 8) as usize;
                }
            }
        }
        type_size(&ins.ty, self.ctx.model, self.ctx.structs).max(1)
    }

    fn emit_atomic_load(&mut self, ins: &Instr, ptr: ValueId, order: AtomicOrder) -> Result<(), String> {
        let id = ins.id;
        let sz = self.atomic_size(ins, ptr, None);
        let acq = matches!(order, AtomicOrder::Acquire | AtomicOrder::AcqRel | AtomicOrder::SeqCst);
        self.load_raw_x(ptr, "x9")?;
        let dst = Self::wreg("x10");
        let op = match (sz, acq) {
            (1, true) => format!("ldarb {}, [x9]", dst),
            (2, true) => format!("ldarh {}, [x9]", dst),
            (4, true) => format!("ldar {}, [x9]", dst),
            (8, true) => "ldar x10, [x9]".to_string(),
            (1, false) => format!("ldrb {}, [x9]", dst),
            (2, false) => format!("ldrh {}, [x9]", dst),
            (4, false) => format!("ldr {}, [x9]", dst),
            (8, false) => "ldr x10, [x9]".to_string(),
            _ => return Err(self.err("bad atomic load size")),
        };
        self.line(&op);
        // canonicalize to destination type
        if let Some((bits, signed)) = int_kind(&ins.ty, self.ctx.structs) {
            if bits <= 64 && !(bits == 64 && sz == 8) {
                self.emit_canon("x10", bits, signed);
            }
        }
        self.store_raw_x(id, "x10")?;
        Ok(())
    }

    fn emit_atomic_store(&mut self, ins: &Instr, ptr: ValueId, val: ValueId, order: AtomicOrder) -> Result<(), String> {
        let sz = self.atomic_size(ins, ptr, Some(val));
        let rel = matches!(order, AtomicOrder::Release | AtomicOrder::AcqRel | AtomicOrder::SeqCst);
        self.load_raw_x(ptr, "x9")?;
        self.load_raw_x(val, "x10")?;
        let w = Self::wreg("x10");
        let op = match (sz, rel) {
            (1, true) => format!("stlrb {}, [x9]", w),
            (2, true) => format!("stlrh {}, [x9]", w),
            (4, true) => format!("stlr {}, [x9]", w),
            (8, true) => "stlr x10, [x9]".to_string(),
            (1, false) => format!("strb {}, [x9]", w),
            (2, false) => format!("strh {}, [x9]", w),
            (4, false) => format!("str {}, [x9]", w),
            (8, false) => "str x10, [x9]".to_string(),
            _ => return Err(self.err("bad atomic store size")),
        };
        self.line(&op);
        Ok(())
    }

    fn emit_atomic_rmw(
        &mut self,
        ins: &Instr,
        op: AtomicRmwOp,
        ptr: ValueId,
        val: ValueId,
        order: AtomicOrder,
    ) -> Result<(), String> {
        let id = ins.id;
        let sz = self.atomic_size(ins, ptr, Some(val));
        let acq = matches!(order, AtomicOrder::Acquire | AtomicOrder::AcqRel | AtomicOrder::SeqCst);
        let rel = matches!(order, AtomicOrder::Release | AtomicOrder::AcqRel | AtomicOrder::SeqCst);
        self.load_raw_x(ptr, "x9")?;
        self.load_raw_x(val, "x10")?;
        let l_loop = self.new_label("rmw");
        let l_done = self.new_label("rmwdone");
        let (ld, st, rw, ww) = match sz {
            1 => ("ldxrb", "stxrb", "w11", "w12"),
            2 => ("ldxrh", "stxrh", "w11", "w12"),
            4 => ("ldxr", "stxr", "w11", "w12"),
            _ => ("ldxr", "stxr", "x11", "x12"),
        };
        let ld = if acq {
            match sz {
                1 => "ldaxrb",
                2 => "ldaxrh",
                _ => "ldaxr",
            }
        } else {
            ld
        };
        let st = if rel {
            match sz {
                1 => "stlxrb",
                2 => "stlxrh",
                _ => "stlxr",
            }
        } else {
            st
        };
        self.label(&l_loop);
        self.line(&format!("{} {}, [x9]", ld, rw));
        let is64 = sz == 8;
        let a = if is64 { "x11" } else { "w11" };
        let b = if is64 { "x10" } else { "w10" };
        let t = if is64 { "x12" } else { "w12" };
        match op {
            AtomicRmwOp::Xchg => {
                if is64 {
                    self.line("mov x12, x10");
                } else {
                    self.line("mov w12, w10");
                }
            }
            AtomicRmwOp::Add => self.line(&format!("add {}, {}, {}", t, a, b)),
            AtomicRmwOp::Sub => self.line(&format!("sub {}, {}, {}", t, a, b)),
            AtomicRmwOp::And => self.line(&format!("and {}, {}, {}", t, a, b)),
            AtomicRmwOp::Or => self.line(&format!("orr {}, {}, {}", t, a, b)),
            AtomicRmwOp::Xor => self.line(&format!("eor {}, {}, {}", t, a, b)),
            AtomicRmwOp::Nand => {
                self.line(&format!("and {}, {}, {}", t, a, b));
                self.line(&format!("mvn {}, {}", t, t));
            }
        }
        self.line(&format!("{} w13, {}, [x9]", st, ww));
        self.line(&format!("cbnz w13, {}", l_loop));
        let _ = l_done;
        // old value was in rw register; canonicalize to result type
        let outreg = if is64 { "x11" } else { "x11" };
        if let Some((bits, signed)) = int_kind(&ins.ty, self.ctx.structs) {
            self.emit_canon(outreg, bits.min(64), signed);
        }
        self.store_raw_x(id, outreg)?;
        Ok(())
    }

    fn emit_atomic_cmpxchg(
        &mut self,
        ins: &Instr,
        ptr: ValueId,
        expected_ptr: ValueId,
        new_val: ValueId,
        order: AtomicOrder,
    ) -> Result<(), String> {
        let id = ins.id;
        let sz = self.atomic_size(ins, ptr, Some(new_val));
        let acq = matches!(order, AtomicOrder::Acquire | AtomicOrder::AcqRel | AtomicOrder::SeqCst);
        let rel = matches!(order, AtomicOrder::Release | AtomicOrder::AcqRel | AtomicOrder::SeqCst);
        self.load_raw_x(ptr, "x9")?;
        self.load_raw_x(expected_ptr, "x10")?;
        self.load_raw_x(new_val, "x11")?;
        // expected value into x12 (zero-extended raw width)
        let exp_load = match sz {
            1 => "ldrb w12, [x10]",
            2 => "ldrh w12, [x10]",
            4 => "ldr w12, [x10]",
            _ => "ldr x12, [x10]",
        };
        self.line(exp_load);
        let l_loop = self.new_label("cmpx");
        let l_fail = self.new_label("cmpxf");
        let l_done = self.new_label("cmpxd");
        self.label(&l_loop);
        let (ld, st) = match (sz, acq, rel) {
            (1, false, false) => ("ldxrb w13, [x9]", "stxrb w14, w11, [x9]"),
            (2, false, false) => ("ldxrh w13, [x9]", "stxrh w14, w11, [x9]"),
            (4, false, false) => ("ldxr w13, [x9]", "stxr w14, w11, [x9]"),
            (8, false, false) => ("ldxr x13, [x9]", "stxr w14, x11, [x9]"),
            (1, true, false) => ("ldaxrb w13, [x9]", "stxrb w14, w11, [x9]"),
            (2, true, false) => ("ldaxrh w13, [x9]", "stxrh w14, w11, [x9]"),
            (4, true, false) => ("ldaxr w13, [x9]", "stxr w14, w11, [x9]"),
            (8, true, false) => ("ldaxr x13, [x9]", "stxr w14, x11, [x9]"),
            (1, false, true) => ("ldxrb w13, [x9]", "stlxrb w14, w11, [x9]"),
            (2, false, true) => ("ldxrh w13, [x9]", "stlxrh w14, w11, [x9]"),
            (4, false, true) => ("ldxr w13, [x9]", "stlxr w14, w11, [x9]"),
            (8, false, true) => ("ldxr x13, [x9]", "stlxr w14, x11, [x9]"),
            (1, true, true) => ("ldaxrb w13, [x9]", "stlxrb w14, w11, [x9]"),
            (2, true, true) => ("ldaxrh w13, [x9]", "stlxrh w14, w11, [x9]"),
            (4, true, true) => ("ldaxr w13, [x9]", "stlxr w14, w11, [x9]"),
            (8, true, true) => ("ldaxr x13, [x9]", "stlxr w14, x11, [x9]"),
            _ => return Err(self.err("bad cmpxchg size")),
        };
        self.line(ld);
        let (cmp_lhs, cmp_rhs) = if sz == 8 { ("x13", "x12") } else { ("w13", "w12") };
        self.line(&format!("cmp {}, {}", cmp_lhs, cmp_rhs));
        self.line(&format!("b.ne {}", l_fail));
        self.line(st);
        self.line(&format!("cbnz w14, {}", l_loop));
        self.emit_mov_imm("x15", 1);
        self.line(&format!("b {}", l_done));
        self.label(&l_fail);
        self.line("clrex");
        let store_old = match sz {
            1 => "strb w13, [x10]",
            2 => "strh w13, [x10]",
            4 => "str w13, [x10]",
            _ => "str x13, [x10]",
        };
        self.line(store_old);
        self.emit_mov_imm("x15", 0);
        self.label(&l_done);
        if let Some((bits, signed)) = int_kind(&ins.ty, self.ctx.structs) {
            if bits <= 64 {
                self.emit_canon("x15", bits, signed);
            }
        }
        self.store_raw_x(id, "x15")?;
        Ok(())
    }
}

fn push_instr_operands(k: &InstrKind, out: &mut Vec<ValueId>) {
    match k {
        InstrKind::ConstInt(_)
        | InstrKind::ConstFloat(_)
        | InstrKind::ConstLongDouble(_)
        | InstrKind::ConstGlobal(..)
        | InstrKind::ConstReg(_)
        | InstrKind::ConstBlockAddr(..)
        | InstrKind::Undef
        | InstrKind::Phi { .. }
        | InstrKind::Fence { .. } => {}
        InstrKind::BinOp(_, a, b) => {
            out.push(*a);
            out.push(*b);
        }
        InstrKind::UnOp(_, a) | InstrKind::Cast(_, a) => out.push(*a),
        InstrKind::Load { ptr } => out.push(*ptr),
        InstrKind::Store { ptr, val } => {
            out.push(*ptr);
            out.push(*val);
        }
        InstrKind::PtrAdd(a, b) => {
            out.push(*a);
            out.push(*b);
        }
        InstrKind::Call { callee, args, sizes, chain, .. } => {
            out.push(*callee);
            out.extend(args.iter().copied());
            for s in sizes {
                if let Some(v) = s {
                    out.push(*v);
                }
            }
            if let Some(c) = chain {
                out.push(*c);
            }
        }
        InstrKind::Alloca { count } => {
            if let Some(c) = count {
                out.push(*c);
            }
        }
        InstrKind::Select { cond, a, b } => {
            out.push(*cond);
            out.push(*a);
            out.push(*b);
        }
        InstrKind::VaStart { ap, .. } | InstrKind::VaEnd { ap } => out.push(*ap),
        InstrKind::VaCopy { dst, src } => {
            out.push(*dst);
            out.push(*src);
        }
        InstrKind::VaArg { ap, size } => {
            out.push(*ap);
            if let Some(s) = size {
                out.push(*s);
            }
        }
        InstrKind::AggCopyFromValue { dst, src, size } => {
            out.push(*dst);
            out.push(*src);
            if let Some(s) = size {
                out.push(*s);
            }
        }
        InstrKind::SaveRsp { slot } | InstrKind::RestoreRsp { slot } => out.push(*slot),
        InstrKind::AtomicLoad { ptr, .. } => out.push(*ptr),
        InstrKind::AtomicStore { ptr, val, .. } | InstrKind::AtomicRmw { ptr, val, .. } => {
            out.push(*ptr);
            out.push(*val);
        }
        InstrKind::AtomicCmpXchg { ptr, expected_ptr, new_val, .. } => {
            out.push(*ptr);
            out.push(*expected_ptr);
            out.push(*new_val);
        }
        InstrKind::InlineAsm { inputs, .. } => {
            for (_, _, v) in inputs {
                out.push(*v);
            }
        }
    }
}

fn push_term_operands(t: &Terminator, out: &mut Vec<ValueId>) {
    match t {
        Terminator::Br(_) | Terminator::Unreachable => {}
        Terminator::CondBr { cond, .. } => out.push(*cond),
        Terminator::Switch { val, .. } => out.push(*val),
        Terminator::Ret(v) => {
            if let Some(v) = v {
                out.push(*v);
            }
        }
    }
}

#[inline]
fn bs_set(s: &mut [u64], i: usize) {
    s[i >> 6] |= 1u64 << (i & 63);
}

#[inline]
fn bs_clear(s: &mut [u64], i: usize) {
    s[i >> 6] &= !(1u64 << (i & 63));
}

fn add_interference(adj: &mut [Vec<u64>], a: usize, live: &[u64], n: usize) {
    for (aw, lw) in adj[a].iter_mut().zip(live.iter()) {
        *aw |= *lw;
    }
    adj[a][a >> 6] &= !(1u64 << (a & 63));
    for (w, lw) in live.iter().enumerate() {
        let mut bits = *lw;
        while bits != 0 {
            let bit = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let b = (w << 6) + bit;
            if b < n && b != a {
                adj[b][a >> 6] |= 1u64 << (a & 63);
            }
        }
    }
}

/// Assign home-slot colors so values whose live ranges overlap get distinct
/// 8-byte stack slots. Returns one color index per `colorable` value.
fn color_value_homes(
    blocks: &[Block],
    colorable: &[u32],
    def_block_of: &HashMap<u32, usize>,
    extra_uses: &HashMap<u32, Vec<ValueId>>,
    entry_defs: &HashSet<u32>,
    entry_idx: usize,
    returns_twice_calls: &HashSet<u32>,
) -> Vec<usize> {
    let n = colorable.len();
    if n == 0 {
        return Vec::new();
    }
    let w = (n + 63) / 64;
    let vid_to_idx: HashMap<u32, usize> =
        colorable.iter().enumerate().map(|(i, &v)| (v, i)).collect();
    let bcnt = blocks.len();
    let bidx: HashMap<BlockId, usize> =
        blocks.iter().enumerate().map(|(i, b)| (b.id, i)).collect();

    let mut edge_uses: HashMap<BlockId, Vec<ValueId>> = HashMap::new();
    for s in blocks {
        for ins in &s.instrs {
            if let InstrKind::Phi { incoming } = &ins.kind {
                for (v, pred) in incoming {
                    edge_uses.entry(*pred).or_default().push(*v);
                }
            }
        }
    }

    let mut use_mask = vec![vec![0u64; w]; bcnt];
    let mut def_mask = vec![vec![0u64; w]; bcnt];
    let mut term_uses = vec![vec![0u64; w]; bcnt];
    for (bi, b) in blocks.iter().enumerate() {
        let mut defs = vec![0u64; w];
        let mut uses = vec![0u64; w];
        let mut terms = vec![0u64; w];
        if bi == entry_idx {
            for id in entry_defs {
                if let Some(&di) = vid_to_idx.get(id) {
                    bs_set(&mut defs, di);
                }
            }
        }
        for ins in &b.instrs {
            if matches!(ins.kind, InstrKind::Phi { .. }) {
                if let Some(&di) = vid_to_idx.get(&ins.id.0) {
                    bs_set(&mut defs, di);
                }
                continue;
            }
            if matches!(ins.kind, InstrKind::Alloca { count: None }) {
                continue;
            }
            let mut ops: Vec<ValueId> = Vec::new();
            push_instr_operands(&ins.kind, &mut ops);
            if let Some(ex) = extra_uses.get(&ins.id.0) {
                ops.extend(ex.iter().copied());
            }
            for u in ops {
                if let Some(&ui) = vid_to_idx.get(&u.0) {
                    if def_block_of.get(&u.0) != Some(&bi) {
                        bs_set(&mut uses, ui);
                    }
                }
            }
            if let Some(&di) = vid_to_idx.get(&ins.id.0) {
                bs_set(&mut defs, di);
            }
        }
        let mut ops: Vec<ValueId> = Vec::new();
        push_term_operands(&b.term, &mut ops);
        if let Some(ex) = edge_uses.get(&b.id) {
            ops.extend(ex.iter().copied());
        }
        for u in ops {
            if let Some(&ui) = vid_to_idx.get(&u.0) {
                bs_set(&mut terms, ui);
                if def_block_of.get(&u.0) != Some(&bi) {
                    bs_set(&mut uses, ui);
                }
            }
        }
        use_mask[bi] = uses;
        def_mask[bi] = defs;
        term_uses[bi] = terms;
    }

    // CFG successors, including asm-goto target edges.
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); bcnt];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); bcnt];
    for (bi, b) in blocks.iter().enumerate() {
        let mut targets: Vec<BlockId> = Vec::new();
        match &b.term {
            Terminator::Br(t) => targets.push(*t),
            Terminator::CondBr { t, f, .. } => {
                targets.push(*t);
                targets.push(*f);
            }
            Terminator::Switch { default, cases, .. } => {
                for (_, t) in cases {
                    targets.push(*t);
                }
                targets.push(*default);
            }
            Terminator::Ret(_) | Terminator::Unreachable => {}
        }
        for ins in &b.instrs {
            if let InstrKind::InlineAsm { targets: tgts, .. } = &ins.kind {
                for (_, t) in tgts {
                    targets.push(*t);
                }
            }
        }
        for t in targets {
            if let Some(&si) = bidx.get(&t) {
                if !succs[bi].contains(&si) {
                    succs[bi].push(si);
                    preds[si].push(bi);
                }
            }
        }
    }

    // Backward liveness over the CFG.
    let mut live_in = vec![vec![0u64; w]; bcnt];
    let mut live_out = vec![vec![0u64; w]; bcnt];
    let mut in_q = vec![false; bcnt];
    let mut q: VecDeque<usize> = VecDeque::new();
    for bi in 0..bcnt {
        q.push_back(bi);
        in_q[bi] = true;
    }
    while let Some(bi) = q.pop_front() {
        in_q[bi] = false;
        let mut out = term_uses[bi].clone();
        for &si in &succs[bi] {
            for k in 0..w {
                out[k] |= live_in[si][k];
            }
        }
        let mut inn = vec![0u64; w];
        for k in 0..w {
            inn[k] = use_mask[bi][k] | (out[k] & !def_mask[bi][k]);
        }
        live_out[bi] = out;
        if inn != live_in[bi] {
            live_in[bi] = inn;
            for &pi in &preds[bi] {
                if !in_q[pi] {
                    in_q[pi] = true;
                    q.push_back(pi);
                }
            }
        }
    }

    let mut adj = vec![vec![0u64; w]; n];

    for (bi, b) in blocks.iter().enumerate() {
        let mut live = live_out[bi].clone();
        for ins in b.instrs.iter().rev() {
            if matches!(ins.kind, InstrKind::Phi { .. })
                || matches!(ins.kind, InstrKind::Alloca { count: None })
            {
                continue;
            }
            if returns_twice_calls.contains(&ins.id.0) {
                // A later longjmp can resume after this call even after the
                // first-return path has run. Keep each live home distinct
                // from every value that path may write before returning again.
                for i in 0..n {
                    if live[i >> 6] & (1u64 << (i & 63)) == 0 {
                        continue;
                    }
                    for j in 0..n {
                        if i != j {
                            adj[i][j >> 6] |= 1u64 << (j & 63);
                            adj[j][i >> 6] |= 1u64 << (i & 63);
                        }
                    }
                }
            }
            let mut ops: Vec<ValueId> = Vec::new();
            push_instr_operands(&ins.kind, &mut ops);
            if let Some(ex) = extra_uses.get(&ins.id.0) {
                ops.extend(ex.iter().copied());
            }
            // Add operand uses before recording interference so a result never
            // aliases an operand of the same instruction (conservative).
            for u in &ops {
                if let Some(&ui) = vid_to_idx.get(&u.0) {
                    bs_set(&mut live, ui);
                }
            }
            if let Some(&di) = vid_to_idx.get(&ins.id.0) {
                bs_clear(&mut live, di);
                add_interference(&mut adj, di, &live, n);
            }
        }
        // Phi results are defined at block entry; they conflict with values
        // live at entry and with each other.
        let mut phi_idxs: Vec<usize> = Vec::new();
        for ins in &b.instrs {
            if matches!(ins.kind, InstrKind::Phi { .. }) {
                if let Some(&pi) = vid_to_idx.get(&ins.id.0) {
                    phi_idxs.push(pi);
                }
            }
        }
        for &pi in &phi_idxs {
            add_interference(&mut adj, pi, &live, n);
            bs_clear(&mut live, pi);
        }
        for i in 0..phi_idxs.len() {
            for j in (i + 1)..phi_idxs.len() {
                let (a, bb) = (phi_idxs[i], phi_idxs[j]);
                adj[a][bb >> 6] |= 1u64 << (bb & 63);
                adj[bb][a >> 6] |= 1u64 << (a & 63);
            }
        }
        if bi == entry_idx {
            let mut entry_idxs: Vec<usize> = Vec::new();
            for id in entry_defs {
                if let Some(&pi) = vid_to_idx.get(id) {
                    entry_idxs.push(pi);
                }
            }
            for &pi in &entry_idxs {
                add_interference(&mut adj, pi, &live, n);
                bs_clear(&mut live, pi);
            }
            for &pi in &entry_idxs {
                add_interference(&mut adj, pi, &live_in[bi], n);
            }
            for i in 0..entry_idxs.len() {
                for j in (i + 1)..entry_idxs.len() {
                    let (a, bb) = (entry_idxs[i], entry_idxs[j]);
                    adj[a][bb >> 6] |= 1u64 << (bb & 63);
                    adj[bb][a >> 6] |= 1u64 << (a & 63);
                }
            }
        }
    }

    // Values co-live at a block entry interfere pairwise.
    for bi in 0..bcnt {
        if live_in[bi].iter().all(|&x| x == 0) {
            continue;
        }
        for k in 0..w {
            let mut bits = live_in[bi][k];
            while bits != 0 {
                let bit = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let a = (k << 6) + bit;
                if a >= n {
                    continue;
                }
                for (aw, lw) in adj[a].iter_mut().zip(live_in[bi].iter()) {
                    *aw |= *lw;
                }
            }
        }
    }
    for a in 0..n {
        adj[a][a >> 6] &= !(1u64 << (a & 63));
    }

    // Deterministic greedy coloring (descending degree, ties by index).
    let mut deg = vec![0usize; n];
    for v in 0..n {
        deg[v] = adj[v].iter().map(|x| x.count_ones() as usize).sum();
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| deg[b].cmp(&deg[a]).then(a.cmp(&b)));
    let mut color = vec![usize::MAX; n];
    let mut used: Vec<u32> = vec![0; 16];
    for (stamp0, &v) in order.iter().enumerate() {
        let mark = (stamp0 as u32).wrapping_add(1);
        for k in 0..w {
            let mut bits = adj[v][k];
            while bits != 0 {
                let bit = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let u = (k << 6) + bit;
                if u >= n {
                    continue;
                }
                let c = color[u];
                if c != usize::MAX {
                    if c >= used.len() {
                        used.resize(c + 1, 0);
                    }
                    used[c] = mark;
                }
            }
        }
        let mut c = 0usize;
        loop {
            if c >= used.len() {
                used.push(0);
            }
            if used[c] != mark {
                break;
            }
            c += 1;
        }
        color[v] = c;
    }
    color
}

fn count_value_uses(func: &IrFunction) -> HashMap<u32, u32> {
    let mut uses: HashMap<u32, u32> = HashMap::new();
    let mut add = |v: ValueId, uses: &mut HashMap<u32, u32>| {
        *uses.entry(v.0).or_insert(0) += 1;
    };
    for b in &func.blocks {
        for ins in &b.instrs {
            match &ins.kind {
                InstrKind::BinOp(_, a, b) | InstrKind::PtrAdd(a, b) => {
                    add(*a, &mut uses);
                    add(*b, &mut uses);
                }
                InstrKind::UnOp(_, a) | InstrKind::Cast(_, a) | InstrKind::Load { ptr: a } => {
                    add(*a, &mut uses)
                }
                InstrKind::Store { ptr, val } => {
                    add(*ptr, &mut uses);
                    add(*val, &mut uses);
                }
                InstrKind::Call { callee, args, sizes, chain, .. } => {
                    add(*callee, &mut uses);
                    for a in args {
                        add(*a, &mut uses);
                    }
                    for s in sizes.iter().flatten() {
                        add(*s, &mut uses);
                    }
                    if let Some(c) = chain {
                        add(*c, &mut uses);
                    }
                }
                InstrKind::Phi { incoming } => {
                    for (v, _) in incoming {
                        add(*v, &mut uses);
                    }
                }
                InstrKind::Alloca { count: Some(c) } => add(*c, &mut uses),
                InstrKind::Select { cond, a, b } => {
                    add(*cond, &mut uses);
                    add(*a, &mut uses);
                    add(*b, &mut uses);
                }
                InstrKind::VaStart { ap, .. } => add(*ap, &mut uses),
                InstrKind::VaCopy { dst, src } => {
                    add(*dst, &mut uses);
                    add(*src, &mut uses);
                }
                InstrKind::VaEnd { ap } | InstrKind::SaveRsp { slot: ap } | InstrKind::RestoreRsp { slot: ap } => {
                    add(*ap, &mut uses)
                }
                InstrKind::VaArg { ap, size } => {
                    add(*ap, &mut uses);
                    if let Some(s) = size {
                        add(*s, &mut uses);
                    }
                }
                InstrKind::AggCopyFromValue { dst, src, size } => {
                    add(*dst, &mut uses);
                    add(*src, &mut uses);
                    if let Some(s) = size {
                        add(*s, &mut uses);
                    }
                }
                InstrKind::AtomicLoad { ptr, .. } => add(*ptr, &mut uses),
                InstrKind::AtomicStore { ptr, val, .. } => {
                    add(*ptr, &mut uses);
                    add(*val, &mut uses);
                }
                InstrKind::AtomicRmw { ptr, val, .. } => {
                    add(*ptr, &mut uses);
                    add(*val, &mut uses);
                }
                InstrKind::AtomicCmpXchg { ptr, expected_ptr, new_val, .. } => {
                    add(*ptr, &mut uses);
                    add(*expected_ptr, &mut uses);
                    add(*new_val, &mut uses);
                }
                InstrKind::InlineAsm { inputs, .. } => {
                    for (_, _, v) in inputs {
                        add(*v, &mut uses);
                    }
                }
                _ => {}
            }
        }
        match &b.term {
            Terminator::CondBr { cond, .. } => add(*cond, &mut uses),
            Terminator::Switch { val, .. } => add(*val, &mut uses),
            Terminator::Ret(Some(v)) => add(*v, &mut uses),
            _ => {}
        }
    }
    uses
}

fn eval_const_binop(op: BinOp, a: i128, b: i128, bits: u32, signed: bool) -> Option<i128> {
    let bits = bits.max(1).min(64);
    let mask: u64 = if bits >= 64 { u64::MAX } else { (1u64 << bits) - 1 };
    let ua = (a as u64) & mask;
    let ub = (b as u64) & mask;
    let sext = |u: u64| -> i128 {
        if signed && bits < 64 && ((u >> (bits - 1)) & 1) != 0 {
            (u as i128) - (1i128 << bits)
        } else {
            u as i128
        }
    };
    let sa = sext(ua);
    let sb = sext(ub);
    let raw: u64 = match op {
        BinOp::Add => ua.wrapping_add(ub) & mask,
        BinOp::Sub => ua.wrapping_sub(ub) & mask,
        BinOp::Mul => ua.wrapping_mul(ub) & mask,
        BinOp::Div => {
            if ub == 0 {
                return None;
            }
            if signed {
                (sa / sb) as u64 & mask
            } else {
                ((ua as u128) / (ub as u128)) as u64 & mask
            }
        }
        BinOp::Mod => {
            if ub == 0 {
                return None;
            }
            if signed {
                (sa % sb) as u64 & mask
            } else {
                ((ua as u128) % (ub as u128)) as u64 & mask
            }
        }
        BinOp::Shl => {
            if bits >= 64 {
                ua.wrapping_shl((ub & 63) as u32) & mask
            } else {
                ua.wrapping_shl(ub as u32) & mask
            }
        }
        BinOp::Shr => {
            if signed {
                (sa >> (ub as u32 & 127)) as u64 & mask
            } else {
                let sh = if bits >= 64 { ub & 63 } else { ub & (bits as u64 - 1) };
                (ua as u128 >> sh) as u64 & mask
            }
        }
        BinOp::BitAnd => ua & ub,
        BinOp::BitOr => ua | ub,
        BinOp::BitXor => ua ^ ub,
        BinOp::Lt => (sa < sb) as u64,
        BinOp::Gt => (sa > sb) as u64,
        BinOp::Le => (sa <= sb) as u64,
        BinOp::Ge => (sa >= sb) as u64,
        BinOp::Eq => (ua == ub) as u64,
        BinOp::Ne => (ua != ub) as u64,
        BinOp::LogAnd => ((ua != 0) && (ub != 0)) as u64,
        BinOp::LogOr => ((ua != 0) || (ub != 0)) as u64,
    };
    let canon = if signed && bits < 64 && ((raw >> (bits - 1)) & 1) != 0 {
        raw | !mask
    } else {
        raw
    };
    Some(canon as i64 as i128)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum K {
    Gp,
    Simd,
    Mem,
    Imm,
}

#[derive(Clone, Debug)]
enum AsmConstVal {
    Int(i128),
    Sym(String, i64),
}

#[derive(Clone, Debug, Default)]
struct AsmOpText {
    plain: String,
    w: String,
    x: String,
    c: String,
    a: String,
}

fn parse_asm_clobber(c: &str) -> Option<(bool, usize)> {
    let s = c.trim().to_ascii_lowercase();
    match s.as_str() {
        "lr" => return Some((false, 30)),
        "fp" => return Some((false, 29)),
        "sp" => return Some((false, 31)),
        "ip0" => return Some((false, 16)),
        "ip1" => return Some((false, 17)),
        "cc" | "memory" | "fpsr" | "fpcr" | "nzcv" => return None,
        _ => {}
    }
    let mut it = s.chars();
    let p = it.next()?;
    let rest: String = it.collect();
    if rest.is_empty() || !rest.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let n: usize = rest.parse().ok()?;
    match p {
        'x' | 'w' if n <= 30 => Some((false, n)),
        'v' | 'q' | 'd' | 's' if n <= 31 => Some((true, n)),
        _ => None,
    }
}

fn classify_asm_constraint(c: &str) -> (K, Option<usize>) {
    let mut tie: Option<usize> = None;
    for alt in c.split(',') {
        let core: String = alt
            .chars()
            .filter(|ch| !matches!(ch, '=' | '+' | '&' | '%' | '*' | '?'))
            .collect();
        if core.is_empty() {
            continue;
        }
        if core.chars().all(|ch| ch.is_ascii_digit()) {
            if let Ok(n) = core.parse::<usize>() {
                if tie.is_none() {
                    tie = Some(n);
                }
            }
            continue;
        }
        if core.contains('r') || core.contains('k') {
            return (K::Gp, tie);
        }
        if core.contains('w') {
            return (K::Simd, tie);
        }
        if core.chars().any(|ch| matches!(ch, 'm' | 'o' | 'V' | 'Q' | 'p')) {
            return (K::Mem, tie);
        }
        if core
            .chars()
            .any(|ch| matches!(ch, 'i' | 'n' | 'I' | 'J' | 'K' | 'L' | 'M' | 'N' | 'S'))
        {
            return (K::Imm, tie);
        }
        if core.contains('Z') || core.contains('g') {
            return (K::Gp, tie);
        }
    }
    if let Some(d) = tie {
        return (K::Gp, Some(d));
    }
    (K::Gp, None)
}

fn asm_imm_constraint_ok(c: &str, cv: &AsmConstVal) -> bool {
    let core: String = c
        .chars()
        .filter(|ch| !matches!(ch, '=' | '+' | '&' | '%' | '*' | '?'))
        .collect();
    let mut any_checked = false;
    for ch in core.chars() {
        match ch {
            'i' => {
                any_checked = true;
                if matches!(cv, AsmConstVal::Int(_) | AsmConstVal::Sym(_, _)) {
                    return true;
                }
            }
            'n' => {
                any_checked = true;
                if matches!(cv, AsmConstVal::Int(_)) {
                    return true;
                }
            }
            'I' => {
                any_checked = true;
                if let AsmConstVal::Int(v) = cv {
                    if *v >= 0 && *v <= 4095 {
                        return true;
                    }
                }
            }
            'J' => {
                any_checked = true;
                if let AsmConstVal::Int(v) = cv {
                    if *v >= -4096 && *v <= 4095 {
                        return true;
                    }
                }
            }
            'K' => {
                any_checked = true;
                if let AsmConstVal::Int(v) = cv {
                    if super::encode::logical_imm_bits((*v as u32) as u64, false).is_some() {
                        return true;
                    }
                }
            }
            'L' => {
                any_checked = true;
                if let AsmConstVal::Int(v) = cv {
                    if super::encode::logical_imm_bits(*v as u64, true).is_some() {
                        return true;
                    }
                }
            }
            'M' | 'N' => {
                any_checked = true;
                if let AsmConstVal::Int(v) = cv {
                    if *v >= 0 && *v <= 65535 {
                        return true;
                    }
                }
            }
            'S' => {
                any_checked = true;
                if matches!(cv, AsmConstVal::Sym(_, _)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    let _ = any_checked;
    false
}

fn gp_default_x(ty: &Type, structs: &StructTable) -> bool {
    if ty.is_pointer() {
        return true;
    }
    if let Some((bits, _)) = int_kind(ty, structs) {
        return bits >= 64;
    }
    true
}

fn asm_scalar_width(ty: &Type, model: &DataModel, structs: &StructTable) -> usize {
    if let Some(bits) = float_bits_of(ty) {
        return (bits / 8) as usize;
    }
    if let Some((bits, _)) = int_kind(ty, structs) {
        return ((bits / 8) as usize).clamp(1, 8);
    }
    if is_agg(ty) {
        let s = type_size(ty, model, structs);
        return s.clamp(1, 8);
    }
    8
}

fn asm_simd_size(ty: &Type, model: &DataModel, structs: &StructTable) -> usize {
    if is_agg(ty) {
        let s = type_size(ty, model, structs);
        if s <= 4 {
            4
        } else if s <= 8 {
            8
        } else {
            16
        }
    } else if let Some(bits) = float_bits_of(ty) {
        if bits == 32 {
            4
        } else {
            8
        }
    } else {
        16
    }
}

fn substitute_asm_template(
    template: &str,
    texts: &[AsmOpText],
    names: &[Option<String>],
    labels: &[(String, String)],
    total_operands: usize,
    label_counter: &mut usize,
) -> Result<String, String> {
    let chars: Vec<char> = template.chars().collect();
    let mut out = String::new();
    let mut i = 0usize;
    while i < chars.len() {
        let ch = chars[i];
        if ch != '%' || i + 1 >= chars.len() {
            out.push(ch);
            i += 1;
            continue;
        }
        let next = chars[i + 1];
        if next == '%' {
            out.push('%');
            i += 2;
            continue;
        }
        if next == '=' {
            *label_counter += 1;
            out.push_str(&format!(".Lasm_{}", *label_counter));
            i += 2;
            continue;
        }
        let mut j = i + 1;
        let mut modifier: Option<char> = None;
        if chars[j].is_ascii_alphabetic() {
            modifier = Some(chars[j]);
            j += 1;
        }
        let mut idx: Option<usize> = None;
        let mut name: Option<String> = None;
        if j < chars.len() && chars[j] == '[' {
            let mut k = j + 1;
            let mut nm = String::new();
            while k < chars.len() && chars[k] != ']' {
                nm.push(chars[k]);
                k += 1;
            }
            if k < chars.len() {
                name = Some(nm.trim().to_string());
                j = k + 1;
            }
        } else if j < chars.len() && chars[j].is_ascii_digit() {
            let mut n = 0usize;
            while j < chars.len() && chars[j].is_ascii_digit() {
                n = n * 10 + (chars[j] as usize - '0' as usize);
                j += 1;
            }
            idx = Some(n);
        } else {
            out.push('%');
            i += 1;
            continue;
        }
        if modifier == Some('l') {
            let target: Option<&str> = if let Some(n) = idx {
                n.checked_sub(total_operands)
                    .and_then(|li| labels.get(li))
                    .map(|(_, t)| t.as_str())
            } else if let Some(nm) = &name {
                labels.iter().find(|(n, _)| n == nm).map(|(_, t)| t.as_str())
            } else {
                None
            };
            if let Some(t) = target {
                out.push_str(t);
            }
            i = j;
            continue;
        }
        let oi: Option<usize> = if let Some(n) = idx {
            Some(n)
        } else if let Some(nm) = &name {
            names.iter().position(|n| n.as_deref() == Some(nm.as_str()))
        } else {
            None
        };
        let Some(oi) = oi else {
            i = j;
            continue;
        };
        if let Some(t) = texts.get(oi) {
            match modifier {
                Some('w') => out.push_str(&t.w),
                Some('x') => out.push_str(&t.x),
                Some('c') => out.push_str(&t.c),
                Some('a') => out.push_str(&t.a),
                _ => out.push_str(&t.plain),
            }
        }
        i = j;
    }
    Ok(out)
}

fn map_const_reg(name: &str) -> Result<Option<String>, String> {
    let n = name.trim().trim_start_matches('%').to_ascii_lowercase();
    let mapped = match n.as_str() {
        "" => return Ok(None),
        "rsp" | "sp" => "sp".to_string(),
        "wsp" => "wsp".to_string(),
        "rbp" | "fp" => "x29".to_string(),
        "lr" => "x30".to_string(),
        "ip0" => "x16".to_string(),
        "ip1" => "x17".to_string(),
        other => {
            if let Some(r) = super::encode::parse_reg(other) {
                match r {
                    super::encode::Reg::X(v) => format!("x{}", v),
                    super::encode::Reg::W(v) => format!("w{}", v),
                    super::encode::Reg::Sp => "sp".to_string(),
                    super::encode::Reg::Wsp => "wsp".to_string(),
                    _ => return Err(format!("unsupported register-asm variable '{}'", name)),
                }
            } else {
                return Err(format!("unsupported register-asm variable '{}'", name));
            }
        }
    };
    Ok(Some(mapped))
}

// ---------------------------------------------------------------------------
// Functions
// ---------------------------------------------------------------------------

fn emit_function(out: &mut String, ctx: &ModCtx, idx: usize, func: &IrFunction) -> Result<(), String> {
    let g = FnGen::new(ctx, idx, func)?;
    let text = g.emit()?;
    out.push_str(&text);
    Ok(())
}

// ---------------------------------------------------------------------------
// Globals / constant initializers
// ---------------------------------------------------------------------------

fn emit_global(out: &mut String, ctx: &ModCtx, g: &IrGlobal) -> Result<(), String> {
    let align = g
        .align_override
        .unwrap_or_else(|| type_align(&g.ty, ctx.model, ctx.structs))
        .max(1);
    let size = type_size(&g.ty, ctx.model, ctx.structs);
    let name = &g.name;
    if let Some(alias) = &g.alias {
        if g.weak {
            out.push_str(&format!(".weak {}\n", name));
        } else if !g.is_static {
            out.push_str(&format!(".globl {}\n", name));
        }
        out.push_str(&format!(".type {}, %object\n", name));
        out.push_str(&format!(".set {}, {}\n", name, alias));
        return Ok(());
    }
    if g.common && g.init.is_none() {
        if g.weak {
            out.push_str(&format!(".weak {}\n", name));
        }
        out.push_str(&format!(".comm {}, {}, {}\n", name, size.max(1), align));
        return Ok(());
    }
    let is_const = g.ty.quals.is_const;
    let base_sect: &str = if g.is_thread_local {
        if g.init.is_none() { ".tbss" } else { ".tdata" }
    } else if g.init.is_none() {
        ".bss"
    } else if is_const {
        ".rodata"
    } else {
        ".data"
    };
    let sect: String = if let Some(s) = &g.section {
        s.clone()
    } else if ctx.opts.data_sections {
        format!("{}.{}", base_sect, name)
    } else {
        base_sect.to_string()
    };
    let is_bss = sect == ".bss" || sect == ".tbss" || sect.starts_with(".bss.") || sect.starts_with(".tbss.");
    // Section switch
    if sect == ".text" {
        out.push_str(".text\n");
    } else if sect == ".data" || sect == ".rodata" || sect == ".bss" {
        out.push_str(&format!("{}\n", sect));
    } else {
        let mut flags = String::from("a");
        if !is_const || g.section.is_some() {
            flags.push('w');
        }
        if g.is_thread_local {
            flags.push('T');
        }
        if sect.contains("text") {
            flags = "ax".to_string();
        } else if sect.contains("rodata") {
            flags = "a".to_string();
        } else if sect.starts_with(".bss") || sect.starts_with(".tbss") || sect.contains("bss") {
            flags = String::from("aw");
            if g.is_thread_local {
                flags.push('T');
            }
        }
        let ty = if is_bss { "%nobits" } else { "%progbits" };
        // `.tbss`/`.tdata` prefixes handled as known names
        if sect.starts_with(".tbss") || sect.starts_with(".tdata") {
            let mut f = flags.clone();
            if !f.contains('T') {
                f.push('T');
            }
            out.push_str(&format!(".section {}, \"{}\", {}\n", sect, f, ty));
        } else {
            out.push_str(&format!(".section {}, \"{}\", {}\n", sect, flags, ty));
        }
    }
    if g.is_thread_local {
        out.push_str(&format!(".type {}, %tls_object\n", name));
    } else {
        out.push_str(&format!(".type {}, %object\n", name));
    }
    if g.weak {
        out.push_str(&format!(".weak {}\n", name));
    } else if !g.is_static {
        out.push_str(&format!(".globl {}\n", name));
    }
    if align > 1 {
        out.push_str(&format!(".balign {}\n", align));
    }
    out.push_str(&format!("{}:\n", name));
    match &g.init {
        None => {
            if size > 0 {
                out.push_str(&format!("    .zero {}\n", size));
            }
        }
        Some(c) => {
            if is_bss {
                if size > 0 {
                    out.push_str(&format!("    .zero {}\n", size));
                }
            } else {
                emit_const_asm(out, ctx, c, &g.ty)?;
            }
        }
    }
    out.push_str(&format!(".size {}, .-{}\n", name, name));
    Ok(())
}

fn emit_bytes(out: &mut String, bytes: &[u8]) {
    if bytes.is_empty() {
        return;
    }
    let mut i = 0;
    while i < bytes.len() {
        let end = (i + 16).min(bytes.len());
        out.push_str("    .byte ");
        for (j, b) in bytes[i..end].iter().enumerate() {
            if j > 0 {
                out.push_str(", ");
            }
            out.push_str(&b.to_string());
        }
        out.push('\n');
        i = end;
    }
}

fn emit_zeros(out: &mut String, n: usize) {
    if n > 0 {
        out.push_str(&format!("    .zero {}\n", n));
    }
}

fn emit_data_reloc(out: &mut String, sym: &str, add: i64, size: usize) {
    let operand = if add == 0 {
        sym.to_string()
    } else if add > 0 {
        format!("{}+{}", sym, add)
    } else {
        format!("{}-{}", sym, -add)
    };
    match size {
        8 => out.push_str(&format!("    .quad {}\n", operand)),
        4 => out.push_str(&format!("    .word {}\n", operand)),
        2 => out.push_str(&format!("    .hword {}\n", operand)),
        _ => out.push_str(&format!("    .quad {}\n", operand)),
    }
}

fn float128_bytes(f: f64) -> Vec<u8> {
    // Convert f64 to IEEE binary128 (16 bytes). Good enough for storage and
    // simple long double constants.
    let bits = f.to_bits();
    let sign = (bits >> 63) as u128;
    let exp = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    let out_bits: u128 = if exp == 0 {
        if frac == 0 {
            sign << 127
        } else {
            // subnormal double -> normalized binary128
            let mut m = frac;
            let mut e = -1022i32;
            while m & (1u64 << 52) == 0 {
                m <<= 1;
                e -= 1;
            }
            let m = m & ((1u64 << 52) - 1);
            let e128 = (e + 16383) as u128;
            (sign << 127) | (e128 << 112) | ((m as u128) << 60)
        }
    } else if exp == 0x7ff {
        let e128 = 0x7fffu128;
        let m = (frac as u128) << 60;
        (sign << 127) | (e128 << 112) | m | if frac == 0 { 0 } else { 1u128 << 59 }
    } else {
        let e128 = (exp - 1023 + 16383) as u128;
        (sign << 127) | (e128 << 112) | ((frac as u128) << 60)
    };
    out_bits.to_le_bytes().to_vec()
}

fn emit_const_asm(out: &mut String, ctx: &ModCtx, c: &IrConst, ty: &Type) -> Result<usize, String> {
    let model = ctx.model;
    let structs = ctx.structs;
    let sz = type_size(ty, model, structs);
    match c {
        IrConst::Int(v) => {
            if let Some(fb) = float_bits_of(ty) {
                let bytes: Vec<u8> = if fb == 32 {
                    (*v as f32).to_bits().to_le_bytes().to_vec()
                } else {
                    (*v as f64).to_bits().to_le_bytes().to_vec()
                };
                emit_bytes(out, &bytes);
                return Ok(bytes.len());
            }
            if matches!(ty.kind, TypeKind::Float { bits: 80 } | TypeKind::Float { bits: 128 }) {
                let bytes = float128_bytes(*v as f64);
                let n = if sz == 0 { 16 } else { sz };
                emit_bytes(out, &bytes[..n.min(16)]);
                if n > 16 {
                    emit_zeros(out, n - 16);
                }
                return Ok(n);
            }
            let n = if sz == 0 { model.ptr_size } else { sz };
            let u = *v as u128;
            let bytes: Vec<u8> = (0..n).map(|i| ((u >> (i * 8)) & 0xff) as u8).collect();
            emit_bytes(out, &bytes);
            Ok(n)
        }
        IrConst::Float(f) => {
            match float_bits_of(ty) {
                Some(32) => {
                    emit_bytes(out, &(*f as f32).to_bits().to_le_bytes());
                    Ok(4)
                }
                Some(64) => {
                    emit_bytes(out, &f.to_bits().to_le_bytes());
                    Ok(8)
                }
                None => {
                    // long double (128-bit IEEE on aarch64)
                    let bytes = float128_bytes(*f);
                    let n = if sz == 0 { 16 } else { sz };
                    emit_bytes(out, &bytes[..n.min(16)]);
                    if n > 16 {
                        emit_zeros(out, n - 16);
                    }
                    if n < 16 {
                        // shouldn't happen
                    }
                    Ok(n)
                }
                Some(_) => {
                    emit_bytes(out, &f.to_bits().to_le_bytes());
                    Ok(8)
                }
            }
        }
        IrConst::Global(sym, add) => {
            let n = if sz == 0 { model.ptr_size } else { sz };
            emit_data_reloc(out, sym, *add, n);
            Ok(n)
        }
        IrConst::BlockAddr(fname, label) => {
            let n = if sz == 0 { model.ptr_size } else { sz };
            let sym = resolve_block_addr(ctx.ir, fname, label);
            emit_data_reloc(out, &sym, 0, n);
            Ok(n)
        }
        IrConst::Zero => {
            emit_zeros(out, sz);
            Ok(sz)
        }
        IrConst::Bytes(b) => {
            emit_bytes(out, b);
            if b.len() < sz {
                emit_zeros(out, sz - b.len());
            }
            Ok(sz.max(b.len()))
        }
        IrConst::Array(elems) => {
            let (elem_ty, expected) = match &ty.kind {
                TypeKind::Array { elem, len } => {
                    let exp = match len {
                        ArrayLen::Const(n) => Some(n * type_size(elem, model, structs)),
                        _ => None,
                    };
                    ((**elem).clone(), exp)
                }
                _ => (Type::int(8, false), None),
            };
            let mut total = 0usize;
            for e in elems {
                total += emit_const_asm(out, ctx, e, &elem_ty)?;
            }
            if let Some(exp) = expected {
                if total < exp {
                    emit_zeros(out, exp - total);
                    total = exp;
                }
            } else if total < sz {
                emit_zeros(out, sz - total);
                total = sz;
            }
            Ok(total)
        }
        IrConst::Struct(fields) => {
            let info = match &ty.kind {
                TypeKind::Struct(id) | TypeKind::Union(id) => {
                    structs.structs.get(*id as usize).cloned()
                }
                _ => None,
            };
            match info {
                Some(info) => {
                    if info.is_union {
                        fn cis_zero(c: &IrConst) -> bool {
                            match c {
                                IrConst::Zero => true,
                                IrConst::Int(v) => *v == 0,
                                IrConst::Float(f) => *f == 0.0,
                                IrConst::Bytes(b) => b.iter().all(|x| *x == 0),
                                IrConst::Array(a) => a.iter().all(cis_zero),
                                IrConst::Struct(a) => a.iter().all(cis_zero),
                                _ => false,
                            }
                        }
                        let chosen = fields
                            .iter()
                            .zip(info.fields.iter())
                            .position(|(fc, _)| !cis_zero(fc))
                            .unwrap_or(0);
                        let mut emitted = 0usize;
                        if let (Some(fc), Some(fi)) = (fields.get(chosen), info.fields.get(chosen)) {
                            if let Some(bf) = &fi.bitfield {
                                let iv = match fc {
                                    IrConst::Int(v) => *v as u128,
                                    _ => 0,
                                };
                                let width = bf.width;
                                let masked = if width >= 128 { iv } else { iv & ((1u128 << width) - 1) };
                                let shifted = masked << bf.bit_offset;
                                let buf: Vec<u8> = (0..bf.container_size)
                                    .map(|k| ((shifted >> (8 * k)) & 0xff) as u8)
                                    .collect();
                                emit_bytes(out, &buf);
                                emitted = bf.container_size;
                            } else {
                                emitted = emit_const_asm(out, ctx, fc, &fi.ty)?;
                            }
                        }
                        if sz > emitted {
                            emit_zeros(out, sz - emitted);
                        }
                        Ok(sz)
                    } else {
                        let mut off = 0usize;
                        let mut idx = 0usize;
                        while idx < fields.len() && idx < info.fields.len() {
                            let fc = &fields[idx];
                            let fi = &info.fields[idx];
                            if let Some(bf) = &fi.bitfield {
                                let start = bf.container_offset;
                                let mut end = start + bf.container_size;
                                let mut j = idx + 1;
                                while j < fields.len() && j < info.fields.len() {
                                    if let Some(b2) = &info.fields[j].bitfield {
                                        if b2.container_offset <= end {
                                            end = end.max(b2.container_offset + b2.container_size);
                                            j += 1;
                                            continue;
                                        }
                                    }
                                    break;
                                }
                                let mut buf = vec![0u8; end.saturating_sub(start)];
                                for k in idx..j {
                                    if let Some(bfk) = &info.fields[k].bitfield {
                                        let iv = match &fields[k] {
                                            IrConst::Int(v) => *v as u128,
                                            _ => 0,
                                        };
                                        let width = bfk.width;
                                        let masked = if width >= 128 {
                                            iv
                                        } else {
                                            iv & ((1u128 << width) - 1)
                                        };
                                        let abs_bit = bfk.container_offset * 8 + bfk.bit_offset as usize;
                                        let rel = abs_bit.saturating_sub(start * 8);
                                        if rel < 128 {
                                            let shifted = masked << rel;
                                            for bi in 0..buf.len() {
                                                buf[bi] |= ((shifted >> (8 * bi)) & 0xff) as u8;
                                            }
                                        }
                                    }
                                }
                                if start > off {
                                    emit_zeros(out, start - off);
                                    off = start;
                                }
                                emit_bytes(out, &buf);
                                off = end.max(off);
                                idx = j;
                                continue;
                            }
                            if fi.offset > off {
                                emit_zeros(out, fi.offset - off);
                                off = fi.offset;
                            }
                            off += emit_const_asm(out, ctx, fc, &fi.ty)?;
                            idx += 1;
                        }
                        if off < sz {
                            emit_zeros(out, sz - off);
                        }
                        Ok(sz.max(off))
                    }
                }
                None => {
                    let mut total = 0usize;
                    for fc in fields {
                        total += emit_const_asm(out, ctx, fc, &Type::int(64, true))?;
                    }
                    if total < sz {
                        emit_zeros(out, sz - total);
                    }
                    Ok(sz.max(total))
                }
            }
        }
    }
}

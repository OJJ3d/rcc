//! SSA IR -> RISC-V RV64 GNU assembly text.
//!
//! Correctness-first stack-home code generation: every SSA value lives in a
//! dedicated frame slot; instructions compute through scratch registers. The
//! emitted text is accepted both by the integrated assembler and by GNU as.

use std::collections::{HashMap, HashSet, VecDeque};

use super::abi::{classify_args, classify_return, Loc, Piece, RetClass};
use crate::ast::{align_of, size_of, ArrayLen, BinOp, DataModel, StructTable, Type, TypeKind, UnOp};
use crate::codegen::CodeGenOpts;
use crate::ir::{
    AtomicOrder, AtomicRmwOp, BlockId, Block, CastKind, Instr, InstrKind, IrConst, IrFunction,
    IrGlobal, IrModule, Terminator, ValueId,
};
use crate::target::TargetInfo;

fn sanitize(s: &str) -> String {
    s.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '$' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

fn align_up(x: usize, a: usize) -> usize {
    if a <= 1 {
        x
    } else {
        (x + a - 1) / a * a
    }
}

fn block_label_name(func_idx: usize, block_id: u32, label: Option<&str>) -> String {
    match label {
        Some(l) => format!(".L{}.__rcc{}_{}", sanitize(l), func_idx, block_id),
        None => format!(".Lrcc{}_b{}", func_idx, block_id),
    }
}

fn resolve_block_addr(funcs: &[IrFunction], fname: &str, label: &str) -> String {
    for (idx, f) in funcs.iter().enumerate() {
        if f.name == fname {
            for b in &f.blocks {
                if b.label.as_deref() == Some(label) {
                    return block_label_name(idx, b.id.0, Some(label));
                }
            }
            return block_label_name(idx, 0, Some(label));
        }
    }
    format!(".L{}.__rcc0_0", sanitize(label))
}

fn push_instr_operands(k: &InstrKind, out: &mut Vec<ValueId>) {
    match k {
        InstrKind::ConstInt(_)
        | InstrKind::ConstFloat(_)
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
    param_count: usize,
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
            for pid in 0..param_count {
                if let Some(&pi) = vid_to_idx.get(&(pid as u32)) {
                    bs_set(&mut defs, pi);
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
            if matches!(ins.kind, InstrKind::Phi { .. }) {
                continue;
            }
            if returns_twice_calls.contains(&ins.id.0) {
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
            if let Some(&di) = vid_to_idx.get(&ins.id.0) {
                bs_clear(&mut live, di);
                add_interference(&mut adj, di, &live, n);
            }
            let mut ops: Vec<ValueId> = Vec::new();
            push_instr_operands(&ins.kind, &mut ops);
            if let Some(ex) = extra_uses.get(&ins.id.0) {
                ops.extend(ex.iter().copied());
            }
            for u in ops {
                if let Some(&ui) = vid_to_idx.get(&u.0) {
                    bs_set(&mut live, ui);
                }
            }
        }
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
            let mut param_idxs: Vec<usize> = Vec::new();
            for pid in 0..param_count {
                if let Some(&pi) = vid_to_idx.get(&(pid as u32)) {
                    param_idxs.push(pi);
                }
            }
            for &pi in &param_idxs {
                add_interference(&mut adj, pi, &live, n);
                bs_clear(&mut live, pi);
            }
            for &pi in &param_idxs {
                add_interference(&mut adj, pi, &live_in[bi], n);
            }
            for i in 0..param_idxs.len() {
                for j in (i + 1)..param_idxs.len() {
                    let (a, bb) = (param_idxs[i], param_idxs[j]);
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

fn float_bits(ty: &Type) -> Option<u32> {
    match &ty.kind {
        TypeKind::Float { bits } => Some(*bits),
        _ => None,
    }
}

fn is_agg(ty: &Type) -> bool {
    matches!(ty.kind, TypeKind::Struct(_) | TypeKind::Union(_))
}

fn is_wide_ty(ty: &Type, model: &DataModel, structs: &StructTable) -> bool {
    if is_agg(ty) || ty.is_vector {
        return true;
    }
    if let TypeKind::Int { bits, .. } = &ty.kind {
        if *bits > 64 {
            return true;
        }
    }
    if float_bits(ty) == Some(80) {
        return true;
    }
    let _ = (model, structs);
    false
}

fn signed_ty(ty: &Type, structs: &StructTable) -> bool {
    match &ty.kind {
        TypeKind::Int { signed, .. } => *signed,
        TypeKind::Bool => false,
        TypeKind::Enum(id) => structs
            .enums
            .get(*id as usize)
            .map(|e| signed_ty(&e.underlying, structs))
            .unwrap_or(true),
        _ => false,
    }
}

fn norm_ty(ty: &Type, structs: &StructTable) -> Type {
    match &ty.kind {
        TypeKind::Enum(id) => structs
            .enums
            .get(*id as usize)
            .map(|e| e.underlying.clone())
            .unwrap_or_else(|| Type::int(32, true)),
        _ => ty.clone(),
    }
}

fn f64_to_f128_bytes(f: f64) -> [u8; 16] {
    // IEEE binary64 -> binary128 conversion for long double initializers.
    let bits = f.to_bits();
    let sign = (bits >> 63) & 1;
    let exp = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    let mut hi: u64 = 0;
    let mut lo: u64 = 0;
    if exp == 0x7ff {
        // Inf / NaN
        let mant = if frac == 0 { 0u128 } else { (1u128 << 111) | ((frac as u128) << 60) };
        hi = ((sign as u64) << 63) | (0x7fffu64 << 48) | ((mant >> 64) as u64 & 0xffff_ffff_ffff);
        lo = mant as u64;
    } else if exp == 0 && frac == 0 {
        hi = (sign as u64) << 63;
    } else if exp == 0 {
        // subnormal double: approximate as zero (rare)
        hi = (sign as u64) << 63;
    } else {
        let ne = (exp - 1023 + 16383) as u64;
        let mant: u128 = ((1u128 << 52) | frac as u128) << 60; // 113 bits total in low 112?
        hi = ((sign as u64) << 63) | (ne << 48) | ((mant >> 64) as u64 & 0xffff_ffff_ffff);
        lo = mant as u64;
    }
    let mut out = [0u8; 16];
    out[..8].copy_from_slice(&lo.to_le_bytes());
    out[8..].copy_from_slice(&hi.to_le_bytes());
    out
}

pub fn compile(ir: &IrModule, tgt: &TargetInfo, structs: &StructTable, model: &DataModel, opts: &CodeGenOpts) -> Result<String, String> {
    let mut out = String::new();
    out.push_str("\t.option norelax\n");
    // top-level asm statements
    for raw in &ir.top_asm {
        out.push_str(raw);
        if !raw.ends_with('\n') {
            out.push('\n');
        }
    }
    let ctx = ModuleCtx { ir, tgt, structs, model, opts };
    for (idx, f) in ir.functions.iter().enumerate() {
        if let Some(alias) = &f.alias {
            let mut g = String::new();
            emit_sym_directives_func(&mut g, f);
            g.push_str(&format!("\t.set {}, {}\n", f.name, alias));
            out.push_str(&g);
            continue;
        }
        let mut fg = FnGen::new(&ctx, idx, f)?;
        fg.generate()?;
        out.push_str(&fg.out);
    }
    for g in &ir.globals {
        emit_global(&mut out, &ctx, g)?;
    }
    Ok(out)
}

fn bind_of(weak: bool, is_static: bool) -> &'static str {
    if weak {
        "weak"
    } else if is_static {
        "local"
    } else {
        "globl"
    }
}

fn emit_sym_directives_func(g: &mut String, f: &IrFunction) {
    if f.is_static {
        g.push_str(&format!("\t.local {}\n", f.name));
    } else if f.weak {
        g.push_str(&format!("\t.weak {}\n", f.name));
    } else {
        g.push_str(&format!("\t.globl {}\n", f.name));
    }
    g.push_str(&format!("\t.type {}, @function\n", f.name));
}

struct ModuleCtx<'a> {
    ir: &'a IrModule,
    tgt: &'a TargetInfo,
    structs: &'a StructTable,
    model: &'a DataModel,
    opts: &'a CodeGenOpts,
}

impl<'a> ModuleCtx<'a> {
    fn defined_local(&self, name: &str) -> bool {
        if name.starts_with(".L") || self.ir.hidden_symbols.contains(name) {
            return true;
        }
        for g in &self.ir.globals {
            if g.name == name {
                return g.is_static;
            }
        }
        for f in &self.ir.functions {
            if f.name == name {
                return f.is_static;
            }
        }
        false
    }
    fn preemptible(&self, name: &str) -> bool {
        if self.defined_local(name) {
            return false;
        }
        for g in &self.ir.globals {
            if g.name == name {
                return g.weak || !g.is_static;
            }
        }
        for f in &self.ir.functions {
            if f.name == name {
                return f.weak || !f.is_static;
            }
        }
        true
    }
}

// ---------------------------------------------------------------------------
// Global data emission
// ---------------------------------------------------------------------------

fn section_directive_for(sect: &str, flags: u64, is_nobits: bool) -> String {
    let mut fs = String::new();
    if flags & crate::elf::SHF_ALLOC != 0 {
        fs.push('a');
    }
    if flags & crate::elf::SHF_WRITE != 0 {
        fs.push('w');
    }
    if flags & crate::elf::SHF_EXECINSTR != 0 {
        fs.push('x');
    }
    if flags & 0x400 != 0 {
        fs.push('T');
    }
    let ty = if is_nobits { "@nobits" } else { "@progbits" };
    format!("\t.section {},\"{}\",{}\n", sect, fs, ty)
}

fn sym_directives_data(out: &mut String, name: &str, bind: &str, ty: &str, size: usize) {
    match bind {
        "globl" => out.push_str(&format!("\t.globl {}\n", name)),
        "weak" => out.push_str(&format!("\t.weak {}\n", name)),
        "local" => out.push_str(&format!("\t.local {}\n", name)),
        _ => {}
    }
    out.push_str(&format!("\t.type {}, @{}\n", name, ty));
    out.push_str(&format!("\t.size {}, {}\n", name, size));
}

fn emit_global(out: &mut String, ctx: &ModuleCtx, g: &IrGlobal) -> Result<(), String> {
    let model = ctx.model;
    let structs = ctx.structs;
    let align = g.align_override.unwrap_or_else(|| align_of(&g.ty, model, structs)).max(1).min(4096);
    let size = size_of(&g.ty, model, structs).unwrap_or(0);
    let bind = bind_of(g.weak, g.is_static);
    if let Some(alias) = &g.alias {
        sym_directives_data(out, &g.name, bind, "object", size);
        out.push_str(&format!("\t.set {}, {}\n", g.name, alias));
        return Ok(());
    }
    if g.common && g.init.is_none() {
        // ELF common symbol via .comm (bind global; weak via .weak then .comm)
        if g.weak {
            out.push_str(&format!("\t.weak {}\n", g.name));
        }
        out.push_str(&format!("\t.comm {}, {}, {}\n", g.name, size.max(1), align));
        out.push_str(&format!("\t.type {}, @object\n", g.name));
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
        format!("{}.{}", base_sect, g.name)
    } else {
        base_sect.to_string()
    };
    let is_nobits = sect == ".bss"
        || sect == ".tbss"
        || sect.starts_with(".bss.")
        || sect.contains("bss");
    let mut flags: u64 = crate::elf::SHF_ALLOC;
    if is_nobits || g.init.is_some() && !is_const {
        flags |= crate::elf::SHF_WRITE;
    }
    if sect.contains("text") {
        flags = crate::elf::SHF_ALLOC | crate::elf::SHF_EXECINSTR;
    }
    if g.is_thread_local {
        flags |= 0x400;
    }
    if let Some(s) = &g.section {
        if s.contains("text") {
            flags = crate::elf::SHF_ALLOC | crate::elf::SHF_EXECINSTR;
        } else if s.contains("rodata") {
            flags = crate::elf::SHF_ALLOC;
        } else if s.starts_with(".bss") || s.contains("bss") {
            flags = crate::elf::SHF_ALLOC | crate::elf::SHF_WRITE;
        } else {
            flags = crate::elf::SHF_ALLOC | crate::elf::SHF_WRITE;
        }
        if g.is_thread_local {
            flags |= 0x400;
        }
    }
    out.push_str(&section_directive_for(&sect, flags, is_nobits));
    if align > 1 {
        out.push_str(&format!("\t.p2align {}\n", align.trailing_zeros()));
    }
    sym_directives_data(
        out,
        &g.name,
        bind,
        if g.is_thread_local { "tls_object" } else { "object" },
        size,
    );
    out.push_str(&format!("{}:\n", g.name));
    match &g.init {
        None => {
            if size > 0 {
                out.push_str(&format!("\t.zero {}\n", size));
            }
        }
        Some(c) => {
            if is_nobits {
                if size > 0 {
                    out.push_str(&format!("\t.zero {}\n", size));
                }
            } else {
                let mut emitted = 0usize;
                emit_const_text(out, ctx, c, &g.ty, &mut emitted)
                    .map_err(|e| format!("global {}: {}", g.name, e))?;
                if emitted < size {
                    out.push_str(&format!("\t.zero {}\n", size - emitted));
                }
            }
        }
    }
    Ok(())
}

fn emit_bytes_directive(out: &mut String, bytes: &[u8]) {
    if bytes.is_empty() {
        return;
    }
    for chunk in bytes.chunks(16) {
        out.push_str("\t.byte ");
        for (i, b) in chunk.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&b.to_string());
        }
        out.push('\n');
    }
}

fn emit_const_text(
    out: &mut String,
    ctx: &ModuleCtx,
    c: &IrConst,
    ty: &Type,
    emitted: &mut usize,
) -> Result<(), String> {
    let model = ctx.model;
    let structs = ctx.structs;
    let sz = size_of(ty, model, structs).unwrap_or(0);
    match c {
        IrConst::Int(v) => {
            if float_bits(ty) == Some(32) {
                let b = (*v as f32).to_bits().to_le_bytes();
                emit_bytes_directive(out, &b);
                *emitted += 4;
                return Ok(());
            }
            if float_bits(ty) == Some(64) {
                let b = (*v as f64).to_bits().to_le_bytes();
                emit_bytes_directive(out, &b);
                *emitted += 8;
                return Ok(());
            }
            if float_bits(ty) == Some(80) {
                let bytes = f64_to_f128_bytes(*v as f64);
                emit_bytes_directive(out, &bytes);
                *emitted += 16;
                return Ok(());
            }
            let n = if sz == 0 { model.ptr_size } else { sz };
            let u = *v as u128;
            let bytes: Vec<u8> = (0..n).map(|i| ((u >> (i * 8)) & 0xff) as u8).collect();
            emit_bytes_directive(out, &bytes);
            *emitted += n;
        }
        IrConst::Float(f) => match float_bits(ty) {
            Some(32) => {
                let b = (*f as f32).to_bits().to_le_bytes();
                emit_bytes_directive(out, &b);
                *emitted += 4;
            }
            Some(80) => {
                let b = f64_to_f128_bytes(*f);
                emit_bytes_directive(out, &b);
                *emitted += 16;
            }
            _ => {
                let b = f.to_bits().to_le_bytes();
                emit_bytes_directive(out, &b);
                *emitted += 8;
            }
        },
        IrConst::Global(sym, add) => {
            let n = if sz == 0 { model.ptr_size } else { sz };
            if n == 8 {
                if *add == 0 {
                    out.push_str(&format!("\t.8byte {}\n", sym));
                } else if *add > 0 {
                    out.push_str(&format!("\t.8byte {}+{}\n", sym, add));
                } else {
                    out.push_str(&format!("\t.8byte {}{}\n", sym, add));
                }
            } else if n == 4 {
                if *add == 0 {
                    out.push_str(&format!("\t.4byte {}\n", sym));
                } else if *add > 0 {
                    out.push_str(&format!("\t.4byte {}+{}\n", sym, add));
                } else {
                    out.push_str(&format!("\t.4byte {}{}\n", sym, add));
                }
            } else {
                return Err(format!(
                    "riscv64: unsupported {}-byte symbol relocation in initializer for '{}' (addend {})",
                    n, sym, add
                ));
            }
            *emitted += n;
        }
        IrConst::BlockAddr(fname, label) => {
            let sym = resolve_block_addr(&ctx.ir.functions, fname, label);
            let n = if sz == 0 { model.ptr_size } else { sz };
            if n == 8 {
                out.push_str(&format!("\t.8byte {}\n", sym));
            } else {
                out.push_str(&format!("\t.4byte {}\n", sym));
            }
            *emitted += n;
        }
        IrConst::Zero => {
            if sz > 0 {
                out.push_str(&format!("\t.zero {}\n", sz));
                *emitted += sz;
            }
        }
        IrConst::Bytes(b) => {
            emit_bytes_directive(out, b);
            *emitted += b.len();
            if b.len() < sz {
                out.push_str(&format!("\t.zero {}\n", sz - b.len()));
                *emitted += sz - b.len();
            }
        }
        IrConst::Array(elems) => {
            let (elem_ty, expected) = match &ty.kind {
                TypeKind::Array { elem, len } => {
                    let exp = match len {
                        ArrayLen::Const(n) => Some(n * size_of(elem, model, structs).unwrap_or(0)),
                        _ => None,
                    };
                    ((**elem).clone(), exp)
                }
                _ => (Type::int(8, false), None),
            };
            let mut total = 0usize;
            for e in elems {
                let mut sub = 0usize;
                emit_const_text(out, ctx, e, &elem_ty, &mut sub)?;
                total += sub;
            }
            if let Some(exp) = expected {
                if total < exp {
                    out.push_str(&format!("\t.zero {}\n", exp - total));
                    total = exp;
                }
            } else if total < sz {
                out.push_str(&format!("\t.zero {}\n", sz - total));
                total = sz;
            }
            *emitted += total;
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
                        let mut total = 0usize;
                        if let (Some(fc), Some(fi)) = (fields.get(chosen), info.fields.get(chosen)) {
                            if let Some(bf) = &fi.bitfield {
                                let buf = bitfield_bytes(bf, fc);
                                emit_bytes_directive(out, &buf);
                                total += bf.container_size.max(bf.container_offset + bf.container_size);
                            } else {
                                emit_const_text(out, ctx, fc, &fi.ty, &mut total)?;
                            }
                        }
                        if sz > total {
                            out.push_str(&format!("\t.zero {}\n", sz - total));
                            total = sz;
                        }
                        *emitted += total;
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
                                                let byte = ((shifted >> (8 * bi)) & 0xff) as u8;
                                                buf[bi] |= byte;
                                            }
                                        }
                                    }
                                }
                                if start > off {
                                    out.push_str(&format!("\t.zero {}\n", start - off));
                                    off = start;
                                }
                                emit_bytes_directive(out, &buf);
                                off = end.max(off);
                                idx = j;
                                continue;
                            }
                            if fi.offset > off {
                                out.push_str(&format!("\t.zero {}\n", fi.offset - off));
                                off = fi.offset;
                            }
                            let mut sub = 0usize;
                            emit_const_text(out, ctx, fc, &fi.ty, &mut sub)?;
                            off += sub;
                            idx += 1;
                        }
                        if off < sz {
                            out.push_str(&format!("\t.zero {}\n", sz - off));
                            off = sz;
                        }
                        *emitted += off;
                    }
                }
                None => {
                    let mut total = 0usize;
                    for fc in fields {
                        let mut sub = 0usize;
                        emit_const_text(out, ctx, fc, &Type::int(64, true), &mut sub)?;
                        total += sub;
                    }
                    if total < sz {
                        out.push_str(&format!("\t.zero {}\n", sz - total));
                        total = sz;
                    }
                    *emitted += total;
                }
            }
        }
    }
    Ok(())
}

fn bitfield_bytes(bf: &crate::ast::Bitfield, c: &IrConst) -> Vec<u8> {
    let iv = match c {
        IrConst::Int(v) => *v as u128,
        _ => 0,
    };
    let width = bf.width;
    let masked = if width >= 128 { iv } else { iv & ((1u128 << width) - 1) };
    let shifted = masked << bf.bit_offset;
    (0..bf.container_size)
        .map(|k| ((shifted >> (8 * k)) & 0xff) as u8)
        .collect()
}

// ---------------------------------------------------------------------------
// Per-function codegen
// ---------------------------------------------------------------------------

struct FnGen<'a> {
    module: &'a IrModule,
    structs: &'a StructTable,
    model: &'a DataModel,
    opts: &'a CodeGenOpts,
    float_abi: u8,
    f: &'a IrFunction,
    fn_idx: usize,
    out: String,
    val_types: HashMap<u32, Type>,
    params: Vec<Type>,
    homes: HashMap<u32, i64>,
    home_sizes: HashMap<u32, usize>,
    alloca_storage: HashMap<u32, i64>,
    frame_cursor: usize,
    va_size: usize,
    sret_off: Option<i64>,
    phi_stage_base: i64,
    phi_stage_slots: HashMap<u32, Vec<(u32, i64, usize)>>, // block id -> [(phi vid, stage off, len)]
    ret_ty: Type,
    ret_class: RetClass,
    variadic: bool,
    named_count: usize,
    param_gp_used: usize,
    has_vastart: bool,
    label_counter: usize,
    cur_block: BlockId,
    next_label_pc: usize,
    /// For RISC-V "+A"/"A" inline-asm operands lowered as a value temp, the
    /// SSA pointer value that denotes the actual lvalue address.
    a_lvalue: HashMap<(u32, usize), ValueId>,
    /// Copyback stores synthesized by the lowering for "+A" temps; these must
    /// be dropped because the asm writes the real lvalue directly.
    skip_instrs: HashSet<u32>,
    /// Constant integer SSA values, rematerialized by load_int_val.
    const_ints: HashMap<u32, i64>,
    /// Instructions between a temporary CSR_SATP write and restore; while
    /// executing them the stack frame is not identity mapped, so they must not
    /// touch frame memory (use rematerialized constants/allocas instead).
    satp_unsafe: HashSet<u32>,
}

impl<'a> FnGen<'a> {
    fn new(ctx: &ModuleCtx<'a>, fn_idx: usize, f: &'a IrFunction) -> Result<Self, String> {
        let params: Vec<Type> = f.params.iter().map(|p| p.ty.clone()).collect();
        let (ret_ty, variadic) = f
            .ty
            .func_parts()
            .map(|(r, _, v)| (r.clone(), v))
            .unwrap_or_else(|| (Type::void(), false));
        let float_abi = ctx.tgt.riscv_float_abi;
        let ret_class = classify_return(&ret_ty, ctx.model, ctx.structs, float_abi);
        Ok(Self {
            module: ctx.ir,
            structs: ctx.structs,
            model: ctx.model,
            opts: ctx.opts,
            float_abi,
            f,
            fn_idx,
            out: String::new(),
            val_types: HashMap::new(),
            params,
            homes: HashMap::new(),
            home_sizes: HashMap::new(),
            alloca_storage: HashMap::new(),
            frame_cursor: 16,
            va_size: 0,
            sret_off: None,
            phi_stage_base: 0,
            phi_stage_slots: HashMap::new(),
            ret_ty,
            ret_class,
            variadic,
            named_count: 0,
            param_gp_used: 0,
            has_vastart: false,
            label_counter: 0,
            cur_block: BlockId(0),
            next_label_pc: 0,
            a_lvalue: HashMap::new(),
            skip_instrs: HashSet::new(),
            const_ints: HashMap::new(),
            satp_unsafe: HashSet::new(),
        })
    }

    fn w(&mut self, s: &str) {
        self.out.push_str(s);
        self.out.push('\n');
    }
    fn wi(&mut self, s: String) {
        self.out.push_str(&s);
        self.out.push('\n');
    }
    fn new_label(&mut self, prefix: &str) -> String {
        let l = format!(".L{}_{}_{}", prefix, self.fn_idx, self.label_counter);
        self.label_counter += 1;
        l
    }

    fn ty_size(&self, ty: &Type) -> usize {
        size_of(ty, self.model, self.structs).unwrap_or(8)
    }
    fn ty_align(&self, ty: &Type) -> usize {
        align_of(ty, self.model, self.structs).max(1)
    }
    fn is_scalar_reg(&self, ty: &Type) -> bool {
        if is_agg(ty) || ty.is_vector {
            return false;
        }
        if let TypeKind::Int { bits, .. } = &ty.kind {
            if *bits > 64 {
                return false;
            }
        }
        if float_bits(ty) == Some(80) {
            return false;
        }
        self.ty_size(ty) <= 8
    }
    fn value_home_layout(&self, ty: &Type) -> (usize, usize) {
        if self.is_scalar_reg(ty) {
            (8, 8)
        } else {
            let sz = self.ty_size(ty);
            let al = self.ty_align(ty).min(16).max(8);
            (align_up(sz.max(1), 8), al)
        }
    }
    fn alloc_object(&mut self, size: usize, align: usize) -> i64 {
        let align = align.max(1);
        if self.frame_cursor % align != 0 {
            self.frame_cursor += align - (self.frame_cursor % align);
        }
        self.frame_cursor += size;
        -(self.frame_cursor as i64)
    }
    fn val_type(&self, v: ValueId) -> Type {
        if let Some(t) = self.val_types.get(&v.0) {
            return t.clone();
        }
        if (v.0 as usize) < self.params.len() {
            return self.params[v.0 as usize].clone();
        }
        Type::int(64, false)
    }
    fn home_off(&self, v: ValueId) -> i64 {
        *self.homes.get(&v.0).unwrap_or(&(-16))
    }
    fn home_size(&self, v: ValueId) -> usize {
        *self.home_sizes.get(&v.0).unwrap_or(&8)
    }
    fn has_home(&self, v: ValueId) -> bool {
        self.homes.contains_key(&v.0)
    }

    fn emit_addr(&mut self, dst: &str, base: &str, off: i64) {
        if dst == base {
            if off == 0 {
                return;
            }
            let scratch = if dst != "t6" { "t6" } else { "t5" };
            self.emit_addr(scratch, base, off);
            self.w(&format!("\tmv {}, {}", dst, scratch));
            return;
        }
        if off == 0 {
            self.w(&format!("\tmv {}, {}", dst, base));
        } else if (-2048..=2047).contains(&off) {
            self.w(&format!("\taddi {}, {}, {}", dst, base, off));
        } else {
            self.w(&format!("\tli {}, {}", dst, off));
            self.w(&format!("\tadd {}, {}, {}", dst, base, dst));
        }
    }

    fn mem_op(&mut self, op: &str, val: &str, base: &str, off: i64) {
        if (-2048..=2047).contains(&off) {
            self.w(&format!("\t{} {}, {}({})", op, val, off, base));
        } else {
            let scratch = if val != "t6" && base != "t6" {
                "t6"
            } else if val != "t5" && base != "t5" {
                "t5"
            } else {
                "t4"
            };
            self.emit_addr(scratch, base, off);
            self.w(&format!("\t{} {}, 0({})", op, val, scratch));
        }
    }

    fn load_int_off(&mut self, rd: &str, off: i64, size: usize, signed: bool) {
        let op = match size {
            0 | 1 => {
                if signed {
                    "lb"
                } else {
                    "lbu"
                }
            }
            2 => {
                if signed {
                    "lh"
                } else {
                    "lhu"
                }
            }
            3 | 4 => {
                if signed {
                    "lw"
                } else {
                    "lwu"
                }
            }
            _ => "ld",
        };
        self.mem_op(op, rd, "s0", off);
    }

    fn load_raw_off(&mut self, rd: &str, off: i64, len: usize) {
        match len {
            0 => {
                self.w(&format!("\tli {}, 0", rd));
            }
            1 | 2 | 4 | 8 => {
                let op = match len {
                    1 => "lbu",
                    2 => "lhu",
                    4 => "lwu",
                    _ => "ld",
                };
                self.mem_op(op, rd, "s0", off);
            }
            _ => {
                self.emit_addr("t4", "s0", off);
                self.w(&format!("\tli {}, 0", rd));
                for i in 0..len {
                    self.w(&format!("\tlbu t5, {}(t4)", i));
                    if i > 0 {
                        self.w(&format!("\tslli t5, t5, {}", i * 8));
                    }
                    self.w(&format!("\tor {}, {}, t5", rd, rd));
                }
            }
        }
    }

    fn store_raw_off(&mut self, rs: &str, off: i64, len: usize) {
        match len {
            1 => self.mem_op("sb", rs, "s0", off),
            2 => self.mem_op("sh", rs, "s0", off),
            3 | 4 => self.mem_op("sw", rs, "s0", off),
            _ => {
                if len >= 8 {
                    self.mem_op("sd", rs, "s0", off);
                } else {
                    // arbitrary 5..7 bytes: byte loop
                    self.emit_addr("t4", "s0", off);
                    let tmp = if rs == "t5" { "t3" } else { "t5" };
                    self.w(&format!("\tmv {}, {}", tmp, rs));
                    for i in 0..len {
                        self.w(&format!("\tandi t3, {}, 255", tmp));
                        self.w(&format!("\tsb t3, {}(t4)", i));
                        if i + 1 < len {
                            self.w(&format!("\tsrli {}, {}, 8", tmp, tmp));
                        }
                    }
                    return;
                }
            }
        }
        if len > 8 {
            // caller should use memcpy helpers; copy remaining chunks
            let full = len / 8;
            if full > 1 {
                // not expected for raw scalar stores
            }
        }
    }

    fn load_int_val(&mut self, rd: &str, v: ValueId) {
        let ty = self.val_type(v);
        let nty = norm_ty(&ty, self.structs);
        let raw_sz = self.ty_size(&nty);
        let sz = raw_sz.min(8).max(1);
        let signed = signed_ty(&ty, self.structs);
        if raw_sz <= 8 && !is_agg(&nty) && !nty.is_vector {
            if let Some(&cv) = self.const_ints.get(&v.0) {
                let val = match sz {
                    1 => if signed { (cv as i8) as i64 } else { (cv as u8) as i64 },
                    2 => if signed { (cv as i16) as i64 } else { (cv as u16) as i64 },
                    3 | 4 => if signed { (cv as i32) as i64 } else { (cv as u32) as i64 },
                    _ => cv,
                };
                self.w(&format!("\tli {}, {}", rd, val));
                return;
            }
        }
        if let Some(&st) = self.alloca_storage.get(&v.0) {
            self.emit_addr(rd, "s0", st);
            return;
        }
        self.load_int_off(rd, self.home_off(v), sz, signed);
    }

    fn store_int_home(&mut self, v: ValueId, rs: &str) {
        self.mem_op("sd", rs, "s0", self.home_off(v));
    }

    fn load_fp_val(&mut self, f: &str, v: ValueId, bits: u32) {
        let off = self.home_off(v);
        if bits == 32 {
            self.mem_op("flw", f, "s0", off);
        } else {
            self.mem_op("fld", f, "s0", off);
        }
    }
    fn store_fp_home(&mut self, v: ValueId, f: &str, bits: u32) {
        let off = self.home_off(v);
        if bits == 32 {
            self.mem_op("fsw", f, "s0", off);
        } else {
            self.mem_op("fsd", f, "s0", off);
        }
    }

    /// Copy `len` bytes between two s0-relative frame slots.
    fn copy_home_bytes(&mut self, dst_off: i64, src_off: i64, len: usize) {
        if len == 0 || dst_off == src_off {
            return;
        }
        if len <= 64 {
            let mut off = 0usize;
            while off + 8 <= len {
                self.mem_op("ld", "t2", "s0", src_off + off as i64);
                self.mem_op("sd", "t2", "s0", dst_off + off as i64);
                off += 8;
            }
            let rem = len - off;
            if rem > 0 {
                self.load_raw_off("t2", src_off + off as i64, rem);
                self.store_raw_off("t2", dst_off + off as i64, rem);
            }
        } else {
            self.emit_addr("t0", "s0", src_off);
            self.emit_addr("t1", "s0", dst_off);
            self.w(&format!("\tli t2, {}", len));
            let lp = self.new_label("cp");
            let done = self.new_label("cpd");
            self.w(&format!("{}:", lp));
            self.w(&format!("\tbeqz t2, {}", done));
            self.w("\tlbu t3, 0(t0)");
            self.w("\tsb t3, 0(t1)");
            self.w("\taddi t0, t0, 1");
            self.w("\taddi t1, t1, 1");
            self.w("\taddi t2, t2, -1");
            self.w(&format!("\tj {}", lp));
            self.w(&format!("{}:", done));
        }
    }

    /// memcpy of constant length between addresses in src/dst registers.
    /// Clobbers t3,t4 (and t2/t5 for large lengths).
    fn memcpy_addr_const(&mut self, dst: &str, src: &str, len: usize) {
        if len == 0 {
            return;
        }
        if len <= 64 {
            let mut off = 0usize;
            while off + 8 <= len {
                self.w(&format!("\tld t3, {}({})", off, src));
                self.w(&format!("\tsd t3, {}({})", off, dst));
                off += 8;
            }
            if off < len {
                let rem = len - off;
                match rem {
                    1 => {
                        self.w(&format!("\tlbu t3, {}({})", off, src));
                        self.w(&format!("\tsb t3, {}({})", off, dst));
                    }
                    2 => {
                        self.w(&format!("\tlhu t3, {}({})", off, src));
                        self.w(&format!("\tsh t3, {}({})", off, dst));
                    }
                    4 => {
                        self.w(&format!("\tlwu t3, {}({})", off, src));
                        self.w(&format!("\tsw t3, {}({})", off, dst));
                    }
                    _ => {
                        for i in 0..rem {
                            self.w(&format!("\tlbu t3, {}({})", off + i, src));
                            self.w(&format!("\tsb t3, {}({})", off + i, dst));
                        }
                    }
                }
            }
        } else {
            self.w(&format!("\tmv t3, {}", src));
            self.w(&format!("\tmv t4, {}", dst));
            self.w(&format!("\tli t5, {}", len));
            let lp = self.new_label("mc");
            let done = self.new_label("mcd");
            self.w(&format!("{}:", lp));
            self.w(&format!("\tbeqz t5, {}", done));
            self.w("\tlbu t2, 0(t3)");
            self.w("\tsb t2, 0(t4)");
            self.w("\taddi t3, t3, 1");
            self.w("\taddi t4, t4, 1");
            self.w("\taddi t5, t5, -1");
            self.w(&format!("\tj {}", lp));
            self.w(&format!("{}:", done));
        }
    }

    /// Copy a runtime byte count from [src] to [dst]; count register is
    /// consumed (decremented to zero). Clobbers t2,t3,t4.
    fn memcpy_addr_dyn(&mut self, dst: &str, src: &str, count: &str) {
        self.w(&format!("\tmv t3, {}", src));
        self.w(&format!("\tmv t4, {}", dst));
        let lp = self.new_label("mcdyn");
        let done = self.new_label("mcdynd");
        self.w(&format!("{}:", lp));
        self.w(&format!("\tbeqz {}, {}", count, done));
        self.w("\tlbu t2, 0(t3)");
        self.w("\tsb t2, 0(t4)");
        self.w("\taddi t3, t3, 1");
        self.w("\taddi t4, t4, 1");
        self.w(&format!("\taddi {}, {}, -1", count, count));
        self.w(&format!("\tj {}", lp));
        self.w(&format!("{}:", done));
    }

    fn emit_copy_home(&mut self, src: ValueId, dst: ValueId) {
        let dty = self.val_type(dst);
        let len = if self.is_scalar_reg(&dty) {
            // copy raw scalar home bytes; float32 has 4 valid bytes, rest ignored
            if float_bits(&dty) == Some(32) {
                4
            } else {
                8
            }
        } else {
            self.home_size(dst)
        };
        let s = self.home_off(src);
        let d = self.home_off(dst);
        self.copy_home_bytes(d, s, len);
    }

    fn zero_home(&mut self, v: ValueId) {
        let ty = self.val_type(v);
        let len = if self.is_scalar_reg(&ty) {
            if float_bits(&ty) == Some(32) {
                4
            } else {
                8
            }
        } else {
            self.home_size(v)
        };
        let off = self.home_off(v);
        if len <= 8 {
            self.w("\tli t0, 0");
            self.store_raw_off("t0", off, len);
        } else {
            let offs = off;
            let mut done = 0usize;
            while done + 8 <= len {
                self.w("\tli t0, 0");
                self.mem_op("sd", "t0", "s0", offs + done as i64);
                done += 8;
            }
            if done < len {
                self.w("\tli t0, 0");
                self.store_raw_off("t0", offs + done as i64, len - done);
            }
        }
    }

    fn emit_la_sym(&mut self, rd: &str, name: &str, add: i64) {
        let pic_got = self.opts.pic && !self.module_defined_local(name);
        let n = self.next_label_pc;
        self.next_label_pc += 1;
        if pic_got {
            let lbl = format!(".Lrcc_got_{}_{}", self.fn_idx, n);
            self.w(&format!("{}:", lbl));
            self.w(&format!("\tauipc {}, %got_pcrel_hi({})", rd, name));
            self.w(&format!("\tld {}, %pcrel_lo({})({})", rd, lbl, rd));
            if add != 0 {
                let scratch = if rd != "t6" { "t6" } else { "t5" };
                self.w(&format!("\tli {}, {}", scratch, add));
                self.w(&format!("\tadd {}, {}, {}", rd, rd, scratch));
            }
        } else if add >= i32::MIN as i64 && add <= i32::MAX as i64 {
            let lbl = format!(".Lrcc_pc_{}_{}", self.fn_idx, n);
            self.w(&format!("{}:", lbl));
            let expr = if add == 0 {
                name.to_string()
            } else if add > 0 {
                format!("{}+{}", name, add)
            } else {
                format!("{}{}", name, add)
            };
            self.w(&format!("\tauipc {}, %pcrel_hi({})", rd, expr));
            self.w(&format!("\taddi {}, {}, %pcrel_lo({})", rd, rd, lbl));
        } else {
            self.emit_la_sym(rd, name, 0);
            let scratch = if rd != "t6" { "t6" } else { "t5" };
            self.w(&format!("\tli {}, {}", scratch, add));
            self.w(&format!("\tadd {}, {}, {}", rd, rd, scratch));
        }
    }

    fn module_defined_local(&self, name: &str) -> bool {
        if name.starts_with(".L") || self.module.hidden_symbols.contains(name) {
            return true;
        }
        for g in &self.module.globals {
            if g.name == name {
                return g.is_static;
            }
        }
        for f in &self.module.functions {
            if f.name == name {
                return f.is_static;
            }
        }
        false
    }

    fn block_label(&self, b: BlockId) -> String {
        for blk in &self.f.blocks {
            if blk.id == b {
                return block_label_name(self.fn_idx, b.0, blk.label.as_deref());
            }
        }
        format!(".Lrcc{}_b{}", self.fn_idx, b.0)
    }

    fn find_block(&self, b: BlockId) -> Option<&Block> {
        self.f.blocks.iter().find(|x| x.id == b)
    }

    // -----------------------------------------------------------------------

    fn generate(&mut self) -> Result<(), String> {
        // Detect va_start usage.
        for b in &self.f.blocks {
            for ins in &b.instrs {
                if matches!(ins.kind, InstrKind::VaStart { .. }) {
                    self.has_vastart = true;
                }
            }
        }
        let is_variadic_va = self.variadic || self.has_vastart;
        let va_size = if is_variadic_va { 64usize } else { 0usize };
        self.va_size = va_size;
        self.named_count = if self.variadic { self.params.len() } else { self.params.len() };

        // Return-hidden pointer slot.
        if self.ret_class.hidden {
            let off = self.alloc_object(8, 8);
            self.sret_off = Some(off);
        }

        // Parameter ABI classification (used when populating parameter homes).
        let param_tys = self.params.clone();
        let hidden_gp = if self.ret_class.hidden { 1 } else { 0 };
        let pcls = classify_args(
            &param_tys,
            self.model,
            self.structs,
            self.variadic,
            param_tys.len(),
            hidden_gp,
            &vec![false; param_tys.len()],
            self.float_abi,
        );
        self.param_gp_used = pcls.gp_used;

        let blocks: Vec<Block> = self.f.blocks.clone();
        let entry_idx = blocks.iter().position(|b| b.id.0 == 0).unwrap_or(0);

        // Find small windows where an inline asm temporarily writes CSR_SATP
        // and a later asm restores it (e.g. set_satp_mode's Sv48 probe). Code
        // in the window must avoid stack-frame memory accesses because only
        // the code window's PMD is identity mapped.
        {
            let mut unsafe_set: HashSet<u32> = HashSet::new();
            for b in &blocks {
                let mut pending: Vec<u32> = Vec::new();
                let mut in_win = false;
                for ins in &b.instrs {
                    if let InstrKind::InlineAsm { template, .. } = &ins.kind {
                        let t = template.trim();
                        let satp_ref = t.contains("0x180")
                            || t.contains("satp")
                            || t.contains("CSR_SATP");
                        let op = t.split_whitespace().next().unwrap_or("");
                        if satp_ref && op == "csrrw" {
                            if in_win {
                                for x in pending.drain(..) {
                                    unsafe_set.insert(x);
                                }
                                unsafe_set.insert(ins.id.0);
                                in_win = false;
                            }
                            continue;
                        }
                        if satp_ref
                            && matches!(op, "csrw" | "csrrs" | "csrrc" | "csrs" | "csrc")
                        {
                            if in_win {
                                pending.push(ins.id.0);
                            } else {
                                in_win = true;
                                pending.clear();
                            }
                            continue;
                        }
                    }
                    if in_win {
                        pending.push(ins.id.0);
                    }
                }
            }
            self.satp_unsafe = unsafe_set;
        }

        // Pre-analyze inline asm: recover lvalue pointers for RISC-V "+A"/"A"
        // memory operands, skip synthesized copyback stores, and pin values
        // refreshed in asm-goto output fixup thunks.
        let mut pinned: HashSet<u32> = HashSet::new();
        let mut extra_uses: HashMap<u32, Vec<ValueId>> = HashMap::new();
        {
            let mut kind_by_id: HashMap<u32, &InstrKind> = HashMap::new();
            for b in &blocks {
                for ins in &b.instrs {
                    kind_by_id.insert(ins.id.0, &ins.kind);
                }
            }
            for b in &blocks {
                for (pos, ins) in b.instrs.iter().enumerate() {
                    let InstrKind::InlineAsm { outputs, inputs, targets, .. } = &ins.kind else {
                        continue;
                    };
                    let k = outputs.len();
                    if k == 0 || inputs.len() < k {
                        continue;
                    }
                    let first_k_alloca = inputs[..k].iter().all(|x| {
                        matches!(kind_by_id.get(&(x.2).0), Some(InstrKind::Alloca { .. }))
                    });
                    let first_k_m = inputs[..k].iter().all(|x| x.0.contains('m'));
                    if !(first_k_alloca || first_k_m) {
                        continue;
                    }
                    if !targets.is_empty() {
                        let mut temps: HashSet<u32> = HashSet::new();
                        for x in &inputs[..k] {
                            temps.insert(x.2.0);
                        }
                        for bb in &blocks {
                            for lins in &bb.instrs {
                                if let InstrKind::Load { ptr } = &lins.kind {
                                    if temps.contains(&ptr.0) {
                                        pinned.insert(lins.id.0);
                                    }
                                }
                            }
                        }
                    }
                    for i in 0..k {
                        if !outputs[i].constraint.contains('A') {
                            continue;
                        }
                        let t = inputs[i].2;
                        let mut lval = None;
                        for prev in b.instrs[..pos].iter().rev() {
                            if let InstrKind::Store { ptr, val } = &prev.kind {
                                if *ptr == t {
                                    if let Some(InstrKind::Load { ptr: lp }) =
                                        kind_by_id.get(&val.0)
                                    {
                                        lval = Some(*lp);
                                    }
                                    break;
                                }
                            }
                        }
                        let Some(lp) = lval else { continue };
                        self.a_lvalue.insert((ins.id.0, i), lp);
                        extra_uses.entry(ins.id.0).or_default().push(lp);
                        let mut load_from_t: Vec<u32> = Vec::new();
                        for nxt in &b.instrs[pos + 1..] {
                            match &nxt.kind {
                                InstrKind::Load { ptr } if *ptr == t => {
                                    load_from_t.push(nxt.id.0);
                                }
                                InstrKind::Store { ptr, val }
                                    if *ptr == lp && load_from_t.iter().any(|x| *x == val.0) =>
                                {
                                    self.skip_instrs.insert(nxt.id.0);
                                    break;
                                }
                                _ => {}
                            }
                        }
                    }
                    for (j, inp) in inputs[k..].iter().enumerate() {
                        if inp.0.contains('A') && !inp.0.contains('m') {
                            if let Some(InstrKind::Load { ptr }) = kind_by_id.get(&(inp.2).0) {
                                self.a_lvalue.insert((ins.id.0, k + j), *ptr);
                                extra_uses.entry(ins.id.0).or_default().push(*ptr);
                            }
                        }
                    }
                }
            }
        }

        // Value types, home layouts, alloca storage, and definition blocks.
        let mut layouts: Vec<(u32, usize, usize)> = Vec::new();
        let mut def_block_of: HashMap<u32, usize> = HashMap::new();
        for i in 0..self.params.len() {
            let ty = self.params[i].clone();
            self.val_types.insert(i as u32, ty.clone());
            let (sz, al) = self.value_home_layout(&ty);
            self.home_sizes.insert(i as u32, sz);
            layouts.push((i as u32, sz, al));
            def_block_of.insert(i as u32, entry_idx);
        }
        for (bi, b) in blocks.iter().enumerate() {
            for ins in &b.instrs {
                self.val_types.insert(ins.id.0, ins.ty.clone());
                def_block_of.insert(ins.id.0, bi);
                if let InstrKind::ConstInt(v) = &ins.kind {
                    self.const_ints.insert(ins.id.0, *v as i64);
                }
                if let InstrKind::Alloca { count: None } = &ins.kind {
                    let pointee = match &ins.ty.kind {
                        TypeKind::Pointer(p) => (**p).clone(),
                        _ => Type::void(),
                    };
                    let psz = size_of(&pointee, self.model, self.structs)
                        .unwrap_or(8)
                        .max(1);
                    let pal = align_of(&pointee, self.model, self.structs)
                        .min(16)
                        .max(1);
                    let storage = self.alloc_object(psz, pal);
                    self.alloca_storage.insert(ins.id.0, storage);
                }
                if ins.ty.is_void() {
                    continue;
                }
                let (sz, al) = self.value_home_layout(&ins.ty);
                self.home_sizes.insert(ins.id.0, sz);
                layouts.push((ins.id.0, sz, al));
            }
        }
        let mut colorable: Vec<u32> = Vec::new();
        for &(id, sz, al) in &layouts {
            let known = def_block_of.contains_key(&id) || (id as usize) < self.params.len();
            if sz == 8 && known && !pinned.contains(&id) {
                colorable.push(id);
            } else {
                let off = self.alloc_object(sz, al);
                self.homes.insert(id, off);
            }
        }
        let mut returns_twice_calls = HashSet::new();
        for b in &blocks {
            for ins in &b.instrs {
                if let InstrKind::Call { callee, .. } = &ins.kind {
                    if self.val_type(*callee).is_returns_twice_func() {
                        returns_twice_calls.insert(ins.id.0);
                    }
                }
            }
        }
        let colors = color_value_homes(
            &blocks,
            &colorable,
            &def_block_of,
            &extra_uses,
            self.params.len(),
            entry_idx,
            &returns_twice_calls,
        );
        if !colorable.is_empty() {
            let num_colors = colors.iter().copied().max().unwrap_or(0) + 1;
            let base = self.alloc_object(num_colors * 8, 8);
            for (i, &vid) in colorable.iter().enumerate() {
                let off = base + (colors[i] * 8) as i64;
                self.homes.insert(vid, off);
            }
        }

        // Phi staging slots: max sum per target block.
        let mut max_phi_total = 0usize;
        let mut phi_descs: Vec<(u32, Vec<(u32, usize)>)> = Vec::new();
        for b in &blocks {
            let mut cum = 0usize;
            let mut v = Vec::new();
            for ins in &b.instrs {
                if matches!(ins.kind, InstrKind::Phi { .. }) {
                    let len = *self.home_sizes.get(&ins.id.0).unwrap_or(&8);
                    v.push((ins.id.0, cum));
                    cum += align_up(len, 8);
                }
            }
            if cum > max_phi_total {
                max_phi_total = cum;
            }
            if !v.is_empty() {
                phi_descs.push((b.id.0, v));
            }
        }
        if max_phi_total > 0 {
            let base = self.alloc_object(align_up(max_phi_total, 8), 8);
            self.phi_stage_base = base;
            for (bid, list) in phi_descs {
                let mut v = Vec::new();
                for (phi_id, cum) in list {
                    let len = *self.home_sizes.get(&phi_id).unwrap_or(&8);
                    v.push((phi_id, base + cum as i64, len));
                }
                self.phi_stage_slots.insert(bid, v);
            }
        }

        let total_frame = align_up(va_size + self.frame_cursor, 16);
        let restore_disp = total_frame - va_size;

        // Function directives and label.
        let f_section = if let Some(s) = &self.f.section {
            Some(s.clone())
        } else if self.opts.function_sections {
            Some(format!(".text.{}", self.f.name))
        } else {
            None
        };
        if let Some(s) = f_section {
            self.w(&section_directive_for(&s, crate::elf::SHF_ALLOC | crate::elf::SHF_EXECINSTR, false).trim_end());
        } else {
            self.w("\t.text");
        }
        emit_sym_directives_func(&mut self.out, self.f);
        self.w("\t.p2align 2");
        self.w(&format!("{}:", self.f.name));

        // Prologue.
        if total_frame <= 2047 {
            self.w(&format!("\taddi sp, sp, -{}", total_frame));
        } else {
            self.w(&format!("\tli t0, {}", total_frame));
            self.w("\tsub sp, sp, t0");
        }
        if restore_disp == 0 {
            self.w("\tmv t1, sp");
        } else if restore_disp <= 2047 {
            self.w(&format!("\taddi t1, sp, {}", restore_disp));
        } else {
            self.w(&format!("\tli t1, {}", restore_disp));
            self.w("\tadd t1, sp, t1");
        }
        self.w("\tsd ra, -8(t1)");
        self.w("\tsd s0, -16(t1)");
        self.w("\tmv s0, t1");

        if va_size > 0 {
            for r in 0..8 {
                self.w(&format!("\tsd a{}, {}(s0)", r, r * 8));
            }
        }
        if let Some(so) = self.sret_off {
            self.mem_op("sd", "a0", "s0", so);
        }
        // Home parameters.
        for (i, arg) in pcls.args.iter().enumerate() {
            let home = self.home_off(ValueId(i as u32));
            for p in &arg.pieces {
                self.home_param_piece(p, home);
            }
        }

        // Emit blocks.
        for b in &blocks {
            self.cur_block = b.id;
            self.w(&format!("{}:", self.block_label(b.id)));
            for ins in &b.instrs {
                if matches!(ins.kind, InstrKind::Phi { .. }) {
                    continue;
                }
                self.gen_instr(ins)?;
            }
            self.emit_terminator(b)?;
            // Ensure the function body does not fall through into the next
            // function if the terminator was Unreachable without an explicit
            // instruction.
            if matches!(b.term, Terminator::Unreachable) {
                self.w("\tunimp");
            }
        }
        self.w(&format!("\t.size {}, .-{}", self.f.name, self.f.name));
        Ok(())
    }

    fn home_param_piece(&mut self, p: &Piece, home: i64) {
        match p {
            Piece::GpScalar { loc, src_off, size, .. } => match loc {
                Loc::Gp(r) => {
                    let reg = format!("a{}", r);
                    self.store_raw_off(&reg, home + *src_off as i64, (*size).min(8));
                }
                Loc::Stack(soff) => {
                    self.mem_op("ld", "t0", "s0", self.va_size as i64 + *soff as i64);
                    self.mem_op("sd", "t0", "s0", home);
                }
                Loc::Fp(_) => {}
            },
            Piece::FpScalar { loc, src_off, size } => {
                if let Loc::Fp(r) = loc {
                    let f = format!("fa{}", r);
                    let off = home + *src_off as i64;
                    let op = if *size == 4 { "fsw" } else { "fsd" };
                    self.mem_op(op, &f, "s0", off);
                }
            }
            Piece::Chunk { loc, src_off, len } => match loc {
                Loc::Gp(r) => {
                    let reg = format!("a{}", r);
                    self.store_raw_off(&reg, home + *src_off as i64, *len);
                }
                Loc::Stack(soff) => {
                    let addr = self.va_size as i64 + *soff as i64;
                    self.emit_addr("t0", "s0", addr);
                    self.load_bytes_from_ptr_to_home("t0", home + *src_off as i64, *len);
                }
                Loc::Fp(_) => {}
            },
            Piece::ByRef { loc, size, dynamic } => {
                match loc {
                    Loc::Gp(r) => {
                        let reg = format!("a{}", r);
                        self.w(&format!("\tmv t0, {}", reg));
                    }
                    Loc::Stack(soff) => {
                        self.mem_op("ld", "t0", "s0", self.va_size as i64 + *soff as i64);
                    }
                    Loc::Fp(_) => {}
                }
                if !*dynamic && *size > 0 {
                    self.load_bytes_from_ptr_to_home("t0", home, *size);
                }
            }
        }
    }

    /// Copy `len` bytes from [ptr_reg] into home+off using only t regs.
    fn load_bytes_from_ptr_to_home(&mut self, ptr_reg: &str, home_off: i64, len: usize) {
        // dest pointer in t1
        self.emit_addr("t1", "s0", home_off);
        self.memcpy_addr_const("t1", ptr_reg, len);
    }

    fn emit_phi_edge(&mut self, from: BlockId, to: BlockId) {
        let slots = match self.phi_stage_slots.get(&to.0) {
            Some(s) => s.clone(),
            None => return,
        };
        // Find incoming values for this edge.
        let target_block = self
            .f
            .blocks
            .iter()
            .find(|b| b.id == to)
            .cloned();
        let Some(tb) = target_block else {
            return;
        };
        let mut pairs: Vec<(u32, i64, usize, ValueId)> = Vec::new();
        for ins in &tb.instrs {
            if let InstrKind::Phi { incoming } = &ins.kind {
                if let Some((src, _)) = incoming.iter().find(|(_, b)| *b == from) {
                    let slot = slots.iter().find(|(pid, _, _)| *pid == ins.id.0);
                    if let Some((_, soff, len)) = slot {
                        pairs.push((ins.id.0, *soff, *len, *src));
                    }
                }
            }
        }
        if pairs.is_empty() {
            return;
        }
        // Phase 1: sources -> staging
        for (_, soff, len, src) in &pairs {
            if self.has_home(*src) {
                self.copy_home_bytes(*soff, self.home_off(*src), *len);
            } else {
                // constant without home shouldn't happen in this backend
                self.w("\tli t2, 0");
                self.store_raw_off("t2", *soff, (*len).min(8));
            }
        }
        // Phase 2: staging -> phi homes
        for (pid, soff, len, _) in &pairs {
            let dst = self.home_off(ValueId(*pid));
            self.copy_home_bytes(dst, *soff, *len);
        }
    }

    fn emit_terminator(&mut self, b: &Block) -> Result<(), String> {
        match &b.term {
            Terminator::Br(t) => {
                self.emit_phi_edge(b.id, *t);
                self.w(&format!("\tj {}", self.block_label(*t)));
            }
            Terminator::CondBr { cond, t, f } => {
                self.load_int_val("t0", *cond);
                let cont = self.new_label("condc");
                let edge_t = self.new_label("edget");
                let edge_f = self.new_label("edgef");
                self.w(&format!("\tbnez t0, {}", cont));
                self.w(&format!("\tj {}", edge_f));
                self.w(&format!("{}:", cont));
                self.w(&format!("\tj {}", edge_t));
                self.w(&format!("{}:", edge_t));
                self.emit_phi_edge(b.id, *t);
                self.w(&format!("\tj {}", self.block_label(*t)));
                self.w(&format!("{}:", edge_f));
                self.emit_phi_edge(b.id, *f);
                self.w(&format!("\tj {}", self.block_label(*f)));
            }
            Terminator::Switch { val, default, cases } => {
                self.load_int_val("t0", *val);
                // Collect unique targets preserving order.
                let mut targets: Vec<BlockId> = Vec::new();
                let mut push = |t: BlockId, v: &mut Vec<BlockId>| {
                    if !v.contains(&t) {
                        v.push(t);
                    }
                };
                for (_, t) in cases {
                    push(*t, &mut targets);
                }
                push(*default, &mut targets);
                let mut edge_labels: HashMap<BlockId, String> = HashMap::new();
                for t in &targets {
                    let l = self.new_label("swedge");
                    edge_labels.insert(*t, l);
                }
                let mut case_idx = 0usize;
                for (c, t) in cases {
                    let c64 = *c as i64;
                    if *c != c64 as i128 {
                        continue;
                    }
                    self.w(&format!("\tli t1, {}", c64));
                    let next = self.new_label("swnext");
                    self.w(&format!("\tbne t0, t1, {}", next));
                    self.w(&format!("\tj {}", edge_labels[t]));
                    self.w(&format!("{}:", next));
                    case_idx += 1;
                }
                let _ = case_idx;
                self.w(&format!("\tj {}", edge_labels[default]));
                for t in &targets {
                    self.w(&format!("{}:", edge_labels[t]));
                    self.emit_phi_edge(b.id, *t);
                    self.w(&format!("\tj {}", self.block_label(*t)));
                }
            }
            Terminator::Ret(v) => {
                self.emit_return(*v)?;
                self.w("\tld ra, -8(s0)");
                // Load saved caller s0 into scratch BEFORE restoring sp.
                // The saved s0 slot (s0 - 16) lies below the restored entry_sp
                // (s0 + va_size); an interrupt between restoring sp and loading
                // s0 would push pt_regs over that slot (PT_CAUSE at entry_sp-16
                // for a timer interrupt = 0x8000000000000005), corrupting s0.
                self.w("\tld t0, -16(s0)");
                // s0 = entry_sp - va_size, so entry_sp = s0 + va_size.
                if self.va_size == 0 {
                    self.w("\tmv sp, s0");
                } else if self.va_size <= 2047 {
                    self.w(&format!("\taddi sp, s0, {}", self.va_size));
                } else {
                    self.w(&format!("\tli t1, {}", self.va_size));
                    self.w("\tadd sp, s0, t1");
                }
                self.w("\tmv s0, t0");
                self.w("\tret");
            }
            Terminator::Unreachable => {
                // emitted by caller after this
            }
        }
        Ok(())
    }

    fn emit_return(&mut self, v: Option<ValueId>) -> Result<(), String> {
        if self.ret_class.hidden {
            let so = self.sret_off.unwrap_or(-8);
            if let Some(src) = v {
                self.mem_op("ld", "t0", "s0", so);
                self.emit_addr("t1", "s0", self.home_off(src));
                let sz = self.ret_class.size;
                // Copy from value home (t1) to destination pointer (t0).
                self.memcpy_to_ptr("t0", "t1", sz);
            }
            // Return the destination pointer in a0.
            self.mem_op("ld", "a0", "s0", so);
            return Ok(());
        }
        if let Some(src) = v {
            let pieces = self.ret_class.pieces.clone();
            for p in &pieces {
                match p {
                    Piece::GpScalar { loc, src_off, size, signed } => {
                        if let Loc::Gp(r) = loc {
                            let reg = format!("a{}", r);
                            let off = self.home_off(src) + *src_off as i64;
                            // ABI canonical extension (4-byte values sign-extended).
                            if *size == 4 {
                                self.load_int_off(&reg, off, 4, true);
                            } else {
                                self.load_int_off(&reg, off, *size, *signed);
                            }
                        }
                    }
                    Piece::FpScalar { loc, src_off, size } => {
                        if let Loc::Fp(r) = loc {
                            let off = self.home_off(src) + *src_off as i64;
                            let f = format!("fa{}", r);
                            if *size == 4 {
                                self.mem_op("flw", &f, "s0", off);
                            } else {
                                self.mem_op("fld", &f, "s0", off);
                            }
                        }
                    }
                    Piece::Chunk { loc, src_off, len } => {
                        if let Loc::Gp(r) = loc {
                            let reg = format!("a{}", r);
                            self.load_raw_off(&reg, self.home_off(src) + *src_off as i64, *len);
                        }
                    }
                    Piece::ByRef { .. } => {}
                }
            }
        }
        Ok(())
    }

    /// Copy `len` bytes from address in src_ptr to address in dst_ptr.
    /// Uses t3/t4/t5 scratch, preserves src_ptr/dst_ptr.
    fn memcpy_to_ptr(&mut self, dst_ptr: &str, src_ptr: &str, len: usize) {
        if len <= 64 {
            let mut off = 0usize;
            while off + 8 <= len {
                self.w(&format!("\tld t3, {}({})", off, src_ptr));
                self.w(&format!("\tsd t3, {}({})", off, dst_ptr));
                off += 8;
            }
            if off < len {
                let rem = len - off;
                match rem {
                    1 | 2 | 4 => {
                        let (lop, sop) = match rem {
                            1 => ("lbu", "sb"),
                            2 => ("lhu", "sh"),
                            _ => ("lwu", "sw"),
                        };
                        self.w(&format!("\t{} t3, {}({})", lop, off, src_ptr));
                        self.w(&format!("\t{} t3, {}({})", sop, off, dst_ptr));
                    }
                    _ => {
                        for i in 0..rem {
                            self.w(&format!("\tlbu t3, {}({})", off + i, src_ptr));
                            self.w(&format!("\tsb t3, {}({})", off + i, dst_ptr));
                        }
                    }
                }
            }
        } else {
            self.w(&format!("\tmv t3, {}", src_ptr));
            self.w(&format!("\tmv t4, {}", dst_ptr));
            self.w(&format!("\tli t5, {}", len));
            let lp = self.new_label("mcp");
            let done = self.new_label("mcpd");
            self.w(&format!("{}:", lp));
            self.w(&format!("\tbeqz t5, {}", done));
            self.w("\tlbu t2, 0(t3)");
            self.w("\tsb t2, 0(t4)");
            self.w("\taddi t3, t3, 1");
            self.w("\taddi t4, t4, 1");
            self.w("\taddi t5, t5, -1");
            self.w(&format!("\tj {}", lp));
            self.w(&format!("{}:", done));
        }
    }

    fn load_addr_of_home(&mut self, rd: &str, home_off: i64) {
        self.emit_addr(rd, "s0", home_off);
    }

    // -----------------------------------------------------------------------
    // Instruction lowering
    // -----------------------------------------------------------------------

    fn gen_instr(&mut self, ins: &Instr) -> Result<(), String> {
        let id = ins.id;
        let rty = ins.ty.clone();
        if self.skip_instrs.contains(&id.0) {
            return Ok(());
        }
        match &ins.kind {
            InstrKind::ConstInt(v) => {
                if is_agg(&rty) || rty.is_vector {
                    // unlikely
                    self.zero_home(id);
                    return Ok(());
                }
                if self.satp_unsafe.contains(&id.0) && self.ty_size(&rty) <= 8 {
                    // Reads are rematerialized in load_int_val; keep the
                    // temporary-MMU window free of frame stores.
                    return Ok(());
                }
                if self.ty_size(&rty) > 8 {
                    let u = *v as u128;
                    let lo = u as u64 as i64;
                    let hi = (u >> 64) as u64 as i64;
                    self.w(&format!("\tli t0, {}", lo));
                    self.mem_op("sd", "t0", "s0", self.home_off(id));
                    self.w(&format!("\tli t0, {}", hi));
                    self.mem_op("sd", "t0", "s0", self.home_off(id) + 8);
                } else {
                    self.w(&format!("\tli t0, {}", *v as i64));
                    self.store_int_home(id, "t0");
                }
            }
            InstrKind::ConstFloat(f) => {
                let bits = float_bits(&rty).unwrap_or(64);
                if bits == 32 {
                    let b = (*f as f32).to_bits() as i64;
                    self.w(&format!("\tli t0, {}", b));
                    self.mem_op("sw", "t0", "s0", self.home_off(id));
                } else if bits == 80 {
                    let bytes = f64_to_f128_bytes(*f);
                    let lo = u64::from_le_bytes(bytes[..8].try_into().unwrap()) as i64;
                    let hi = u64::from_le_bytes(bytes[8..].try_into().unwrap()) as i64;
                    self.w(&format!("\tli t0, {}", lo));
                    self.mem_op("sd", "t0", "s0", self.home_off(id));
                    self.w(&format!("\tli t0, {}", hi));
                    self.mem_op("sd", "t0", "s0", self.home_off(id) + 8);
                } else {
                    let b = f.to_bits() as i64;
                    self.w(&format!("\tli t0, {}", b));
                    self.mem_op("sd", "t0", "s0", self.home_off(id));
                }
            }
            InstrKind::ConstGlobal(name, add) => {
                if name.starts_with("@builtin.") {
                    self.zero_home(id);
                } else {
                    self.emit_la_sym("t0", name, *add);
                    self.store_int_home(id, "t0");
                }
            }
            InstrKind::ConstReg(name) => {
                let regname = match name.as_str() {
                    "rsp" => "sp",
                    "rbp" => "s0",
                    "r10" => "s1",
                    other => other,
                };
                let Some(xn) = crate::riscv64::isa::xreg(regname) else {
                    return Err(format!("riscv64: unsupported register-asm register '{}'", name));
                };
                let rn = crate::riscv64::isa::xreg_name(xn);
                self.w(&format!("\tmv t0, {}", rn));
                self.store_int_home(id, "t0");
            }
            InstrKind::ConstBlockAddr(fname, label) => {
                let sym = resolve_block_addr(&self.module.functions, fname, label);
                self.emit_la_sym("t0", &sym, 0);
                self.store_int_home(id, "t0");
            }
            InstrKind::Undef => self.zero_home(id),
            InstrKind::BinOp(op, a, b) => self.gen_binop(*op, *a, *b, id, &rty)?,
            InstrKind::UnOp(op, a) => self.gen_unop(*op, *a, id, &rty)?,
            InstrKind::Cast(kind, a) => self.gen_cast(*kind, *a, id, &rty)?,
            InstrKind::Load { ptr } => self.gen_load(*ptr, id, &rty)?,
            InstrKind::Store { ptr, val } => self.gen_store(*ptr, *val)?,
            InstrKind::PtrAdd(a, b) => {
                self.load_int_val("t0", *a);
                self.load_int_val("t1", *b);
                self.w("\tadd t0, t0, t1");
                self.store_int_home(id, "t0");
            }
            InstrKind::Call { callee, args, sizes, tail, chain } => {
                let _ = (tail, chain);
                self.gen_call(ins, *callee, args, sizes)?;
            }
            InstrKind::Phi { .. } => {}
            InstrKind::Alloca { count } => {
                match count {
                    None => {
                        if !self.satp_unsafe.contains(&id.0) {
                            if let Some(st) = self.alloca_storage.get(&id.0).copied() {
                                self.emit_addr("t0", "s0", st);
                            } else {
                                self.emit_addr("t0", "s0", self.home_off(id));
                            }
                            self.store_int_home(id, "t0");
                        }
                    }
                    Some(cv) => {
                        let elem = match &rty.kind {
                            TypeKind::Pointer(p) => (**p).clone(),
                            _ => Type::void(),
                        };
                        let esz = size_of(&elem, self.model, self.structs).unwrap_or(1).max(1);
                        self.load_int_val("t0", *cv);
                        if esz != 1 {
                            self.w(&format!("\tli t1, {}", esz));
                            self.w("\tmul t0, t0, t1");
                        }
                        self.w("\taddi t0, t0, 15");
                        self.w("\tandi t0, t0, -16");
                        self.w("\tsub sp, sp, t0");
                        self.w("\tmv t0, sp");
                        self.store_int_home(id, "t0");
                    }
                }
            }
            InstrKind::Select { cond, a, b } => {
                self.load_int_val("t0", *cond);
                let cont = self.new_label("selc");
                let bl = self.new_label("selb");
                let el = self.new_label("sele");
                self.w(&format!("\tbnez t0, {}", cont));
                self.w(&format!("\tj {}", bl));
                self.w(&format!("{}:", cont));
                self.emit_copy_home(*a, id);
                self.w(&format!("\tj {}", el));
                self.w(&format!("{}:", bl));
                self.emit_copy_home(*b, id);
                self.w(&format!("{}:", el));
            }
            InstrKind::VaStart { ap, last_param } => {
                // ap is a pointer value pointing at the va_list variable.
                self.load_int_val("t0", *ap);
                let named_tys: Vec<Type> = self
                    .params
                    .iter()
                    .take((*last_param + 1).min(self.params.len()))
                    .cloned()
                    .collect();
                let init_gp = if self.ret_class.hidden { 1 } else { 0 };
                let cls = classify_args(
                    &named_tys,
                    self.model,
                    self.structs,
                    self.variadic,
                    named_tys.len(),
                    init_gp,
                    &vec![false; named_tys.len()],
                    self.float_abi,
                );
                let gp_used = cls.gp_used.min(8);
                let off = (gp_used * 8) as i64;
                self.emit_addr("t1", "s0", off);
                self.w("\tsd t1, 0(t0)");
            }
            InstrKind::VaCopy { dst, src } => {
                self.load_int_val("t0", *dst);
                self.load_int_val("t1", *src);
                self.w("\tld t2, 0(t1)");
                self.w("\tsd t2, 0(t0)");
            }
            InstrKind::VaEnd { .. } => {}
            InstrKind::VaArg { ap, size } => {
                self.gen_vaarg(*ap, id, &rty, *size)?;
            }
            InstrKind::SaveRsp { slot } => {
                self.load_int_val("t0", *slot);
                self.w("\tsd sp, 0(t0)");
            }
            InstrKind::RestoreRsp { slot } => {
                self.load_int_val("t0", *slot);
                self.w("\tld t1, 0(t0)");
                let done = self.new_label("rspok");
                self.w(&format!("\tbeqz t1, {}", done));
                self.w("\tmv sp, t1");
                self.w(&format!("{}:", done));
            }
            InstrKind::AggCopyFromValue { dst, src, size } => {
                self.load_int_val("t0", *dst);
                self.emit_addr("t1", "s0", self.home_off(*src));
                match size {
                    Some(sv) => {
                        self.load_int_val("t2", *sv);
                        self.memcpy_addr_dyn("t0", "t1", "t2");
                    }
                    None => {
                        let sz = self.ty_size(&rty);
                        self.memcpy_to_ptr("t0", "t1", sz);
                    }
                }
            }
            InstrKind::AtomicLoad { ptr, order } => {
                self.load_int_val("t0", *ptr);
                let sz = self.ty_size(&rty).min(8).max(1);
                let (lop, signed) = match sz {
                    1 => ("lbu", false),
                    2 => ("lhu", false),
                    4 => ("lw", true),
                    _ => ("ld", true),
                };
                self.w(&format!("\t{} t1, 0(t0)", lop));
                self.store_int_home(id, "t1");
                if matches!(order, AtomicOrder::Acquire | AtomicOrder::SeqCst) {
                    self.w("\tfence r, r");
                }
                if matches!(order, AtomicOrder::SeqCst) {
                    self.w("\tfence rw, rw");
                }
                let _ = signed;
            }
            InstrKind::AtomicStore { ptr, val, order } => {
                if matches!(order, AtomicOrder::Release | AtomicOrder::SeqCst) {
                    self.w("\tfence rw, w");
                }
                if matches!(order, AtomicOrder::SeqCst) {
                    self.w("\tfence rw, rw");
                }
                self.load_int_val("t0", *ptr);
                let vty = self.val_type(*val);
                let sz = self.ty_size(&vty).min(8).max(1);
                self.load_int_val("t1", *val);
                let sop = match sz {
                    1 => "sb",
                    2 => "sh",
                    4 => "sw",
                    _ => "sd",
                };
                self.w(&format!("\t{} t1, 0(t0)", sop));
                if matches!(order, AtomicOrder::SeqCst) {
                    self.w("\tfence rw, rw");
                }
            }
            InstrKind::AtomicRmw { op, ptr, val, order } => {
                self.gen_atomic_rmw(*op, *ptr, *val, id, &rty, *order)?;
            }
            InstrKind::AtomicCmpXchg { ptr, expected_ptr, new_val, order } => {
                self.gen_atomic_cmpxchg(*ptr, *expected_ptr, *new_val, id, &rty, *order)?;
            }
            InstrKind::Fence { order } => {
                if !matches!(order, AtomicOrder::Relaxed) {
                    self.w("\tfence iorw, iorw");
                }
            }
            InstrKind::InlineAsm { template, outputs, inputs, clobbers, volatile_, targets } => {
                let a_lvals: HashMap<usize, ValueId> = self
                    .a_lvalue
                    .iter()
                    .filter_map(|((aid, idx), v)| {
                        if *aid == id.0 { Some((*idx, *v)) } else { None }
                    })
                    .collect();
                self.gen_inline_asm(template, outputs, inputs, clobbers, targets, &a_lvals)?;
                let _ = volatile_;
            }
        }
        Ok(())
    }

    fn load_scalar_for_compare(&mut self, rd: &str, v: ValueId) {
        self.load_int_val(rd, v);
    }

    fn is_i128(&self, ty: &Type) -> bool {
        matches!(ty.kind, TypeKind::Int { bits: 128, .. })
    }
    fn load_i128(&mut self, lo: &str, hi: &str, v: ValueId) {
        let off = self.home_off(v);
        self.mem_op("ld", lo, "s0", off);
        self.mem_op("ld", hi, "s0", off + 8);
    }
    fn store_i128(&mut self, id: ValueId, lo: &str, hi: &str) {
        let off = self.home_off(id);
        self.mem_op("sd", lo, "s0", off);
        self.mem_op("sd", hi, "s0", off + 8);
    }

    fn gen_binop_128(&mut self, op: BinOp, a: ValueId, b: ValueId, id: ValueId, rty: &Type, aty: &Type, bty: &Type) -> Result<(), String> {
        let signed = if self.is_i128(&norm_ty(aty, self.structs)) {
            signed_ty(&norm_ty(aty, self.structs), self.structs)
        } else {
            signed_ty(&norm_ty(rty, self.structs), self.structs)
        };
        match op {
            BinOp::Add | BinOp::Sub => {
                self.load_i128("t0", "t1", a);
                self.load_i128("t2", "t3", b);
                if op == BinOp::Add {
                    self.w("\tadd t4, t0, t2");
                    self.w("\tsltu t5, t4, t0");
                    self.w("\tadd t1, t1, t3");
                    self.w("\tadd t1, t1, t5");
                } else {
                    self.w("\tsub t4, t0, t2");
                    self.w("\tsltu t5, t0, t2");
                    self.w("\tsub t1, t1, t3");
                    self.w("\tsub t1, t1, t5");
                }
                self.store_i128(id, "t4", "t1");
            }
            BinOp::Mul => {
                self.load_i128("t0", "t1", a);
                self.load_i128("t2", "t3", b);
                self.w("\tmul t4, t0, t2");
                self.w("\tmulhu t5, t0, t2");
                self.w("\tmul t6, t0, t3");
                self.w("\tadd t5, t5, t6");
                self.w("\tmul t6, t1, t2");
                self.w("\tadd t5, t5, t6");
                self.store_i128(id, "t4", "t5");
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                self.load_i128("t0", "t1", a);
                self.load_i128("t2", "t3", b);
                let ins = match op {
                    BinOp::BitAnd => "and",
                    BinOp::BitOr => "or",
                    _ => "xor",
                };
                self.w(&format!("\t{} t4, t0, t2", ins));
                self.w(&format!("\t{} t5, t1, t3", ins));
                self.store_i128(id, "t4", "t5");
            }
            BinOp::Shl => {
                self.load_i128("t0", "t1", a);
                self.load_int_val("t6", b);
                let done = self.new_label("shld");
                let lt64 = self.new_label("shll");
                self.w(&format!("\tbeqz t6, {}", done));
                self.w("\tli t5, 64");
                self.w(&format!("\tbltu t6, t5, {}", lt64));
                self.w("\tsub t5, t6, t5");
                self.w("\tsll t1, t0, t5");
                self.w("\tli t0, 0");
                self.w(&format!("\tj {}", done));
                self.w(&format!("{}:", lt64));
                self.w("\tsll t2, t1, t6");
                self.w("\tli t5, 64");
                self.w("\tsub t5, t5, t6");
                self.w("\tsrl t4, t0, t5");
                self.w("\tor t1, t2, t4");
                self.w("\tsll t0, t0, t6");
                self.w(&format!("{}:", done));
                self.store_i128(id, "t0", "t1");
            }
            BinOp::Shr => {
                self.load_i128("t0", "t1", a);
                self.load_int_val("t6", b);
                let done = self.new_label("shrd");
                let lt64 = self.new_label("shrl");
                self.w(&format!("\tbeqz t6, {}", done));
                self.w("\tli t5, 64");
                self.w(&format!("\tbltu t6, t5, {}", lt64));
                self.w("\tsub t5, t6, t5");
                if signed {
                    self.w("\tsra t0, t1, t5");
                    self.w("\tsrai t1, t1, 63");
                } else {
                    self.w("\tsrl t0, t1, t5");
                    self.w("\tli t1, 0");
                }
                self.w(&format!("\tj {}", done));
                self.w(&format!("{}:", lt64));
                self.w("\tli t5, 64");
                self.w("\tsub t5, t5, t6");
                self.w("\tsll t4, t1, t5");
                self.w("\tsrl t3, t0, t6");
                if signed {
                    self.w("\tsra t2, t1, t6");
                } else {
                    self.w("\tsrl t2, t1, t6");
                }
                self.w("\tor t0, t3, t4");
                self.w("\tmv t1, t2");
                self.w(&format!("{}:", done));
                self.store_i128(id, "t0", "t1");
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge => {
                self.load_i128("t0", "t1", a);
                self.load_i128("t2", "t3", b);
                match op {
                    BinOp::Eq => {
                        self.w("\txor t4, t0, t2");
                        self.w("\txor t5, t1, t3");
                        self.w("\tor t4, t4, t5");
                        self.w("\tsltiu t0, t4, 1");
                    }
                    BinOp::Ne => {
                        self.w("\txor t4, t0, t2");
                        self.w("\txor t5, t1, t3");
                        self.w("\tor t4, t4, t5");
                        self.w("\tsltu t0, zero, t4");
                    }
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        // compute a < b into t4
                        let hi_cmp = if signed { "slt" } else { "sltu" };
                        self.w(&format!("\t{} t4, t1, t3", hi_cmp));
                        self.w("\txor t5, t1, t3");
                        self.w("\tsltiu t5, t5, 1");
                        self.w("\tsltu t6, t0, t2");
                        self.w("\tand t5, t5, t6");
                        self.w("\tor t4, t4, t5");
                        // compute b < a into t5
                        self.w(&format!("\t{} t5, t3, t1", hi_cmp));
                        self.w("\txor t6, t1, t3");
                        self.w("\tsltiu t6, t6, 1");
                        self.w("\tsltu a0, t2, t0");
                        self.w("\tand t6, t6, a0");
                        self.w("\tor t5, t5, t6");
                        match op {
                            BinOp::Lt => self.w("\tmv t0, t4"),
                            BinOp::Gt => self.w("\tmv t0, t5"),
                            BinOp::Le => {
                                self.w("\txori t0, t5, 1");
                            }
                            _ => {
                                self.w("\txori t0, t4, 1");
                            }
                        }
                    }
                    _ => unreachable!(),
                }
                self.store_int_home(id, "t0");
            }
            _ => {
                return Err("riscv64: unsupported __int128 operation".to_string());
            }
        }
        Ok(())
    }

    fn gen_binop(&mut self, op: BinOp, a: ValueId, b: ValueId, id: ValueId, rty: &Type) -> Result<(), String> {
        let aty = self.val_type(a);
        let bty = self.val_type(b);
        if self.is_i128(&aty) || self.is_i128(&bty) || self.is_i128(&norm_ty(rty, self.structs)) {
            return self.gen_binop_128(op, a, b, id, rty, &aty, &bty);
        }
        let fb_a = float_bits(&aty);
        let fb_b = float_bits(&bty);
        let fb_r = float_bits(rty);
        let any_float = matches!(fb_a, Some(32) | Some(64))
            || matches!(fb_b, Some(32) | Some(64))
            || matches!(fb_r, Some(32) | Some(64));
        if fb_a == Some(80) || fb_b == Some(80) || fb_r == Some(80) {
            return Err("riscv64: long double arithmetic is not implemented yet".to_string());
        }
        if any_float {
            let bits = if fb_a == Some(32) || fb_b == Some(32) || fb_r == Some(32) {
                32u32
            } else {
                64u32
            };
            match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                    self.load_fp_val("ft0", a, bits);
                    self.load_fp_val("ft1", b, bits);
                    let sfx = if bits == 32 { "s" } else { "d" };
                    let opn = match op {
                        BinOp::Add => "fadd",
                        BinOp::Sub => "fsub",
                        BinOp::Mul => "fmul",
                        _ => "fdiv",
                    };
                    self.w(&format!("\t{}.{} ft0, ft0, ft1", opn, sfx));
                    self.store_fp_home(id, "ft0", bits);
                }
                BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne => {
                    self.load_fp_val("ft0", a, bits);
                    self.load_fp_val("ft1", b, bits);
                    let sfx = if bits == 32 { "s" } else { "d" };
                    match op {
                        BinOp::Eq => self.w(&format!("\tfeq.{} t0, ft0, ft1", sfx)),
                        BinOp::Ne => {
                            self.w(&format!("\tfeq.{} t0, ft0, ft1", sfx));
                            self.w("\txori t0, t0, 1");
                        }
                        BinOp::Lt => self.w(&format!("\tflt.{} t0, ft0, ft1", sfx)),
                        BinOp::Le => self.w(&format!("\tfle.{} t0, ft0, ft1", sfx)),
                        BinOp::Gt => self.w(&format!("\tflt.{} t0, ft1, ft0", sfx)),
                        BinOp::Ge => self.w(&format!("\tfle.{} t0, ft1, ft0", sfx)),
                        _ => unreachable!(),
                    }
                    self.store_int_home(id, "t0");
                }
                _ => {
                    // fallback copy
                    self.emit_copy_home(a, id);
                }
            }
            return Ok(());
        }
        // Integer / pointer operations.
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                self.load_int_val("t0", a);
                self.load_int_val("t1", b);
                let ins = match op {
                    BinOp::Add => "add",
                    BinOp::Sub => "sub",
                    BinOp::Mul => "mul",
                    BinOp::BitAnd => "and",
                    BinOp::BitOr => "or",
                    _ => "xor",
                };
                self.w(&format!("\t{} t0, t0, t1", ins));
                self.store_int_home(id, "t0");
            }
            BinOp::Div | BinOp::Mod => {
                let signed = signed_ty(&norm_ty(rty, self.structs), self.structs)
                    || (rty.is_pointer() == false && aty.is_integer() && signed_ty(&norm_ty(&aty, self.structs), self.structs));
                let sz = self.ty_size(&norm_ty(rty, self.structs));
                let is32 = sz <= 4;
                let opn = match (op, signed, is32) {
                    (BinOp::Div, true, true) => "divw",
                    (BinOp::Div, false, true) => "divuw",
                    (BinOp::Div, true, false) => "div",
                    (BinOp::Div, false, false) => "divu",
                    (BinOp::Mod, true, true) => "remw",
                    (BinOp::Mod, false, true) => "remuw",
                    (BinOp::Mod, true, false) => "rem",
                    (BinOp::Mod, false, false) => "remu",
                    _ => unreachable!(),
                };
                self.load_int_val("t0", a);
                self.load_int_val("t1", b);
                self.w(&format!("\t{} t0, t0, t1", opn));
                if is32 && signed {
                    self.w("\tsext.w t0, t0");
                }
                self.store_int_home(id, "t0");
            }
            BinOp::Shl | BinOp::Shr => {
                let signed = signed_ty(&norm_ty(&aty, self.structs), self.structs);
                self.load_int_val("t0", a);
                self.load_int_val("t1", b);
                let opn = if op == BinOp::Shl {
                    "sll"
                } else if signed {
                    "sra"
                } else {
                    "srl"
                };
                self.w(&format!("\t{} t0, t0, t1", opn));
                // Truncate to 32 bits for 32-bit result types (our load of
                // the value later truncates, but keep division/shift results
                // canonical in low bits regardless).
                self.store_int_home(id, "t0");
            }
            BinOp::LogAnd | BinOp::LogOr => {
                self.load_int_val("t0", a);
                self.load_int_val("t1", b);
                self.w("\tsnez t0, t0");
                self.w("\tsnez t1, t1");
                if op == BinOp::LogAnd {
                    self.w("\tand t0, t0, t1");
                } else {
                    self.w("\tor t0, t0, t1");
                }
                self.store_int_home(id, "t0");
            }
            BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne => {
                let signed = signed_ty(&norm_ty(&aty, self.structs), self.structs)
                    || (aty.is_integer() && signed_ty(&norm_ty(&aty, self.structs), self.structs));
                self.load_int_val("t0", a);
                self.load_int_val("t1", b);
                match op {
                    BinOp::Eq => {
                        self.w("\txor t0, t0, t1");
                        self.w("\tsltiu t0, t0, 1");
                    }
                    BinOp::Ne => {
                        self.w("\txor t0, t0, t1");
                        self.w("\tsltu t0, zero, t0");
                    }
                    BinOp::Lt => {
                        self.w(&format!("\t{} t0, t0, t1", if signed { "slt" } else { "sltu" }));
                    }
                    BinOp::Gt => {
                        self.w(&format!("\t{} t0, t1, t0", if signed { "slt" } else { "sltu" }));
                    }
                    BinOp::Le => {
                        self.w(&format!("\t{} t0, t1, t0", if signed { "slt" } else { "sltu" }));
                        self.w("\txori t0, t0, 1");
                    }
                    BinOp::Ge => {
                        self.w(&format!("\t{} t0, t0, t1", if signed { "slt" } else { "sltu" }));
                        self.w("\txori t0, t0, 1");
                    }
                    _ => unreachable!(),
                }
                self.store_int_home(id, "t0");
            }
        }
        Ok(())
    }

    fn gen_unop(&mut self, op: UnOp, a: ValueId, id: ValueId, rty: &Type) -> Result<(), String> {
        let aty0 = self.val_type(a);
        if self.is_i128(&norm_ty(&aty0, self.structs)) || self.is_i128(&norm_ty(rty, self.structs)) {
            match op {
                UnOp::Neg => {
                    self.load_i128("t0", "t1", a);
                    self.w("\tneg t2, t0");
                    self.w("\tsltu t3, zero, t0");
                    self.w("\tnot t1, t1");
                    self.w("\tadd t1, t1, t3");
                    self.store_i128(id, "t2", "t1");
                }
                UnOp::Pos => self.emit_copy_home(a, id),
                UnOp::BitNot => {
                    self.load_i128("t0", "t1", a);
                    self.w("\tnot t4, t0");
                    self.w("\tnot t5, t1");
                    self.store_i128(id, "t4", "t5");
                }
                UnOp::Not => {
                    self.load_i128("t0", "t1", a);
                    self.w("\tor t2, t0, t1");
                    self.w("\tseqz t0, t2");
                    self.store_int_home(id, "t0");
                }
                other => {
                    return Err(format!("riscv64: unexpected IR unary op {:?} on __int128", other));
                }
            }
            return Ok(());
        }
        match op {
            UnOp::Neg => {
                if let Some(bits) = float_bits(rty) {
                    if bits == 32 {
                        let off = self.home_off(a);
                        self.mem_op("lwu", "t0", "s0", off);
                        self.w("\tli t1, 2147483648");
                        self.w("\txor t0, t0, t1");
                        self.mem_op("sw", "t0", "s0", self.home_off(id));
                    } else if bits == 64 {
                        let off = self.home_off(a);
                        self.mem_op("ld", "t0", "s0", off);
                        self.w("\tli t1, -9223372036854775808");
                        self.w("\txor t0, t0, t1");
                        self.mem_op("sd", "t0", "s0", self.home_off(id));
                    } else {
                        return Err("riscv64: long double negation is not implemented yet".to_string());
                    }
                } else {
                    self.load_int_val("t0", a);
                    self.w("\tneg t0, t0");
                    self.store_int_home(id, "t0");
                }
            }
            UnOp::Pos => self.emit_copy_home(a, id),
            UnOp::Not => {
                self.load_int_val("t0", a);
                self.w("\tseqz t0, t0");
                self.store_int_home(id, "t0");
            }
            UnOp::BitNot => {
                self.load_int_val("t0", a);
                self.w("\tnot t0, t0");
                self.store_int_home(id, "t0");
            }
            other => {
                return Err(format!("riscv64: unexpected IR unary op {:?}", other));
            }
        }
        Ok(())
    }

    fn gen_cast(&mut self, kind: CastKind, a: ValueId, id: ValueId, rty: &Type) -> Result<(), String> {
        let aty = self.val_type(a);
        let a_sz = self.ty_size(&norm_ty(&aty, self.structs));
        let d_sz = self.ty_size(&norm_ty(rty, self.structs));
        match kind {
            CastKind::Trunc => {
                if float_bits(&aty).is_some() {
                    // float bits to narrower int (unusual): route via int
                    return Err("riscv64: unexpected float Trunc cast".to_string());
                }
                self.load_int_val("t0", a);
                self.store_int_home(id, "t0");
            }
            CastKind::ExtS | CastKind::ExtU => {
                let signed = matches!(kind, CastKind::ExtS);
                let src_sz = a_sz.min(8).max(1);
                if a_sz > 8 && d_sz > 8 {
                    let src = self.home_off(a);
                    let dst = self.home_off(id);
                    self.copy_home_bytes(dst, src, 16);
                    return Ok(());
                }
                if src_sz >= 8 {
                    self.mem_op("ld", "t0", "s0", self.home_off(a));
                } else {
                    self.load_int_off("t0", self.home_off(a), src_sz, signed);
                }
                self.store_int_home(id, "t0");
                if d_sz > 8 {
                    if signed {
                        self.w("\tsrai t1, t0, 63");
                    } else {
                        self.w("\tli t1, 0");
                    }
                    self.mem_op("sd", "t1", "s0", self.home_off(id) + 8);
                }
            }
            CastKind::BitCast => {
                let min_sz = a_sz.min(d_sz).max(1);
                if min_sz <= 8 {
                    // copy 8 bytes if both scalar homes are 8 bytes; for
                    // narrower float<->int bitcasts copy min size bytes.
                    if d_sz <= 8 && a_sz <= 8 {
                        self.mem_op("ld", "t0", "s0", self.home_off(a));
                        self.mem_op("sd", "t0", "s0", self.home_off(id));
                    } else {
                        self.load_raw_off("t0", self.home_off(a), min_sz);
                        self.store_raw_off("t0", self.home_off(id), min_sz);
                        if d_sz > 8 {
                            self.w("\tli t0, 0");
                            let mut off = (min_sz + 7) / 8 * 8;
                            while off < d_sz {
                                self.mem_op("sd", "t0", "s0", self.home_off(id) + off as i64);
                                off += 8;
                            }
                        }
                    }
                } else {
                    let len = align_up(min_sz, 8);
                    let src = self.home_off(a);
                    let dst = self.home_off(id);
                    self.copy_home_bytes(dst, src, len);
                    if d_sz > min_sz {
                        // zero remaining bytes
                        let rem = d_sz - min_sz;
                        self.w("\tli t0, 0");
                        let mut off = min_sz;
                        while off + 8 <= d_sz {
                            self.mem_op("sd", "t0", "s0", dst + off as i64);
                            off += 8;
                        }
                        if off < d_sz {
                            self.store_raw_off("t0", dst + off as i64, d_sz - off);
                        }
                        let _ = rem;
                    }
                }
            }
            CastKind::PtrToInt => {
                self.mem_op("ld", "t0", "s0", self.home_off(a));
                self.store_int_home(id, "t0");
                if d_sz > 8 {
                    self.w("\tli t0, 0");
                    self.mem_op("sd", "t0", "s0", self.home_off(id) + 8);
                }
            }
            CastKind::IntToPtr => {
                self.load_int_val("t0", a);
                self.store_int_home(id, "t0");
            }
            CastKind::FPToInt => {
                let bits = float_bits(&aty).unwrap_or(64);
                if bits != 32 && bits != 64 {
                    return Err("riscv64: long double to int cast is not implemented yet".to_string());
                }
                self.load_fp_val("ft0", a, bits);
                let dst_sz = d_sz.min(8).max(1);
                let signed = signed_ty(&norm_ty(rty, self.structs), self.structs);
                let sfx = if bits == 32 { "s" } else { "d" };
                let op = if dst_sz <= 4 {
                    if signed { "fcvt.w" } else { "fcvt.wu" }
                } else if signed {
                    "fcvt.l"
                } else {
                    "fcvt.lu"
                };
                self.w(&format!("\t{}.{} t0, ft0, rtz", op, sfx));
                self.store_int_home(id, "t0");
            }
            CastKind::IntToFP => {
                let dst_bits = float_bits(rty).unwrap_or(64);
                if dst_bits != 32 && dst_bits != 64 {
                    return Err("riscv64: int to long double cast is not implemented yet".to_string());
                }
                let signed = signed_ty(&norm_ty(&aty, self.structs), self.structs);
                // Load source canonical to 64-bit
                let src_sz = a_sz.min(8).max(1);
                if src_sz >= 8 {
                    self.mem_op("ld", "t0", "s0", self.home_off(a));
                } else {
                    self.load_int_off("t0", self.home_off(a), src_sz, signed);
                }
                let sfx = if dst_bits == 32 { "s" } else { "d" };
                let op = if signed { "fcvt" } else { "fcvt" };
                let int_sfx = if signed { "l" } else { "lu" };
                self.w(&format!("\t{}.{}.{} ft0, t0", op, sfx, int_sfx));
                self.store_fp_home(id, "ft0", dst_bits);
            }
            CastKind::FPToFP => {
                let sb = float_bits(&aty).unwrap_or(64);
                let db = float_bits(rty).unwrap_or(64);
                if sb == 32 && db == 32 {
                    self.mem_op("lwu", "t0", "s0", self.home_off(a));
                    self.mem_op("sw", "t0", "s0", self.home_off(id));
                } else if sb == 64 && db == 64 {
                    self.mem_op("ld", "t0", "s0", self.home_off(a));
                    self.mem_op("sd", "t0", "s0", self.home_off(id));
                } else if sb == 32 && db == 64 {
                    self.load_fp_val("ft0", a, 32);
                    self.w("\tfcvt.d.s ft0, ft0");
                    self.store_fp_home(id, "ft0", 64);
                } else if sb == 64 && db == 32 {
                    self.load_fp_val("ft0", a, 64);
                    self.w("\tfcvt.s.d ft0, ft0");
                    self.store_fp_home(id, "ft0", 32);
                } else {
                    return Err("riscv64: unsupported long double FPToFP conversion".to_string());
                }
            }
        }
        Ok(())
    }

    fn gen_load(&mut self, ptr: ValueId, id: ValueId, rty: &Type) -> Result<(), String> {
        self.load_int_val("t0", ptr);
        let nty = norm_ty(rty, self.structs);
        if let Some(bits) = float_bits(&nty) {
            if bits == 32 {
                self.w("\tflw ft0, 0(t0)");
                self.store_fp_home(id, "ft0", 32);
                return Ok(());
            }
            if bits == 64 {
                self.w("\tfld ft0, 0(t0)");
                self.store_fp_home(id, "ft0", 64);
                return Ok(());
            }
            // long double: copy 16 bytes
            self.emit_addr("t1", "s0", self.home_off(id));
            self.memcpy_to_ptr("t1", "t0", 16);
            return Ok(());
        }
        if is_agg(&nty) || nty.is_vector || self.ty_size(&nty) > 8 {
            let sz = self.ty_size(&nty);
            self.emit_addr("t1", "s0", self.home_off(id));
            self.memcpy_to_ptr("t1", "t0", sz);
            return Ok(());
        }
        let sz = self.ty_size(&nty).max(1);
        let signed = signed_ty(&nty, self.structs);
        let op = match sz {
            1 => if signed { "lb" } else { "lbu" },
            2 => if signed { "lh" } else { "lhu" },
            3 | 4 => if signed { "lw" } else { "lwu" },
            _ => "ld",
        };
        self.w(&format!("\t{} t1, 0(t0)", op));
        self.store_int_home(id, "t1");
        Ok(())
    }

    fn gen_store(&mut self, ptr: ValueId, val: ValueId) -> Result<(), String> {
        self.load_int_val("t0", ptr);
        let vty = self.val_type(val);
        let nty = norm_ty(&vty, self.structs);
        if let Some(bits) = float_bits(&nty) {
            if bits == 32 {
                self.load_fp_val("ft0", val, 32);
                self.w("\tfsw ft0, 0(t0)");
                return Ok(());
            }
            if bits == 64 {
                self.load_fp_val("ft0", val, 64);
                self.w("\tfsd ft0, 0(t0)");
                return Ok(());
            }
            self.emit_addr("t1", "s0", self.home_off(val));
            self.memcpy_addr_const("t0", "t1", 16);
            return Ok(());
        }
        if is_agg(&nty) || nty.is_vector || self.ty_size(&nty) > 8 {
            let sz = self.ty_size(&nty);
            self.emit_addr("t1", "s0", self.home_off(val));
            self.memcpy_to_ptr("t0", "t1", sz);
            return Ok(());
        }
        let sz = self.ty_size(&nty).max(1);
        self.load_int_val("t1", val);
        let sop = match sz {
            1 => "sb",
            2 => "sh",
            3 | 4 => "sw",
            _ => "sd",
        };
        self.w(&format!("\t{} t1, 0(t0)", sop));
        Ok(())
    }

    fn gen_atomic_rmw(
        &mut self,
        op: AtomicRmwOp,
        ptr: ValueId,
        val: ValueId,
        id: ValueId,
        rty: &Type,
        order: AtomicOrder,
    ) -> Result<(), String> {
        let sz = self.ty_size(&norm_ty(rty, self.structs)).min(8).max(1);
        let suf = match order {
            AtomicOrder::Relaxed => "",
            AtomicOrder::Acquire => ".aq",
            AtomicOrder::Release => ".rl",
            AtomicOrder::AcqRel | AtomicOrder::SeqCst => ".aqrl",
        };
        if order == AtomicOrder::SeqCst {
            self.w("\tfence iorw, iorw");
        }
        if op == AtomicRmwOp::Nand || (sz != 4 && sz != 8) {
            // LR/SC loop (masked on the containing aligned word for 1/2-byte).
            self.load_int_val("t0", ptr);
            self.load_int_val("t1", val);
            if sz == 4 || sz == 8 {
                let w = if sz == 4 { "w" } else { "d" };
                let mask: i64 = if sz == 4 { 0xffff_ffff } else { -1 };
                let lp = self.new_label("rmw");
                self.w(&format!("{}:", lp));
                self.w(&format!("\tlr.{}.aqrl t2, (t0)", w));
                match op {
                    AtomicRmwOp::Nand => {
                        self.w("\tand t3, t2, t1");
                        if sz == 4 {
                            self.w("\tli t4, 0xffffffff");
                            self.w("\tand t3, t3, t4");
                        }
                        self.w("\tnot t3, t3");
                        if sz == 4 {
                            // keep only low 32 bits in the new value
                            self.w("\tli t4, 0xffffffff");
                            self.w("\tand t3, t3, t4");
                        }
                    }
                    AtomicRmwOp::Add => self.w("\tadd t3, t2, t1"),
                    AtomicRmwOp::Sub => self.w("\tsub t3, t2, t1"),
                    AtomicRmwOp::And => self.w("\tand t3, t2, t1"),
                    AtomicRmwOp::Or => self.w("\tor t3, t2, t1"),
                    AtomicRmwOp::Xor => self.w("\txor t3, t2, t1"),
                    AtomicRmwOp::Xchg => self.w("\tmv t3, t1"),
                }
                let _ = mask;
                self.w(&format!("\tsc.{}.aqrl t4, t3, (t0)", w));
                self.w(&format!("\tbnez t4, {}", lp));
                self.store_int_home(id, "t2");
            } else {
                // 1/2-byte atomic via aligned word mask.
                let unshifted_mask: i64 = if sz == 1 { 0xff } else { 0xffff };
                // t0=addr, t1=val, t2=shift, t3=base, t4=shifted mask, a0=unshifted mask
                self.w("\tandi t2, t0, 3");
                self.w("\tslli t2, t2, 3");
                self.w("\tandi t3, t0, -4");
                self.w(&format!("\tli a0, {}", unshifted_mask));
                self.w("\tand t1, t1, a0");
                self.w("\tsll t4, a0, t2");
                let lp = self.new_label("rmwb");
                let retry = self.new_label("rmwr");
                self.w(&format!("{}:", lp));
                self.w("\tlr.w.aqrl t5, (t3)");
                self.w("\tand t6, t5, t4");
                self.w("\tsrl t6, t6, t2"); // old field, unshifted
                match op {
                    AtomicRmwOp::Add => self.w("\tadd a1, t6, t1"),
                    AtomicRmwOp::Sub => self.w("\tsub a1, t6, t1"),
                    AtomicRmwOp::And => self.w("\tand a1, t6, t1"),
                    AtomicRmwOp::Or => self.w("\tor a1, t6, t1"),
                    AtomicRmwOp::Xor => self.w("\txor a1, t6, t1"),
                    AtomicRmwOp::Nand => {
                        self.w("\tand a1, t6, t1");
                        self.w("\tnot a1, a1");
                    }
                    AtomicRmwOp::Xchg => self.w("\tmv a1, t1"),
                }
                self.w("\tand a1, a1, a0");
                self.w("\tsll a1, a1, t2");
                self.w("\tnot a2, t4");
                self.w("\tand a2, t5, a2");
                self.w("\tor a2, a2, a1");
                self.w("\tsc.w.aqrl a3, a2, (t3)");
                self.w(&format!("\tbnez a3, {}", retry));
                // done: store old field (t6) as result
                let done = self.new_label("rmwbd");
                self.w(&format!("\tj {}", done));
                self.w(&format!("{}:", retry));
                self.w(&format!("\tj {}", lp));
                self.w(&format!("{}:", done));
                self.store_int_home(id, "t6");
            }
            if order == AtomicOrder::SeqCst {
                self.w("\tfence iorw, iorw");
            }
            return Ok(());
        }
        // AMO instruction path (4/8 byte, non-Nand)
        self.load_int_val("t0", ptr);
        self.load_int_val("t1", val);
        let w = if sz == 4 { "w" } else { "d" };
        let mnem = match op {
            AtomicRmwOp::Xchg => "amoswap",
            AtomicRmwOp::Add => "amoadd",
            AtomicRmwOp::Sub => "amoadd",
            AtomicRmwOp::And => "amoand",
            AtomicRmwOp::Or => "amoor",
            AtomicRmwOp::Xor => "amoxor",
            AtomicRmwOp::Nand => unreachable!(),
        };
        if op == AtomicRmwOp::Sub {
            self.w("\tneg t1, t1");
        }
        self.w(&format!("\t{}.{}{} t2, t1, (t0)", mnem, w, suf));
        self.store_int_home(id, "t2");
        if order == AtomicOrder::SeqCst {
            self.w("\tfence iorw, iorw");
        }
        Ok(())
    }

    fn gen_atomic_cmpxchg(
        &mut self,
        ptr: ValueId,
        expected_ptr: ValueId,
        new_val: ValueId,
        id: ValueId,
        rty: &Type,
        order: AtomicOrder,
    ) -> Result<(), String> {
        let _ = (rty, order);
        self.load_int_val("t0", ptr);
        self.load_int_val("t1", expected_ptr);
        self.load_int_val("t2", new_val);
        let nty = norm_ty(&self.val_type(new_val), self.structs);
        let sz = self.ty_size(&nty).min(8).max(1);
        if sz == 4 || sz == 8 {
            let w = if sz == 4 { "w" } else { "d" };
            let ldop = if sz == 4 { "lw" } else { "ld" };
            let stop = if sz == 4 { "sw" } else { "sd" };
            self.w(&format!("\t{} t3, 0(t1)", ldop));
            let lp = self.new_label("cx");
            let fail = self.new_label("cxf");
            let done = self.new_label("cxd");
            self.w(&format!("{}:", lp));
            self.w(&format!("\tlr.{}.aqrl t4, (t0)", w));
            self.w(&format!("\tbne t4, t3, {}", fail));
            self.w(&format!("\tsc.{}.aqrl t5, t2, (t0)", w));
            self.w(&format!("\tbnez t5, {}", lp));
            self.w("\tli t6, 1");
            self.store_int_home(id, "t6");
            self.w(&format!("\tj {}", done));
            self.w(&format!("{}:", fail));
            self.w(&format!("\t{} t4, 0(t1)", stop));
            self.w("\tli t6, 0");
            self.store_int_home(id, "t6");
            self.w(&format!("{}:", done));
        } else {
            // 1/2-byte compare-exchange via aligned word mask.
            let unshifted_mask: i64 = if sz == 1 { 0xff } else { 0xffff };
            let ldop = if sz == 1 { "lbu" } else { "lhu" };
            let stop = if sz == 1 { "sb" } else { "sh" };
            // expected value (zero-extended) in t3
            self.w(&format!("\t{} t3, 0(t1)", ldop));
            // t4 = base word addr, t5 = shift, a0 = mask, a1 = new bits in place
            self.w("\tandi t4, t0, -4");
            self.w("\tandi t5, t0, 3");
            self.w("\tslli t5, t5, 3");
            self.w(&format!("\tli a0, {}", unshifted_mask));
            self.w("\tand a1, t2, a0");
            self.w("\tsll a1, a1, t5");
            self.w("\tsll a2, a0, t5"); // shifted mask
            self.w("\tnot a3, a2");
            let lp = self.new_label("cxb");
            let fail = self.new_label("cxbf");
            let done = self.new_label("cxbd");
            self.w(&format!("{}:", lp));
            self.w("\tlr.w.aqrl t6, (t4)");
            self.w("\tand a4, t6, a2");
            self.w("\tsrl a4, a4, t5"); // old field
            self.w(&format!("\tbne a4, t3, {}", fail));
            self.w("\tand a5, t6, a3");
            self.w("\tor a5, a5, a1");
            self.w("\tsc.w.aqrl a6, a5, (t4)");
            self.w(&format!("\tbnez a6, {}", lp));
            self.w("\tli t3, 1");
            self.store_int_home(id, "t3");
            self.w(&format!("\tj {}", done));
            self.w(&format!("{}:", fail));
            self.w(&format!("\t{} a4, 0(t1)", stop));
            self.w("\tli t3, 0");
            self.store_int_home(id, "t3");
            self.w(&format!("{}:", done));
        }
        Ok(())
    }

    fn gen_vaarg(&mut self, ap: ValueId, id: ValueId, rty: &Type, size_val: Option<ValueId>) -> Result<(), String> {
        // ap points at the va_list variable (a pointer-sized slot).
        self.load_int_val("t0", ap);
        self.w("\tld t1, 0(t0)"); // current pointer
        let nty = norm_ty(rty, self.structs);
        // Determine whether value is passed by reference: aggregate > 16 bytes.
        let sz = self.ty_size(&nty);
        let is_agg_ty = is_agg(&nty) || nty.is_vector;
        let by_ref = size_val.is_some() || (is_agg_ty && sz > 16);
        let align_req = if by_ref {
            8
        } else if is_agg_ty {
            align_of(&nty, self.model, self.structs).max(8).min(16)
        } else if self.ty_size(&nty) == 16 {
            16
        } else {
            8
        };
        if align_req == 16 {
            self.w("\taddi t1, t1, 15");
            self.w("\tandi t1, t1, -16");
        } else if align_req == 8 {
            // pointers are already 8-byte aligned
        }
        if by_ref {
            self.w("\tld t2, 0(t1)"); // pointer to actual object
            if let Some(sv) = size_val {
                self.load_int_val("t3", sv);
                self.emit_addr("t4", "s0", self.home_off(id));
                self.memcpy_addr_dyn("t4", "t2", "t3");
                // advance by runtime size rounded to 8
                self.load_int_val("t3", sv);
                self.w("\taddi t3, t3, 7");
                self.w("\tandi t3, t3, -8");
                self.w("\tadd t1, t1, t3");
                self.w("\tsd t1, 0(t0)");
            } else {
                self.emit_addr("t3", "s0", self.home_off(id));
                self.memcpy_to_ptr("t3", "t2", sz);
                self.w("\taddi t1, t1, 8");
                self.w("\tsd t1, 0(t0)");
            }
            return Ok(());
        }
        // Passed inline in slots. Copy size bytes into the destination home,
        // then advance the cursor by align_up(size, 8).
        if is_agg_ty || self.ty_size(&nty) > 8 {
            self.emit_addr("t3", "s0", self.home_off(id));
            self.memcpy_to_ptr("t3", "t1", sz);
        } else if let Some(bits) = float_bits(&nty) {
            if bits == 32 {
                self.w("\tlwu t2, 0(t1)");
                self.mem_op("sw", "t2", "s0", self.home_off(id));
            } else if bits == 64 {
                self.w("\tld t2, 0(t1)");
                self.mem_op("sd", "t2", "s0", self.home_off(id));
            } else {
                self.w("\tld t2, 0(t1)");
                self.mem_op("sd", "t2", "s0", self.home_off(id));
                self.w("\tld t2, 8(t1)");
                self.mem_op("sd", "t2", "s0", self.home_off(id) + 8);
            }
        } else if self.ty_size(&nty) > 8 {
            self.w("\tld t2, 0(t1)");
            self.mem_op("sd", "t2", "s0", self.home_off(id));
            self.w("\tld t2, 8(t1)");
            self.mem_op("sd", "t2", "s0", self.home_off(id) + 8);
        } else {
            // integer scalar: copy 8-byte slot raw into home (low bits valid)
            self.w("\tld t2, 0(t1)");
            self.store_int_home(id, "t2");
        }
        let slot = if is_agg_ty {
            align_up(sz, 8)
        } else if self.ty_size(&nty) == 16 {
            16
        } else {
            8
        };
        if slot == 8 {
            self.w("\taddi t1, t1, 8");
        } else {
            self.w(&format!("\taddi t1, t1, {}", slot));
        }
        self.w("\tsd t1, 0(t0)");
        Ok(())
    }

    // -----------------------------------------------------------------------
    // Calls
    // -----------------------------------------------------------------------

    fn proto_of_callee(&self, callee: ValueId) -> Option<(Type, Vec<Type>, bool)> {
        let ty = self.val_type(callee);
        if let TypeKind::Pointer(p) = &ty.kind {
            if let Some((r, params, v)) = p.func_parts() {
                return Some((r.clone(), params.to_vec(), v));
            }
        }
        if let Some((r, params, v)) = ty.func_parts() {
            return Some((r.clone(), params.to_vec(), v));
        }
        // Look up defined function by ConstGlobal instruction.
        if let Some(ins) = self.find_instr(callee) {
            if let InstrKind::ConstGlobal(name, _) = &ins.kind {
                for f in &self.module.functions {
                    if f.name == *name {
                        if let Some((r, params, v)) = f.ty.func_parts() {
                            return Some((r.clone(), params.to_vec(), v));
                        }
                    }
                }
            }
        }
        None
    }

    fn find_instr(&self, v: ValueId) -> Option<&Instr> {
        for b in &self.f.blocks {
            for i in &b.instrs {
                if i.id == v {
                    return Some(i);
                }
            }
        }
        None
    }

    fn callee_const_name_fuel(&self, v: ValueId, fuel: u32) -> Option<(String, i64)> {
        if fuel == 0 {
            return None;
        }
        let ins = self.find_instr(v)?;
        match &ins.kind {
            InstrKind::ConstGlobal(name, add) => Some((name.clone(), *add)),
            InstrKind::Cast(_, src) => self.callee_const_name_fuel(*src, fuel - 1),
            InstrKind::Phi { incoming } => {
                let mut found: Option<(String, i64)> = None;
                for (val, _) in incoming {
                    if *val == v {
                        continue;
                    }
                    match self.callee_const_name_fuel(*val, fuel - 1) {
                        Some(x) => {
                            if let Some(f) = &found {
                                if *f != x {
                                    return None;
                                }
                            } else {
                                found = Some(x);
                            }
                        }
                        None => return None,
                    }
                }
                found
            }
            _ => None,
        }
    }

    fn gen_call(&mut self, ins: &Instr, callee: ValueId, args: &[ValueId], sizes: &[Option<ValueId>]) -> Result<(), String> {
        let dst = ins.id;
        let rty = ins.ty.clone();
        // Builtin pseudo-calls.
        if let Some((name, _)) = self.callee_const_name_fuel(callee, 32) {
            if name.starts_with('@') || name.starts_with("__builtin_") {
                let key = name
                    .strip_prefix("@builtin.")
                    .or_else(|| name.strip_prefix("__builtin_"))
                    .unwrap_or_else(|| name.trim_start_matches('@'));
                return self.gen_builtin(key, ins, args);
            }
        }
        let proto = self.proto_of_callee(callee);
        let ret_class = classify_return(&rty, self.model, self.structs, self.float_abi);
        let ret_hidden = ret_class.hidden;
        let mut supplied_hidden: Option<ValueId> = None;
        if ret_hidden {
            if let Some((_, params, variadic)) = &proto {
                if !*variadic && args.len() == params.len() + 1 {
                    let ft = self.val_type(args[0]);
                    if ft.is_pointer() {
                        supplied_hidden = Some(args[0]);
                    }
                }
            }
        }
        let skip = if supplied_hidden.is_some() { 1 } else { 0 };
        let eff_args: Vec<ValueId> = args.iter().skip(skip).copied().collect();
        let eff_sizes: Vec<Option<ValueId>> = sizes.iter().skip(skip).copied().collect();
        let (variadic_call, named_count) = match &proto {
            Some((_, params, v)) => {
                if *v {
                    (*v, params.len().min(eff_args.len()))
                } else {
                    (false, eff_args.len())
                }
            }
            None => (false, eff_args.len()),
        };
        let arg_tys: Vec<Type> = eff_args.iter().map(|v| self.val_type(*v)).collect();
        let dyn_flags: Vec<bool> = eff_sizes.iter().map(|s| s.is_some()).collect();
        let init_gp = if ret_hidden { 1 } else { 0 };
        let cls = classify_args(
            &arg_tys,
            self.model,
            self.structs,
            variadic_call,
            named_count,
            init_gp,
            &dyn_flags,
            self.float_abi,
        );
        let stack_total = align_up(cls.stack_bytes, 16);

        // Stack argument area.
        if stack_total > 0 {
            if stack_total <= 2047 {
                self.w(&format!("\taddi sp, sp, -{}", stack_total));
            } else {
                self.w(&format!("\tli t0, {}", stack_total));
                self.w("\tsub sp, sp, t0");
            }
        }
        // Store stack-located pieces first.
        for (ai, arg) in cls.args.iter().enumerate() {
            let vid = eff_args[ai];
            let home = self.home_off(vid);
            for p in &arg.pieces {
                match p {
                    Piece::GpScalar { loc: Loc::Stack(off), src_off, size, signed } => {
                        let sz = *size;
                        let s = *signed;
                        if sz <= 8 {
                            // canonical extension in an 8-byte slot
                            let signed_load = if sz == 4 { true } else { s };
                            self.load_int_off("t0", home + *src_off as i64, sz, signed_load);
                        } else {
                            self.mem_op("ld", "t0", "s0", home);
                        }
                        self.mem_op("sd", "t0", "sp", *off as i64);
                    }
                    Piece::Chunk { loc: Loc::Stack(off), src_off, len } => {
                        self.emit_addr("t0", "s0", home + *src_off as i64);
                        self.emit_addr("t1", "sp", *off as i64);
                        self.memcpy_addr_const("t1", "t0", *len);
                    }
                    Piece::ByRef { loc: Loc::Stack(off), dynamic, .. } => {
                        if *dynamic {
                            self.mem_op("ld", "t0", "s0", home);
                        } else {
                            self.emit_addr("t0", "s0", home);
                        }
                        self.mem_op("sd", "t0", "sp", *off as i64);
                    }
                    Piece::FpScalar { loc: Loc::Stack(_), .. } => {
                        // not produced by classifier
                    }
                    _ => {}
                }
            }
        }
        // Register pieces.
        for (ai, arg) in cls.args.iter().enumerate() {
            let vid = eff_args[ai];
            let home = self.home_off(vid);
            for p in &arg.pieces {
                match p {
                    Piece::GpScalar { loc: Loc::Gp(r), src_off, size, signed } => {
                        let reg = format!("a{}", r);
                        let sz = *size;
                        let s = *signed;
                        let signed_load = if sz == 4 { true } else { s };
                        if sz <= 8 {
                            self.load_int_off(&reg, home + *src_off as i64, sz, signed_load);
                        } else {
                            self.mem_op("ld", &reg, "s0", home);
                        }
                    }
                    Piece::FpScalar { loc: Loc::Fp(r), src_off, size } => {
                        let f = format!("fa{}", r);
                        let off = home + *src_off as i64;
                        if *size == 4 {
                            self.mem_op("flw", &f, "s0", off);
                        } else {
                            self.mem_op("fld", &f, "s0", off);
                        }
                    }
                    Piece::Chunk { loc: Loc::Gp(r), src_off, len } => {
                        let reg = format!("a{}", r);
                        self.load_raw_off(&reg, home + *src_off as i64, *len);
                    }
                    Piece::ByRef { loc: Loc::Gp(r), dynamic, .. } => {
                        let reg = format!("a{}", r);
                        if *dynamic {
                            self.mem_op("ld", &reg, "s0", home);
                        } else {
                            self.emit_addr(&reg, "s0", home);
                        }
                    }
                    _ => {}
                }
            }
        }
        // Hidden return pointer in a0.
        if ret_hidden {
            if let Some(hv) = supplied_hidden {
                let home = self.home_off(hv);
                self.mem_op("ld", "a0", "s0", home);
            } else {
                self.emit_addr("a0", "s0", self.home_off(dst));
            }
        }
        // Direct vs indirect call.
        let direct = self.callee_const_name_fuel(callee, 32);
        let mut used_direct = false;
        if let Some((name, add)) = &direct {
            if !name.starts_with('@') && *add == 0 {
                self.w(&format!("\tcall {}", name));
                used_direct = true;
            }
        }
        if !used_direct {
            match &direct {
                Some((name, add)) => {
                    self.emit_la_sym("t2", name, *add);
                }
                None => {
                    self.mem_op("ld", "t2", "s0", self.home_off(callee));
                }
            }
            self.w("\tjalr ra, t2, 0");
        }
        if stack_total > 0 {
            if stack_total <= 2047 {
                self.w(&format!("\taddi sp, sp, {}", stack_total));
            } else {
                self.w(&format!("\tli t0, {}", stack_total));
                self.w("\tadd sp, sp, t0");
            }
        }
        // Store return value.
        if !rty.is_void() {
            if ret_hidden {
                if let Some(hv) = supplied_hidden {
                    // Copy result bytes from *hv into dst home.
                    let sz = ret_class.size;
                    let h = self.home_off(hv);
                    self.mem_op("ld", "t0", "s0", h);
                    self.emit_addr("t1", "s0", self.home_off(dst));
                    self.memcpy_to_ptr("t1", "t0", sz);
                }
                // else callee wrote directly into dst home
            } else {
                let pieces = ret_class.pieces.clone();
                for p in &pieces {
                    match p {
                        Piece::GpScalar { loc: Loc::Gp(r), src_off, size, .. } => {
                            let reg = format!("a{}", r);
                            self.store_raw_off(&reg, self.home_off(dst) + *src_off as i64, *size);
                        }
                        Piece::FpScalar { loc: Loc::Fp(r), src_off, size } => {
                            let f = format!("fa{}", r);
                            let off = self.home_off(dst) + *src_off as i64;
                            if *size == 4 {
                                self.mem_op("fsw", &f, "s0", off);
                            } else {
                                self.mem_op("fsd", &f, "s0", off);
                            }
                        }
                        Piece::Chunk { loc: Loc::Gp(r), src_off, len } => {
                            let reg = format!("a{}", r);
                            self.store_raw_off(&reg, self.home_off(dst) + *src_off as i64, *len);
                        }
                        _ => {}
                    }
                }
            }
        }
        Ok(())
    }

    fn gen_builtin(&mut self, key: &str, ins: &Instr, args: &[ValueId]) -> Result<(), String> {
        let dst = ins.id;
        let rty = ins.ty.clone();
        let base = key.strip_suffix("ll").unwrap_or(key);
        let base = base.strip_suffix('l').unwrap_or(base);
        match base {
            "ctz" | "ffs" | "clz" | "popcount" | "parity" | "bswap" => {
                let arg = args.first().copied().unwrap_or(ValueId(0));
                if args.is_empty() {
                    self.w("\tli t0, 0");
                    self.store_int_home(dst, "t0");
                    return Ok(());
                }
                let aty = self.val_type(arg);
                let aw = self.ty_size(&norm_ty(&aty, self.structs)).min(8).max(1);
                let bits = aw * 8;
                // Load raw low bytes, zero-extended.
                self.load_int_off("t0", self.home_off(arg), aw, false);
                match base {
                    "ctz" | "ffs" => {
                        let zero = self.new_label("ctzz");
                        let lp = self.new_label("ctzl");
                        let done = self.new_label("ctzd");
                        self.w(&format!("\tbeqz t0, {}", zero));
                        self.w("\tli t1, 0");
                        self.w(&format!("{}:", lp));
                        self.w("\tandi t2, t0, 1");
                        self.w(&format!("\tbnez t2, {}", done));
                        self.w("\tsrli t0, t0, 1");
                        self.w("\taddi t1, t1, 1");
                        self.w(&format!("\tj {}", lp));
                        self.w(&format!("{}:", done));
                        if base == "ffs" {
                            self.w("\taddi t1, t1, 1");
                        }
                        let end = self.new_label("ctze");
                        self.w(&format!("\tj {}", end));
                        self.w(&format!("{}:", zero));
                        if base == "ffs" {
                            self.w("\tli t1, 0");
                        } else {
                            self.w(&format!("\tli t1, {}", bits));
                        }
                        self.w(&format!("{}:", end));
                        self.store_int_home(dst, "t1");
                    }
                    "clz" => {
                        let zero = self.new_label("clzz");
                        let lp = self.new_label("clzl");
                        let end = self.new_label("clze");
                        self.w(&format!("\tbeqz t0, {}", zero));
                        self.w("\tli t1, 0");
                        self.w(&format!("{}:", lp));
                        self.w("\taddi t1, t1, 1");
                        self.w("\tsrli t0, t0, 1");
                        self.w(&format!("\tbnez t0, {}", lp));
                        self.w(&format!("\tli t2, {}", bits));
                        self.w("\tsub t1, t2, t1");
                        self.w(&format!("\tj {}", end));
                        self.w(&format!("{}:", zero));
                        self.w(&format!("\tli t1, {}", bits));
                        self.w(&format!("{}:", end));
                        self.store_int_home(dst, "t1");
                    }
                    "popcount" | "parity" => {
                        let lp = self.new_label("pop");
                        let done = self.new_label("popd");
                        self.w("\tli t1, 0");
                        self.w(&format!("{}:", lp));
                        self.w(&format!("\tbeqz t0, {}", done));
                        self.w("\tandi t2, t0, 1");
                        self.w("\tadd t1, t1, t2");
                        self.w("\tsrli t0, t0, 1");
                        self.w(&format!("\tj {}", lp));
                        self.w(&format!("{}:", done));
                        if base == "parity" {
                            self.w("\tandi t1, t1, 1");
                        }
                        self.store_int_home(dst, "t1");
                    }
                    "bswap" => {
                        if aw <= 1 {
                            self.store_int_home(dst, "t0");
                        } else {
                            let lp = self.new_label("bsw");
                            let done = self.new_label("bswd");
                            self.w("\tli t1, 0");
                            self.w(&format!("\tli t2, {}", aw));
                            self.w(&format!("{}:", lp));
                            self.w(&format!("\tbeqz t2, {}", done));
                            self.w("\tslli t1, t1, 8");
                            self.w("\tandi t3, t0, 255");
                            self.w("\tor t1, t1, t3");
                            self.w("\tsrli t0, t0, 8");
                            self.w("\taddi t2, t2, -1");
                            self.w(&format!("\tj {}", lp));
                            self.w(&format!("{}:", done));
                            self.store_int_home(dst, "t1");
                        }
                    }
                    _ => unreachable!(),
                }
            }
            "expect" | "launder" | "assume_aligned" => {
                if let Some(a0) = args.first() {
                    let sty = self.val_type(*a0);
                    let len = if self.is_scalar_reg(&sty) {
                        if float_bits(&sty) == Some(32) { 4 } else { 8 }
                    } else {
                        self.home_size(*a0)
                    };
                    self.copy_home_bytes(self.home_off(dst), self.home_off(*a0), len);
                } else {
                    self.zero_home(dst);
                }
            }
            "object_size" => {
                self.w("\tli t0, -1");
                self.store_int_home(dst, "t0");
            }
            "trap" | "unreachable" => {
                self.w("\tunimp");
            }
            "frame_address" => {
                if let Some(a0) = args.first() {
                    self.load_int_val("t0", *a0);
                } else {
                    self.w("\tli t0, 0");
                }
                self.w("\tmv t1, s0");
                let lp = self.new_label("fra");
                let done = self.new_label("frad");
                self.w(&format!("{}:", lp));
                self.w(&format!("\tbeqz t0, {}", done));
                self.w("\tld t1, -16(t1)");
                self.w("\taddi t0, t0, -1");
                self.w(&format!("\tj {}", lp));
                self.w(&format!("{}:", done));
                self.store_int_home(dst, "t1");
            }
            "return_address" => {
                if let Some(a0) = args.first() {
                    self.load_int_val("t0", *a0);
                } else {
                    self.w("\tli t0, 0");
                }
                self.w("\tmv t1, s0");
                let lp = self.new_label("ra");
                let done = self.new_label("rad");
                self.w(&format!("{}:", lp));
                self.w(&format!("\tbeqz t0, {}", done));
                self.w("\tld t1, -16(t1)");
                self.w("\taddi t0, t0, -1");
                self.w(&format!("\tj {}", lp));
                self.w(&format!("{}:", done));
                self.w("\tld t1, -8(t1)");
                self.store_int_home(dst, "t1");
            }
            _ => {
                return Err(format!("riscv64: unsupported builtin '@builtin.{}'", key));
            }
        }
        Ok(())
    }

    // -----------------------------------------------------------------------
    // Inline asm
    // -----------------------------------------------------------------------

    /// Fold simple constant/address SSA expressions for inline-asm immediate
    /// operands: returns (symbol, addend), where symbol None means plain int.
    fn eval_imm_val(&self, v: ValueId, depth: usize) -> Option<(Option<String>, i64)> {
        if depth > 16 {
            return None;
        }
        let ins = self.find_instr(v)?;
        match &ins.kind {
            InstrKind::ConstInt(n) => Some((None, *n as i64)),
            InstrKind::ConstGlobal(name, add) => Some((Some(name.clone()), *add)),
            InstrKind::ConstBlockAddr(fname, label) => {
                Some((Some(resolve_block_addr(&self.module.functions, fname, label)), 0))
            }
            InstrKind::Undef => Some((None, 0)),
            InstrKind::Cast(kind, a) => match kind {
                CastKind::BitCast | CastKind::PtrToInt | CastKind::IntToPtr => {
                    self.eval_imm_val(*a, depth + 1)
                }
                CastKind::ExtS | CastKind::ExtU | CastKind::Trunc => {
                    let (sym, val) = self.eval_imm_val(*a, depth + 1)?;
                    if sym.is_some() {
                        return Some((sym, val));
                    }
                    let src_bits = match &self.val_type(*a).kind {
                        TypeKind::Int { bits, .. } => *bits,
                        _ => 64,
                    };
                    let dst_bits = match &self.val_type(v).kind {
                        TypeKind::Int { bits, .. } => *bits,
                        _ => 64,
                    };
                    let masked = |bits: u32, x: i64| -> i64 {
                        if bits >= 64 {
                            x
                        } else {
                            x & ((1i64 << bits) - 1)
                        }
                    };
                    let r = match kind {
                        CastKind::Trunc => masked(dst_bits, val),
                        CastKind::ExtU => masked(dst_bits, masked(src_bits, val)),
                        CastKind::ExtS => {
                            let x = masked(src_bits, val);
                            if src_bits < 64 && src_bits > 0 && ((x >> (src_bits - 1)) & 1) != 0 {
                                if dst_bits >= 64 {
                                    x | !((1i64 << src_bits) - 1)
                                } else {
                                    masked(dst_bits, x | !((1i64 << src_bits) - 1))
                                }
                            } else {
                                if dst_bits >= 64 {
                                    x
                                } else {
                                    masked(dst_bits, x)
                                }
                            }
                        }
                        _ => return None,
                    };
                    Some((None, r))
                }
                _ => None,
            },
            InstrKind::PtrAdd(a, b) => {
                let (sa, va) = self.eval_imm_val(*a, depth + 1)?;
                let (sb, vb) = self.eval_imm_val(*b, depth + 1)?;
                match (sa, sb) {
                    (None, None) => Some((None, va.wrapping_add(vb))),
                    (Some(s), None) => Some((Some(s), va.wrapping_add(vb))),
                    (None, Some(s)) => Some((Some(s), va.wrapping_add(vb))),
                    _ => None,
                }
            }
            InstrKind::BinOp(op, a, b) => {
                let (sa, va) = self.eval_imm_val(*a, depth + 1)?;
                let (sb, vb) = self.eval_imm_val(*b, depth + 1)?;
                match op {
                    BinOp::Add => match (sa, sb) {
                        (None, None) => Some((None, va.wrapping_add(vb))),
                        (Some(s), None) => Some((Some(s), va.wrapping_add(vb))),
                        (None, Some(s)) => Some((Some(s), va.wrapping_add(vb))),
                        _ => None,
                    },
                    BinOp::Sub => match (sa, sb) {
                        (None, None) => Some((None, va.wrapping_sub(vb))),
                        (Some(s), None) => Some((Some(s), va.wrapping_sub(vb))),
                        _ => None,
                    },
                    BinOp::Mul if sa.is_none() && sb.is_none() => {
                        Some((None, va.wrapping_mul(vb)))
                    }
                    BinOp::Shl if sa.is_none() && sb.is_none() => {
                        Some((None, va.wrapping_shl(vb as u32)))
                    }
                    BinOp::Shr if sa.is_none() && sb.is_none() => {
                        Some((None, va.wrapping_shr(vb as u32)))
                    }
                    BinOp::BitAnd if sa.is_none() && sb.is_none() => Some((None, va & vb)),
                    BinOp::BitOr if sa.is_none() && sb.is_none() => Some((None, va | vb)),
                    BinOp::BitXor if sa.is_none() && sb.is_none() => Some((None, va ^ vb)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn store_inline_asm_outputs(
        &mut self,
        op_regs: &[String],
        out_tys: &[Type],
        aux_temps: &[ValueId],
        n_out: usize,
    ) {
        for i in 0..n_out {
            if op_regs[i].is_empty() {
                continue;
            }
            let Some(st) = aux_temps
                .get(i)
                .and_then(|pv| self.alloca_storage.get(&pv.0).copied())
            else {
                continue;
            };
            let reg = op_regs[i].clone();
            let oty = out_tys[i].clone();
            if op_regs[i].starts_with("ft") || op_regs[i].starts_with("fa") {
                let bits = float_bits(&oty).unwrap_or(64);
                if bits == 32 {
                    self.mem_op("fsw", &reg, "s0", st);
                } else {
                    self.mem_op("fsd", &reg, "s0", st);
                }
            } else {
                let sz = if let Some(bits) = float_bits(&oty) {
                    if bits == 32 { 4 } else { 8 }
                } else {
                    self.ty_size(&norm_ty(&oty, self.structs)).min(8).max(1)
                };
                self.store_raw_off(&reg, st, sz);
            }
        }
    }

    fn gen_inline_asm(
        &mut self,
        template: &str,
        outputs: &[crate::ir::AsmOut],
        inputs: &[(String, Option<String>, ValueId)],
        clobbers: &[String],
        targets: &[(String, crate::ir::BlockId)],
        a_lvals: &HashMap<usize, ValueId>,
    ) -> Result<(), String> {
        let k = outputs.len();
        let mut aux_temps: Vec<ValueId> = Vec::new();
        let mut real_inputs: Vec<(String, Option<String>, ValueId)> = inputs.to_vec();
        if k > 0 && inputs.len() >= k {
            let first_k_alloca = inputs[..k].iter().all(|x| {
                matches!(
                    self.find_instr(x.2).map(|i| &i.kind),
                    Some(InstrKind::Alloca { .. })
                )
            });
            let first_k_m = inputs[..k].iter().all(|x| x.0.contains('m'));
            if first_k_alloca || first_k_m {
                aux_temps = inputs[..k].iter().map(|x| x.2).collect();
                real_inputs = inputs[k..].to_vec();
            }
        }
        let n_out = outputs.len();
        let n_in = real_inputs.len();
        let total = n_out + n_in;
        #[derive(Clone, Copy, PartialEq, Debug)]
        enum OKind {
            Gp,
            Fp,
            Mem,
            Imm,
            Tie(usize),
        }
        let mut cons = vec![String::new(); total];
        for i in 0..n_out {
            cons[i] = outputs[i].constraint.clone();
        }
        for j in 0..n_in {
            cons[n_out + j] = real_inputs[j].0.clone();
        }
        let mut kinds = vec![OKind::Gp; total];
        for i in 0..total {
            let c = cons[i].trim().to_string();
            let stripped: String = c
                .chars()
                .filter(|ch| !matches!(ch, '=' | '+' | '&'))
                .collect();
            if i >= n_out && stripped.len() == 1 && stripped.chars().next().unwrap().is_ascii_digit() {
                let d = stripped.chars().next().unwrap().to_digit(10).unwrap() as usize;
                if d < n_out {
                    kinds[i] = OKind::Tie(d);
                    continue;
                }
            }
            let has_reg = stripped
                .chars()
                .any(|ch| matches!(ch, 'r' | 'q' | 'l' | 'a' | 'b' | 'c' | 'd' | 'e' | 'g' | 'h' | 'S' | 'D' | 'R'));
            let has_fp = stripped
                .chars()
                .any(|ch| matches!(ch, 'f' | 't' | 'u' | 'x' | 'v' | 'w'));
            let has_mem = stripped
                .chars()
                .any(|ch| matches!(ch, 'm' | 'o' | 'V' | 's' | 'A'));
            let has_imm = stripped.chars().any(|ch| matches!(ch, 'i' | 'n' | 'I'));
            kinds[i] = if has_reg {
                OKind::Gp
            } else if has_fp {
                OKind::Fp
            } else if has_mem {
                OKind::Mem
            } else if has_imm {
                OKind::Imm
            } else {
                OKind::Gp
            };
        }
        // Clobbered register names.
        let mut clobber_names: HashSet<String> = HashSet::new();
        for c in clobbers {
            let lc = c.trim().to_ascii_lowercase();
            if lc == "memory" || lc == "cc" || lc.is_empty() {
                continue;
            }
            // Normalize xN/fN names to ABI names so the pool check works.
            if let Some(x) = crate::riscv64::isa::xreg(&lc) {
                clobber_names.insert(crate::riscv64::isa::xreg_name(x).to_string());
            } else if let Some(f) = crate::riscv64::isa::freg(&lc) {
                clobber_names.insert(format!("f{}", f));
            } else {
                clobber_names.insert(lc);
            }
        }
        let gp_pool: Vec<&str> = vec![
            "t0", "t1", "t2", "t3", "t4", "t5", "t6", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7",
        ];
        let fp_pool: Vec<String> = {
            let mut v: Vec<String> = Vec::new();
            for i in 0..12 {
                v.push(format!("ft{}", i));
            }
            for i in 0..8 {
                v.push(format!("fa{}", i));
            }
            v
        };
        let mut used_gp: HashSet<String> = HashSet::new();
        let mut used_fp: HashSet<String> = HashSet::new();
        let mut op_regs: Vec<String> = vec![String::new(); total];
        let mut tied_input: Vec<Option<usize>> = vec![None; n_out];
        let mut tied_of_input: Vec<Option<usize>> = vec![None; n_in];
        // Allocate outputs first (explicit registers in constraints like "a0" not
        // modeled; treat as allocatable GP).
        for i in 0..n_out {
            match kinds[i] {
                OKind::Gp => {
                    let mut chosen = None;
                    for cand in &gp_pool {
                        if !used_gp.contains(*cand) && !clobber_names.contains(*cand) {
                            chosen = Some(cand.to_string());
                            break;
                        }
                    }
                    if chosen.is_none() {
                        // allow reusing a clobbered-by-list register only if not used
                        for cand in &gp_pool {
                            if !used_gp.contains(*cand) {
                                chosen = Some(cand.to_string());
                                break;
                            }
                        }
                    }
                    let reg = chosen.ok_or_else(|| {
                        "riscv64: inline asm ran out of GP registers for constraints".to_string()
                    })?;
                    used_gp.insert(reg.clone());
                    op_regs[i] = reg;
                }
                OKind::Fp => {
                    let mut chosen = None;
                    for cand in &fp_pool {
                        if !used_fp.contains(cand) && !clobber_names.contains(cand) {
                            chosen = Some(cand.clone());
                            break;
                        }
                    }
                    if chosen.is_none() {
                        for cand in &fp_pool {
                            if !used_fp.contains(cand) {
                                chosen = Some(cand.clone());
                                break;
                            }
                        }
                    }
                    let reg = chosen.ok_or_else(|| {
                        "riscv64: inline asm ran out of FP registers for constraints".to_string()
                    })?;
                    used_fp.insert(reg.clone());
                    op_regs[i] = reg;
                }
                _ => {}
            }
        }
        // Allocate inputs (handling tied-digit constraints).
        for j in 0..n_in {
            let idx = n_out + j;
            match kinds[idx] {
                OKind::Tie(d) => {
                    if op_regs[d].is_empty() {
                        if kinds[d] == OKind::Fp {
                            let mut chosen = None;
                            for cand in &fp_pool {
                                if !used_fp.contains(cand) && !clobber_names.contains(cand) {
                                    chosen = Some(cand.clone());
                                    break;
                                }
                            }
                            let reg = chosen.ok_or_else(|| {
                                "riscv64: inline asm ran out of FP registers".to_string()
                            })?;
                            used_fp.insert(reg.clone());
                            op_regs[d] = reg;
                        } else {
                            let mut chosen = None;
                            for cand in &gp_pool {
                                if !used_gp.contains(*cand) && !clobber_names.contains(*cand) {
                                    chosen = Some(cand.to_string());
                                    break;
                                }
                            }
                            let reg = chosen.ok_or_else(|| {
                                "riscv64: inline asm ran out of GP registers".to_string()
                            })?;
                            used_gp.insert(reg.clone());
                            op_regs[d] = reg;
                        }
                    }
                    op_regs[idx] = op_regs[d].clone();
                    tied_of_input[j] = Some(d);
                    tied_input[d] = Some(j);
                }
                OKind::Gp => {
                    let mut chosen = None;
                    for cand in &gp_pool {
                        if !used_gp.contains(*cand) && !clobber_names.contains(*cand) {
                            chosen = Some(cand.to_string());
                            break;
                        }
                    }
                    if chosen.is_none() {
                        for cand in &gp_pool {
                            if !used_gp.contains(*cand) {
                                chosen = Some(cand.to_string());
                                break;
                            }
                        }
                    }
                    let reg = chosen.ok_or_else(|| {
                        "riscv64: inline asm ran out of GP registers for constraints".to_string()
                    })?;
                    used_gp.insert(reg.clone());
                    op_regs[idx] = reg;
                }
                OKind::Fp => {
                    let mut chosen = None;
                    for cand in &fp_pool {
                        if !used_fp.contains(cand) && !clobber_names.contains(cand) {
                            chosen = Some(cand.clone());
                            break;
                        }
                    }
                    if chosen.is_none() {
                        for cand in &fp_pool {
                            if !used_fp.contains(cand) {
                                chosen = Some(cand.clone());
                                break;
                            }
                        }
                    }
                    let reg = chosen.ok_or_else(|| {
                        "riscv64: inline asm ran out of FP registers for constraints".to_string()
                    })?;
                    used_fp.insert(reg.clone());
                    op_regs[idx] = reg;
                }
                _ => {}
            }
        }
        // Memory operand address registers. For RISC-V "+A" operands that the
        // lowering passes as a stack temp value (current lowering), use the
        // temp storage address directly; when lowering passes an address value
        // (pure memory output), load that pointer below. If the address value
        // is itself an Alloca pointer, its storage address is also direct.
        let mut direct_mem: HashMap<usize, String> = HashMap::new();
        let mut mem_direct_storage: HashMap<usize, i64> = HashMap::new();
        let mut mem_lvalue: HashMap<usize, ValueId> = HashMap::new();
        let mut mem_regs: HashMap<usize, String> = HashMap::new();
        for i in 0..total {
            if kinds[i] == OKind::Mem {
                let vid_opt = if i < n_out {
                    aux_temps.get(i).copied()
                } else {
                    Some(real_inputs[i - n_out].2)
                };
                if let Some(lv) = a_lvals.get(&i).copied() {
                    mem_lvalue.insert(i, lv);
                } else if cons[i].contains('A') {
                    if let Some(vid) = vid_opt {
                        if let Some(st) = self.alloca_storage.get(&vid.0).copied() {
                            mem_direct_storage.insert(i, st);
                        }
                    }
                }
                let mut chosen = None;
                for cand in &gp_pool {
                    if !used_gp.contains(*cand) && !clobber_names.contains(*cand) {
                        chosen = Some(cand.to_string());
                        break;
                    }
                }
                if chosen.is_none() {
                    for cand in &gp_pool {
                        if !used_gp.contains(*cand) {
                            chosen = Some(cand.to_string());
                            break;
                        }
                    }
                }
                let reg = chosen.ok_or_else(|| {
                    "riscv64: inline asm ran out of GP registers for memory operands".to_string()
                })?;
                used_gp.insert(reg.clone());
                mem_regs.insert(i, reg);
            }
        }
        // Output types (pointee of the alloca pointer value).
        let mut out_tys: Vec<Type> = Vec::new();
        for i in 0..n_out {
            let ty = aux_temps
                .get(i)
                .map(|pv| match &self.val_type(*pv).kind {
                    TypeKind::Pointer(p) => (**p).clone(),
                    _ => Type::int(64, true),
                })
                .unwrap_or_else(|| Type::int(64, true));
            out_tys.push(ty);
        }
        let out_storage = |this: &Self, i: usize| -> Option<i64> {
            aux_temps.get(i).and_then(|pv| this.alloca_storage.get(&pv.0).copied())
        };
        // RISC-V system call inline asm: the frontend lowers register-asm
        // variables (register ... asm("a0")) as ordinary locals, so the
        // implicit a0/a1/a7 register binding carried by the C source would be
        // lost. The "ecall" templates in the kernel rely on the standard SBI /
        // syscall register assignment; force it here until the shared frontend
        // preserves register-asm operands.
        if template.trim() == "ecall" {
            if n_out == 2 && n_in == 6 {
                let regs = ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"];
                for i in 0..total.min(8) {
                    op_regs[i] = regs[i].to_string();
                    kinds[i] = OKind::Gp;
                    tied_input[i.min(n_out - 1)] = None;
                }
                for j in 0..n_in {
                    tied_of_input[j] = None;
                }
            } else if n_out == 1 && n_in == 3 {
                let regs = ["a0", "a0", "a1", "a7"];
                for i in 0..total.min(4) {
                    op_regs[i] = regs[i].to_string();
                    kinds[i] = OKind::Gp;
                }
                tied_of_input[0] = None;
                tied_of_input[1] = None;
                tied_of_input[2] = None;
            }
        }
        let load_value_into_gp = |this: &mut Self, reg: &str, v: ValueId| {
            let ty = this.val_type(v);
            if let Some(bits) = float_bits(&ty) {
                let off = this.home_off(v);
                if bits == 32 {
                    this.mem_op("lwu", reg, "s0", off);
                } else {
                    this.mem_op("ld", reg, "s0", off);
                }
            } else if this.is_scalar_reg(&ty) {
                this.load_int_val(reg, v);
            } else {
                this.emit_addr(reg, "s0", this.home_off(v));
            }
        };
        let load_value_into_fp = |this: &mut Self, reg: &str, v: ValueId| {
            let ty = this.val_type(v);
            let bits = float_bits(&ty).unwrap_or(64);
            let off = this.home_off(v);
            if bits == 32 {
                this.mem_op("flw", reg, "s0", off);
            } else {
                this.mem_op("fld", reg, "s0", off);
            }
        };
        // Initialize outputs: tied input or '+' preloaded value.
        for i in 0..n_out {
            if op_regs[i].is_empty() {
                continue;
            }
            let reg = op_regs[i].clone();
            if let Some(j) = tied_input[i] {
                let v = real_inputs[j].2;
                if kinds[i] == OKind::Fp || op_regs[i].starts_with("ft") || op_regs[i].starts_with("fa") {
                    load_value_into_fp(self, &reg, v);
                } else {
                    load_value_into_gp(self, &reg, v);
                }
            } else if outputs[i].constraint.contains('+') {
                if let Some(st) = out_storage(self, i) {
                    let oty = out_tys[i].clone();
                    if op_regs[i].starts_with("ft") || op_regs[i].starts_with("fa") {
                        let bits = float_bits(&oty).unwrap_or(64);
                        if bits == 32 {
                            self.mem_op("flw", &reg, "s0", st);
                        } else {
                            self.mem_op("fld", &reg, "s0", st);
                        }
                    } else {
                        let sz = self.ty_size(&norm_ty(&oty, self.structs)).min(8).max(1);
                        self.load_int_off(&reg, st, sz, true);
                    }
                }
            }
        }
        // Load inputs into registers.
        for j in 0..n_in {
            let idx = n_out + j;
            if tied_of_input[j].is_some() {
                continue;
            }
            let v = real_inputs[j].2;
            match kinds[idx] {
                OKind::Gp => {
                    let reg = op_regs[idx].clone();
                    load_value_into_gp(self, &reg, v);
                }
                OKind::Fp => {
                    let reg = op_regs[idx].clone();
                    load_value_into_fp(self, &reg, v);
                }
                _ => {}
            }
        }
        // Load memory addresses.
        for (&i, reg) in mem_regs.clone().iter() {
            if let Some(lv) = mem_lvalue.get(&i).copied() {
                self.load_int_val(reg, lv);
            } else if let Some(st) = mem_direct_storage.get(&i).copied() {
                self.emit_addr(reg, "s0", st);
            } else if i < n_out {
                if let Some(pv) = aux_temps.get(i) {
                    self.load_int_val(reg, *pv);
                }
            } else {
                let v = real_inputs[i - n_out].2;
                self.load_int_val(reg, v);
            }
        }
        // Build operand text.
        let mut texts: Vec<String> = vec![String::new(); total];
        for i in 0..total {
            match kinds[i] {
                OKind::Gp | OKind::Fp => texts[i] = op_regs[i].clone(),
                OKind::Tie(_) => texts[i] = op_regs[i].clone(),
                OKind::Mem => {
                    if let Some(txt) = direct_mem.get(&i) {
                        texts[i] = txt.clone();
                    } else if let Some(reg) = mem_regs.get(&i) {
                        texts[i] = format!("0({})", reg);
                    }
                }
                OKind::Imm => {
                    let v = if i < n_out {
                        aux_temps.get(i).copied()
                    } else {
                        Some(real_inputs[i - n_out].2)
                    };
                    if let Some(vid) = v {
                        if let Some((sym, add)) = self.eval_imm_val(vid, 0) {
                            texts[i] = match sym {
                                None => format!("{}", add),
                                Some(s) => if add == 0 {
                                    s
                                } else if add > 0 {
                                    format!("{}+{}", s, add)
                                } else {
                                    format!("{}{}", s, add)
                                },
                            };
                        } else if self.find_instr(vid).is_some() {
                            texts[i] = "0".to_string();
                        }
                    }
                }
            }
        }
        // Named operands map.
        let mut named: HashMap<String, usize> = HashMap::new();
        for i in 0..n_out {
            if let Some(n) = &outputs[i].name {
                named.insert(n.clone(), i);
            }
        }
        for j in 0..n_in {
            if let Some(n) = &real_inputs[j].1 {
                named.insert(n.clone(), n_out + j);
            }
        }
        // asm goto with outputs: on the jump path the output registers must
        // still be stored back to their SSA homes. Redirect `%l[...]` to small
        // fixup thunks that do the storeback and then jump to the real target.
        let goto_output_fixup = n_out > 0 && !targets.is_empty();
        let mut fix_labels: Vec<String> = Vec::new();
        let mut target_block_labels: Vec<String> = Vec::new();
        let mut temp_refresh: Vec<(ValueId, ValueId, Type)> = Vec::new();
        if goto_output_fixup {
            for (_, bid) in targets {
                fix_labels.push(self.new_label("agof"));
                target_block_labels.push(self.block_label(*bid));
            }
            // The shared optimizer may fold target-block uses onto a Load of
            // an asm output temp that was emitted on the fallthrough path.
            // Recompute every such Load in the jump thunks after refreshing
            // the temp from the output registers.
            let mut temps: HashSet<u32> = HashSet::new();
            for i in 0..n_out {
                if !op_regs[i].is_empty() {
                    if let Some(t) = aux_temps.get(i) {
                        temps.insert(t.0);
                    }
                }
            }
            for b in &self.f.blocks {
                for ins in &b.instrs {
                    if let InstrKind::Load { ptr } = &ins.kind {
                        if temps.contains(&ptr.0) {
                            temp_refresh.push((*ptr, ins.id, ins.ty.clone()));
                        }
                    }
                }
            }
        }
        let mut tgt_names: HashMap<String, String> = HashMap::new();
        for (k, (name, bid)) in targets.iter().enumerate() {
            let dest = if goto_output_fixup {
                fix_labels[k].clone()
            } else {
                self.block_label(*bid)
            };
            tgt_names.insert(name.clone(), dest);
        }
        // Substitute template.
        let mut expanded = String::new();
        let bytes = template.as_bytes();
        let mut p = 0;
        while p < bytes.len() {
            let b = bytes[p];
            if b == b'%' {
                if p + 1 < bytes.len() && bytes[p + 1] == b'%' {
                    expanded.push('%');
                    p += 2;
                    continue;
                }
                // Optional modifier letters: l (label), c (constant), z/i/etc.
                let mut q = p + 1;
                let modc = if q < bytes.len()
                    && matches!(
                        bytes[q],
                        b'l' | b'c' | b'z' | b'i' | b'n' | b'p' | b'a' | b'I'
                    )
                {
                    let m = bytes[q];
                    q += 1;
                    Some(m)
                } else {
                    None
                };
                if q < bytes.len() && bytes[q] == b'[' {
                    if let Some(end) = template[q + 1..].find(']') {
                        let name = &template[q + 1..q + 1 + end];
                        if modc == Some(b'l') {
                            if let Some(lbl) = tgt_names.get(name) {
                                expanded.push_str(lbl);
                            }
                        } else if let Some(&idx) = named.get(name) {
                            expanded.push_str(&texts[idx]);
                        }
                        p = q + 1 + end + 1;
                        continue;
                    }
                }
                if q < bytes.len() && bytes[q].is_ascii_digit() {
                    let mut r = q;
                    while r < bytes.len() && bytes[r].is_ascii_digit() {
                        r += 1;
                    }
                    let idx: usize = template[q..r].parse().unwrap_or(0);
                    if modc == Some(b'l') {
                        if goto_output_fixup {
                            if let Some(lbl) = fix_labels.get(idx) {
                                expanded.push_str(lbl);
                            }
                        } else if let Some((_, bid)) = targets.get(idx) {
                            expanded.push_str(&self.block_label(*bid));
                        }
                    } else if idx < total {
                        expanded.push_str(&texts[idx]);
                    }
                    p = r;
                    continue;
                }
                expanded.push('%');
                p += 1;
                continue;
            }
            expanded.push(b as char);
            p += 1;
        }
        // Emit body lines.
        for raw_line in expanded.lines() {
            for part in raw_line.split(';') {
                let t = part.trim();
                if t.is_empty() {
                    continue;
                }
                self.w(&format!("\t{}", t));
            }
        }
        // Store register outputs back into their temp storage.
        self.store_inline_asm_outputs(&op_regs, &out_tys, &aux_temps, n_out);
        if goto_output_fixup {
            let skip = self.new_label("agos");
            self.w(&format!("\tj {}", skip));
            for k in 0..targets.len() {
                self.w(&format!("{}:", fix_labels[k]));
                self.store_inline_asm_outputs(&op_regs, &out_tys, &aux_temps, n_out);
                for (ptr, lid, ty) in temp_refresh.clone() {
                    self.gen_load(ptr, lid, &ty)?;
                }
                self.w(&format!("\tj {}", target_block_labels[k]));
            }
            self.w(&format!("{}:", skip));
        }
        Ok(())
    }

}

pub fn compile_module_text(
    ir: &IrModule,
    tgt: &TargetInfo,
    structs: &StructTable,
    model: &DataModel,
    opts: &CodeGenOpts,
) -> Result<String, String> {
    compile(ir, tgt, structs, model, opts)
}

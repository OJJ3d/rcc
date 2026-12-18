//! SSA optimizer + AsmProgram peephole. Owner: opt agent.
//! optimize() passes by level:
//! - O0: nothing except (always) dead static function/global elimination? NO: keep everything
//!   at O0 (debug fidelity).
//! - O1+: constant folding (BinOp/Cast of consts incl. float ops, Select const cond, PtrAdd
//!   const offsets on ConstGlobal), copy propagation (substitution map over value ids,
//!   phi-aware), DCE (instructions with no users and no side effects: pure ops; calls/loads/
//!   stores/asm/atomics kept), trivial phi removal (single incoming / self-reference),
//!   mem2reg: promote allocas of scalar types (non-volatile, address not taken except
//!   load/store, not VLA) using standard SSA construction with phi insertion at dominators
//!   (implement simple iterative algorithm: compute dominators, iterated DF phi placement,
//!   renaming walk). This is required for reasonable code.
use crate::ast::{align_of, size_of, BinOp, DataModel, Type, TypeKind, UnOp};
use crate::asm::{AsmItem, AsmProgram, Operand};
use crate::ir::{BlockId, Instr, InstrKind, IrFunction, IrModule, Terminator, ValueId};
use crate::target::Arch;
use std::collections::{HashMap, HashSet, VecDeque};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Default)]
pub enum OptLevel {
    #[default]
    O0,
    O1,
    O2,
    O3,
    Os,
    Oz,
}

pub fn optimize(m: &mut IrModule, level: OptLevel, model: &DataModel) {
    // GNU extern-inline definitions emit no standalone copy (calls are
    // inlined; a leftover call is a loud undefined reference, matching
    // C99 inline semantics). Prevents multiple-definition link errors
    // from header-defined extern inline functions (e.g. native_save_fl).
    m.functions.retain(|f| f.is_static || !f.is_inline || f.plain_inline || f.weak || f.used);
    // Dead control-flow regions (e.g. unselected switch(sizeof(...)) cases
    // whose default calls compiletime_error stubs) must not emit code: drop
    // blocks not reachable from entry at every optimization level.
    for f in m.functions.iter_mut() {
        prune_unreachable(f);
    }
    if level == OptLevel::O0 {
        return;
    }
    let no_opt = std::env::var_os("RCC_NO_OPT").is_some();
    for f in m.functions.iter_mut() {
        if no_opt { continue; }
        optimize_function(f, model);
    }
    if no_opt { return; }
    eliminate_unused_args(m);
    eliminate_dead_inline(m);
}

/// Calls to functions defined in this module whose parameters are unused can
/// drop pure argument computations (e.g. empty config stub
/// `apply_retpolines(__retpoline_sites, __retpoline_sites_end)` in a config
/// where the linker script does not define those section-bound symbols).
/// The ABI slot stays, filled with a fresh zeroed Undef value.
fn eliminate_unused_args(m: &mut IrModule) {
    let mut info: HashMap<String, (Vec<bool>, Vec<Type>)> = HashMap::new();
    for f in &m.functions {
        if f.blocks.is_empty() || f.params.is_empty() {
            continue;
        }
        // A weak function may be overridden by a strong definition at link
        // time (e.g. the weak empty release_thread() in exit.c replaced by
        // arch/x86 release_thread()); its caller arguments must stay live.
        if f.weak || f.alias.is_some() {
            continue;
        }
        let mut used: HashSet<ValueId> = HashSet::new();
        for b in &f.blocks {
            for i in &b.instrs {
                for o in instr_operands_in_kind(&i.kind) {
                    used.insert(o);
                }
            }
            for o in term_operands(&b.term) {
                used.insert(o);
            }
        }
        let unused: Vec<bool> = (0..f.params.len())
            .map(|i| !used.contains(&ValueId(i as u32)))
            .collect();
        if unused.iter().any(|x| *x) {
            info.insert(
                f.name.clone(),
                (unused, f.params.iter().map(|p| p.ty.clone()).collect()),
            );
        }
    }
    if info.is_empty() {
        return;
    }
    let mut any_changed = false;
    for f in m.functions.iter_mut() {
        if f.blocks.is_empty() {
            continue;
        }
        let mut defs: HashMap<ValueId, InstrKind> = HashMap::new();
        let mut next_id: u32 = 0;
        for b in &f.blocks {
            for i in &b.instrs {
                defs.insert(i.id, i.kind.clone());
                if i.id.0 >= next_id {
                    next_id = i.id.0 + 1;
                }
            }
        }
        let mut new_instrs: Vec<Instr> = Vec::new();
        let mut touched = false;
        for b in f.blocks.iter_mut() {
            for ins in b.instrs.iter_mut() {
                let span = ins.span;
                if let InstrKind::Call { callee, args, .. } = &mut ins.kind {
                    let callee = *callee;
                    let fname = match defs.get(&callee) {
                        Some(InstrKind::ConstGlobal(n, 0)) => Some(n.clone()),
                        _ => None,
                    };
                    let Some(fname) = fname else { continue };
                    let Some((unused, ptys)) = info.get(&fname) else { continue };
                    for (idx, arg) in args.iter_mut().enumerate() {
                        if idx >= unused.len() || !unused[idx] {
                            continue;
                        }
                        let pure = match defs.get(arg) {
                            Some(k) => !has_side_effect(k),
                            None => true,
                        };
                        if pure {
                            let id = ValueId(next_id);
                            next_id += 1;
                            new_instrs.push(Instr {
                                id,
                                kind: InstrKind::Undef,
                                ty: ptys[idx].clone(),
                                span,
                            });
                            *arg = id;
                            touched = true;
                        }
                    }
                }
            }
        }
        if touched {
            any_changed = true;
            if let Some(entry) = f.blocks.first_mut() {
                entry.instrs.splice(0..0, new_instrs);
            }
        }
    }
    if any_changed {
        for f in m.functions.iter_mut() {
            dce(f);
        }
    }
}

fn eliminate_dead_inline(m: &mut IrModule) {
    fn scan_const(c: &crate::ir::IrConst, refs: &mut HashSet<String>) {
        match c {
            crate::ir::IrConst::Global(n, _) => { refs.insert(n.clone()); }
            crate::ir::IrConst::Array(v) | crate::ir::IrConst::Struct(v) => {
                for x in v { scan_const(x, refs); }
            }
            _ => {}
        }
    }
    // Mark-and-sweep from roots: externally-visible functions, weak/used
    // functions, and anything referenced from global initializers, alias
    // targets, or inline-asm templates. Static functions/globals reachable
    // only from other dead code are dropped (GCC-equivalent DCE; keeps
    // e.g. vdso objects free of unused header inline bodies that would
    // drag in undefined kernel symbols and dynamic relocations).
    let func_names: Vec<String> = m.functions.iter().map(|f| f.name.clone()).collect();
    let global_names: Vec<String> = m.globals.iter().map(|g| g.name.clone()).collect();
    let mut reachable: HashSet<String> = HashSet::new();
    let mut work: Vec<String> = Vec::new();
    let seed = |name: &str, reachable: &mut HashSet<String>, work: &mut Vec<String>| {
        if reachable.insert(name.to_string()) { work.push(name.to_string()); }
    };
    // Roots from global initializers of kept (non-static or used/weak) globals.
    for g in &m.globals {
        if g.is_static && !g.weak && !g.used { continue; }
        if let Some(init) = &g.init { scan_const(init, &mut reachable); }
        if let Some(a) = &g.alias { seed(a, &mut reachable, &mut work); }
        seed(&g.name.clone(), &mut reachable, &mut work);
    }
    for f in m.functions.iter() {
        if let Some(a) = &f.alias { seed(a, &mut reachable, &mut work); }
        if !f.is_static || f.weak || f.used {
            seed(&f.name.clone(), &mut reachable, &mut work);
        }
    }
    for n in reachable.clone() { work.push(n); }
    let by_name: HashMap<&str, &IrFunction> = m.functions.iter().map(|f| (f.name.as_str(), f)).collect();
    let global_by_name: HashMap<&str, &crate::ir::IrGlobal> =
        m.globals.iter().map(|g| (g.name.as_str(), g)).collect();
    while let Some(name) = work.pop() {
        if let Some(g) = global_by_name.get(name.as_str()) {
            if let Some(init) = &g.init {
                let mut refs = HashSet::new();
                scan_const(init, &mut refs);
                for r in refs { seed(&r, &mut reachable, &mut work); }
            }
            if let Some(a) = &g.alias { seed(a, &mut reachable, &mut work); }
        }
        if let Some(f) = by_name.get(name.as_str()) {
            for b in &f.blocks {
                for ins in &b.instrs {
                    match &ins.kind {
                        InstrKind::ConstGlobal(n, _) => seed(n, &mut reachable, &mut work),
                        InstrKind::InlineAsm { template, .. } => {
                            for cand in func_names.iter().chain(global_names.iter()) {
                                if template.contains(cand.as_str()) {
                                    seed(cand, &mut reachable, &mut work);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            if let Some(a) = &f.alias { seed(a, &mut reachable, &mut work); }
        }
    }
    m.functions.retain(|f| !f.is_static || f.weak || f.used || reachable.contains(&f.name));
    m.globals.retain(|g| !g.is_static || g.weak || g.used || reachable.contains(&g.name));
}

/// Drop instructions/blocks not reachable from the entry block. asm goto
/// target blocks are CFG successors of their InlineAsm instruction.
fn prune_unreachable(f: &mut IrFunction) {
    if f.blocks.is_empty() {
        return;
    }
    // Actual successor sets (terminator edges plus asm-goto targets).
    let mut succ: HashMap<BlockId, HashSet<BlockId>> = HashMap::new();
    for blk in &f.blocks {
        let mut s: HashSet<BlockId> = successors_of(&blk.term).into_iter().collect();
        for i in &blk.instrs {
            if let InstrKind::InlineAsm { targets, .. } = &i.kind {
                for (_, tb) in targets {
                    s.insert(*tb);
                }
            }
        }
        succ.insert(blk.id, s);
    }
    let entry = f.blocks[0].id;
    let mut reach: HashSet<BlockId> = HashSet::new();
    let mut work: Vec<BlockId> = vec![entry];
    while let Some(b) = work.pop() {
        if !reach.insert(b) {
            continue;
        }
        if let Some(ss) = succ.get(&b) {
            for s in ss {
                if !reach.contains(s) { work.push(*s); }
            }
        }
    }
    let dropped = !f.blocks.iter().all(|b| reach.contains(&b.id));
    if dropped {
        // Automatic storage must exist even when its declaration sits in a
        // block that cannot be reached (e.g. `switch (x) { int y; case 1: ... }`
        // or a declaration jumped over by goto). Keep static allocas that are
        // referenced from reachable code by moving them to the entry block;
        // prune_unreachable has no other home for their storage.
        let mut used: HashSet<ValueId> = HashSet::new();
        for b in &f.blocks {
            if !reach.contains(&b.id) { continue; }
            for i in &b.instrs {
                for v in instr_operands_in_kind(&i.kind) {
                    used.insert(v);
                }
            }
            for v in term_operands(&b.term) {
                used.insert(v);
            }
        }
        let mut preserved: Vec<Instr> = Vec::new();
        for b in &f.blocks {
            if reach.contains(&b.id) { continue; }
            for i in &b.instrs {
                if matches!(&i.kind, InstrKind::Alloca { count: None }) && used.contains(&i.id) {
                    preserved.push(i.clone());
                }
            }
        }
        f.blocks.retain(|b| reach.contains(&b.id));
        if !preserved.is_empty() {
            if let Some(entry_blk) = f.blocks.iter_mut().find(|b| b.id == entry) {
                preserved.append(&mut entry_blk.instrs);
                entry_blk.instrs = preserved;
            }
        }
    }
    // Phi inputs must come from a predecessor block that actually has an
    // edge to this block (fold_terminators may have removed an edge without
    // deleting its predecessor).
    for b in f.blocks.iter_mut() {
        let bid = b.id;
        for i in b.instrs.iter_mut() {
            if let InstrKind::Phi { incoming } = &mut i.kind {
                incoming.retain(|(_, pb)| {
                    succ.get(pb).map(|s| s.contains(&bid)).unwrap_or(false)
                });
            }
        }
    }
}

/// Simplify branch conditions: `cond != 0` where `cond` is an integer or
/// pointer is equivalent to testing `cond` itself. This collapses the
/// lowering's to_bool chain (`cmp; setcc; store; test; jcc`) so codegen can
/// branch directly on the comparison flags.
fn simplify_condbr(f: &mut IrFunction) -> bool {
    let mut defs: HashMap<ValueId, InstrKind> = HashMap::new();
    let tmap = ty_map(f);
    for b in &f.blocks {
        for i in &b.instrs {
            defs.insert(i.id, i.kind.clone());
        }
    }
    let cmap = const_map(f);
    let is_zero = |v: ValueId| -> bool {
        matches!(cmap.get(&v), Some(ConstVal::Int(0)))
    };
    let is_int_or_ptr = |v: ValueId| -> bool {
        let Some(t) = tmap.get(&v) else { return false };
        (t.is_integer() || t.is_pointer()) && !t.is_float()
    };
    let truth_bits = |t: &Type| -> Option<u32> {
        match &t.kind {
            TypeKind::Int { bits, .. } => Some(*bits),
            TypeKind::Bool => Some(8),
            TypeKind::Enum(_) => Some(32),
            _ => None,
        }
    };
    let cast_preserves = |k: &crate::ir::CastKind, src: ValueId, dst: ValueId| -> bool {
        let (Some(st), Some(dt)) = (tmap.get(&src), tmap.get(&dst)) else { return false };
        match k {
            crate::ir::CastKind::ExtS | crate::ir::CastKind::ExtU => match (truth_bits(st), truth_bits(dt)) {
                (Some(sb), Some(db)) => db >= sb && (st.is_integer() || matches!(st.kind, TypeKind::Bool | TypeKind::Enum(_))),
                _ => false,
            },
            crate::ir::CastKind::BitCast => match (truth_bits(st), truth_bits(dt)) {
                (Some(sb), Some(db)) => sb == db,
                _ => matches!(st.kind, TypeKind::Pointer(_)) && matches!(dt.kind, TypeKind::Pointer(_)),
            },
            _ => false,
        }
    };
    let mut changed = false;
    for b in f.blocks.iter_mut() {
        let cond = match &b.term {
            Terminator::CondBr { cond, .. } => *cond,
            _ => continue,
        };
        let mut new_cond = cond;
        let mut swapped = false;
        for _ in 0..8 {
            match defs.get(&new_cond) {
                Some(InstrKind::BinOp(BinOp::Ne, a, c)) => {
                    let pick = if is_zero(*c) && is_int_or_ptr(*a) {
                        Some(*a)
                    } else if is_zero(*a) && is_int_or_ptr(*c) {
                        Some(*c)
                    } else {
                        None
                    };
                    match pick {
                        Some(v) if v != new_cond => new_cond = v,
                        _ => break,
                    }
                }
                Some(InstrKind::BinOp(BinOp::Eq, a, c)) => {
                    // `x == 0` is the negation of `x`'s truthiness.
                    let pick = if is_zero(*c) && is_int_or_ptr(*a) {
                        Some(*a)
                    } else if is_zero(*a) && is_int_or_ptr(*c) {
                        Some(*c)
                    } else {
                        None
                    };
                    match pick {
                        Some(v) if v != new_cond => {
                            new_cond = v;
                            swapped = !swapped;
                        }
                        _ => break,
                    }
                }
                Some(InstrKind::UnOp(UnOp::Not, a)) if is_int_or_ptr(*a) => {
                    if *a == new_cond {
                        break;
                    }
                    new_cond = *a;
                    swapped = !swapped;
                }
                Some(InstrKind::Cast(k, a)) if cast_preserves(k, *a, new_cond) && *a != new_cond => {
                    new_cond = *a;
                }
                Some(InstrKind::UnOp(UnOp::Pos, a)) if is_int_or_ptr(*a) && *a != new_cond => {
                    new_cond = *a;
                }
                _ => break,
            }
        }
        if new_cond != cond || swapped {
            if let Terminator::CondBr { cond: slot, t, f } = &mut b.term {
                *slot = new_cond;
                if swapped {
                    std::mem::swap(t, f);
                }
                changed = true;
            }
        }
    }
    changed
}

/// Fold branch terminators whose tested value became constant (e.g. an
/// inlined config helper returning false, or `mask & 0`). Dead target
/// blocks are then dropped by prune_unreachable.
fn fold_terminators(f: &mut IrFunction) -> bool {
    let cmap = const_map(f);
    let mut changed = false;
    for b in f.blocks.iter_mut() {
        let term = b.term.clone();
        match term {
            Terminator::CondBr { cond, t, f: fb } => {
                if t == fb {
                    b.term = Terminator::Br(t);
                    changed = true;
                    continue;
                }
                if let Some(c) = cmap.get(&cond) {
                    let v = as_int(c).or_else(|| as_float(c).map(|x| if x == 0.0 { 0 } else { 1 }));
                    if let Some(v) = v {
                        b.term = Terminator::Br(if v != 0 { t } else { fb });
                        changed = true;
                    }
                }
            }
            Terminator::Switch { val, default, cases } => {
                if cases.iter().all(|(_, b)| *b == default) {
                    b.term = Terminator::Br(default);
                    changed = true;
                    continue;
                }
                if let Some(v) = cmap.get(&val).and_then(as_int) {
                    let target = cases
                        .iter()
                        .find(|(k, _)| *k == v)
                        .map(|(_, b)| *b)
                        .unwrap_or(default);
                    b.term = Terminator::Br(target);
                    changed = true;
                }
            }
            _ => {}
        }
    }
    changed
}

fn optimize_function(f: &mut IrFunction, model: &DataModel) {
    let off: std::collections::HashSet<String> = std::env::var("RCC_OPT_OFF")
        .map(|s| s.split(',').map(|x| x.trim().to_string()).collect())
        .unwrap_or_default();
    let off_funcs: std::collections::HashSet<String> = std::env::var("RCC_OPT_OFF_FUNCS")
        .map(|s| s.split(',').map(|x| x.trim().to_string()).collect())
        .unwrap_or_default();
    let fn_off = off_funcs.contains(f.name.as_str());
    let on = |name: &str| !off.contains(name) && !fn_off;
    for _ in 0..2 {
        if on("mem2reg") { mem2reg(f, model); }
        for _ in 0..12 {
            let mut changed = if on("fold") { fold_pass(f, model) } else { false };
            if on("foldterm") { changed |= fold_terminators(f); }
            if on("simplifycond") { changed |= simplify_condbr(f); }
            if on("copyprop") { changed |= copy_propagate(f, model); }
            if on("trivialphi") { changed |= trivial_phi(f); }
            if on("mergeblocks") { changed |= merge_trivial_blocks(f); }
            if changed {
                // Also drops phi incoming edges from folded-away branch
                // predecessors, so single-predecessor phis collapse on the
                // next iteration.
                prune_unreachable(f);
            }
            if !changed {
                break;
            }
        }
        dce(f);
    }
    // Cross-block simplification: distribute branches on boolean-result
    // phis and coalesce linear blocks (which exposes branch-on-phi and
    // comparison/branch fusion), then rerun local simplification.
    if on("xblock") {
    for _ in 0..48 {
        let pushed = push_condbr_through_phi(f);
        let merged = if pushed { false } else { merge_trivial_blocks(f) };
        if !pushed && !merged {
            break;
        }
        prune_unreachable(f);
        for _ in 0..8 {
            let mut changed = fold_pass(f, model);
            changed |= fold_terminators(f);
            changed |= simplify_condbr(f);
            changed |= copy_propagate(f, model);
            changed |= trivial_phi(f);
            let m2 = if changed { false } else { merge_trivial_blocks(f) };
            changed |= m2;
            if changed {
                prune_unreachable(f);
            }
            dce(f);
            if !changed {
                break;
            }
        }
    }
    }
    prune_unreachable(f);
}

/// Coalesce a block B into its unique predecessor A when A ends in an
/// unconditional branch to B, B has no label/phi (so goto/asm targets and SSA
/// edge values are unaffected), and B does not branch back to A. This joins
/// branch conditions with their defining comparisons across empty landing
/// blocks and enables the branch-on-phi fold.
fn merge_trivial_blocks(f: &mut IrFunction) -> bool {
    if f.blocks.len() < 2 {
        return false;
    }
    let entry_id = f.blocks[0].id;
    let mut asm_targets: HashSet<BlockId> = HashSet::new();
    for b in &f.blocks {
        for i in &b.instrs {
            if let InstrKind::InlineAsm { targets, .. } = &i.kind {
                for (_, tb) in targets {
                    asm_targets.insert(*tb);
                }
            }
        }
    }
    for ai in 0..f.blocks.len() {
        let a_id = f.blocks[ai].id;
        let b_id = match &f.blocks[ai].term {
            Terminator::Br(x) => *x,
            _ => continue,
        };
        if b_id == a_id || b_id == entry_id {
            continue;
        }
        let Some(bi) = f.blocks.iter().position(|b| b.id == b_id) else { continue };
        if f.blocks[bi].label.is_some() || asm_targets.contains(&b_id) {
            continue;
        }
        if f.blocks[bi].instrs.iter().any(|i| matches!(i.kind, InstrKind::Phi { .. })) {
            continue;
        }
        let b_term = f.blocks[bi].term.clone();
        let succs = successors_of(&b_term);
        if succs.contains(&a_id) || succs.contains(&b_id) {
            continue;
        }
        // B must have A as its only predecessor.
        let mut only_a = true;
        for b in &f.blocks {
            match &b.term {
                Terminator::Br(x) => {
                    if *x == b_id && b.id != a_id {
                        only_a = false;
                        break;
                    }
                }
                Terminator::CondBr { t, f, .. } => {
                    if *t == b_id || *f == b_id {
                        only_a = false;
                        break;
                    }
                }
                Terminator::Switch { default, cases, .. } => {
                    if *default == b_id || cases.iter().any(|c| c.1 == b_id) {
                        only_a = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if !only_a {
            continue;
        }
        // Reject if a successor phi already has an incoming entry from A
        // (e.g. stale from a just-folded branch): rewriting B's incoming to A
        // would create two entries for the same predecessor.
        let mut ok = true;
        for &x in &succs {
            if let Some(sb) = f.blocks.iter().find(|b| b.id == x) {
                for ins in &sb.instrs {
                    if let InstrKind::Phi { incoming } = &ins.kind {
                        if incoming.iter().any(|(_, blk)| *blk == a_id) {
                            ok = false;
                            break;
                        }
                    }
                }
            }
            if !ok {
                break;
            }
        }
        if !ok {
            continue;
        }
        // Any phi in B's successors sees the edge from A instead of B.
        for &x in &succs {
            if let Some(xi) = f.blocks.iter().position(|b| b.id == x) {
                for ins in f.blocks[xi].instrs.iter_mut() {
                    if let InstrKind::Phi { incoming } = &mut ins.kind {
                        for (_, blk) in incoming.iter_mut() {
                            if *blk == b_id {
                                *blk = a_id;
                            }
                        }
                    }
                }
            }
        }
        let b_instrs = f.blocks[bi].instrs.clone();
        f.blocks[ai].instrs.extend(b_instrs);
        f.blocks[ai].term = b_term;
        f.blocks.retain(|b| b.id != b_id);
        return true;
    }
    false
}

/// If a block consists solely of a boolean phi and a conditional branch on
/// that phi, push the branch into the predecessor edges: each edge now
/// branches on the phi value supplied by that edge. Predecessor edges that
/// supply a constant redirect directly to the taken target. This removes the
/// phi copy/load/test sequence for short-circuit and ternary conditions and
/// exposes the incoming comparisons to branch fusion.
fn push_condbr_through_phi(f: &mut IrFunction) -> bool {
    if f.blocks.len() < 2 {
        return false;
    }
    let entry_id = f.blocks[0].id;
    // Inline-asm goto targets are named blocks; never delete a block that is
    // referenced as one.
    let mut asm_targets: HashSet<BlockId> = HashSet::new();
    for b in &f.blocks {
        for i in &b.instrs {
            if let InstrKind::InlineAsm { targets, .. } = &i.kind {
                for (_, tb) in targets {
                    asm_targets.insert(*tb);
                }
            }
        }
    }
    let mut uses: HashMap<ValueId, usize> = HashMap::new();
    for b in &f.blocks {
        for i in &b.instrs {
            for v in instr_operands_in_kind(&i.kind) {
                *uses.entry(v).or_insert(0) += 1;
            }
        }
        for v in term_operands(&b.term) {
            *uses.entry(v).or_insert(0) += 1;
        }
    }
    let consts = const_map(f);
    let truth_of = |v: ValueId| -> Option<bool> {
        let c = consts.get(&v)?;
        match c {
            ConstVal::Int(x) => Some(*x != 0),
            ConstVal::Float(x) => Some(*x != 0.0),
            _ => None,
        }
    };
    for mi in 0..f.blocks.len() {
        let m_id = f.blocks[mi].id;
        let (cond, t, ff) = match &f.blocks[mi].term {
            Terminator::CondBr { cond, t, f } => (*cond, *t, *f),
            _ => continue,
        };
        if m_id == entry_id || f.blocks[mi].label.is_some() || asm_targets.contains(&m_id) {
            continue;
        }
        if t == ff || t == m_id || ff == m_id {
            continue;
        }
        if f.blocks[mi].instrs.len() != 1 {
            continue;
        }
        if f.blocks[mi].instrs[0].id != cond {
            continue;
        }
        let incoming: Vec<(ValueId, BlockId)> = match &f.blocks[mi].instrs[0].kind {
            InstrKind::Phi { incoming } => incoming.clone(),
            _ => continue,
        };
        if incoming.is_empty() || uses.get(&cond).copied().unwrap_or(0) != 1 {
            continue;
        }
        // Each predecessor must appear exactly once, and the incoming value
        // must not be the phi itself or defined in the block being removed.
        let mut in_preds: HashSet<BlockId> = HashSet::new();
        let mut ok = true;
        for (val, pb) in &incoming {
            if *pb == m_id || !in_preds.insert(*pb) || *val == cond {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        if in_preds.contains(&t) || in_preds.contains(&ff) {
            continue;
        }
        // Enumerate predecessors from terminators. Switch edges and asm-goto
        // provenance are rejected: their multi-way shape does not give one
        // unique phi incoming per predecessor edge.
        let mut term_preds: HashSet<BlockId> = HashSet::new();
        for b in &f.blocks {
            match &b.term {
                Terminator::Br(x) if *x == m_id => {
                    term_preds.insert(b.id);
                }
                Terminator::CondBr { t: bt, f: bf, .. } => {
                    let cnt = usize::from(*bt == m_id) + usize::from(*bf == m_id);
                    if cnt == 2 {
                        ok = false;
                        break;
                    }
                    if cnt == 1 {
                        term_preds.insert(b.id);
                    }
                }
                Terminator::Switch { default, cases, .. } => {
                    let mut cnt = usize::from(*default == m_id);
                    for (_, x) in cases {
                        if *x == m_id {
                            cnt += 1;
                        }
                    }
                    if cnt > 0 {
                        ok = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if !ok || term_preds != in_preds {
            continue;
        }
        // Check every predecessor can be rewritten.
        let mut edge_dest: Vec<(BlockId, Option<BlockId>)> = Vec::new();
        for (val, pb) in &incoming {
            let pbix = f.blocks.iter().position(|b| b.id == *pb).unwrap();
            match &f.blocks[pbix].term {
                Terminator::Br(x) if *x == m_id => {
                    edge_dest.push((*pb, None));
                }
                Terminator::CondBr { t: bt, f: bf, .. } => {
                    let Some(truth) = truth_of(*val) else {
                        ok = false;
                        break;
                    };
                    let is_t = *bt == m_id;
                    let dest = if truth { t } else { ff };
                    let other = if is_t { *bf } else { *bt };
                    if other == dest {
                        ok = false;
                        break;
                    }
                    edge_dest.push((*pb, Some(dest)));
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            continue;
        }
        let mut new_edges: Vec<(BlockId, BlockId)> = Vec::new();
        for (idx, (_val, pb)) in incoming.iter().enumerate() {
            if edge_dest[idx].1.is_some() {
                new_edges.push((*pb, edge_dest[idx].1.unwrap()));
            } else {
                new_edges.push((*pb, t));
                new_edges.push((*pb, ff));
            }
        }
        // Successors with phis must have exactly one incoming from M.
        let mut succ_ids: Vec<BlockId> = vec![t];
        if ff != t {
            succ_ids.push(ff);
        }
        for x in &succ_ids {
            if let Some(sb) = f.blocks.iter().find(|b| b.id == *x) {
                for sb_ins in &sb.instrs {
                    if let InstrKind::Phi { incoming: inc } = &sb_ins.kind {
                        let n = inc.iter().filter(|(_, b)| *b == m_id).count();
                        if n != 1 {
                            ok = false;
                            break;
                        }
                        for (pred, succ) in &new_edges {
                            if *succ == *x && inc.iter().any(|(_, b)| b == pred) {
                                ok = false;
                                break;
                            }
                        }
                        if !ok {
                            break;
                        }
                    }
                }
            }
            if !ok {
                break;
            }
        }
        if !ok {
            continue;
        }
        // Replicate successor phi inputs from M to the new incoming edges.
        for x in &succ_ids {
            let Some(sbix) = f.blocks.iter().position(|b| b.id == *x) else { continue };
            for sb_ins in f.blocks[sbix].instrs.iter_mut() {
                if let InstrKind::Phi { incoming: inc } = &mut sb_ins.kind {
                    let m_vals: Vec<ValueId> =
                        inc.iter().filter(|(_, b)| *b == m_id).map(|(v, _)| *v).collect();
                    if m_vals.len() != 1 {
                        continue;
                    }
                    let v = m_vals[0];
                    let mut added: Vec<(ValueId, BlockId)> = Vec::new();
                    for (pred, succ) in &new_edges {
                        if *succ == *x {
                            added.push((v, *pred));
                        }
                    }
                    inc.retain(|(_, b)| *b != m_id);
                    inc.extend(added);
                }
            }
        }
        // Rewrite predecessor terminators.
        for (idx, (val, pb)) in incoming.iter().enumerate() {
            let pbix = f.blocks.iter().position(|b| b.id == *pb).unwrap();
            match f.blocks[pbix].term.clone() {
                Terminator::Br(x) if x == m_id => {
                    f.blocks[pbix].term = Terminator::CondBr { cond: *val, t, f: ff };
                }
                Terminator::CondBr { cond: pc, t: bt, f: bf } => {
                    let dest = edge_dest[idx].1.unwrap();
                    let nt = if bt == m_id { dest } else { bt };
                    let nf = if bf == m_id { dest } else { bf };
                    f.blocks[pbix].term = if nt == nf {
                        Terminator::Br(nt)
                    } else {
                        Terminator::CondBr { cond: pc, t: nt, f: nf }
                    };
                }
                _ => {}
            }
        }
        f.blocks.retain(|b| b.id != m_id);
        return true;
    }
    false
}

// ---------- shared helpers ----------

fn successors_of(t: &Terminator) -> Vec<BlockId> {
    match t {
        Terminator::Br(b) => vec![*b],
        Terminator::CondBr { t, f, .. } => vec![*t, *f],
        Terminator::Switch { default, cases, .. } => {
            let mut v = vec![*default];
            v.extend(cases.iter().map(|c| c.1));
            v
        }
        Terminator::Ret(_) | Terminator::Unreachable => Vec::new(),
    }
}

fn term_operands(t: &Terminator) -> Vec<ValueId> {
    match t {
        Terminator::CondBr { cond, .. } => vec![*cond],
        Terminator::Switch { val, .. } => vec![*val],
        Terminator::Ret(Some(v)) => vec![*v],
        _ => Vec::new(),
    }
}

fn instr_operands_in_kind(k: &InstrKind) -> Vec<ValueId> {
    match k {
        InstrKind::BinOp(_, a, b) => vec![*a, *b],
        InstrKind::UnOp(_, a) => vec![*a],
        InstrKind::Cast(_, a) => vec![*a],
        InstrKind::Load { ptr } => vec![*ptr],
        InstrKind::Store { ptr, val } => vec![*ptr, *val],
        InstrKind::PtrAdd(a, b) => vec![*a, *b],
        InstrKind::Call { callee, args, sizes, .. } => {
            let mut v = vec![*callee];
            v.extend(args.iter().copied());
            v.extend(sizes.iter().flatten().copied());
            v
        }
        InstrKind::Phi { incoming } => incoming.iter().map(|c| c.0).collect(),
        InstrKind::Alloca { count } => count.iter().copied().collect(),
        InstrKind::Select { cond, a, b } => vec![*cond, *a, *b],
        InstrKind::VaStart { ap, .. } => vec![*ap],
        InstrKind::VaCopy { dst, src } => vec![*dst, *src],
        InstrKind::VaEnd { ap } => vec![*ap],
        InstrKind::VaArg { ap, size } => {
            let mut v = vec![*ap];
            v.extend(size.iter().copied());
            v
        }
        InstrKind::AggCopyFromValue { dst, src, size } => {
            let mut v = vec![*dst, *src];
            v.extend(size.iter().copied());
            v
        }
        InstrKind::SaveRsp { slot } => vec![*slot],
        InstrKind::RestoreRsp { slot } => vec![*slot],
        InstrKind::AtomicLoad { ptr, .. } => vec![*ptr],
        InstrKind::AtomicStore { ptr, val, .. } => vec![*ptr, *val],
        InstrKind::AtomicRmw { ptr, val, .. } => vec![*ptr, *val],
        InstrKind::AtomicCmpXchg { ptr, expected_ptr, new_val, .. } => vec![*ptr, *expected_ptr, *new_val],
        InstrKind::InlineAsm { inputs, .. } => inputs.iter().map(|i| i.2).collect(),
        InstrKind::ConstInt(_)
        | InstrKind::ConstFloat(_)
        | InstrKind::ConstLongDouble(_)
        | InstrKind::ConstGlobal(..)
        | InstrKind::ConstReg(_)
        | InstrKind::ConstBlockAddr(..)
        | InstrKind::Undef
        | InstrKind::Fence { .. } => Vec::new(),
    }
}

fn resolve(id: ValueId, subst: &HashMap<ValueId, ValueId>) -> ValueId {
    let mut cur = id;
    let mut guard = 0usize;
    loop {
        match subst.get(&cur) {
            Some(&n) if n != cur && guard < 100000 => {
                cur = n;
                guard += 1;
            }
            _ => return cur,
        }
    }
}

fn rewrite_kind(k: &mut InstrKind, subst: &HashMap<ValueId, ValueId>) {
    fn r(v: &mut ValueId, s: &HashMap<ValueId, ValueId>) {
        *v = resolve(*v, s);
    }
    match k {
        InstrKind::BinOp(_, a, b) => {
            r(a, subst);
            r(b, subst);
        }
        InstrKind::UnOp(_, a) => r(a, subst),
        InstrKind::Cast(_, a) => r(a, subst),
        InstrKind::Load { ptr } => r(ptr, subst),
        InstrKind::Store { ptr, val } => {
            r(ptr, subst);
            r(val, subst);
        }
        InstrKind::PtrAdd(a, b) => {
            r(a, subst);
            r(b, subst);
        }
        InstrKind::Call { callee, args, sizes, .. } => {
            r(callee, subst);
            for a in args.iter_mut() {
                r(a, subst);
            }
            for s in sizes.iter_mut().flatten() {
                r(s, subst);
            }
        }
        InstrKind::Phi { incoming } => {
            for c in incoming.iter_mut() {
                r(&mut c.0, subst);
            }
        }
        InstrKind::Alloca { count } => {
            if let Some(c) = count.as_mut() {
                r(c, subst);
            }
        }
        InstrKind::Select { cond, a, b } => {
            r(cond, subst);
            r(a, subst);
            r(b, subst);
        }
        InstrKind::VaStart { ap, .. } => r(ap, subst),
        InstrKind::VaCopy { dst, src } => {
            r(dst, subst);
            r(src, subst);
        }
        InstrKind::VaEnd { ap } => r(ap, subst),
        InstrKind::VaArg { ap, size } => {
            r(ap, subst);
            if let Some(s) = size { r(s, subst); }
        }
        InstrKind::AggCopyFromValue { dst, src, size } => {
            r(dst, subst);
            r(src, subst);
            if let Some(s) = size { r(s, subst); }
        }
        InstrKind::SaveRsp { slot } => r(slot, subst),
        InstrKind::RestoreRsp { slot } => r(slot, subst),
        InstrKind::AtomicLoad { ptr, .. } => r(ptr, subst),
        InstrKind::AtomicStore { ptr, val, .. } => {
            r(ptr, subst);
            r(val, subst);
        }
        InstrKind::AtomicRmw { ptr, val, .. } => {
            r(ptr, subst);
            r(val, subst);
        }
        InstrKind::AtomicCmpXchg { ptr, expected_ptr, new_val, .. } => {
            r(ptr, subst);
            r(expected_ptr, subst);
            r(new_val, subst);
        }
        InstrKind::InlineAsm { inputs, .. } => {
            for i in inputs.iter_mut() {
                r(&mut i.2, subst);
            }
        }
        _ => {}
    }
}

fn rewrite_term(t: &mut Terminator, subst: &HashMap<ValueId, ValueId>) {
    match t {
        Terminator::CondBr { cond, .. } => *cond = resolve(*cond, subst),
        Terminator::Switch { val, .. } => *val = resolve(*val, subst),
        Terminator::Ret(Some(v)) => *v = resolve(*v, subst),
        _ => {}
    }
}

fn apply_subst(f: &mut IrFunction, subst: &HashMap<ValueId, ValueId>) {
    if subst.is_empty() {
        return;
    }
    for b in f.blocks.iter_mut() {
        for i in b.instrs.iter_mut() {
            rewrite_kind(&mut i.kind, subst);
        }
        rewrite_term(&mut b.term, subst);
    }
}

fn ty_map(f: &IrFunction) -> HashMap<ValueId, Type> {
    let mut m = HashMap::new();
    for (i, p) in f.params.iter().enumerate() {
        m.insert(ValueId(i as u32), p.ty.clone());
    }
    for b in &f.blocks {
        for i in &b.instrs {
            m.insert(i.id, i.ty.clone());
        }
    }
    m
}

#[derive(Clone, Debug, PartialEq)]
enum ConstVal {
    Int(i128),
    Float(f64),
    Global(String, i64),
    BlockAddr(String, String),
}

fn const_map(f: &IrFunction) -> HashMap<ValueId, ConstVal> {
    let mut m = HashMap::new();
    for b in &f.blocks {
        for i in &b.instrs {
            match &i.kind {
                InstrKind::ConstInt(v) => {
                    m.insert(i.id, ConstVal::Int(*v));
                }
                InstrKind::ConstFloat(v) => {
                    m.insert(i.id, ConstVal::Float(*v));
                }
                InstrKind::ConstGlobal(s, o) => {
                    m.insert(i.id, ConstVal::Global(s.clone(), *o));
                }
                InstrKind::ConstBlockAddr(a, b) => {
                    m.insert(i.id, ConstVal::BlockAddr(a.clone(), b.clone()));
                }
                _ => {}
            }
        }
    }
    m
}

fn as_int(c: &ConstVal) -> Option<i128> {
    match c {
        ConstVal::Int(v) => Some(*v),
        _ => None,
    }
}

fn as_float(c: &ConstVal) -> Option<f64> {
    match c {
        ConstVal::Float(v) => Some(*v),
        ConstVal::Int(v) => Some(*v as f64),
        _ => None,
    }
}

fn is_signed_ty(t: &Type) -> bool {
    match &t.kind {
        TypeKind::Int { signed, .. } => *signed,
        TypeKind::Enum(_) => true,
        _ => false,
    }
}

fn int_bits_of(t: &Type, model: &DataModel) -> u32 {
    match &t.kind {
        TypeKind::Int { bits, .. } => *bits,
        TypeKind::Bool => 8,
        TypeKind::Enum(_) => 32,
        TypeKind::Pointer(_) => model.ptr_size as u32 * 8,
        TypeKind::Float { bits } => *bits,
        _ => 32,
    }
}

fn trunc_val(v: i128, bits: u32, signed: bool) -> i128 {
    crate::ast::truncate_int(v as u128, bits, signed)
}

// ---------- constant folding ----------

fn eval_int_binop(op: BinOp, l: i128, r: i128, lt: &Type, rt: &Type, model: &DataModel) -> Option<i128> {
    // Normalize operands to their declared types first (producers may
    // leave untruncated i128 values, e.g. folded -13U == -13).
    let l = if lt.is_integer() || matches!(lt.kind, TypeKind::Enum(_)) {
        trunc_val(l, int_bits_of(lt, model), is_signed_ty(lt))
    } else { l };
    let r = if rt.is_integer() || matches!(rt.kind, TypeKind::Enum(_)) {
        trunc_val(r, int_bits_of(rt, model), is_signed_ty(rt))
    } else { r };
    let unsigned = (!is_signed_ty(lt) && matches!(lt.kind, TypeKind::Int { .. } | TypeKind::Bool))
        || (!is_signed_ty(rt) && matches!(rt.kind, TypeKind::Int { .. } | TypeKind::Bool));
    let cmp_unsigned = unsigned
        || (int_bits_of(lt, model) == int_bits_of(rt, model) && !is_signed_ty(lt) && !is_signed_ty(rt));
    Some(match op {
        BinOp::Add => l.wrapping_add(r),
        BinOp::Sub => l.wrapping_sub(r),
        BinOp::Mul => l.wrapping_mul(r),
        BinOp::Div => {
            if r == 0 {
                return None;
            }
            if cmp_unsigned {
                ((l as u128) / (r as u128)) as i128
            } else {
                l.wrapping_div(r)
            }
        }
        BinOp::Mod => {
            if r == 0 {
                return None;
            }
            if cmp_unsigned {
                ((l as u128) % (r as u128)) as i128
            } else {
                l.wrapping_rem(r)
            }
        }
        BinOp::Shl => {
            if r < 0 || r >= 128 {
                return None;
            }
            l.wrapping_shl(r as u32)
        }
        BinOp::Shr => {
            if r < 0 || r >= 128 {
                return None;
            }
            if is_signed_ty(lt) {
                l.wrapping_shr(r as u32)
            } else {
                ((l as u128) >> (r as u32)) as i128
            }
        }
        BinOp::Lt => {
            if cmp_unsigned {
                ((l as u128) < (r as u128)) as i128
            } else {
                (l < r) as i128
            }
        }
        BinOp::Gt => {
            if cmp_unsigned {
                ((l as u128) > (r as u128)) as i128
            } else {
                (l > r) as i128
            }
        }
        BinOp::Le => {
            if cmp_unsigned {
                ((l as u128) <= (r as u128)) as i128
            } else {
                (l <= r) as i128
            }
        }
        BinOp::Ge => {
            if cmp_unsigned {
                ((l as u128) >= (r as u128)) as i128
            } else {
                (l >= r) as i128
            }
        }
        BinOp::Eq => (l == r) as i128,
        BinOp::Ne => (l != r) as i128,
        BinOp::BitAnd => l & r,
        BinOp::BitOr => l | r,
        BinOp::BitXor => l ^ r,
        BinOp::LogAnd => (l != 0 && r != 0) as i128,
        BinOp::LogOr => (l != 0 || r != 0) as i128,
    })
}

fn eval_float_binop(op: BinOp, l: f64, r: f64) -> Option<f64> {
    Some(match op {
        BinOp::Add => l + r,
        BinOp::Sub => l - r,
        BinOp::Mul => l * r,
        BinOp::Div => l / r,
        BinOp::Lt => (l < r) as i128 as f64,
        BinOp::Gt => (l > r) as i128 as f64,
        BinOp::Le => (l <= r) as i128 as f64,
        BinOp::Ge => (l >= r) as i128 as f64,
        BinOp::Eq => (l == r) as i128 as f64,
        BinOp::Ne => (l != r) as i128 as f64,
        _ => return None,
    })
}

fn fold_cast(
    kind: crate::ir::CastKind,
    c: &ConstVal,
    src_ty: &Type,
    dst_ty: &Type,
    model: &DataModel,
) -> Option<InstrKind> {
    use crate::ir::CastKind::*;
    if let ConstVal::Global(s, o) = c {
        if dst_ty.is_pointer() && matches!(kind, BitCast | IntToPtr) {
            return Some(InstrKind::ConstGlobal(s.clone(), *o));
        }
        return None;
    }
    if let ConstVal::BlockAddr(a, b) = c {
        if dst_ty.is_pointer() && matches!(kind, BitCast | IntToPtr) {
            return Some(InstrKind::ConstBlockAddr(a.clone(), b.clone()));
        }
        return None;
    }
    match (kind, c) {
        (Trunc, ConstVal::Int(v)) => {
            let bits = int_bits_of(dst_ty, model);
            let signed = is_signed_ty(dst_ty);
            if matches!(dst_ty.kind, TypeKind::Bool) {
                Some(InstrKind::ConstInt(if *v != 0 { 1 } else { 0 }))
            } else {
                Some(InstrKind::ConstInt(trunc_val(*v, bits, signed)))
            }
        }
        (ExtS, ConstVal::Int(v)) => {
            let sb = int_bits_of(src_ty, model);
            Some(InstrKind::ConstInt(trunc_val(*v, sb, true)))
        }
        (ExtU, ConstVal::Int(v)) | (PtrToInt, ConstVal::Int(v)) => {
            let sb = int_bits_of(src_ty, model);
            Some(InstrKind::ConstInt(trunc_val(*v, sb, false)))
        }
        (IntToPtr, ConstVal::Int(v)) => {
            // Sign-extend signed narrow ints (e.g. (void *)-1 -> all ones),
            // zero-extend unsigned ones. This matches pointer-width integer
            // conversion semantics and avoids (void *)-1 becoming 0xffffffff.
            let sb = int_bits_of(src_ty, model);
            Some(InstrKind::ConstInt(trunc_val(*v, sb, is_signed_ty(src_ty))))
        }
        (IntToFP, ConstVal::Int(v)) => {
            // Normalize the bit pattern to the source type first: a u32
            // 0x80000000 cast to int then to float must be -2^31, not +2^31.
            let sb = int_bits_of(src_ty, model);
            let sv = trunc_val(*v, sb, is_signed_ty(src_ty));
            let dst_bits = match &dst_ty.kind { TypeKind::Float { bits } => *bits, _ => 64 };
            // Long double holds 64-bit mantissas; folding through f64 would
            // lose low bits for |v| >= 2^53 (runtime FILD stays exact).
            if dst_bits == 80 && sv.abs() >= (1i128 << 53) {
                return None;
            }
            let f = if dst_bits == 32 { sv as f32 as f64 } else { sv as f64 };
            Some(InstrKind::ConstFloat(f))
        }
        (FPToInt, ConstVal::Float(v)) => {
            let bits = int_bits_of(dst_ty, model);
            let signed = is_signed_ty(dst_ty);
            Some(InstrKind::ConstInt(trunc_val(*v as i128, bits, signed)))
        }
        (FPToFP, ConstVal::Float(v)) => {
            let sb = match &src_ty.kind { TypeKind::Float { bits } => *bits, _ => 64 };
            let db = match &dst_ty.kind { TypeKind::Float { bits } => *bits, _ => 64 };
            let mut f = *v;
            if sb == 32 { f = f as f32 as f64; }
            if db == 32 { f = f as f32 as f64; }
            Some(InstrKind::ConstFloat(f))
        }
        (BitCast, ConstVal::Int(v)) => {
            if dst_ty.is_float() {
                let f = match &dst_ty.kind {
                    TypeKind::Float { bits: 32 } => f32::from_bits(*v as u32) as f64,
                    _ => f64::from_bits(*v as u64),
                };
                Some(InstrKind::ConstFloat(f))
            } else {
                Some(InstrKind::ConstInt(*v))
            }
        }
        (BitCast, ConstVal::Float(v)) => {
            if dst_ty.is_float() {
                Some(InstrKind::ConstFloat(*v))
            } else if matches!(dst_ty.kind, TypeKind::Float { bits: 32 }) {
                Some(InstrKind::ConstInt(0))
            } else {
                let bits_now = int_bits_of(dst_ty, model);
                let b = if bits_now == 32 {
                    (*v as f32).to_bits() as i128
                } else {
                    v.to_bits() as i128
                };
                Some(InstrKind::ConstInt(b))
            }
        }
        _ => None,
    }
}

fn fold_pass(f: &mut IrFunction, model: &DataModel) -> bool {
    let cmap = const_map(f);
    let tmap = ty_map(f);
    let mut bmap: HashMap<ValueId, bool> = HashMap::new();
    for b in &f.blocks {
        for i in &b.instrs {
            let isb = match &i.kind {
                InstrKind::BinOp(op, _, _) => matches!(op, BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne | BinOp::LogAnd | BinOp::LogOr),
                InstrKind::UnOp(crate::ast::UnOp::Not, _) => true,
                InstrKind::ConstInt(v) => *v == 0 || *v == 1,
                _ => false,
            };
            if isb { bmap.insert(i.id, true); }
        }
    }
    let mut subst: HashMap<ValueId, ValueId> = HashMap::new();
    let mut changed = false;
    let int32 = Type::int(32, true);
    for block in f.blocks.iter_mut() {
        for instr in block.instrs.iter_mut() {
            let kind = instr.kind.clone();
            let ity = instr.ty.clone();
            let id = instr.id;
            let default_ty = int32.clone();
            let get_ty = |v: ValueId, tmap: &HashMap<ValueId, Type>| -> Type {
                tmap.get(&v).cloned().unwrap_or_else(|| default_ty.clone())
            };
            match kind {
                InstrKind::BinOp(op, a, b) => {
                    let ca = cmap.get(&a);
                    let cb = cmap.get(&b);
                    let ia = ca.and_then(as_int);
                    let ib = cb.and_then(as_int);
                    let is_cmp = matches!(op, BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne | BinOp::LogAnd | BinOp::LogOr);
                    // `Ne(bool, 0)` is just `bool` for any 0/1-producing
                    // comparison/logical value (removes double-to_bool chains).
                    if op == BinOp::Ne && ia.is_none() && ib == Some(0) && bmap.get(&a) == Some(&true) && !get_ty(a, &tmap).is_float() {
                        subst.insert(id, a);
                        changed = true;
                        continue;
                    }
                    if op == BinOp::Ne && ib.is_none() && ia == Some(0) && bmap.get(&b) == Some(&true) && !get_ty(b, &tmap).is_float() {
                        subst.insert(id, b);
                        changed = true;
                        continue;
                    }
                    // identities (integer)
                    if ia.is_some() || ib.is_some() {
                        let mut done = true;
                        match op {
                            BinOp::Add => {
                                if ia == Some(0) { subst.insert(id, b); }
                                else if ib == Some(0) { subst.insert(id, a); }
                                else { done = false; }
                            }
                            BinOp::Sub => {
                                if ib == Some(0) { subst.insert(id, a); }
                                else if a == b { instr.kind = InstrKind::ConstInt(0); }
                                else { done = false; }
                            }
                            BinOp::Mul => {
                                if ia == Some(1) { subst.insert(id, b); }
                                else if ib == Some(1) { subst.insert(id, a); }
                                else if ia == Some(0) || ib == Some(0) { instr.kind = InstrKind::ConstInt(0); }
                                else { done = false; }
                            }
                            BinOp::BitAnd => {
                                if ia == Some(0) || ib == Some(0) { instr.kind = InstrKind::ConstInt(0); }
                                else if a == b { subst.insert(id, a); }
                                else { done = false; }
                            }
                            BinOp::BitOr => {
                                if ia == Some(0) { subst.insert(id, b); }
                                else if ib == Some(0) { subst.insert(id, a); }
                                else if a == b { subst.insert(id, a); }
                                else { done = false; }
                            }
                            BinOp::BitXor => {
                                if ia == Some(0) { subst.insert(id, b); }
                                else if ib == Some(0) { subst.insert(id, a); }
                                else if a == b { instr.kind = InstrKind::ConstInt(0); }
                                else { done = false; }
                            }
                            BinOp::Shl | BinOp::Shr => {
                                if ib == Some(0) { subst.insert(id, a); } else { done = false; }
                            }
                            BinOp::Div => {
                                if ib == Some(1) { subst.insert(id, a); } else { done = false; }
                            }
                            _ => { done = false; }
                        }
                        if done { changed = true; continue; }
                    }
                    if let (Some(x), Some(y)) = (ia, ib) {
                        let lt = get_ty(a, &tmap);
                        let rt = get_ty(b, &tmap);
                        if let Some(v) = eval_int_binop(op, x, y, &lt, &rt, model) {
                            // Truncate to the result type width: folded
                            // arithmetic in i128 would otherwise leak
                            // out-of-range values (e.g. 2147483652 as i32)
                            // into later comparisons.
                            let v = if is_cmp { v } else { trunc_val(v, int_bits_of(&ity, model), is_signed_ty(&ity)) };
                            instr.kind = InstrKind::ConstInt(v);
                            changed = true;
                        }
                        continue;
                    }
                    // float path
                    let fa = ca.and_then(as_float);
                    let fb = cb.and_then(as_float);
                    let ta = get_ty(a, &tmap);
                    let tb = get_ty(b, &tmap);
                    if (ta.is_float() || tb.is_float()) && fa.is_some() && fb.is_some() {
                        if let Some(v) = eval_float_binop(op, fa.unwrap(), fb.unwrap()) {
                            if is_cmp {
                                instr.kind = InstrKind::ConstInt(v as i128);
                            } else {
                                // Round f32 results to single precision.
                                let v = if matches!(ity.kind, crate::ast::TypeKind::Float { bits: 32 }) { (v as f32) as f64 } else { v };
                                instr.kind = InstrKind::ConstFloat(v);
                            }
                            changed = true;
                        }
                    }
                }
                InstrKind::PtrAdd(a, b) => {
                    let cb = cmap.get(&b).and_then(as_int);
                    if cb == Some(0) {
                        subst.insert(id, a);
                        changed = true;
                        continue;
                    }
                    if let (Some(ConstVal::Global(sym, off)), Some(delta)) = (cmap.get(&a), cb) {
                        instr.kind = InstrKind::ConstGlobal(sym.clone(), off + delta as i64);
                        changed = true;
                    }
                }
                InstrKind::Cast(ck, a) => {
                    if let Some(c) = cmap.get(&a) {
                        let st = get_ty(a, &tmap);
                        if let Some(nk) = fold_cast(ck, c, &st, &ity, model) {
                            instr.kind = nk;
                            changed = true;
                        }
                    }
                }
                InstrKind::UnOp(uop, a) => {
                    if let Some(c) = cmap.get(&a) {
                        match uop {
                            crate::ast::UnOp::Neg => {
                                if let Some(v) = as_int(c) {
                                    // Truncate to the result width: -13U must
                                    // fold to 4294967283, not -13.
                                    let nv = if ity.is_integer() || matches!(ity.kind, TypeKind::Enum(_)) {
                                        trunc_val(-v, int_bits_of(&ity, model), is_signed_ty(&ity))
                                    } else { -v };
                                    instr.kind = InstrKind::ConstInt(nv);
                                    changed = true;
                                } else if let Some(v) = as_float(c) {
                                    instr.kind = InstrKind::ConstFloat(-v);
                                    changed = true;
                                }
                            }
                            crate::ast::UnOp::BitNot => {
                                if let Some(v) = as_int(c) {
                                    let st = get_ty(a, &tmap);
                                    let bits = int_bits_of(&st, model);
                                    let nv = !v;
                                    instr.kind = InstrKind::ConstInt(trunc_val(nv, bits, is_signed_ty(&st)));
                                    changed = true;
                                }
                            }
                            crate::ast::UnOp::Not => {
                                if let Some(v) = as_int(c) {
                                    instr.kind = InstrKind::ConstInt(if v == 0 { 1 } else { 0 });
                                    changed = true;
                                } else if let Some(v) = as_float(c) {
                                    instr.kind = InstrKind::ConstInt(if v == 0.0 { 1 } else { 0 });
                                    changed = true;
                                }
                            }
                            crate::ast::UnOp::Pos => {
                                subst.insert(id, a);
                                changed = true;
                            }
                            _ => {}
                        }
                    }
                }
                InstrKind::Select { cond, a, b } => {
                    if a == b {
                        subst.insert(id, a);
                        changed = true;
                        continue;
                    }
                    if let Some(c) = cmap.get(&cond) {
                        let v = as_int(c).or_else(|| as_float(c).map(|x| if x == 0.0 { 0 } else { 1 }));
                        if let Some(v) = v {
                            subst.insert(id, if v != 0 { a } else { b });
                            changed = true;
                        }
                    }
                }
                _ => {}
            }
            let _ = &ity;
        }
    }
    apply_subst(f, &subst);
    changed
}

fn copy_propagate(f: &mut IrFunction, model: &DataModel) -> bool {
    let _ = model;
    let tmap = ty_map(f);
    let mut subst: HashMap<ValueId, ValueId> = HashMap::new();
    for b in &f.blocks {
        for i in &b.instrs {
            match &i.kind {
                InstrKind::Cast(crate::ir::CastKind::BitCast, a) => {
                    let st = tmap.get(a);
                    if let Some(st) = st {
                        if st.same_unqualified(&i.ty)
                            || (st.is_pointer() && i.ty.is_pointer())
                        {
                            subst.insert(i.id, *a);
                        }
                    }
                }
                InstrKind::UnOp(crate::ast::UnOp::Pos, a) => {
                    subst.insert(i.id, *a);
                }
                InstrKind::Phi { incoming } => {
                    if incoming.len() == 1 && incoming[0].0 != i.id {
                        subst.insert(i.id, incoming[0].0);
                    }
                }
                _ => {}
            }
        }
    }
    let changed = !subst.is_empty();
    apply_subst(f, &subst);
    changed
}

fn trivial_phi(f: &mut IrFunction) -> bool {
    let cmap = const_map(f);
    let mut subst: HashMap<ValueId, ValueId> = HashMap::new();
    let mut to_undef: HashSet<ValueId> = HashSet::new();
    let mut const_fold: Vec<(usize, usize, InstrKind)> = Vec::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        for (ii, i) in b.instrs.iter().enumerate() {
            if let InstrKind::Phi { incoming } = &i.kind {
                let mut uniq: Vec<ValueId> = Vec::new();
                for (v, _) in incoming {
                    if *v != i.id && !uniq.contains(v) {
                        uniq.push(*v);
                    }
                }
                if uniq.len() == 1 {
                    subst.insert(i.id, uniq[0]);
                } else if uniq.is_empty() && !incoming.is_empty() {
                    to_undef.insert(i.id);
                } else if uniq.len() > 1 {
                    // All incoming values are the same constant: fold the phi
                    // in place to a constant instruction in its own block.
                    // Replacing it with one branch's constant would make uses
                    // read a value that does not dominate them.
                    let mut first: Option<&ConstVal> = None;
                    let mut ok = true;
                    for v in &uniq {
                        let Some(c) = cmap.get(v) else { ok = false; break };
                        match first {
                            None => first = Some(c),
                            Some(f0) => {
                                let same = match (f0, c) {
                                    (ConstVal::Int(a), ConstVal::Int(b)) => a == b,
                                    (ConstVal::Float(a), ConstVal::Float(b)) => a.to_bits() == b.to_bits(),
                                    _ => false,
                                };
                                if !same { ok = false; break; }
                            }
                        }
                    }
                    if ok {
                        match first {
                            Some(ConstVal::Int(v)) => {
                                let v = *v;
                                const_fold.push((bi, ii, InstrKind::ConstInt(v)));
                            }
                            Some(ConstVal::Float(v)) => {
                                let v = *v;
                                const_fold.push((bi, ii, InstrKind::ConstFloat(v)));
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
    }
    let changed = !subst.is_empty() || !to_undef.is_empty() || !const_fold.is_empty();
    if !to_undef.is_empty() {
        for b in f.blocks.iter_mut() {
            for i in b.instrs.iter_mut() {
                if to_undef.contains(&i.id) {
                    i.kind = InstrKind::Undef;
                }
            }
        }
    }
    for (bi, ii, k) in const_fold {
        f.blocks[bi].instrs[ii].kind = k;
    }
    apply_subst(f, &subst);
    changed
}

fn has_side_effect(k: &InstrKind) -> bool {
    matches!(
        k,
        InstrKind::Call { .. }
            | InstrKind::Store { .. }
            | InstrKind::Load { .. }
            | InstrKind::InlineAsm { .. }
            | InstrKind::AtomicLoad { .. }
            | InstrKind::AtomicStore { .. }
            | InstrKind::AtomicRmw { .. }
            | InstrKind::AtomicCmpXchg { .. }
            | InstrKind::Fence { .. }
            | InstrKind::VaStart { .. }
            | InstrKind::VaCopy { .. }
            | InstrKind::VaEnd { .. }
            | InstrKind::VaArg { .. }
            | InstrKind::AggCopyFromValue { .. }
            | InstrKind::SaveRsp { .. }
            | InstrKind::RestoreRsp { .. }
    )
}

fn dce(f: &mut IrFunction) {
    let mut def_operands: HashMap<ValueId, Vec<ValueId>> = HashMap::new();
    let mut seeds: Vec<ValueId> = Vec::new();
    for b in &f.blocks {
        seeds.extend(term_operands(&b.term));
        for i in &b.instrs {
            def_operands.insert(i.id, instr_operands_in_kind(&i.kind));
            if has_side_effect(&i.kind) {
                seeds.push(i.id);
            }
        }
    }
    let mut live: HashSet<ValueId> = HashSet::new();
    let mut stack: Vec<ValueId> = seeds;
    while let Some(v) = stack.pop() {
        if !live.insert(v) {
            continue;
        }
        if let Some(ops) = def_operands.get(&v) {
            for o in ops {
                if !live.contains(o) {
                    stack.push(*o);
                }
            }
        }
    }
    for b in f.blocks.iter_mut() {
        b.instrs.retain(|i| live.contains(&i.id));
    }
}

// ---------- mem2reg ----------

fn scalar_size(ty: &Type, model: &DataModel) -> Option<usize> {
    match &ty.kind {
        TypeKind::Bool => Some(1),
        TypeKind::Int { bits, .. } => {
            let b = *bits as usize;
            if b % 8 == 0 {
                Some(b / 8)
            } else {
                None
            }
        }
        TypeKind::Float { bits } => match bits {
            32 => Some(4),
            64 => Some(8),
            80 => Some(model.long_double_size),
            _ => Some(8),
        },
        TypeKind::Pointer(_) => Some(model.ptr_size),
        TypeKind::Enum(_) => Some(4),
        _ => None,
    }
}

fn promotable_check(f: &IrFunction, alloca_id: ValueId, alloca_ty: &Type, model: &DataModel, reachable: &HashSet<usize>, block_of: &dyn Fn(ValueId) -> Option<usize>) -> bool {
    let _ = block_of;
    if alloca_ty.quals.is_volatile {
        return false;
    }
    if !alloca_ty.is_scalar() {
        return false;
    }
    match scalar_size(alloca_ty, model) {
        Some(s) if s <= 8 && s > 0 => {}
        _ => return false,
    }
    let tmap = ty_map(f);
    for (bi, b) in f.blocks.iter().enumerate() {
        for i in &b.instrs {
            if i.id == alloca_id {
                continue;
            }
            // check roles
            let mut bad = false;
            match &i.kind {
                InstrKind::Load { ptr } if *ptr == alloca_id => {
                    if i.ty.unqualified() != alloca_ty.unqualified() {
                        bad = true;
                    }
                    if !reachable.contains(&bi) {
                        bad = true;
                    }
                }
                InstrKind::Store { ptr, val } if *ptr == alloca_id => {
                    if *val == alloca_id {
                        bad = true;
                    }
                    if i.ty.unqualified() != alloca_ty.unqualified() {
                        // store ty is usually val/alloca ty; tolerate if val ty matches
                        if let Some(vt) = tmap.get(val) {
                            if vt.unqualified() != alloca_ty.unqualified() {
                                bad = true;
                            }
                        } else {
                            bad = true;
                        }
                    }
                    if !reachable.contains(&bi) {
                        bad = true;
                    }
                }
                _ => {
                    if instr_operands_in_kind(&i.kind).contains(&alloca_id) {
                        bad = true;
                    }
                }
            }
            if bad {
                return false;
            }
        }
        if term_operands(&b.term).contains(&alloca_id) {
            return false;
        }
    }
    true
}

fn intersect_dom(mut a: usize, mut b: usize, idom: &[Option<usize>], pos: &[usize]) -> usize {
    while a != b {
        while pos[a] > pos[b] {
            a = idom[a].unwrap_or(a);
        }
        while pos[b] > pos[a] {
            b = idom[b].unwrap_or(b);
        }
    }
    a
}

fn mem2reg(f: &mut IrFunction, model: &DataModel) {
    let nb = f.blocks.len();
    if nb == 0 {
        return;
    }
    // block index maps
    let mut idx_of: HashMap<BlockId, usize> = HashMap::new();
    for (i, b) in f.blocks.iter().enumerate() {
        idx_of.insert(b.id, i);
    }
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); nb];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); nb];
    for (i, b) in f.blocks.iter().enumerate() {
        let mut seen: HashSet<usize> = HashSet::new();
        // CFG edges include asm-goto target labels: kernel code after an
        // inline asm goto (folio_ref_sub_and_test etc.) is reached only
        // through those edges; omitting them made promotable allocas look
        // unreachable (blocking mem2reg promotion and constant folding).
        let mut succ_ids: Vec<BlockId> = successors_of(&b.term);
        for ins in &b.instrs {
            if let InstrKind::InlineAsm { targets, .. } = &ins.kind {
                for (_, tb) in targets {
                    succ_ids.push(*tb);
                }
            }
        }
        for s in succ_ids {
            if let Some(&si) = idx_of.get(&s) {
                if seen.insert(si) {
                    succs[i].push(si);
                    if !preds[si].contains(&i) {
                        preds[si].push(i);
                    }
                }
            }
        }
    }
    // RPO via iterative DFS postorder
    let entry = 0usize;
    let mut visited: HashSet<usize> = HashSet::new();
    let mut post: Vec<usize> = Vec::new();
    {
        let mut stack: Vec<(usize, bool)> = vec![(entry, false)];
        visited.insert(entry);
        while let Some((n, done)) = stack.pop() {
            if done {
                post.push(n);
                continue;
            }
            stack.push((n, true));
            for &s in &succs[n] {
                if visited.insert(s) {
                    stack.push((s, false));
                }
            }
        }
    }
    let reachable = visited.clone();
    let order: Vec<usize> = post.iter().rev().copied().collect();
    let mut pos = vec![usize::MAX; nb];
    for (i, &b) in order.iter().enumerate() {
        pos[b] = i;
    }
    let mut idom: Vec<Option<usize>> = vec![None; nb];
    idom[entry] = Some(entry);
    let mut changed = true;
    let mut iter_guard = 0;
    while changed && iter_guard < nb * 4 + 16 {
        changed = false;
        iter_guard += 1;
        for &b in order.iter().skip(1) {
            let mut new_idom: Option<usize> = None;
            for &p in &preds[b] {
                if idom[p].is_some() {
                    new_idom = Some(match new_idom {
                        None => p,
                        Some(old) => intersect_dom(p, old, &idom, &pos),
                    });
                }
            }
            if let Some(ni) = new_idom {
                if idom[b] != Some(ni) {
                    idom[b] = Some(ni);
                    changed = true;
                }
            }
        }
    }
    let mut children: Vec<Vec<usize>> = vec![Vec::new(); nb];
    for b in 0..nb {
        if b != entry {
            if let Some(p) = idom[b] {
                if p != b {
                    children[p].push(b);
                }
            }
        }
    }
    for c in children.iter_mut() {
        c.sort_unstable();
    }
    // dominance frontiers
    let mut df: Vec<HashSet<usize>> = vec![HashSet::new(); nb];
    for &b in &order {
        if let Some(idom_b) = idom[b] {
            if idom_b == b {
                continue;
            }
            for &p in &preds[b] {
                if !reachable.contains(&p) {
                    continue;
                }
                let mut runner = p;
                let mut guard = 0;
                loop {
                    if runner == idom_b {
                        break;
                    }
                    df[runner].insert(b);
                    match idom[runner] {
                        Some(nr) if nr != runner => runner = nr,
                        _ => break,
                    }
                    guard += 1;
                    if guard > nb + 2 {
                        break;
                    }
                }
            }
        }
    }
    // collect promotable allocas
    struct PVar {
        id: ValueId,
        ty: Type,
    }
    let mut pvars: Vec<PVar> = Vec::new();
    let block_of_map: HashMap<ValueId, usize> = {
        let mut m = HashMap::new();
        for (bi, b) in f.blocks.iter().enumerate() {
            for i in &b.instrs {
                m.insert(i.id, bi);
            }
        }
        m
    };
    let block_of_fn = |v: ValueId| block_of_map.get(&v).copied();
    for (bi, b) in f.blocks.iter().enumerate() {
        if !reachable.contains(&bi) {
            continue;
        }
        for i in &b.instrs {
            if let InstrKind::Alloca { count } = &i.kind {
                if count.is_some() {
                    continue;
                }
                let elem_ty = i.ty.pointee().cloned().unwrap_or_else(|| i.ty.clone());
                if promotable_check(f, i.id, &elem_ty, model, &reachable, &block_of_fn) {
                    pvars.push(PVar { id: i.id, ty: elem_ty });
                }
            }
        }
    }
    if pvars.is_empty() {
        return;
    }
    let pvar_ids: HashSet<ValueId> = pvars.iter().map(|p| p.id).collect();
    // fresh ids
    let mut next_id: u32 = f.params.len() as u32;
    for b in &f.blocks {
        for i in &b.instrs {
            next_id = next_id.max(i.id.0 + 1);
        }
    }
    let alloc_fresh = |next_id: &mut u32| -> ValueId {
        let v = ValueId(*next_id);
        *next_id += 1;
        v
    };
    let mut undef_of: HashMap<ValueId, ValueId> = HashMap::new();
    for p in &pvars {
        let u = alloc_fresh(&mut next_id);
        undef_of.insert(p.id, u);
    }
    // phi placement
    let mut phi_of: HashMap<(ValueId, usize), ValueId> = HashMap::new();
    // def blocks per var
    for p in &pvars {
        let mut def_blocks: Vec<usize> = Vec::new();
        for (bi, b) in f.blocks.iter().enumerate() {
            if !reachable.contains(&bi) {
                continue;
            }
            for i in &b.instrs {
                if let InstrKind::Store { ptr, .. } = &i.kind {
                    if *ptr == p.id {
                        def_blocks.push(bi);
                        break;
                    }
                }
            }
        }
        let mut queue: VecDeque<usize> = VecDeque::new();
        let mut in_queue: HashSet<usize> = HashSet::new();
        let mut has_phi: HashSet<usize> = HashSet::new();
        for &d in &def_blocks {
            if in_queue.insert(d) {
                queue.push_back(d);
            }
        }
        while let Some(b) = queue.pop_front() {
            in_queue.remove(&b);
            let mut ys: Vec<usize> = df[b].iter().copied().collect();
            ys.sort_unstable();
            for y in ys {
                if has_phi.insert(y) {
                    let pid = alloc_fresh(&mut next_id);
                    phi_of.insert((p.id, y), pid);
                    if in_queue.insert(y) {
                        queue.push_back(y);
                    }
                }
            }
        }
    }
    // renaming walk over dominator tree
    let mut loads_subst: HashMap<ValueId, ValueId> = HashMap::new();
    let mut phi_fill: HashMap<ValueId, HashMap<BlockId, ValueId>> = HashMap::new();
    let mut stacks: HashMap<ValueId, Vec<ValueId>> = HashMap::new();
    for p in &pvars {
        stacks.insert(p.id, Vec::new());
    }
    struct Frame {
        b: usize,
        exit: bool,
        pushed: Vec<ValueId>,
    }
    let mut stack_frames: Vec<Frame> = vec![Frame { b: entry, exit: false, pushed: Vec::new() }];
    // snapshot of block instr kinds to avoid borrow issues
    let snapshot: Vec<Vec<Instr>> = f.blocks.iter().map(|b| b.instrs.clone()).collect();
    while let Some(frame) = stack_frames.pop() {
        let b = frame.b;
        if frame.exit {
            for var in frame.pushed.iter().rev() {
                if let Some(s) = stacks.get_mut(var) {
                    s.pop();
                }
            }
            continue;
        }
        let mut pushed: Vec<ValueId> = Vec::new();
        // phis in this block
        for p in &pvars {
            if let Some(&pid) = phi_of.get(&(p.id, b)) {
                stacks.get_mut(&p.id).unwrap().push(pid);
                pushed.push(p.id);
            }
        }
        for instr in &snapshot[b] {
            match &instr.kind {
                InstrKind::Load { ptr } if pvar_ids.contains(ptr) => {
                    let cur = stacks.get(ptr).and_then(|s| s.last().copied()).unwrap_or_else(|| undef_of[ptr]);
                    loads_subst.insert(instr.id, cur);
                }
                InstrKind::Store { ptr, val } if pvar_ids.contains(ptr) => {
                    stacks.get_mut(ptr).unwrap().push(*val);
                    pushed.push(*ptr);
                }
                _ => {}
            }
        }
        // fill successor phis
        let bid = f.blocks[b].id;
        for &s in &succs[b] {
            for p in &pvars {
                if let Some(&pid) = phi_of.get(&(p.id, s)) {
                    let cur = stacks.get(&p.id).and_then(|st| st.last().copied()).unwrap_or_else(|| undef_of[&p.id]);
                    phi_fill.entry(pid).or_insert_with(HashMap::new).insert(bid, cur);
                }
            }
        }
        stack_frames.push(Frame { b, exit: true, pushed });
        let mut ch = children[b].clone();
        ch.reverse();
        for c in ch {
            stack_frames.push(Frame { b: c, exit: false, pushed: Vec::new() });
        }
    }
    // apply load substitution to existing instrs/terms
    apply_subst(f, &loads_subst);
    // ids to remove: promoted allocas, their stores, and the loads that
    // were substituted (DCE intentionally keeps loads, so a substituted
    // load would dangle on the removed alloca and dereference garbage).
    let mut remove: HashSet<ValueId> = HashSet::new();
    for p in &pvars {
        remove.insert(p.id);
    }
    for load_id in loads_subst.keys() {
        remove.insert(*load_id);
    }
    for b in &f.blocks {
        for i in &b.instrs {
            if let InstrKind::Store { ptr, .. } = &i.kind {
                if pvar_ids.contains(ptr) {
                    remove.insert(i.id);
                }
            }
        }
    }
    for b in f.blocks.iter_mut() {
        b.instrs.retain(|i| !remove.contains(&i.id));
    }
    // insert undefs in entry
    {
        let entry_ty = |f: &IrFunction| f.blocks[0].id;
        let _ = entry_ty(f);
        let mut undef_instrs: Vec<Instr> = Vec::new();
        for p in &pvars {
            undef_instrs.push(Instr {
                id: undef_of[&p.id],
                kind: InstrKind::Undef,
                ty: p.ty.clone(),
                span: crate::token::Span::dummy(),
            });
        }
        let eb = &mut f.blocks[entry];
        let mut new_instrs = undef_instrs;
        new_instrs.extend(eb.instrs.drain(..));
        eb.instrs = new_instrs;
    }
    // insert phis
    let mut phis_by_block: HashMap<usize, Vec<Instr>> = HashMap::new();
    for p in &pvars {
        for (&(var, b), &pid) in phi_of.iter() {
            if var != p.id {
                continue;
            }
            let mut incoming: Vec<(ValueId, BlockId)> = Vec::new();
            for &pb in &preds[b] {
                let pred_id = f.blocks[pb].id;
                let fillv = phi_fill
                    .get(&pid)
                    .and_then(|mm| mm.get(&pred_id).copied())
                    .unwrap_or_else(|| undef_of[&p.id]);
                let resolved = resolve(fillv, &loads_subst);
                incoming.push((resolved, pred_id));
            }
            if incoming.is_empty() {
                incoming.push((undef_of[&p.id], f.blocks[b].id));
            }
            phis_by_block.entry(b).or_default().push(Instr {
                id: pid,
                kind: InstrKind::Phi { incoming },
                ty: p.ty.clone(),
                span: crate::token::Span::dummy(),
            });
        }
    }
    for (b, phis) in phis_by_block {
        let blk = &mut f.blocks[b];
        let mut new_instrs = phis;
        new_instrs.extend(blk.instrs.drain(..));
        blk.instrs = new_instrs;
    }
    let _ = (model, preds, df);
}

/// Peephole on assembly: remove `mov r,r` same-reg, `push r; pop r` pairs, jumps to
/// immediately following label, `test r,r` -> keep (flags needed) no-op, `mov eax,0` after
/// xor eax,eax redundancy is out of scope. Keep list of passes implemented in code comments.
///
/// Passes implemented:
/// 1. `mov %r,%r` with the same register removed (no lock/rep prefixes). Guards: on x86-64 a
///    4-byte `mov %eax,%eax` zero-extends and is NOT removed; 0/1/2/8-byte forms and all forms
///    on i686 are true no-ops. Same-XMM-register moves are removed.
/// 2. Adjacent `push %r` immediately followed by `pop %r` (same register) removed as a pair.
/// 3. Unconditional or conditional jump whose target label is the immediately following item
///    (skipping SwitchLine items, which emit no code) removed.
/// 4. `test %r,%r` is deliberately kept (flags are observable by a following jcc).
/// No other rewrites are performed.
pub fn peephole(prog: &mut AsmProgram, arch: Arch) {
    for _ in 0..4 {
        let before = prog.items.len();
        let items = std::mem::take(&mut prog.items);
        let mut out: Vec<AsmItem> = Vec::with_capacity(items.len());
        let mut i = 0usize;
        while i < items.len() {
            let cur = &items[i];
            // pass 2: push r; pop r
            if let AsmItem::Instr(a) = cur {
                if a.op == "push" && a.prefixes.is_empty() && a.args.len() == 1 {
                    if i + 1 < items.len() {
                        if let AsmItem::Instr(b) = &items[i + 1] {
                            if b.op == "pop"
                                && b.prefixes.is_empty()
                                && b.args.len() == 1
                                && a.args[0] == b.args[0]
                                && matches!(a.args[0], Operand::Reg(_))
                            {
                                i += 2;
                                continue;
                            }
                        }
                    }
                }
                // pass 1: mov r,r same reg
                if is_same_reg_mov(a, arch) {
                    i += 1;
                    continue;
                }
                // pass 3: jump to immediately following label
                if is_jump_to_following_label(&items, i, a) {
                    i += 1;
                    continue;
                }
            }
            out.push(items[i].clone());
            i += 1;
        }
        prog.items = out;
        if prog.items.len() == before {
            break;
        }
    }
    // Pass 5: conditional-branch inversion. `jcc L1; jmp L2; L1:` is
    // equivalent to `j!cc L2; L1:`, removing an unconditional jump.
    for _ in 0..4 {
        if !invert_branch_jumps(prog) {
            break;
        }
    }
}

fn negate_jcc_op(op: &str) -> Option<String> {
    let low = op.to_ascii_lowercase();
    let rest = low.strip_prefix('j')?;
    if rest.is_empty() || rest == "mp" || !rest.chars().all(|c| c.is_ascii_alphabetic()) {
        return None;
    }
    let inv = match rest {
        "e" | "z" => "ne",
        "ne" | "nz" => "e",
        "l" | "nge" => "ge",
        "ge" | "nl" => "l",
        "g" | "nle" => "le",
        "le" | "ng" => "g",
        "b" | "c" | "nae" => "ae",
        "ae" | "nb" | "nc" => "b",
        "a" | "nbe" => "be",
        "be" | "na" => "a",
        "s" => "ns",
        "ns" => "s",
        "o" => "no",
        "no" => "o",
        "p" | "pe" => "np",
        "np" | "po" => "p",
        _ => return None,
    };
    Some(format!("j{}", inv))
}

fn invert_branch_jumps(prog: &mut AsmProgram) -> bool {
    let items = std::mem::take(&mut prog.items);
    let mut out: Vec<AsmItem> = Vec::with_capacity(items.len());
    let mut i = 0usize;
    let mut changed = false;
    while i < items.len() {
        if let AsmItem::Instr(a) = &items[i] {
            if a.prefixes.is_empty() && a.args.len() == 1 {
                if let Operand::Label(l1) = &a.args[0] {
                    if let Some(inv) = negate_jcc_op(&a.op) {
                        let mut j = i + 1;
                        while j < items.len() && matches!(items[j], AsmItem::SwitchLine { .. }) { j += 1; }
                        let mut matched = None;
                        if j < items.len() {
                            if let AsmItem::Instr(b) = &items[j] {
                                if b.op == "jmp" && b.prefixes.is_empty() && b.args.len() == 1 {
                                    if let Operand::Label(l2) = &b.args[0] {
                                        let mut k = j + 1;
                                        while k < items.len() && matches!(items[k], AsmItem::SwitchLine { .. }) { k += 1; }
                                        if k < items.len() {
                                            if let AsmItem::Label(nm) = &items[k] {
                                                if nm == l1 {
                                                    matched = Some(l2.clone());
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(l2) = matched {
                            let mut na = a.clone();
                            na.op = inv;
                            na.args = vec![Operand::Label(l2)];
                            out.push(AsmItem::Instr(na));
                            for t in (i + 1)..j {
                                out.push(items[t].clone());
                            }
                            i = j + 1;
                            changed = true;
                            continue;
                        }
                    }
                }
            }
        }
        out.push(items[i].clone());
        i += 1;
    }
    prog.items = out;
    changed
}

fn is_same_reg_mov(insn: &crate::asm::Insn, arch: Arch) -> bool {
    if insn.op != "mov" || !insn.prefixes.is_empty() || insn.args.len() != 2 {
        return false;
    }
    let (Operand::Reg(a), Operand::Reg(b)) = (&insn.args[0], &insn.args[1]) else {
        return false;
    };
    if a != b {
        return false;
    }
    if a.is_xmm() {
        return true;
    }
    if a.is_st() {
        return false;
    }
    match arch {
        Arch::I686 | Arch::X86_16 => true,
        Arch::X86_64 => matches!(insn.size, 0 | 1 | 2 | 8),
        Arch::Aarch64 | Arch::Riscv64 => false,
    }
}

fn is_jump_to_following_label(items: &[AsmItem], idx: usize, insn: &crate::asm::Insn) -> bool {
    if !insn.prefixes.is_empty() || insn.args.len() != 1 {
        return false;
    }
    if !(insn.op == "jmp" || (insn.op.starts_with('j') && insn.op.len() > 1 && insn.op.chars().skip(1).all(|c| c.is_ascii_alphabetic()))) {
        return false;
    }
    let Operand::Label(l) = &insn.args[0] else {
        return false;
    };
    let mut j = idx + 1;
    while j < items.len() {
        match &items[j] {
            AsmItem::SwitchLine { .. } => {
                j += 1;
            }
            AsmItem::Label(name) => return name == l,
            _ => return false,
        }
    }
    false
}

// keep unused-import references honest for helpers shared with future passes
#[allow(dead_code)]
fn _unused(_m: &DataModel, _t: &Type) {
    let _ = align_of;
    let _ = size_of;
}

#[cfg(test)]
mod tests;

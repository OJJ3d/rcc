use super::*;
use crate::ir::Block;
use std::collections::{HashMap, HashSet, VecDeque};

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

/// Assign stack-slot colors so values whose live ranges overlap get distinct
/// slots. Used by the x86 codegen so large functions (and recursive ones)
/// do not reserve one permanent frame slot per SSA temporary.
pub(super) fn color_value_homes(
    blocks: &[Block],
    colorable: &[u32],
    def_block_of: &HashMap<u32, usize>,
    entry_defs: &HashSet<u32>,
    entry_idx: usize,
    term_extra_uses: &HashMap<u32, Vec<ValueId>>,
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
        // Values whose codegen was deferred to the terminator (branch fusion)
        // are read there, not at their own instruction, so they stay live
        // until the end of the block.
        if let Some(ex) = term_extra_uses.get(&b.id.0) {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::BinOp;
    use crate::ir::{Instr, Terminator, ValueId};
    use crate::token::Span;

    fn ins(id: u32, kind: InstrKind) -> Instr {
        Instr { id: ValueId(id), kind, ty: Type::int(64, true), span: Span::dummy() }
    }

    #[test]
    fn fused_branch_operands_stay_live_until_terminator() {
        // b0: %10 = 5; %11 = 7; %1 = (%10 < %11); %2 = 0; br %1
        // b1: %4 = 9; %3 = phi[(%2, b0), (%4, b1)]; ret %3
        // Branch fusion reads %10/%11 at the terminator instead of
        // materializing %1, but %2 is defined after %1 and used on the edge.
        // Without the fused operands counted as terminator uses, %2 reuses
        // %10's slot and the branch compares the wrong value.
        let blocks = vec![
            Block {
                id: BlockId(0),
                label: None,
                instrs: vec![
                    ins(10, InstrKind::ConstInt(5)),
                    ins(11, InstrKind::ConstInt(7)),
                    ins(1, InstrKind::BinOp(BinOp::Lt, ValueId(10), ValueId(11))),
                    ins(2, InstrKind::ConstInt(0)),
                ],
                term: Terminator::CondBr { cond: ValueId(1), t: BlockId(1), f: BlockId(1) },
            },
            Block {
                id: BlockId(1),
                label: None,
                instrs: vec![
                    ins(4, InstrKind::ConstInt(9)),
                    ins(3, InstrKind::Phi { incoming: vec![(ValueId(2), BlockId(0)), (ValueId(4), BlockId(1))] }),
                ],
                term: Terminator::Ret(Some(ValueId(3))),
            },
        ];
        let colorable = vec![10, 11, 1, 2, 3, 4];
        let def_block_of: HashMap<u32, usize> =
            [(10, 0), (11, 0), (1, 0), (2, 0), (3, 1), (4, 1)].into_iter().collect();
        let entry_defs: HashSet<u32> = HashSet::new();
        let idx = |v: u32| colorable.iter().position(|&x| x == v).unwrap();
        // Canary: this shape must still make %2 reuse %10's slot when the
        // fused operands are not counted, otherwise the test proves nothing.
        let plain = color_value_homes(&blocks, &colorable, &def_block_of, &entry_defs, 0, &HashMap::new(), &HashSet::new());
        assert_eq!(plain[idx(2)], plain[idx(10)], "shape no longer exhibits the collision");
        let mut extra: HashMap<u32, Vec<ValueId>> = HashMap::new();
        extra.insert(0, vec![ValueId(10), ValueId(11)]);
        let fused = color_value_homes(&blocks, &colorable, &def_block_of, &entry_defs, 0, &extra, &HashSet::new());
        assert_ne!(fused[idx(2)], fused[idx(10)]);
        assert_ne!(fused[idx(2)], fused[idx(11)]);
    }
}

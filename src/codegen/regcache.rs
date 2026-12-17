use super::*;
use super::peephole::{setcc_op, is_movx_op, ext_load_src_size, home_slot_of};

pub(super) fn optimize_reg_cache(
    items: &mut Vec<AsmItem>,
    homes: &HashMap<i64, i64>,
    frame_objs: &mut Vec<(i64, usize, usize)>,
    frame_size: &mut usize,
    frame_align: usize,
    has_inline_asm: bool,
    push_save: bool,
) -> bool {
    if has_inline_asm {
        // Inline asm is still allowed: registers it mentions (or implicitly
        // clobbers) are added to used_regs below, and SSA home slots are never
        // passed as inline-asm memory operands.
    }
    for it in items.iter() {
        if matches!(it, AsmItem::RawText(_) | AsmItem::DataExpr { .. } | AsmItem::DataSkip { .. } | AsmItem::Bytes(_)) {
            return false;
        }
    }
    let pw = 4usize;
    let mut used_regs: HashSet<Reg> = HashSet::new();
    for it in items.iter() {
        if let AsmItem::Instr(insn) = it {
            let op = insn.op.as_str();
            let implicit: &[Reg] = match op {
                "cpuid" => &[Reg::RAX, Reg::RBX, Reg::RCX, Reg::RDX],
                "movs" | "movsb" | "movsw" | "movsl" => &[Reg::RSI, Reg::RDI],
                "cmps" | "cmpsb" | "cmpsw" | "cmpsl" => &[Reg::RSI, Reg::RDI],
                "stos" | "stosb" | "stosw" | "stosl" => &[Reg::RDI],
                "lods" | "lodsb" | "lodsw" | "lodsl" => &[Reg::RSI],
                "scas" | "scasb" | "scasw" | "scasl" => &[Reg::RDI],
                "xlat" => &[Reg::RBX],
                "mul" | "imul" | "div" | "idiv" => &[Reg::RAX, Reg::RDX],
                "rdmsr" | "wrmsr" => &[Reg::RAX, Reg::RCX, Reg::RDX],
                _ => &[],
            };
            for r in implicit {
                used_regs.insert(*r);
            }
            if insn.prefixes.iter().any(|p| p == "rep" || p == "repz" || p == "repe" || p == "repnz" || p == "repne") {
                used_regs.insert(Reg::RSI);
                used_regs.insert(Reg::RDI);
            }
            for a in &insn.args {
                match a {
                    Operand::Reg(r) => { used_regs.insert(*r); }
                    Operand::Mem(m) => {
                        if let Some(b) = m.base { used_regs.insert(b); }
                        if let Some(i) = m.index { used_regs.insert(i); }
                    }
                    _ => {}
                }
            }
        }
    }
    let mut counts: HashMap<i64, usize> = HashMap::new();
    let mut byte_slots: HashSet<i64> = HashSet::new();
    let mut bad: HashSet<i64> = HashSet::new();
    for it in items.iter() {
        if let AsmItem::Instr(insn) = it {
            let op = insn.op.as_str();
            let allowed = matches!(op, "mov" | "movzx" | "movsx" | "movsxd" | "add" | "sub" | "adc" | "sbb"
                | "and" | "or" | "xor" | "cmp" | "test" | "imul" | "push" | "call" | "inc" | "dec"
                | "neg" | "not" | "shl" | "shr" | "sar" | "sal" | "rol" | "ror") || setcc_op(op) || is_movx_op(op);
            let pref = !insn.prefixes.is_empty();
            let access_w: u8 = if let Some(sw) = ext_load_src_size(op) { sw }
                else if setcc_op(op) { 1 }
                else if op == "call" || op == "push" { pw as u8 }
                else { insn.size };
            for a in &insn.args {
                if let Operand::Mem(m) = a {
                    if m.base == Some(Reg::RBP) && m.index.is_none() && m.sym.is_none() && m.seg == 0 && m.disp < 0 {
                        if let Some(slot) = home_slot_of(a, homes) {
                            let oi = frame_objs.iter().position(|&(d, sz, _)| m.disp >= d && m.disp < d + sz as i64);
                            let Some(oi) = oi else { bad.insert(slot); continue; };
                            let (od, osz, _) = frame_objs[oi];
                            if !allowed || pref || osz > pw || m.disp != od || od != slot {
                                bad.insert(od);
                                bad.insert(slot);
                            } else {
                                *counts.entry(od).or_insert(0) += 1;
                                if access_w == 1 { byte_slots.insert(od); }
                            }
                        }
                    }
                }
            }
        }
    }
    let mut regs: Vec<Reg> = [Reg::RBX, Reg::RSI, Reg::RDI].iter().copied().filter(|r| !used_regs.contains(r)).collect();
    let min_uses: usize = std::env::var("RCC_RC_MIN").ok().and_then(|s| s.parse().ok()).unwrap_or(5);
    let mut cands: Vec<(usize, i64)> = counts.iter()
        .filter(|(slot, c)| **c >= min_uses && !bad.contains(*slot))
        .map(|(slot, c)| (*c, *slot))
        .collect();
    cands.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)));
    let mut chosen: Vec<(Reg, i64)> = Vec::new();
    for &(_, slot) in cands.iter() {
        if chosen.len() >= 3 || regs.is_empty() { break; }
        let need_byte = byte_slots.contains(&slot);
        let pick = regs.iter().position(|r| !need_byte || *r == Reg::RBX);
        if let Some(pos) = pick {
            let r = regs.remove(pos);
            chosen.push((r, slot));
        }
    }
    if chosen.is_empty() { return false; }
    if push_save {
        // x86-16 / i386 real-mode setup: save callee-saved registers with
        // push before the frame pointer and pop them after leave. The extra
        // stack words sit between the saved frame pointer and the return
        // address, so shift all positive rbp-relative offsets (stack args,
        // hidden return pointer, va_list overflow area, return address).
        let shift = (pw * chosen.len()) as i64;
        let map: HashMap<i64, Reg> = chosen.iter().map(|&(r, s)| (s, r)).collect();
        let mut push_rbp: Option<usize> = None;
        for (i, it) in items.iter().enumerate() {
            if let AsmItem::Instr(insn) = it {
                if insn.prefixes.is_empty() && insn.op == "push" && insn.args.len() == 1
                    && insn.args[0] == Operand::Reg(Reg::RBP)
                {
                    push_rbp = Some(i);
                    break;
                }
            }
        }
        let Some(pi) = push_rbp else { return false; };
        for it in items.iter_mut() {
            if let AsmItem::Instr(insn) = it {
                for a in insn.args.iter_mut() {
                    if let Operand::Mem(m) = a {
                        if m.base == Some(Reg::RBP) && m.index.is_none() && m.sym.is_none() && m.seg == 0 {
                            if m.disp < 0 {
                                if let Some(&r) = map.get(&m.disp) { *a = Operand::Reg(r); }
                            } else if m.disp > 0 {
                                m.disp += shift;
                            }
                        }
                    }
                }
            }
        }
        for (k, &(r, _)) in chosen.iter().enumerate() {
            let mut ins = Insn::new("push", vec![Operand::Reg(r)]);
            ins.size = 4;
            items.insert(pi + k, AsmItem::Instr(ins));
        }
        let leave_idxs: Vec<usize> = items.iter().enumerate().filter_map(|(i, it)| match it {
            AsmItem::Instr(ins) if ins.op == "leave" => Some(i),
            _ => None,
        }).collect();
        for li in leave_idxs.into_iter().rev() {
            for (j, &(r, _)) in chosen.iter().rev().enumerate() {
                let mut ins = Insn::new("pop", vec![Operand::Reg(r)]);
                ins.size = 4;
                items.insert(li + 1 + j, AsmItem::Instr(ins));
            }
        }
        return true;
    }
    let pw8 = pw as u8;
    let old_frame = *frame_size;
    let mut saved: Vec<(Reg, i64)> = Vec::new();
    for (k, &(r, _)) in chosen.iter().enumerate() {
        let disp = -((old_frame + pw * (k + 1)) as i64);
        frame_objs.push((disp, pw, pw));
        saved.push((r, disp));
    }
    let new_frame = align_up(old_frame + pw * chosen.len(), frame_align);
    *frame_size = new_frame;
    let map: HashMap<i64, Reg> = chosen.iter().map(|&(r, s)| (s, r)).collect();
    for it in items.iter_mut() {
        if let AsmItem::Instr(insn) = it {
            for a in insn.args.iter_mut() {
                if let Operand::Mem(m) = a {
                    if m.base == Some(Reg::RBP) && m.index.is_none() && m.sym.is_none() && m.seg == 0 && m.disp < 0 {
                        if let Some(&r) = map.get(&m.disp) {
                            *a = Operand::Reg(r);
                        }
                    }
                }
            }
        }
    }
    // Find prologue sub rsp and update to new frame size.
    let mut prologue_mov: Option<usize> = None;
    let mut sub_idx: Option<usize> = None;
    for (i, it) in items.iter().enumerate() {
        if let AsmItem::Instr(insn) = it {
            if insn.op == "mov" && insn.args.len() == 2 {
                if let (Operand::Reg(s), Operand::Reg(d)) = (&insn.args[0], &insn.args[1]) {
                    if *s == Reg::RSP && *d == Reg::RBP {
                        prologue_mov = Some(i);
                        let mut j = i + 1;
                        while j < items.len() && matches!(items[j], AsmItem::SwitchLine { .. }) { j += 1; }
                        if let Some(AsmItem::Instr(sub)) = items.get(j) {
                            if sub.op == "sub" && sub.args.len() == 2 {
                                if let (Operand::Imm(_), Operand::Reg(rr)) = (&sub.args[0], &sub.args[1]) {
                                    if *rr == Reg::RSP { sub_idx = Some(j); }
                                }
                            }
                        }
                        break;
                    }
                }
            }
        }
    }
    let Some(pmov) = prologue_mov else { return false; };
    let save_pos = if let Some(si) = sub_idx {
        if let AsmItem::Instr(sub) = &mut items[si] {
            sub.args[0] = Operand::Imm(new_frame as i64);
        }
        si + 1
    } else {
        let mut ins = Insn::new("sub", vec![Operand::Imm(new_frame as i64), Operand::Reg(Reg::RSP)]);
        ins.size = pw8;
        items.insert(pmov + 1, AsmItem::Instr(ins));
        // fix saved disps? they were based on old frame; new frame includes them; okay.
        let _ = pmov;
        // save position after inserted sub; but if selected chosen refs? insertion shifts indices; compute fresh? we know pmov+2
        // We'll recompute sub_idx not needed; use pmov+2, but insert at current index+1 relative after insertion
        // Actually pmov is index before insertion; sub at pmov+1; saves at pmov+2.
        // However restores scan below uses current items, fine.
        // We'll place saves via a helper variable.
        usize::MAX // temporary marker
    };
    let mut save_items: Vec<AsmItem> = Vec::new();
    for &(r, disp) in &saved {
        let mut ins = Insn::new("mov", vec![Operand::Reg(r), mem_rbp(disp)]);
        ins.size = pw8;
        save_items.push(AsmItem::Instr(ins));
    }
    if save_pos == usize::MAX {
        // Find the sub we just inserted after pmov (skipping SwitchLine).
        let mut j = pmov + 1;
        while j < items.len() && matches!(items[j], AsmItem::SwitchLine { .. }) { j += 1; }
        items.splice(j + 1..j + 1, save_items);
    } else {
        items.splice(save_pos..save_pos, save_items);
    }
    // Restore before every epilogue `leave; ret` (or legacy mov/pop pair).
    let mut inserts: Vec<usize> = Vec::new();
    for i in 0..items.len() {
        if let AsmItem::Instr(insn) = &items[i] {
            if insn.op == "leave" {
                inserts.push(i);
                continue;
            }
            if insn.op == "mov" && insn.args.len() == 2 {
                if let (Operand::Reg(s), Operand::Reg(d)) = (&insn.args[0], &insn.args[1]) {
                    if *s == Reg::RBP && *d == Reg::RSP {
                        let mut j = i + 1;
                        while j < items.len() && matches!(items[j], AsmItem::SwitchLine { .. }) { j += 1; }
                        if let Some(AsmItem::Instr(pop)) = items.get(j) {
                            if pop.op == "pop" && pop.args.len() == 1 {
                                if let Operand::Reg(pr) = pop.args[0] {
                                    if pr == Reg::RBP {
                                        inserts.push(i);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    for idx in inserts.into_iter().rev() {
        let mut restores: Vec<AsmItem> = Vec::new();
        for &(r, disp) in saved.iter().rev() {
            let mut ins = Insn::new("mov", vec![mem_rbp(disp), Operand::Reg(r)]);
            ins.size = pw8;
            restores.push(AsmItem::Instr(ins));
        }
        items.splice(idx..idx, restores);
    }
    true
}

pub(super) fn compact_frame(items: &mut Vec<AsmItem>, objs: &[(i64, usize, usize)], old_frame: usize, frame_align: usize) {
    if objs.is_empty() || old_frame == 0 {
        return;
    }
    let find_obj = |disp: i64| -> Option<usize> {
        objs.iter().position(|&(d, sz, _)| disp >= d && disp < d + sz as i64)
    };
    let mut counts = vec![0usize; objs.len()];
    for it in items.iter() {
        if let AsmItem::Instr(insn) = it {
            for a in &insn.args {
                if let Operand::Mem(m) = a {
                    if m.base == Some(Reg::RBP) && m.index.is_none() && m.sym.is_none() && m.seg == 0 && m.disp < 0 {
                        match find_obj(m.disp) {
                            Some(k) => counts[k] += 1,
                            None => return,
                        }
                    }
                }
            }
        }
    }
    let mut order: Vec<usize> = (0..objs.len()).filter(|&i| counts[i] > 0).collect();
    order.sort_by(|&a, &b| {
        counts[b].cmp(&counts[a])
            .then(objs[a].1.cmp(&objs[b].1))
            .then(objs[a].0.cmp(&objs[b].0))
    });
    let mut used: usize = 0;
    let mut map: HashMap<i64, (i64, usize)> = HashMap::new();
    for i in order {
        let (od, sz, al) = objs[i];
        used = align_up(used + sz, al.max(1));
        let nd = -(used as i64);
        map.insert(od, (nd, sz));
    }
    let new_frame = align_up(used, frame_align);
    for it in items.iter_mut() {
        if let AsmItem::Instr(insn) = it {
            for a in insn.args.iter_mut() {
                if let Operand::Mem(m) = a {
                    if m.base == Some(Reg::RBP) && m.index.is_none() && m.sym.is_none() && m.seg == 0 && m.disp < 0 {
                        if let Some(k) = find_obj(m.disp) {
                            if let Some(&(nd, _)) = map.get(&objs[k].0) {
                                m.disp = nd + (m.disp - objs[k].0);
                            }
                        }
                    }
                }
            }
        }
    }
    let mut idx = 0usize;
    while idx < items.len() {
        if let AsmItem::Instr(insn) = &items[idx] {
            if insn.op == "sub" && insn.args.len() == 2 {
                if let (Operand::Imm(v), Operand::Reg(r)) = (&insn.args[0], &insn.args[1]) {
                    if *v == old_frame as i64 && *r == Reg::RSP {
                        if new_frame == 0 {
                            items.remove(idx);
                        } else if let AsmItem::Instr(insn) = &mut items[idx] {
                            insn.args[0] = Operand::Imm(new_frame as i64);
                        }
                        break;
                    }
                }
            }
        }
        idx += 1;
    }
}

pub(super) fn alloca_elem_ty(rt: &Type) -> Type {
    match &rt.kind {
        TypeKind::Pointer(p) => (**p).clone(),
        TypeKind::Array { elem, .. } => (**elem).clone(),
        _ => rt.clone(),
    }
}

/// Weighted trace layout (greedy path cover over CFG edges): choosing a
/// successor as the physically next block lets its terminator fall through
/// and saves an unconditional jump. Br/Switch-default edges get weight 2;
/// each CondBr target gets weight 1. Traces never cycle, and all blocks keep
/// their labels, so jumps/asm-goto labels remain valid; entry stays first.
pub(super) fn compute_block_layout(func: &IrFunction) -> Vec<BlockId> {
    let n = func.blocks.len();
    if n == 0 {
        return Vec::new();
    }
    let entry = func.blocks[0].id;
    let mut trace_of: HashMap<BlockId, usize> = HashMap::new();
    let mut traces: Vec<Vec<BlockId>> = Vec::with_capacity(n);
    for (i, b) in func.blocks.iter().enumerate() {
        trace_of.insert(b.id, i);
        traces.push(vec![b.id]);
    }
    let mut edges: Vec<(BlockId, BlockId, u32)> = Vec::new();
    for b in &func.blocks {
        match &b.term {
            Terminator::Br(t) => {
                if *t != b.id {
                    edges.push((b.id, *t, 2));
                }
            }
            Terminator::CondBr { t, f, .. } => {
                if t == f {
                    if *t != b.id {
                        edges.push((b.id, *t, 2));
                    }
                } else {
                    if *t != b.id {
                        edges.push((b.id, *t, 1));
                    }
                    if *f != b.id {
                        edges.push((b.id, *f, 1));
                    }
                }
            }
            Terminator::Switch { default, .. } => {
                if *default != b.id {
                    edges.push((b.id, *default, 2));
                }
            }
            Terminator::Ret(_) | Terminator::Unreachable => {}
        }
    }
    loop {
        let mut best: Option<(u32, usize)> = None;
        for (ei, (u, v, w)) in edges.iter().enumerate() {
            if *w == 0 || *v == entry {
                continue;
            }
            let (Some(&tu), Some(&tv)) = (trace_of.get(u), trace_of.get(v)) else { continue };
            if tu == tv {
                continue;
            }
            if traces[tu].last() != Some(u) || traces[tv].first() != Some(v) {
                continue;
            }
            if best.map_or(true, |(bw, _)| *w > bw) {
                best = Some((*w, ei));
            }
        }
        let Some((_, ei)) = best else { break };
        let (u, v, _) = edges[ei];
        let tu = trace_of[&u];
        let tv = trace_of[&v];
        let vblocks = std::mem::take(&mut traces[tv]);
        for b in &vblocks {
            trace_of.insert(*b, tu);
        }
        traces[tu].extend(vblocks);
    }
    let entry_tid = trace_of[&entry];
    let mut order: Vec<BlockId> = Vec::with_capacity(n);
    let mut seen: HashSet<usize> = HashSet::new();
    seen.insert(entry_tid);
    order.extend(traces[entry_tid].iter().copied());
    for b in &func.blocks {
        let tid = trace_of[&b.id];
        if seen.insert(tid) {
            order.extend(traces[tid].iter().copied());
        }
    }
    order
}

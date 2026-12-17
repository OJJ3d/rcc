use super::*;

// ---------------- generated-function asm peephole ----------------
//
// Codegen deliberately uses memory homes for every SSA value. These local
// passes clean up the resulting redundancies on the emitted AsmProgram:
//  * fold `mov $imm, reg; mov reg, home` into a direct immediate store;
//  * forward home store -> reload into register moves/elision;
//  * delete stores to SSA homes that are never read in the function;
//  * delete dead flag-neutral register definitions (using local liveness).
// SSA home slots are never address-taken except for explicit `lea` uses
// (which we mark escaped and exclude).

pub(super) fn is_gp_reg(r: Reg) -> bool {
    matches!(r, Reg::RAX | Reg::RCX | Reg::RDX | Reg::RBX | Reg::RSP | Reg::RBP | Reg::RSI | Reg::RDI
        | Reg::R8 | Reg::R9 | Reg::R10 | Reg::R11 | Reg::R12 | Reg::R13 | Reg::R14 | Reg::R15)
}

pub(super) fn gp_bit(r: Reg) -> u16 {
    match r {
        Reg::RAX => 1 << 0, Reg::RCX => 1 << 1, Reg::RDX => 1 << 2, Reg::RBX => 1 << 3,
        Reg::RSP => 1 << 4, Reg::RBP => 1 << 5, Reg::RSI => 1 << 6, Reg::RDI => 1 << 7,
        Reg::R8 => 1 << 8, Reg::R9 => 1 << 9, Reg::R10 => 1 << 10, Reg::R11 => 1 << 11,
        Reg::R12 => 1 << 12, Reg::R13 => 1 << 13, Reg::R14 => 1 << 14, Reg::R15 => 1 << 15,
        _ => 0,
    }
}

pub(super) fn home_slot_of(op: &Operand, homes: &HashMap<i64, i64>) -> Option<i64> {
    if let Operand::Mem(m) = op {
        if m.base == Some(Reg::RBP) && m.index.is_none() && m.sym.is_none() && m.seg == 0
            && homes.get(&m.disp) == Some(&m.disp) {
            return Some(m.disp);
        }
    }
    None
}

/// Owning home slot for any byte offset inside a slot (base or sub-field).
pub(super) fn home_owner_of(op: &Operand, homes: &HashMap<i64, i64>) -> Option<i64> {
    if let Operand::Mem(m) = op {
        if m.base == Some(Reg::RBP) && m.index.is_none() && m.sym.is_none() && m.seg == 0 {
            return homes.get(&m.disp).copied();
        }
    }
    None
}

pub(super) fn setcc_op(op: &str) -> bool {
    op.starts_with("set") && op.len() > 3
}

pub(super) fn is_movx_op(op: &str) -> bool {
    matches!(op, "movzx" | "movsx" | "movsxd")
        || (op.len() == 6 && (op.starts_with("movz") || op.starts_with("movs")))
}

pub(super) fn is_cf_op(op: &str) -> bool {
    (op.starts_with('j') && op.len() > 1)
        || matches!(op, "ret" | "retq" | "ud2" | "iret" | "iretd" | "iretq" | "sysret" | "sysexit"
            | "loop" | "loope" | "loopne" | "jecxz" | "jrcxz" | "int" | "int3" | "syscall" | "sysenter"
            | "hlt" | "into")
}

/// Home slots read by an instruction (conservative: unknown ops treat every
/// home operand as read).
pub(super) fn home_reads_of(insn: &Insn, homes: &HashMap<i64, i64>) -> Vec<i64> {
    let op = insn.op.as_str();
    let mut out = Vec::new();
    if op == "lea" || op == "pop" {
        return out;
    }
    if setcc_op(op) {
        return out;
    }
    let store_like = matches!(op, "mov" | "movss" | "movsd" | "movups" | "movaps" | "movdqu" | "movd" | "movq");
    if store_like {
        if let Some(a) = insn.args.first() {
            if let Some(s) = home_owner_of(a, homes) {
                out.push(s);
            }
        }
        return out;
    }
    for a in &insn.args {
        if let Some(s) = home_owner_of(a, homes) {
            out.push(s);
        }
    }
    out
}

pub(super) fn pure_store_slot(insn: &Insn, homes: &HashMap<i64, i64>) -> Option<i64> {
    if !insn.prefixes.is_empty() {
        return None;
    }
    let op = insn.op.as_str();
    let store_like = matches!(op, "mov" | "movss" | "movsd" | "movups" | "movaps" | "movdqu" | "movd" | "movq");
    if !store_like || insn.args.len() != 2 {
        return None;
    }
    if matches!(insn.args[0], Operand::Mem(_)) {
        return None;
    }
    home_slot_of(&insn.args[1], homes)
}

pub(super) fn pass_dead_home_stores(items: &mut Vec<AsmItem>, homes: &HashMap<i64, i64>) -> bool {
    let mut reads: HashSet<i64> = HashSet::new();
    for it in items.iter() {
        if let AsmItem::Instr(insn) = it {
            for s in home_reads_of(insn, homes) {
                reads.insert(s);
            }
        }
    }
    let mut changed = false;
    items.retain(|it| {
        if let AsmItem::Instr(insn) = it {
            if let Some(slot) = pure_store_slot(insn, homes) {
                if !reads.contains(&slot) {
                    changed = true;
                    return false;
                }
            }
        }
        true
    });
    changed
}

pub(super) fn next_code_item(items: &[AsmItem], mut i: usize) -> Option<usize> {
    i += 1;
    while i < items.len() {
        match &items[i] {
            AsmItem::SwitchLine { .. } => { i += 1; }
            AsmItem::Instr(_) => return Some(i),
            _ => return None,
        }
    }
    None
}

pub(super) fn pass_fold_imm_stores(items: &mut Vec<AsmItem>, _homes: &HashMap<i64, i64>) -> bool {
    let n = items.len();
    let mut changed = false;
    for i in 0..n {
        let mut sym_rep: Option<(Operand, Reg)> = None;
        if let AsmItem::Instr(ins) = &items[i] {
            if ins.op == "mov" && ins.prefixes.is_empty() && ins.args.len() == 2 && ins.size == 4 {
                if let (Operand::ImmSym(n, a, h), Operand::Reg(r)) = (&ins.args[0], &ins.args[1]) {
                    if is_gp_reg(*r) {
                        sym_rep = Some((Operand::ImmSym(n.clone(), *a, *h), *r));
                    }
                }
            }
        }
        if let Some((symop, reg)) = sym_rep {
            if let Some(j) = next_code_item(items, i) {
                let ok = if let AsmItem::Instr(store) = &items[j] {
                    store.prefixes.is_empty() && store.op == "mov" && store.args.len() == 2 && store.size == 4
                        && store.args[0] == Operand::Reg(reg) && matches!(store.args[1], Operand::Mem(_))
                } else { false };
                if ok {
                    if let AsmItem::Instr(store) = &mut items[j] {
                        store.args[0] = symop;
                        changed = true;
                    }
                }
            }
            continue;
        }
        let (imm, reg, width, was_xor) = match &items[i] {
            AsmItem::Instr(ins) if ins.prefixes.is_empty() && ins.args.len() == 2 => {
                match (&ins.args[0], &ins.args[1]) {
                    (Operand::Imm(v), Operand::Reg(r)) if ins.op == "mov" && is_gp_reg(*r) => (*v, *r, ins.size, false),
                    (Operand::Reg(r1), Operand::Reg(r2)) if r1 == r2 && is_gp_reg(*r1) && ins.op == "xor" => (0i64, *r1, ins.size, true),
                    _ => continue,
                }
            }
            _ => continue,
        };
        let Some(j) = next_code_item(items, i) else { continue };
        let mut replaced = None;
        if let AsmItem::Instr(store) = &items[j] {
            if store.prefixes.is_empty() && store.op == "mov" && store.args.len() == 2 && store.size <= width && store.size > 0 {
                if let (Operand::Reg(r2), Operand::Mem(_)) = (&store.args[0], &store.args[1]) {
                    if *r2 == reg {
                        // xor reg,reg + 32-bit store is shorter than a direct
                        // 32-bit immediate-to-memory zero store; keep it.
                        if was_xor && imm == 0 && store.size == 4 {
                            continue;
                        }
                        // On x86-64 a 64-bit immediate store encodes a
                        // sign-extended imm32; only fold values that fit.
                        let fits = store.size != 8
                            || (imm >= i32::MIN as i64 && imm <= i32::MAX as i64);
                        if fits {
                            replaced = Some(trunc_imm(imm as i128, store.size));
                        }
                    }
                }
            }
        }
        if let Some(v) = replaced {
            if let AsmItem::Instr(store) = &mut items[j] {
                store.args[0] = Operand::Imm(v);
                changed = true;
            }
        }
    }
    changed
}

pub(super) fn written_home_slots(insn: &Insn, homes: &HashMap<i64, i64>) -> Vec<i64> {
    let op = insn.op.as_str();
    let mut out = Vec::new();
    if !insn.prefixes.is_empty() {
        return out;
    }
    let store_like = matches!(op, "mov" | "movss" | "movsd" | "movups" | "movaps" | "movdqu" | "movd" | "movq");
    if is_movx_op(op) {
        return out;
    }
    if store_like {
        if let Some(a) = insn.args.get(1) {
            if let Some(s) = home_owner_of(a, homes) { out.push(s); }
        }
        return out;
    }
    if op == "pop" || setcc_op(op) {
        if let Some(a) = insn.args.first() {
            if let Some(s) = home_owner_of(a, homes) { out.push(s); }
        }
        return out;
    }
    if matches!(op, "add" | "sub" | "adc" | "sbb" | "and" | "or" | "xor" | "shl" | "shr" | "sar"
        | "sal" | "rol" | "ror" | "inc" | "dec" | "neg" | "not" | "imul") {
        if let Some(a) = insn.args.last() {
            if let Some(s) = home_owner_of(a, homes) { out.push(s); }
        }
        return out;
    }
    if op == "lea" || op == "cmp" || op == "test" || op == "push" || op == "call" || is_cf_op(op) {
        return out;
    }
    for a in &insn.args {
        if let Some(s) = home_owner_of(a, homes) { out.push(s); }
    }
    out
}

pub(super) fn reg_writes_of(insn: &Insn, _is64: bool) -> Option<Vec<Reg>> {
    if !insn.prefixes.is_empty() {
        return None;
    }
    let op = insn.op.as_str();
    let dst_last = |insn: &Insn| -> Option<Reg> {
        match insn.args.last() {
            Some(Operand::Reg(r)) if is_gp_reg(*r) => Some(*r),
            Some(_) => None,
            None => None,
        }
    };
    if setcc_op(op) {
        if let Some(Operand::Reg(r)) = insn.args.first() {
            return Some(if is_gp_reg(*r) { vec![*r] } else { vec![] });
        }
        return Some(vec![]);
    }
    if is_movx_op(op) {
        return match dst_last(insn) {
            Some(r) => Some(vec![r]),
            None => Some(vec![]),
        };
    }
    match op {
        "mov" | "movzx" | "movsx" | "movsxd" | "movabs" | "movss" | "movsd" | "movups" | "movaps"
        | "movdqu" | "movd" | "movq" | "lea" | "cvtsi2ss" | "cvtsi2sd" | "cvttss2si" | "cvttsd2si" => {
            match dst_last(insn) {
                Some(r) => Some(vec![r]),
                None => {
                    if insn.args.is_empty() { None } else { Some(vec![]) }
                }
            }
        }
        "add" | "sub" | "adc" | "sbb" | "and" | "or" | "xor" | "shl" | "shr" | "sar" | "sal"
        | "rol" | "ror" => match dst_last(insn) {
            Some(r) => Some(vec![r]),
            None => Some(vec![]),
        },
        "imul" => {
            if insn.args.len() == 1 {
                Some(vec![Reg::RAX, Reg::RDX])
            } else {
                match dst_last(insn) {
                    Some(r) => Some(vec![r]),
                    None => Some(vec![]),
                }
            }
        }
        "neg" | "not" | "inc" | "dec" => match insn.args.first() {
            Some(Operand::Reg(r)) if is_gp_reg(*r) => Some(vec![*r]),
            _ => Some(vec![]),
        },
        "cmp" | "test" | "nop" | "ucomiss" | "ucomisd" | "comiss" | "comisd" | "fwait" => Some(vec![]),
        "push" => Some(vec![Reg::RSP]),
        "pop" => {
            let mut w = vec![Reg::RSP];
            match insn.args.first() {
                Some(Operand::Reg(r)) if is_gp_reg(*r) => w.push(*r),
                _ => {}
            }
            Some(w)
        }
        "call" | "ret" | "retq" | "ud2" | "leave" => None,
        "cdq" | "cltd" | "cqo" | "cqto" => Some(vec![Reg::RDX]),
        "addss" | "addsd" | "subss" | "subsd" | "mulss" | "mulsd" | "divss" | "divsd" | "sqrtss"
        | "sqrtsd" | "minss" | "minsd" | "maxss" | "maxsd" | "xorps" | "xorpd" | "pxor" | "andps"
        | "andpd" | "orps" | "orpd" | "movdqa" => Some(vec![]),
        "movs" | "movsb" | "movsw" | "movsl" | "stos" | "stosb" | "stosw" | "stosl"
        | "scas" | "scasb" | "cmps" | "cmpsb" => None,
        _ => {
            if is_cf_op(op) { None } else {
                // Conservative: unknown instructions clear register tracking.
                None
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum SlotVal {
    Reg(Reg, u8),
    Imm(i64, u8),
}

pub(super) fn pass_forward_home_loads(items: &mut Vec<AsmItem>, homes: &HashMap<i64, i64>, is64: bool) -> bool {
    let n = items.len();
    let mut deleted = vec![false; n];
    let mut slot_reg: HashMap<i64, SlotVal> = HashMap::new();
    let mut changed = false;
    for idx in 0..n {
        if let AsmItem::SwitchLine { .. } = &items[idx] { continue; }
        let mut insn = match &items[idx] {
            AsmItem::Instr(i) => i.clone(),
            _ => { slot_reg.clear(); continue; }
        };
        let op = insn.op.clone();
        if op == "call" {
            slot_reg.retain(|_, v| matches!(v, SlotVal::Imm(..)));
            continue;
        }
        if is_cf_op(&op) || !insn.prefixes.is_empty() {
            slot_reg.clear();
            continue;
        }
        let Some(writes) = reg_writes_of(&insn, is64) else {
            slot_reg.clear();
            continue;
        };
        let mut modified = false;
        let mut forwarded: Option<(i64, SlotVal)> = None;
        let mut loaded_slot: Option<(i64, Reg, u8)> = None;
        if op == "mov" && insn.args.len() == 2 {
            if let Operand::Reg(dst) = insn.args[1] {
                if is_gp_reg(dst) {
                    if let Some(slot) = home_slot_of(&insn.args[0], homes) {
                        match slot_reg.get(&slot).copied() {
                            Some(SlotVal::Reg(r, w)) if is_gp_reg(r) && insn.size >= 1 && insn.size <= w => {
                                if r == dst {
                                    // A 32-bit load into the same x86-64
                                    // register zero-extends the upper half;
                                    // keeping RAX in place does not.
                                    if !(is64 && insn.size == 4) {
                                        deleted[idx] = true;
                                        changed = true;
                                        continue;
                                    }
                                } else {
                                    insn.args[0] = Operand::Reg(r);
                                    forwarded = Some((slot, SlotVal::Reg(dst, insn.size)));
                                    modified = true;
                                    changed = true;
                                }
                            }
                            Some(SlotVal::Imm(v, w)) if insn.size >= 1 && insn.size <= w => {
                                insn.args[0] = Operand::Imm(trunc_imm(v as i128, insn.size));
                                modified = true;
                                changed = true;
                            }
                            _ => {
                                loaded_slot = Some((slot, dst, insn.size));
                            }
                        }
                    }
                }
            }
            // Redundant store of the exact value already known to be in the slot.
            if let Some(slot) = home_slot_of(&insn.args[1], homes) {
                if let Operand::Reg(r) = insn.args[0] {
                    if is_gp_reg(r) {
                        if let Some(SlotVal::Reg(mr, mw)) = slot_reg.get(&slot).copied() {
                            if mr == r && mw >= insn.size {
                                deleted[idx] = true;
                                changed = true;
                                continue;
                            }
                        }
                    }
                }
            }
        }
        for s in written_home_slots(&insn, homes) {
            slot_reg.remove(&s);
        }
        for w in &writes {
            slot_reg.retain(|_, v| match v {
                SlotVal::Reg(r, _) => r != w,
                SlotVal::Imm(..) => true,
            });
        }
        if insn.op == "mov" && insn.args.len() == 2 {
            if let Some(slot) = home_slot_of(&insn.args[1], homes) {
                match &insn.args[0] {
                    Operand::Reg(r) if is_gp_reg(*r) => {
                        slot_reg.insert(slot, SlotVal::Reg(*r, insn.size));
                    }
                    Operand::Imm(v) => {
                        slot_reg.insert(slot, SlotVal::Imm(*v, insn.size));
                    }
                    _ => { slot_reg.remove(&slot); }
                }
            }
        }
        if let Some((slot, sv)) = forwarded {
            slot_reg.insert(slot, sv);
        }
        if let Some((slot, dst, w)) = loaded_slot {
            if !modified && !deleted[idx] {
                slot_reg.insert(slot, SlotVal::Reg(dst, w));
            }
        }
        if modified {
            items[idx] = AsmItem::Instr(insn);
        }
    }
    if changed {
        let mut i = 0usize;
        items.retain(|_| {
            let keep = !deleted[i];
            i += 1;
            keep
        });
    }
    changed
}

#[derive(Clone, Debug, Default)]
pub(super) struct LiveFx {
    reads: Vec<Reg>,
    writes: Vec<Reg>,
    flags_read: bool,
    flags_kill: bool,
    flags_mod: bool,
    has_mem_read: bool,
    has_mem_write: bool,
    can_delete: bool,
}

pub(super) fn live_effects(insn: &Insn, is64: bool) -> Option<LiveFx> {
    if !insn.prefixes.is_empty() {
        return None;
    }
    let op = insn.op.as_str();
    let mut fx = LiveFx::default();
    if setcc_op(op) {
        if insn.args.len() != 1 { return None; }
        fx.flags_read = true;
        match &insn.args[0] {
            Operand::Reg(r) if is_gp_reg(*r) => {
                fx.reads.push(*r);
                fx.writes.push(*r);
            }
            Operand::Mem(m) => {
                fx.has_mem_write = true;
                if let Some(b) = m.base { if is_gp_reg(b) { fx.reads.push(b); } }
                if let Some(i) = m.index { if is_gp_reg(i) { fx.reads.push(i); } }
            }
            _ => return None,
        }
        return Some(fx);
    }
    let read_src = |opnd: &Operand, fx: &mut LiveFx, mem_is_read: bool| {
        match opnd {
            Operand::Reg(r) if is_gp_reg(*r) => fx.reads.push(*r),
            Operand::Mem(m) => {
                if mem_is_read { fx.has_mem_read = true; }
                if let Some(b) = m.base { if is_gp_reg(b) { fx.reads.push(b); } }
                if let Some(i) = m.index { if is_gp_reg(i) { fx.reads.push(i); } }
            }
            _ => {}
        }
    };
    let write_dst = |opnd: &Operand, size: u8, fx: &mut LiveFx| {
        match opnd {
            Operand::Reg(r) if is_gp_reg(*r) => {
                if size == 1 || size == 2 { fx.reads.push(*r); }
                fx.writes.push(*r);
            }
            Operand::Mem(m) => {
                fx.has_mem_write = true;
                if let Some(b) = m.base { if is_gp_reg(b) { fx.reads.push(b); } }
                if let Some(i) = m.index { if is_gp_reg(i) { fx.reads.push(i); } }
            }
            _ => {}
        }
    };
    if is_movx_op(op) {
        if insn.args.len() != 2 { return None; }
        read_src(&insn.args[0], &mut fx, true);
        let dst_gp = matches!(insn.args[1], Operand::Reg(r) if is_gp_reg(r));
        write_dst(&insn.args[1], insn.size, &mut fx);
        if dst_gp { fx.can_delete = true; }
        return Some(fx);
    }
    match op {
        "mov" | "movzx" | "movsx" | "movsxd" | "movabs" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            let dst_gp = matches!(insn.args[1], Operand::Reg(r) if is_gp_reg(r));
            write_dst(&insn.args[1], insn.size, &mut fx);
            if dst_gp { fx.can_delete = true; }
        }
        "lea" => {
            if insn.args.len() != 2 { return None; }
            match &insn.args[0] {
                Operand::Mem(m) => {
                    if let Some(b) = m.base { if is_gp_reg(b) { fx.reads.push(b); } }
                    if let Some(i) = m.index { if is_gp_reg(i) { fx.reads.push(i); } }
                }
                _ => return None,
            }
            let dst_gp = matches!(insn.args[1], Operand::Reg(r) if is_gp_reg(r));
            write_dst(&insn.args[1], insn.size, &mut fx);
            if dst_gp { fx.can_delete = true; }
        }
        "movss" | "movsd" | "movups" | "movaps" | "movdqu" | "movd" | "movq" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            write_dst(&insn.args[1], insn.size, &mut fx);
        }
        "cmp" | "test" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            read_src(&insn.args[1], &mut fx, true);
            fx.flags_kill = true;
        }
        "add" | "sub" | "and" | "or" | "xor" | "adc" | "sbb" => {
            if insn.args.len() != 2 { return None; }
            if op == "xor" {
                if let (Operand::Reg(r1), Operand::Reg(r2)) = (&insn.args[0], &insn.args[1]) {
                    if r1 == r2 && is_gp_reg(*r1) {
                        if insn.size == 1 || insn.size == 2 {
                            fx.reads.push(*r1);
                        }
                        fx.writes.push(*r1);
                        fx.flags_kill = true;
                        fx.can_delete = true;
                        return Some(fx);
                    }
                }
            }
            read_src(&insn.args[0], &mut fx, true);
            let dst_reg = matches!(insn.args[1], Operand::Reg(r) if is_gp_reg(r));
            if dst_reg {
                if let Operand::Reg(r) = insn.args[1] {
                    fx.reads.push(r);
                }
                write_dst(&insn.args[1], insn.size, &mut fx);
            } else {
                match &insn.args[1] {
                    Operand::Mem(m) => {
                        fx.has_mem_read = true;
                        fx.has_mem_write = true;
                        if let Some(b) = m.base { if is_gp_reg(b) { fx.reads.push(b); } }
                        if let Some(i) = m.index { if is_gp_reg(i) { fx.reads.push(i); } }
                    }
                    _ => return None,
                }
            }
            if op == "adc" || op == "sbb" {
                fx.flags_read = true;
            }
            fx.flags_kill = true;
            if !fx.has_mem_read && !fx.has_mem_write && dst_reg {
                fx.can_delete = true;
            }
        }
        "inc" | "dec" | "neg" | "not" => {
            if insn.args.len() != 1 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            write_dst(&insn.args[0], insn.size, &mut fx);
            if op == "neg" { fx.flags_kill = true; }
            if op == "inc" || op == "dec" { fx.flags_mod = true; }
            if !fx.has_mem_read && !fx.has_mem_write { fx.can_delete = true; }
        }
        "imul" => {
            if insn.args.is_empty() || insn.args.len() > 3 { return None; }
            if insn.args.len() == 1 {
                read_src(&insn.args[0], &mut fx, true);
                fx.reads.push(Reg::RAX);
                fx.writes.push(Reg::RAX);
                fx.writes.push(Reg::RDX);
            } else if insn.args.len() == 2 {
                read_src(&insn.args[0], &mut fx, true);
                if let Operand::Reg(r) = insn.args[1] {
                    if is_gp_reg(r) { fx.reads.push(r); }
                }
                write_dst(&insn.args[1], insn.size, &mut fx);
            } else {
                read_src(&insn.args[1], &mut fx, true);
                write_dst(&insn.args[2], insn.size, &mut fx);
            }
            fx.flags_mod = true;
        }
        "shl" | "shr" | "sar" | "sal" | "rol" | "ror" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, false);
            read_src(&insn.args[1], &mut fx, true);
            write_dst(&insn.args[1], insn.size, &mut fx);
            fx.flags_mod = true;
        }
        "cdq" | "cltd" | "cqo" | "cqto" => {
            fx.reads.push(Reg::RAX);
            fx.writes.push(Reg::RDX);
        }
        "push" => {
            if insn.args.len() != 1 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            fx.writes.push(Reg::RSP);
            fx.has_mem_write = true;
        }
        "pop" => {
            if insn.args.len() != 1 { return None; }
            write_dst(&insn.args[0], insn.size, &mut fx);
            fx.reads.push(Reg::RSP);
            fx.has_mem_read = true;
        }
        "call" => {
            if let Some(opnd) = insn.args.first() {
                read_src(opnd, &mut fx, true);
                if matches!(opnd, Operand::Mem(_)) { fx.has_mem_read = true; }
            }
            if is64 {
                for r in [Reg::RDI, Reg::RSI, Reg::RDX, Reg::RCX, Reg::R8, Reg::R9] { fx.reads.push(r); }
                fx.reads.push(Reg::RAX);
                for r in [Reg::RAX, Reg::RCX, Reg::RDX, Reg::RSI, Reg::RDI, Reg::R8, Reg::R9, Reg::R10, Reg::R11] { fx.writes.push(r); }
            } else {
                for r in [Reg::RAX, Reg::RDX, Reg::RCX] { fx.reads.push(r); }
                for r in [Reg::RAX, Reg::RCX, Reg::RDX] { fx.writes.push(r); }
            }
            fx.flags_kill = true;
            fx.has_mem_read = true;
            fx.has_mem_write = true;
        }
        "nop" => {}
        "ucomiss" | "ucomisd" | "comiss" | "comisd" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            read_src(&insn.args[1], &mut fx, true);
            fx.flags_kill = true;
        }
        "addss" | "addsd" | "subss" | "subsd" | "mulss" | "mulsd" | "divss" | "divsd" | "sqrtss"
        | "sqrtsd" | "minss" | "minsd" | "maxss" | "maxsd" | "xorps" | "xorpd" | "pxor" | "andps"
        | "andpd" | "orps" | "orpd" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            write_dst(&insn.args[1], insn.size, &mut fx);
        }
        "cvtsi2ss" | "cvtsi2sd" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            write_dst(&insn.args[1], insn.size, &mut fx);
        }
        "cvttss2si" | "cvttsd2si" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            write_dst(&insn.args[1], insn.size, &mut fx);
        }
        _ => return None,
    }
    Some(fx)
}

pub(super) fn process_live_segment(items: &mut Vec<AsmItem>, seg: &[usize], deleted: &mut [bool], is64: bool, _pic: bool, boundary: Option<usize>) -> bool {
    // The frame pointer and stack pointer are fixed function-wide state used
    // by instructions in later blocks; they must stay live across every
    // control-flow boundary.
    let frame_live = gp_bit(Reg::RBP) | gp_bit(Reg::RSP);
    let (mut live, mut flags_live) = match boundary.and_then(|bi| match &items[bi] {
        AsmItem::Instr(i) => Some(i),
        _ => None,
    }) {
        Some(bi) => {
            let op = bi.op.as_str();
            if op == "leave" || op == "ret" || op == "retq" || op == "retl" || op == "retw" || op == "ud2" {
                (gp_bit(Reg::RAX) | gp_bit(Reg::RDX) | frame_live, false)
            } else if op == "jmp" || op.starts_with('j') {
                // The other branch path can still read any register.
                (0xffff, true)
            } else {
                (0xffff, true)
            }
        }
        None => {
            match boundary.and_then(|bi| items.get(bi)) {
                Some(AsmItem::Label(_)) => (0xffff, true),
                Some(AsmItem::SwitchLine { .. }) => (0xffff, true),
                _ => (0xffff, true),
            }
        }
    };
    let mut changed = false;
    for &idx in seg.iter().rev() {
        let insn = match &items[idx] {
            AsmItem::Instr(i) => i.clone(),
            _ => continue,
        };
        let Some(fx) = live_effects(&insn, is64) else {
            live = 0xffff;
            flags_live = true;
            continue;
        };
        let mut write_mask = 0u16;
        for w in &fx.writes { write_mask |= gp_bit(*w); }
        let mut read_mask = 0u16;
        for r in &fx.reads { read_mask |= gp_bit(*r); }
        let writes_dead = (write_mask & live) == 0;
        let flags_ok = !fx.flags_read && !((fx.flags_kill || fx.flags_mod) && flags_live);
        if fx.can_delete && !fx.has_mem_read && !fx.has_mem_write && writes_dead && flags_ok {
            deleted[idx] = true;
            changed = true;
            continue;
        }
        // mov $0, %r32/%r64 -> xor %r,%r is much shorter and flags are
        // provably dead here.
        if !flags_live && insn.prefixes.is_empty() && insn.op == "mov" && insn.size >= 4 && insn.args.len() == 2 {
            if let (Operand::Imm(0), Operand::Reg(r)) = (&insn.args[0], &insn.args[1]) {
                if is_gp_reg(*r) {
                    if let AsmItem::Instr(slot) = &mut items[idx] {
                        slot.op = "xor".to_string();
                        slot.args = vec![Operand::Reg(*r), Operand::Reg(*r)];
                        changed = true;
                    }
                }
            }
        }
        let mut newlive = (live & !write_mask) | read_mask;
        newlive |= 1 << 4; // RSP is always live
        live = newlive;
        if fx.flags_read {
            flags_live = true;
        } else if fx.flags_kill {
            flags_live = false;
        } else if fx.flags_mod {
            // flags may be partially preserved/modified; keep prior state forward
        } else {
            // no flag effect
        }
    }
    changed
}

/// Delete pure register-defining moves/LEAs whose destination is dead across
/// the CFG. Unlike `pass_dead_reg_defs`, this uses full backward liveness, so
/// dead defs immediately before branches are removed too.
pub(super) fn pass_dead_reg_defs_cfg(items: &mut Vec<AsmItem>, is64: bool) -> bool {
    let Some(live_out) = compute_live_out(items, is64) else { return false };
    let mut deleted = vec![false; items.len()];
    let mut changed = false;
    for i in 0..items.len() {
        let AsmItem::Instr(insn) = &items[i] else { continue };
        if !insn.prefixes.is_empty() || insn.args.len() != 2 { continue; }
        let op = insn.op.as_str();
        let pure = op == "mov" || op == "lea" || is_movx_op(op);
        if !pure { continue; }
        let Operand::Reg(dst) = insn.args[1] else { continue };
        if !is_gp_reg(dst) { continue; }
        if op != "lea" && matches!(insn.args[0], Operand::Mem(_)) { continue; }
        if live_out[i] & gp_bit(dst) != 0 { continue; }
        deleted[i] = true;
        changed = true;
    }
    if changed {
        let mut idx = 0usize;
        items.retain(|_| { let keep = !deleted[idx]; idx += 1; keep });
    }
    changed
}

pub(super) fn pass_dead_reg_defs(items: &mut Vec<AsmItem>, is64: bool, pic: bool) -> bool {
    let n = items.len();
    let mut deleted = vec![false; n];
    let mut segments: Vec<(Vec<usize>, Option<usize>)> = Vec::new();
    let mut seg: Vec<usize> = Vec::new();
    for idx in 0..n {
        match &items[idx] {
            AsmItem::SwitchLine { .. } => {}
            AsmItem::Instr(insn) => {
                let op = insn.op.as_str();
                if is_cf_op(op) || live_effects(insn, is64).is_none() {
                    if !seg.is_empty() {
                        segments.push((std::mem::take(&mut seg), Some(idx)));
                    }
                } else {
                    seg.push(idx);
                }
            }
            _ => {
                if !seg.is_empty() {
                    segments.push((std::mem::take(&mut seg), Some(idx)));
                }
            }
        }
    }
    if !seg.is_empty() {
        segments.push((seg, None));
    }
    let mut changed = false;
    for (s, boundary) in &segments {
        changed |= process_live_segment(items, s, &mut deleted, is64, pic, *boundary);
    }
    if changed {
        let mut i = 0usize;
        items.retain(|_| {
            let keep = !deleted[i];
            i += 1;
            keep
        });
    }
    changed
}

pub(super) fn ext_load_src_size(op: &str) -> Option<u8> {
    match op {
        "movzbl" | "movsbl" | "movsbq" => Some(1),
        "movzwl" | "movswl" | "movswq" => Some(2),
        "movslq" | "movsxd" => Some(4),
        _ => None,
    }
}


/// Compute backward GP-register liveness for the per-function asm stream.
/// Returns live-out masks (bits from `gp_bit`) for every item, or None when
/// the stream contains data items with no instruction-level CFG.
pub(super) fn compute_live_out(items: &[AsmItem], is64: bool) -> Option<Vec<u16>> {
    use std::collections::VecDeque;
    let n = items.len();
    let mut labels: HashMap<&str, usize> = HashMap::new();
    for (i, it) in items.iter().enumerate() {
        if let AsmItem::Label(name) = it {
            labels.insert(name.as_str(), i);
        }
    }
    let frame_live = gp_bit(Reg::RBP) | gp_bit(Reg::RSP);
    const ALL_GP: u16 = 0xffff;
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut gens: Vec<u16> = vec![0; n];
    let mut kills: Vec<u16> = vec![0; n];
    for i in 0..n {
        let next = if i + 1 < n { vec![i + 1] } else { Vec::new() };
        match &items[i] {
            AsmItem::Label(_) | AsmItem::SwitchLine { .. } | AsmItem::Section { .. } => {
                succs[i] = next;
            }
            AsmItem::SymbolSize { .. } => {}
            AsmItem::Instr(insn) => {
                let op = insn.op.as_str();
                if op == "jmp" {
                    let target = insn.args.iter().find_map(|a| match a {
                        Operand::Label(s) => Some(s.as_str()),
                        Operand::Sym(s, _, _) => Some(s.as_str()),
                        _ => None,
                    });
                    if let Some(t) = target {
                        if let Some(&ti) = labels.get(t) { succs[i].push(ti); }
                        else { return None; }
                    }
                } else if op.starts_with('j') && op.len() > 1 && op != "jmp" {
                    succs[i] = next;
                    if let Some(Operand::Label(t)) = insn.args.first() {
                        if let Some(&ti) = labels.get(t.as_str()) {
                            succs[i].push(ti);
                        } else { return None; }
                    }
                } else if matches!(op, "ret" | "retq" | "retl" | "retw" | "ud2" | "hlt"
                    | "iret" | "iretd" | "iretq") {
                    // No successors. Preserve return-value registers.
                    if op.starts_with("ret") {
                        gens[i] = gp_bit(Reg::RAX) | gp_bit(Reg::RDX) | frame_live;
                    }
                } else if op == "leave" {
                    succs[i] = next;
                    gens[i] = frame_live;
                    kills[i] = frame_live;
                } else if op == "call" {
                    succs[i] = next;
                    // Conservative: unknown call may read any incoming arg reg
                    // and clobbers caller-saved state.
                    gens[i] = ALL_GP;
                } else if let Some(fx) = live_effects(insn, is64) {
                    succs[i] = next;
                    let mut gm = 0u16;
                    for r in &fx.reads { gm |= gp_bit(*r); }
                    let mut km = 0u16;
                    for w in &fx.writes { km |= gp_bit(*w); }
                    gens[i] = gm | frame_live;
                    kills[i] = km;
                } else {
                    succs[i] = next;
                    gens[i] = ALL_GP;
                }
            }
            _ => return None,
        }
    }
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for i in 0..n {
        for &s in &succs[i] {
            if s < n { preds[s].push(i); }
        }
    }
    let mut live_in: Vec<u16> = vec![0; n];
    let mut live_out: Vec<u16> = vec![0; n];
    let mut queue: VecDeque<usize> = (0..n).collect();
    let mut in_queue: Vec<bool> = vec![true; n];
    while let Some(i) = queue.pop_front() {
        in_queue[i] = false;
        let mut out = 0u16;
        for &s in &succs[i] { out |= live_in[s]; }
        let new_in = (gens[i] | (out & !kills[i]) | frame_live) & ALL_GP;
        if out != live_out[i] || new_in != live_in[i] {
            live_out[i] = out;
            live_in[i] = new_in;
            for &p in &preds[i] {
                if !in_queue[p] { in_queue[p] = true; queue.push_back(p); }
            }
        }
    }
    Some(live_out)
}

pub(super) fn reg_dead_after(live_out: Option<&[u16]>, idx: usize, reg: Reg, _is64: bool) -> bool {
    if matches!(reg, Reg::RBP | Reg::RSP) { return false; }
    match live_out {
        Some(masks) => masks.get(idx).map(|m| (*m & gp_bit(reg)) == 0).unwrap_or(false),
        None => false,
    }
}

/// Forward immediate stores to SSA homes (`mov $imm, home`) into later
/// plain loads from that home within the same straight-line region.
pub(super) fn pass_forward_home_imms(items: &mut Vec<AsmItem>, homes: &HashMap<i64, i64>) -> bool {
    let mut slot_imm: HashMap<i64, (i64, u8)> = HashMap::new();
    let mut changed = false;
    let n = items.len();
    for idx in 0..n {
        match &items[idx] {
            AsmItem::SwitchLine { .. } => continue,
            AsmItem::Instr(insn) => {
                let op = insn.op.clone();
                if op == "call" || is_cf_op(&op) || !insn.prefixes.is_empty() {
                    slot_imm.clear();
                    continue;
                }
                let mut insn = insn.clone();
                let mut modified = false;
                if op == "mov" && insn.args.len() == 2 {
                    if let Some(slot) = home_slot_of(&insn.args[0], homes) {
                        if let Some(&(imm, w)) = slot_imm.get(&slot) {
                            if insn.size > 0 && insn.size <= w {
                                insn.args[0] = Operand::Imm(trunc_imm(imm as i128, insn.size));
                                modified = true;
                                changed = true;
                            }
                        }
                    }
                }
                for s in written_home_slots(&insn, homes) {
                    slot_imm.remove(&s);
                }
                if op == "mov" && insn.args.len() == 2 && insn.prefixes.is_empty() {
                    if let Some(slot) = home_slot_of(&insn.args[1], homes) {
                        if let Operand::Imm(v) = insn.args[0] {
                            if insn.size > 0 {
                                slot_imm.insert(slot, (v, insn.size));
                            }
                        }
                    }
                }
                if modified {
                    items[idx] = AsmItem::Instr(insn);
                }
            }
            _ => slot_imm.clear(),
        }
    }
    changed
}

/// Fold `mov regA/imm, regB; mov regB, dst` into `mov regA/imm, dst` when
/// regB is dead afterwards and the second instruction does not address
/// through regB.
pub(super) fn pass_fold_reg_copies(items: &mut Vec<AsmItem>, is64: bool) -> bool {
    let n = items.len();
    let mut deleted = vec![false; n];
    let mut changed = false;
    let live_out = compute_live_out(items, is64);
    for i in 0..n {
        if deleted[i] { continue; }
        let AsmItem::Instr(first) = &items[i] else { continue };
        if first.op != "mov" || !first.prefixes.is_empty() || first.args.len() != 2 { continue; }
        let Operand::Reg(b) = first.args[1] else { continue };
        if !is_gp_reg(b) { continue; }
        let w1 = first.size;
        if !(1..=4).contains(&w1) { continue; }
        let src_is_reg = match &first.args[0] {
            Operand::Reg(a) if is_gp_reg(*a) && *a != b => true,
            Operand::Reg(_) => false,
            Operand::Imm(_) | Operand::Mem(_) => false,
            _ => continue,
        };
        let src_mem = match &first.args[0] {
            Operand::Mem(m) if m.base != Some(b) && m.index != Some(b) => true,
            Operand::Mem(_) => false,
            _ => false,
        };
        if src_mem {
            // ok
        } else if !src_is_reg && !matches!(first.args[0], Operand::Imm(_)) { continue; }
        let Some(j) = next_code_item(items, i) else { continue };
        if deleted[j] { continue; }
        let new_src = {
            let AsmItem::Instr(second) = &items[j] else { continue };
            if second.op != "mov" || !second.prefixes.is_empty() || second.args.len() != 2 { continue; }
            if second.args[0] != Operand::Reg(b) { continue; }
            let w2 = second.size;
            if w2 == 0 || w2 > w1 || w2 > 4 { continue; }
            match &second.args[1] {
                Operand::Mem(m) => {
                    if m.base == Some(b) || m.index == Some(b) { continue; }
                    if src_mem { continue; }
                }
                Operand::Reg(c) if *c == b => continue,
                Operand::Reg(_) => {}
                _ => continue,
            }
            if src_mem && w2 != w1 { continue; }
            if !reg_dead_after(live_out.as_deref(), j, b, is64) { continue; }
            // x86 has no mov-immediate to segment/control/XMM/x87 registers;
            // only fold an immediate when the destination can encode it.
            if matches!(first.args[0], Operand::Imm(_)) {
                if let Operand::Reg(c) = &second.args[1] {
                    if !is_gp_reg(*c) { continue; }
                }
            }
            match &first.args[0] {
                Operand::Reg(a) => Operand::Reg(*a),
                Operand::Imm(v) => Operand::Imm(trunc_imm(*v as i128, w2)),
                Operand::Mem(m) => Operand::Mem(m.clone()),
                _ => continue,
            }
        };
        if let AsmItem::Instr(second) = &mut items[j] {
            second.args[0] = new_src;
        }
        deleted[i] = true;
        changed = true;
    }
    if changed {
        let mut k = 0usize;
        items.retain(|_| { let keep = !deleted[k]; k += 1; keep });
    }
    changed
}

/// Fold `mov X, regB; movz/movs regB, regC` into a direct extended load from
/// X when regB is dead (or overwritten by the extension) afterwards.
pub(super) fn pass_fuse_load_extend(items: &mut Vec<AsmItem>, is64: bool) -> bool {
    let n = items.len();
    let mut deleted = vec![false; n];
    let mut changed = false;
    let live_out = compute_live_out(items, is64);
    for i in 0..n {
        if deleted[i] { continue; }
        let AsmItem::Instr(first) = &items[i] else { continue };
        if first.op != "mov" || !first.prefixes.is_empty() || first.args.len() != 2 { continue; }
        let Operand::Reg(b) = first.args[1] else { continue };
        if !is_gp_reg(b) { continue; }
        let w1 = first.size;
        if w1 == 0 || w1 > 4 { continue; }
        match &first.args[0] {
            Operand::Mem(_) => {}
            Operand::Reg(a) if is_gp_reg(*a) && *a != b => {}
            _ => continue,
        }
        let Some(j) = next_code_item(items, i) else { continue };
        if deleted[j] { continue; }
        let new_src = {
            let AsmItem::Instr(second) = &items[j] else { continue };
            let Some(sw) = ext_load_src_size(&second.op) else { continue };
            if second.args.len() != 2 || sw > w1 { continue; }
            if second.args[0] != Operand::Reg(b) { continue; }
            let Operand::Reg(c) = second.args[1] else { continue };
            if !is_gp_reg(c) { continue; }
            if c != b && !reg_dead_after(live_out.as_deref(), j, b, is64) { continue; }
            match &first.args[0] {
                Operand::Mem(m) => Operand::Mem(m.clone()),
                Operand::Reg(a) => Operand::Reg(*a),
                _ => continue,
            }
        };
        if let AsmItem::Instr(second) = &mut items[j] {
            second.args[0] = new_src;
        }
        deleted[i] = true;
        changed = true;
    }
    if changed {
        let mut k = 0usize;
        items.retain(|_| { let keep = !deleted[k]; k += 1; keep });
    }
    changed
}

/// Fold `mov home, reg; ALU/immediate, reg; mov reg, same_home` into a
/// single read-modify-write on the home slot when `reg` is dead afterwards.
/// The ALU op and width are unchanged, so condition flags are preserved too.
pub(super) fn pass_fold_home_rmw(items: &mut Vec<AsmItem>, homes: &HashMap<i64, i64>, is64: bool) -> bool {
    let n = items.len();
    let mut deleted = vec![false; n];
    let mut changed = false;
    let live_out = compute_live_out(items, is64);
    for i in 0..n {
        if deleted[i] { continue; }
        let AsmItem::Instr(load) = &items[i] else { continue };
        if load.op != "mov" || !load.prefixes.is_empty() || load.args.len() != 2 { continue; }
        let (Operand::Mem(_), Operand::Reg(r)) = (&load.args[0], &load.args[1]) else { continue };
        let r = *r;
        if !is_gp_reg(r) { continue; }
        if load.size == 0 || load.size > 4 { continue; }
        let Some(slot) = home_slot_of(&load.args[0], homes) else { continue };
        let load_size = load.size;
        let Some(j) = next_code_item(items, i) else { continue };
        if deleted[j] { continue; }
        let AsmItem::Instr(opins) = &items[j] else { continue };
        if !opins.prefixes.is_empty() { continue; }
        let op = opins.op.as_str();
        let binary = matches!(op, "add" | "sub" | "and" | "or" | "xor" | "adc" | "sbb" | "shl" | "shr" | "sar" | "sal" | "rol" | "ror");
        let unary = matches!(op, "neg" | "not" | "inc" | "dec");
        let mut mem_src = false;
        if binary {
            if opins.args.len() != 2 || opins.args[1] != Operand::Reg(r) { continue; }
            if matches!(opins.args[0], Operand::Reg(x) if x == r) { continue; }
            match &opins.args[0] {
                Operand::Imm(_) | Operand::Reg(_) => {}
                Operand::Mem(m) => {
                    if matches!(op, "shl" | "shr" | "sar" | "sal" | "rol" | "ror") { continue; }
                    if m.base == Some(r) || m.index == Some(r) { continue; }
                    mem_src = true;
                }
                _ => continue,
            }
            if opins.size != 0 && opins.size != load_size { continue; }
        } else if unary {
            if opins.args.len() != 1 || opins.args[0] != Operand::Reg(r) { continue; }
            if opins.size != 0 && opins.size != load_size { continue; }
        } else { continue; }
        let Some(k) = next_code_item(items, j) else { continue };
        if deleted[k] { continue; }
        let AsmItem::Instr(store) = &items[k] else { continue };
        if store.op != "mov" || !store.prefixes.is_empty() || store.args.len() != 2 { continue; }
        if store.args[0] != Operand::Reg(r) || store.size != load_size { continue; }
        let Some(slot2) = home_slot_of(&store.args[1], homes) else { continue };
        if slot2 != slot { continue; }
        if !reg_dead_after(live_out.as_deref(), k, r, is64) { continue; }
        let mem_dest = store.args[1].clone();
        if mem_src {
            let src_mem = match &items[j] {
                AsmItem::Instr(o) => o.args[0].clone(),
                _ => continue,
            };
            if let AsmItem::Instr(lm) = &mut items[i] { lm.args[0] = src_mem; }
            if let AsmItem::Instr(opmut) = &mut items[j] {
                opmut.args[0] = Operand::Reg(r);
                opmut.args[1] = mem_dest;
            }
            deleted[k] = true;
        } else {
            if let AsmItem::Instr(opmut) = &mut items[j] {
                if binary { opmut.args[1] = mem_dest; } else { opmut.args[0] = mem_dest; }
            }
            deleted[i] = true;
            deleted[k] = true;
        }
        changed = true;
    }
    if changed {
        let mut idx = 0usize;
        items.retain(|_| { let keep = !deleted[idx]; idx += 1; keep });
    }
    changed
}

/// Fold `mov mem, reg; cmp $imm, reg` (or `test reg, reg`) into a direct
/// memory compare when `reg` is dead afterwards. The comparison result and
/// flags are identical for the same operand width.
pub(super) fn pass_fold_load_cmp(items: &mut Vec<AsmItem>, is64: bool) -> bool {
    let n = items.len();
    let mut deleted = vec![false; n];
    let mut changed = false;
    let live_out = compute_live_out(items, is64);
    for i in 0..n {
        if deleted[i] { continue; }
        let AsmItem::Instr(load) = &items[i] else { continue };
        if load.op != "mov" || !load.prefixes.is_empty() || load.args.len() != 2 { continue; }
        let (Operand::Mem(m0), Operand::Reg(r)) = (&load.args[0], &load.args[1]) else { continue };
        let r = *r;
        if !is_gp_reg(r) || m0.base == Some(r) || m0.index == Some(r) || m0.seg != 0 { continue; }
        if !matches!(load.size, 1 | 2 | 4) { continue; }
        let Some(j) = next_code_item(items, i) else { continue };
        if deleted[j] { continue; }
        let AsmItem::Instr(cmp) = &items[j] else { continue };
        if !cmp.prefixes.is_empty() || cmp.size != load.size || cmp.args.len() != 2 { continue; }
        if cmp.args[1] != Operand::Reg(r) { continue; }
        let new_args = match (cmp.op.as_str(), &cmp.args[0]) {
            ("cmp", Operand::Imm(v)) => vec![Operand::Imm(*v), load.args[0].clone()],
            ("test", Operand::Reg(x)) if *x == r => vec![Operand::Imm(0), load.args[0].clone()],
            _ => continue,
        };
        if !reg_dead_after(live_out.as_deref(), j, r, is64) { continue; }
        if let AsmItem::Instr(c) = &mut items[j] {
            c.op = "cmp".to_string();
            c.args = new_args;
        }
        deleted[i] = true;
        changed = true;
    }
    if changed {
        let mut idx = 0usize;
        items.retain(|_| { let keep = !deleted[idx]; idx += 1; keep });
    }
    changed
}

pub(super) fn optimize_fn_asm(items: &mut Vec<AsmItem>, home_map: &HashMap<i64, i64>, is64: bool, pic: bool) {
    let mut homes = home_map.clone();
    // Slots whose address is taken (lea) may be read/written through the
    // pointer later; never treat them as private homes.
    for it in items.iter() {
        if let AsmItem::Instr(insn) = it {
            if insn.op == "lea" && insn.prefixes.is_empty() {
                if let Some(a) = insn.args.first() {
                    if let Some(s) = home_owner_of(a, &homes) {
                        homes.retain(|_, v| *v != s);
                    }
                }
            }
        }
    }
    for _ in 0..5 {
        let mut changed = false;
        if std::env::var_os("RCC_NO_FOLD").is_none() { changed |= pass_fold_imm_stores(items, &homes); }
        if std::env::var_os("RCC_NO_FORWARD").is_none() { changed |= pass_forward_home_loads(items, &homes, is64); }
        if std::env::var_os("RCC_DISABLE_NEW_PEEPH").is_none() {
            changed |= pass_forward_home_imms(items, &homes);
            changed |= pass_fold_reg_copies(items, is64);
            changed |= pass_fuse_load_extend(items, is64);
        }
        if std::env::var_os("RCC_NO_RMW_FOLD").is_none() { changed |= pass_fold_home_rmw(items, &homes, is64); }
        if std::env::var_os("RCC_NO_CMP_FOLD").is_none() { changed |= pass_fold_load_cmp(items, is64); }
        if std::env::var_os("RCC_NO_CMP0_FOLD").is_none() {
            for it in items.iter_mut() {
                if let AsmItem::Instr(i) = it {
                    if i.op == "cmp" && i.prefixes.is_empty() && i.args.len() == 2 && i.size >= 1 {
                        if let (Operand::Imm(0), Operand::Reg(r)) = (&i.args[0], &i.args[1]) {
                            if is_gp_reg(*r) {
                                let r = *r;
                                i.op = "test".to_string();
                                i.args = vec![Operand::Reg(r), Operand::Reg(r)];
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        if std::env::var_os("RCC_NO_DSE").is_none() { changed |= pass_dead_home_stores(items, &homes); }
        if std::env::var_os("RCC_NO_LIVE").is_none() {
            changed |= pass_dead_reg_defs(items, is64, pic);
            changed |= pass_dead_reg_defs_cfg(items, is64);
        }
        if !changed {
            break;
        }
    }
}

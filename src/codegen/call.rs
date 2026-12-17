use super::*;

impl<'a> FnGen<'a> {
    pub(super) fn vaarg_overflow_copy(&mut self, ap_reg: Reg, dst: ValueId, rty: &Type, slot: usize) {
        // ap_reg holds pointer to va_list; overflow ptr at +8. advances by slot.
        self.emit("mov", 8, vec![mem_reg(ap_reg, 8), Operand::Reg(Reg::RAX)]);
        if is_float_scalar(rty) {
            let op = if float_bits(rty) == Some(32) { "movss" } else { "movsd" };
            self.emit(op, 0, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::XMM0)]);
            self.store_float_val(dst, Reg::XMM0);
        } else if is_aggregate(rty) || ty_size(rty, self.ctx.model, self.ctx.structs) > 8 {
            self.copy_ptr_reg_to_home(Reg::RAX, dst, ty_size(rty, self.ctx.model, self.ctx.structs));
        } else {
            let w = opsize_ty(rty, self.ctx.model, self.ctx.structs);
            self.emit("mov", w, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RCX)]);
            self.store_val(dst, Reg::RCX, w);
        }
        self.emit("mov", 8, vec![mem_reg(ap_reg, 8), Operand::Reg(Reg::RAX)]);
        self.emit("add", 8, vec![Operand::Imm(slot as i64), Operand::Reg(Reg::RAX)]);
        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 8)]);
    }

    pub(super) fn gen_vaarg(&mut self, ap: ValueId, id: ValueId, rty: &Type, size_val: Option<ValueId>) {
        if !self.is64 {
            let ap_reg = Reg::RDX;
            self.load_val(ap, ap_reg, 4);
            self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
            if let Some(sv) = size_val {
                // Runtime-size aggregate: byte-copy sv bytes, advance by align4(sv).
                self.load_val(sv, Reg::RCX, 4);
                self.emit("lea", 4, vec![self.home_op(id), Operand::Reg(Reg::RDI)]);
                let loop_lbl = self.new_label("vabyte");
                let done_lbl = self.new_label("vabyteend");
                self.items.push(AsmItem::Label(loop_lbl.clone()));
                self.emit("test", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.jcc("jz", &done_lbl);
                self.emit("mov", 1, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RDX)]);
                self.emit("mov", 1, vec![Operand::Reg(Reg::RDX), mem_reg(Reg::RDI, 0)]);
                self.emit("inc", 4, vec![Operand::Reg(Reg::RAX)]);
                self.emit("inc", 4, vec![Operand::Reg(Reg::RDI)]);
                self.emit("dec", 4, vec![Operand::Reg(Reg::RCX)]);
                self.jmp(&loop_lbl);
                self.items.push(AsmItem::Label(done_lbl));
                self.load_val(ap, ap_reg, 4);
                self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
                self.load_val(sv, Reg::RCX, 4);
                self.emit("add", 4, vec![Operand::Imm(3), Operand::Reg(Reg::RCX)]);
                self.emit("and", 4, vec![Operand::Imm(-4), Operand::Reg(Reg::RCX)]);
                self.emit("add", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 0)]);
                return;
            }
            let slot = align_up(decayed_size(rty, self.ctx.model, self.ctx.structs), 4);
            if is_float_scalar(rty) {
                let op = if float_bits(rty) == Some(32) { "movss" } else { "movsd" };
                self.emit(op, 0, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::XMM0)]);
                self.store_float_val(id, Reg::XMM0);
            } else if is_aggregate(rty) || ty_size(rty, self.ctx.model, self.ctx.structs) > 4 {
                self.copy_ptr_reg_to_home(Reg::RAX, id, ty_size(rty, self.ctx.model, self.ctx.structs));
            } else {
                let w = opsize_ty(rty, self.ctx.model, self.ctx.structs);
                self.emit("mov", w, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RCX)]);
                self.store_val(id, Reg::RCX, w);
            }
            self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
            self.emit("add", 4, vec![Operand::Imm(slot as i64), Operand::Reg(Reg::RAX)]);
            self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 0)]);
            return;
        }
        let ap_reg = Reg::RSI;
        self.load_val(ap, ap_reg, 8);
        let done_lbl = self.new_label("vaend");
        if float_bits(rty) == Some(80) {
            // Long double varargs always live in the overflow (stack) area
            // at long-double alignment; slot size is sizeof(long double).
            let align = self.ctx.model.long_double_align.max(1) as i64;
            let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
            self.emit("mov", 8, vec![mem_reg(ap_reg, 8), Operand::Reg(Reg::RAX)]);
            if align > 8 {
                self.emit("add", 8, vec![Operand::Imm(align - 1), Operand::Reg(Reg::RAX)]);
                self.emit("and", 8, vec![Operand::Imm(-align), Operand::Reg(Reg::RAX)]);
            }
            self.copy_ptr_reg_to_home(Reg::RAX, id, sz);
            self.emit("add", 8, vec![Operand::Imm(sz as i64), Operand::Reg(Reg::RAX)]);
            self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 8)]);
            self.items.push(AsmItem::Label(done_lbl));
            return;
        }
        if rty.is_vector {
            // <=8 bytes: GP regsave; <=16: single xmm save slot; else stack.
            let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
            if sz <= 8 {
                let over_lbl = self.new_label("vaover");
                self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
                self.emit("cmp", 8, vec![Operand::Imm(48), Operand::Reg(Reg::RAX)]);
                self.jcc("jae", &over_lbl);
                self.emit("mov", 8, vec![mem_reg(ap_reg, 16), Operand::Reg(Reg::RCX)]);
                self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
                self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                self.copy_ptr_reg_to_home(Reg::RAX, id, sz);
                self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
                self.emit("add", 4, vec![Operand::Imm(8), Operand::Reg(Reg::RAX)]);
                self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 0)]);
                self.jmp(&done_lbl);
                self.items.push(AsmItem::Label(over_lbl));
                self.vaarg_overflow_copy(ap_reg, id, rty, 8);
                self.items.push(AsmItem::Label(done_lbl));
            } else if sz <= 16 {
                let over_lbl = self.new_label("vaover");
                self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
                self.emit("cmp", 8, vec![Operand::Imm(176 - 16), Operand::Reg(Reg::RAX)]);
                self.jcc("ja", &over_lbl);
                self.emit("mov", 8, vec![mem_reg(ap_reg, 16), Operand::Reg(Reg::RCX)]);
                self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
                self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                self.copy_ptr_reg_to_home(Reg::RAX, id, sz);
                self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
                self.emit("add", 4, vec![Operand::Imm(16), Operand::Reg(Reg::RAX)]);
                self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 4)]);
                self.jmp(&done_lbl);
                self.items.push(AsmItem::Label(over_lbl));
                self.vaarg_overflow_copy(ap_reg, id, rty, align_up(sz, 8));
                self.items.push(AsmItem::Label(done_lbl));
            } else {
                self.vaarg_overflow_copy(ap_reg, id, rty, align_up(sz, 8));
                self.items.push(AsmItem::Label(done_lbl));
            }
            return;
        }
        if is_aggregate(rty) {
            if let Some(sv) = size_val {
                // Runtime-size aggregate: overflow-area byte copy, advance by align8(sv).
                self.emit("mov", 8, vec![mem_reg(ap_reg, 8), Operand::Reg(Reg::RAX)]);
                self.load_val(sv, Reg::RCX, 8);
                self.emit("lea", 8, vec![self.home_op(id), Operand::Reg(Reg::RDI)]);
                let loop_lbl = self.new_label("vabyte");
                let done2 = self.new_label("vabyteend");
                self.items.push(AsmItem::Label(loop_lbl.clone()));
                self.emit("test", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.jcc("jz", &done2);
                self.emit("mov", 1, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RDX)]);
                self.emit("mov", 1, vec![Operand::Reg(Reg::RDX), mem_reg(Reg::RDI, 0)]);
                self.emit("inc", 8, vec![Operand::Reg(Reg::RAX)]);
                self.emit("inc", 8, vec![Operand::Reg(Reg::RDI)]);
                self.emit("dec", 8, vec![Operand::Reg(Reg::RCX)]);
                self.jmp(&loop_lbl);
                self.items.push(AsmItem::Label(done2));
                self.load_val(sv, Reg::RCX, 8);
                self.emit("add", 8, vec![Operand::Imm(7), Operand::Reg(Reg::RCX)]);
                self.emit("and", 8, vec![Operand::Imm(-8), Operand::Reg(Reg::RCX)]);
                self.emit("mov", 8, vec![mem_reg(ap_reg, 8), Operand::Reg(Reg::RAX)]);
                self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 8)]);
                self.jmp(&done_lbl);
                self.items.push(AsmItem::Label(done_lbl));
                return;
            }
            let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
            match classify_agg(rty, self.ctx.target, self.ctx.structs) {
                AggClass::Memory => {
                    self.vaarg_overflow_copy(ap_reg, id, rty, align_up(sz, 8));
                }
                AggClass::Regs(classes) => {
                    let ni = classes.iter().filter(|c| **c == RegClass::Int).count() as i64;
                    let nf = classes.iter().filter(|c| **c == RegClass::Float).count() as i64;
                    let over_lbl = self.new_label("vaover");
                    // gp check: gp_offset > 48-8*ni -> overflow
                    self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
                    self.emit("cmp", 8, vec![Operand::Imm(48 - 8 * ni), Operand::Reg(Reg::RAX)]);
                    self.jcc("ja", &over_lbl);
                    self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
                    self.emit("cmp", 8, vec![Operand::Imm(176 - 16 * nf), Operand::Reg(Reg::RAX)]);
                    self.jcc("ja", &over_lbl);
                    let mut gp_cum: i64 = 0;
                    let mut fp_cum: i64 = 0;
                    for (ci, c) in classes.iter().enumerate() {
                        match c {
                            RegClass::Int => {
                                self.emit("mov", 8, vec![mem_reg(ap_reg, 16), Operand::Reg(Reg::RCX)]);
                                self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
                                self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                                if gp_cum != 0 { self.emit("add", 8, vec![Operand::Imm(gp_cum), Operand::Reg(Reg::RAX)]); }
                                self.emit("mov", 8, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RDX)]);
                                self.emit("mov", 8, vec![Operand::Reg(Reg::RDX), self.home_off_op(id, (ci as i64) * 8)]);
                                gp_cum += 8;
                            }
                            RegClass::Float => {
                                self.emit("mov", 8, vec![mem_reg(ap_reg, 16), Operand::Reg(Reg::RCX)]);
                                self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
                                self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                                if fp_cum != 0 { self.emit("add", 8, vec![Operand::Imm(fp_cum), Operand::Reg(Reg::RAX)]); }
                                self.emit("movsd", 0, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::XMM0)]);
                                self.emit("movsd", 0, vec![Operand::Reg(Reg::XMM0), self.home_off_op(id, (ci as i64) * 8)]);
                                fp_cum += 16;
                            }
                        }
                    }
                    if ni > 0 {
                        self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
                        self.emit("add", 4, vec![Operand::Imm(8 * ni), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 0)]);
                    }
                    if nf > 0 {
                        self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
                        self.emit("add", 4, vec![Operand::Imm(16 * nf), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 4)]);
                    }
                    self.jmp(&done_lbl);
                    self.items.push(AsmItem::Label(over_lbl));
                    self.vaarg_overflow_copy(ap_reg, id, rty, align_up(sz, 8));
                    self.items.push(AsmItem::Label(done_lbl));
                }
            }
            return;
        }
        if is_float_scalar(rty) {
            let over_lbl = self.new_label("vaover");
            self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
            self.emit("cmp", 8, vec![Operand::Imm(176), Operand::Reg(Reg::RAX)]);
            self.jcc("jae", &over_lbl);
            self.emit("mov", 8, vec![mem_reg(ap_reg, 16), Operand::Reg(Reg::RCX)]);
            self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
            self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
            let op = if float_bits(rty) == Some(32) { "movss" } else { "movsd" };
            self.emit(op, 0, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::XMM0)]);
            self.store_float_val(id, Reg::XMM0);
            self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
            self.emit("add", 4, vec![Operand::Imm(16), Operand::Reg(Reg::RAX)]);
            self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 4)]);
            self.jmp(&done_lbl);
            self.items.push(AsmItem::Label(over_lbl));
            self.vaarg_overflow_copy(ap_reg, id, rty, 8);
            self.items.push(AsmItem::Label(done_lbl));
            return;
        }
        // __int128 varargs: our caller always stacks them (16-byte slot).
        if rty.is_integer() && ty_size(rty, self.ctx.model, self.ctx.structs) == 16 {
            self.vaarg_overflow_copy(ap_reg, id, rty, 16);
            self.items.push(AsmItem::Label(done_lbl));
            return;
        }
        // integer / pointer
        {
            let over_lbl = self.new_label("vaover");
            self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
            self.emit("cmp", 8, vec![Operand::Imm(48), Operand::Reg(Reg::RAX)]);
            self.jcc("jae", &over_lbl);
            self.emit("mov", 8, vec![mem_reg(ap_reg, 16), Operand::Reg(Reg::RCX)]);
            self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
            self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
            let w = opsize_ty(rty, self.ctx.model, self.ctx.structs);
            self.emit("mov", w, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RDX)]);
            self.store_val(id, Reg::RDX, w);
            self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
            self.emit("add", 4, vec![Operand::Imm(8), Operand::Reg(Reg::RAX)]);
            self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 0)]);
            self.jmp(&done_lbl);
            self.items.push(AsmItem::Label(over_lbl));
            self.vaarg_overflow_copy(ap_reg, id, rty, 8);
            self.items.push(AsmItem::Label(done_lbl));
        }
    }

    // ---- calls ----
    pub(super) fn proto_of_callee(&self, callee: ValueId) -> Option<(Type, Vec<Type>, bool)> {
        if let Some(ins) = self.find_instr(callee) {
            if let InstrKind::ConstGlobal(name, _) = &ins.kind {
                for f in self.ctx.funcs { if f.name == *name { if let Some(p) = f.ty.func_parts() { return Some((p.0.clone(), p.1.to_vec(), p.2)); } } }
                return func_parts_of(&ins.ty);
            }
            return func_parts_of(&ins.ty);
        }
        let ty = self.val_ty_of(callee);
        func_parts_of(&ty)
    }

    pub(super) fn callee_const_name(&self, callee: ValueId) -> Option<(String, i64)> {
        self.callee_const_name_fuel(callee, 32)
    }

    pub(super) fn callee_const_name_fuel(&self, callee: ValueId, fuel: u32) -> Option<(String, i64)> {
        if fuel == 0 { return None; }
        let ins = self.find_instr(callee)?;
        match &ins.kind {
            InstrKind::ConstGlobal(name, add) => Some((name.clone(), *add)),
            InstrKind::Cast(_, src) => self.callee_const_name_fuel(*src, fuel - 1),
            InstrKind::Phi { incoming } => {
                // All non-self incoming edges must resolve to the same const.
                let mut found: Option<(String, i64)> = None;
                for (val, _) in incoming {
                    if *val == callee { continue; }
                    match self.callee_const_name_fuel(*val, fuel - 1) {
                        Some(x) => {
                            if let Some(f) = &found { if *f != x { return None; } } else { found = Some(x); }
                        }
                        None => return None,
                    }
                }
                found
            }
            _ => None,
        }
    }

    pub(super) fn emit_call_target(&mut self, callee: ValueId) {
        self.emit_call_target_with(callee, None);
    }

    pub(super) fn emit_call_target_with(&mut self, callee: ValueId, indirect_reg: Option<Reg>) {
        if let Some((name, add)) = self.callee_mem_symbol(callee) {
            if let Some(m) = self.direct_mem_for_symbol(&name, add) {
                self.emit("call", 0, vec![m]);
                return;
            }
        }
        if let Some((name, add)) = self.callee_const_name(callee) {
            let hint = if !self.ctx.defined_local(&name) && (self.ctx.opts.pic || self.ctx.preemptible(&name)) && self.is64 {
                RelocHint::Plt
            } else if self.ctx.opts.pic && !self.ctx.defined_local(&name) {
                RelocHint::Plt
            } else {
                RelocHint::PcRel
            };
            let hint = if self.is64 || hint == RelocHint::Plt { hint } else { RelocHint::PcRel };
            self.emit("call", 0, vec![Operand::Sym(name, add, hint)]);
        } else {
            let r = indirect_reg.unwrap_or(if self.is64 { Reg::R10 } else { Reg::RAX });
            self.load_val(callee, r, self.ptr_sz as u8);
            self.emit("call", 0, vec![Operand::Reg(r)]);
        }
    }

    pub(super) fn store_return_regs(&mut self, dst: ValueId, rty: &Type) {
        if rty.is_void() { return; }
        if self.is64 {
            if is_aggregate(rty) {
                if let AggClass::Regs(classes) = classify_agg(rty, self.ctx.target, self.ctx.structs) {
                    let mut gi = 0usize;
                    let mut fi = 0usize;
                    for (ci, c) in classes.iter().enumerate() {
                        match c {
                            RegClass::Int => { let r = GP_RET64[gi.min(1)]; gi += 1; self.emit("mov", 8, vec![Operand::Reg(r), self.home_off_op(dst, (ci as i64) * 8)]); }
                            RegClass::Float => { let r = xmm_reg(fi); fi += 1; self.emit("movsd", 0, vec![Operand::Reg(r), self.home_off_op(dst, (ci as i64) * 8)]); }
                        }
                    }
                }
                return;
            }
            if ty_size(rty, self.ctx.model, self.ctx.structs) == 16 && rty.is_integer() {
                self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_op(dst)]);
                self.emit("mov", 8, vec![Operand::Reg(Reg::RDX), self.home_off_op(dst, 8)]);
                return;
            }
            if rty.is_vector {
                let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
                if sz <= 8 {
                    self.store_val(dst, Reg::RAX, 8);
                } else {
                    self.emit("movups", 0, vec![Operand::Reg(Reg::XMM0), self.home_op(dst)]);
                }
                return;
            }
            if is_float_scalar(rty) {
                self.store_float_val(dst, Reg::XMM0);
                return;
            }
            if float_bits(rty) == Some(80) {
                self.emit("fstpt", 0, vec![self.home_op(dst)]);
                return;
            }
            let w = opsize_ty(rty, self.ctx.model, self.ctx.structs);
            self.store_val(dst, Reg::RAX, w);
        } else {
            if is_aggregate(rty) {
                let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
                if sz >= 1 && sz <= 8 {
                    self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_op(dst)]);
                    if sz > 4 { self.emit("mov", 4, vec![Operand::Reg(Reg::RDX), self.home_off_op(dst, 4)]); }
                }
                return;
            }
            if is_float_scalar(rty) {
                self.store_float_val(dst, Reg::XMM0);
                return;
            }
            if float_bits(rty) == Some(80) {
                self.emit("fstpt", 0, vec![self.home_op(dst)]);
                return;
            }
            let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
            if sz == 8 && rty.is_integer() {
                self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_op(dst)]);
                self.emit("mov", 4, vec![Operand::Reg(Reg::RDX), self.home_off_op(dst, 4)]);
                return;
            }
            let w = opsize_ty(rty, self.ctx.model, self.ctx.structs);
            self.store_val(dst, Reg::RAX, w);
        }
    }

    pub(super) fn gen_call(&mut self, ins: &Instr, callee: ValueId, args: &[ValueId], sizes: &[Option<ValueId>], chain: Option<ValueId>) -> Result<(), String> {
        if let Some((name, _add)) = self.callee_const_name(callee) {
            let key = name.strip_prefix("@builtin.").or_else(|| name.strip_prefix("__builtin_")).map(|s| s.to_string());
            if key.is_some() || name.starts_with('@') {
                let k = key.unwrap_or_else(|| name.trim_start_matches('@').to_string());
                return self.gen_builtin(&k, ins, args);
            }
        }
        let dst = ins.id;
        let rty = ins.ty.clone();
        let hidden_needed = return_needs_hidden(&rty, self.ctx.target, self.ctx.structs, self.ctx.model);
        let proto = self.proto_of_callee(callee);
        let mut supplied_hidden: Option<ValueId> = None;
        if hidden_needed {
            if let Some((_, params, variadic)) = &proto {
                if !*variadic && args.len() == params.len() + 1 {
                    let first_ty = self.val_ty_of(args[0]);
                    if first_ty.is_pointer() {
                        supplied_hidden = Some(args[0]);
                    }
                }
            }
        }
        let eff_args: Vec<ValueId> = if let Some(h) = supplied_hidden {
            let _ = h;
            args.iter().skip(1).copied().collect()
        } else {
            args.to_vec()
        };
        let eff_sizes: Vec<Option<ValueId>> = if supplied_hidden.is_some() {
            sizes.iter().skip(1).copied().collect()
        } else {
            sizes.to_vec()
        };
        if self.is64 {
            self.gen_call_x64(callee, &eff_args, &eff_sizes, supplied_hidden, hidden_needed && supplied_hidden.is_none(), dst, &rty, &proto, chain);
        } else {
            self.gen_call_i386(callee, &eff_args, supplied_hidden, hidden_needed && supplied_hidden.is_none(), dst, &rty, &proto);
        }
        Ok(())
    }

    pub(super) fn gen_call_x64(&mut self, callee: ValueId, eff_args: &[ValueId], eff_sizes: &[Option<ValueId>], supplied_hidden: Option<ValueId>, temp_hidden: bool, dst: ValueId, rty: &Type, proto: &Option<(Type, Vec<Type>, bool)>, chain: Option<ValueId>) {
        let _ = proto;
        if eff_sizes.iter().any(|s| s.is_some()) {
            self.gen_call_x64_dyn(callee, eff_args, eff_sizes, supplied_hidden, temp_hidden, dst, rty, chain);
            return;
        }
        let arg_tys: Vec<Type> = eff_args.iter().map(|v| self.val_ty_of(*v)).collect();
        let init_gp = if self.hidden_needed_call(rty) { 1 } else { 0 };
        let (locs, _gp_next, fp_next, stack_bytes) = classify_args64(&arg_tys, self.ctx.target, self.ctx.structs, self.ctx.model, init_gp);
        let ret_sz = ty_size(rty, self.ctx.model, self.ctx.structs);
        let temp_alloc = if temp_hidden { align_up(ret_sz.max(1), 16) } else { 0 };
        let pad = (16 - ((temp_alloc + stack_bytes) % 16)) % 16;
        let pw = 8u8;
        if let Some(hv) = supplied_hidden {
            self.load_val(hv, Reg::RDI, 8);
        }
        for (ai, loc) in locs.iter().enumerate() {
            let av = eff_args[ai];
            let aty = &arg_tys[ai];
            match loc {
                ArgLoc64::Gp(g) => {
                    let w = opsize_ty(aty, self.ctx.model, self.ctx.structs);
                    self.load_val(av, GP64[*g], w);
                }
                ArgLoc64::Xmm(x) => {
                    if aty.is_vector {
                        self.emit("movups", 0, vec![self.home_op(av), Operand::Reg(xmm_reg(*x))]);
                    } else if is_float_scalar(aty) {
                        self.load_float_val(av, xmm_reg(*x));
                    } else {
                        self.load_val(av, Reg::RAX, opsize_ty(aty, self.ctx.model, self.ctx.structs));
                        if opsize_ty(aty, self.ctx.model, self.ctx.structs) == 4 { self.emit("movd", 0, vec![Operand::Reg(Reg::RAX), Operand::Reg(xmm_reg(*x))]); }
                        else { self.emit("movq", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(xmm_reg(*x))]); }
                    }
                }
                ArgLoc64::Agg(pieces) => {
                    for (ci, (class, reg)) in pieces.iter().enumerate() {
                        match class {
                            RegClass::Int => self.emit("mov", 8, vec![self.home_off_op(av, (ci as i64) * 8), Operand::Reg(*reg)]),
                            RegClass::Float => self.emit("movsd", 0, vec![self.home_off_op(av, (ci as i64) * 8), Operand::Reg(*reg)]),
                        }
                    }
                }
                _ => {}
            }
        }
        // %al = number of vector regs used (harmless for non-variadic)
        self.load_imm(Reg::RAX, fp_next as i128, 4);
        let pre_sub = temp_alloc + pad;
        if pre_sub > 0 {
            self.emit("sub", pw, vec![Operand::Imm(pre_sub as i64), Operand::Reg(Reg::RSP)]);
        }
        if temp_hidden {
            self.emit("lea", 8, vec![mem_reg(Reg::RSP, pad as i64), Operand::Reg(Reg::RDI)]);
        }
        // push stack args in reverse, chunks descending within each arg
        for (ai, loc) in locs.iter().enumerate().rev() {
            let av = eff_args[ai];
            let slot = match loc {
                ArgLoc64::Stack(_) => {
                    let sz = decayed_size(&self.val_ty_of(av), self.ctx.model, self.ctx.structs);
                    if sz > 8 { align_up(sz, 8) } else { 8 }
                }
                ArgLoc64::AggStack(_, sz) => align_up(*sz, 8),
                _ => continue,
            };
            for (off, w) in chunks_of(slot, 8).into_iter().rev() {
                let _ = w;
                self.emit("push", 8, vec![self.home_off_op(av, off)]);
            }
        }
        // Nested-function static chain goes in %r10 (GCC x86-64 ABI),
        // loaded last so arg setup scratch use cannot clobber it.
        if let Some(cv) = chain {
            self.emit("mov", 8, vec![self.home_op(cv), Operand::Reg(Reg::R10)]);
        }
        self.emit_call_target(callee);
        if temp_hidden {
            // Stack args are still pushed below the temp buffer at this point.
            self.emit("lea", 8, vec![mem_reg(Reg::RSP, (pad + stack_bytes) as i64), Operand::Reg(Reg::RAX)]);
            self.copy_ptr_reg_to_home(Reg::RAX, dst, ret_sz);
            let cleanup = pre_sub + stack_bytes;
            if cleanup > 0 { self.emit("add", pw, vec![Operand::Imm(cleanup as i64), Operand::Reg(Reg::RSP)]); }
        } else {
            let cleanup = pre_sub + stack_bytes;
            if cleanup > 0 { self.emit("add", pw, vec![Operand::Imm(cleanup as i64), Operand::Reg(Reg::RSP)]); }
            if let Some(hv) = supplied_hidden {
                self.copy_ptr_to_home(hv, dst, ret_sz);
            } else if self.hidden_needed_call(rty) {
                // handled above (temp) - unreachable
            } else {
                self.store_return_regs(dst, rty);
            }
        }
    }

    /// Emit total+pad stack bytes for a dynamic-size call into RAX.
    /// items: (static_slot_bytes, Option<runtime_size_value>) per stack arg
    /// in forward (callee overflow) order.
    pub(super) fn emit_dyn_total(&mut self, items: &[(usize, Option<ValueId>)]) {
        self.emit("xor", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
        for (static_slot, sz) in items {
            match sz {
                Some(sv) => {
                    self.load_val(*sv, Reg::R11, 8);
                    self.emit("add", 8, vec![Operand::Imm(7), Operand::Reg(Reg::R11)]);
                    self.emit("and", 8, vec![Operand::Imm(-8), Operand::Reg(Reg::R11)]);
                    self.emit("add", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::RAX)]);
                }
                None => {
                    if *static_slot > 0 {
                        self.emit("add", 8, vec![Operand::Imm(*static_slot as i64), Operand::Reg(Reg::RAX)]);
                    }
                }
            }
        }
        // pad = (-total) & 15 ; rax += pad
        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RCX)]);
        self.emit("neg", 8, vec![Operand::Reg(Reg::RCX)]);
        self.emit("and", 8, vec![Operand::Imm(15), Operand::Reg(Reg::RCX)]);
        self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
    }

    /// Call path for arguments with runtime (VLA-derived) sizes: stack
    /// layout and copies are computed at runtime. Register args load after
    /// placement so the copy loops may clobber caller-saved registers.
    pub(super) fn gen_call_x64_dyn(&mut self, callee: ValueId, eff_args: &[ValueId], eff_sizes: &[Option<ValueId>], supplied_hidden: Option<ValueId>, temp_hidden: bool, dst: ValueId, rty: &Type, chain: Option<ValueId>) {
        let arg_tys: Vec<Type> = eff_args.iter().map(|v| self.val_ty_of(*v)).collect();
        let init_gp = if self.hidden_needed_call(rty) { 1 } else { 0 };
        let (mut locs, _gp_next, fp_next, _stack_bytes) = classify_args64(&arg_tys, self.ctx.target, self.ctx.structs, self.ctx.model, init_gp);
        for (i, s) in eff_sizes.iter().enumerate() {
            if s.is_some() {
                if i < locs.len() {
                    locs[i] = ArgLoc64::Stack(0);
                }
            }
        }
        let ret_sz = ty_size(rty, self.ctx.model, self.ctx.structs);
        // Stack items in forward order: (arg index, static slot, copy size static)
        let mut items: Vec<(usize, usize, usize)> = Vec::new();
        for (ai, loc) in locs.iter().enumerate() {
            match loc {
                ArgLoc64::Stack(_) => {
                    let aty = &arg_tys[ai];
                    let csz = decayed_size(aty, self.ctx.model, self.ctx.structs);
                    let slot = if eff_sizes[ai].is_some() { 0 } else { align_up(csz, 8).max(8) };
                    items.push((ai, slot, csz));
                }
                ArgLoc64::AggStack(_, sz) => {
                    items.push((ai, align_up(*sz, 8), *sz));
                }
                _ => {}
            }
        }
        let total_items: Vec<(usize, Option<ValueId>)> = items.iter().map(|(ai, slot, _)| (*slot, eff_sizes[*ai])).collect();
        // total+pad -> rax; sub rsp
        self.emit_dyn_total(&total_items);
        self.emit("sub", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RSP)]);
        // placement: r10 = cursor offset from rsp
        self.emit("xor", 8, vec![Operand::Reg(Reg::R10), Operand::Reg(Reg::R10)]);
        for (ai, slot, copy_static) in &items {
            let av = eff_args[*ai];
            // rdi = rsp + r10
            self.emit("mov", 8, vec![Operand::Reg(Reg::RSP), Operand::Reg(Reg::RDI)]);
            self.emit("add", 8, vec![Operand::Reg(Reg::R10), Operand::Reg(Reg::RDI)]);
            // rax = src addr: sized (dynamic) args carry a pointer to the
            // bytes; static args live in their home slot.
            match eff_sizes[*ai] {
                Some(_) => self.load_val(av, Reg::RAX, 8),
                None => self.emit("lea", 8, vec![self.home_op(av), Operand::Reg(Reg::RAX)]),
            }
            // r11 = copy size
            match eff_sizes[*ai] {
                Some(sv) => self.load_val(sv, Reg::R11, 8),
                None => {
                    self.load_imm(Reg::R11, *copy_static as i128, 8);
                }
            }
            let loop_lbl = self.new_label("dynmv");
            let done_lbl = self.new_label("dynmvend");
            self.items.push(AsmItem::Label(loop_lbl.clone()));
            self.emit("test", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::R11)]);
            self.jcc("jz", &done_lbl);
            self.emit("mov", 1, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RDX)]);
            self.emit("mov", 1, vec![Operand::Reg(Reg::RDX), mem_reg(Reg::RDI, 0)]);
            self.emit("inc", 8, vec![Operand::Reg(Reg::RAX)]);
            self.emit("inc", 8, vec![Operand::Reg(Reg::RDI)]);
            self.emit("dec", 8, vec![Operand::Reg(Reg::R11)]);
            self.jmp(&loop_lbl);
            self.items.push(AsmItem::Label(done_lbl));
            // r10 += slot (runtime or static)
            match eff_sizes[*ai] {
                Some(sv) => {
                    self.load_val(sv, Reg::R11, 8);
                    self.emit("add", 8, vec![Operand::Imm(7), Operand::Reg(Reg::R11)]);
                    self.emit("and", 8, vec![Operand::Imm(-8), Operand::Reg(Reg::R11)]);
                    self.emit("add", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::R10)]);
                }
                None => {
                    if *slot > 0 {
                        self.emit("add", 8, vec![Operand::Imm(*slot as i64), Operand::Reg(Reg::R10)]);
                    }
                }
            }
        }
        // register args
        if let Some(hv) = supplied_hidden {
            self.load_val(hv, Reg::RDI, 8);
        }
        for (ai, loc) in locs.iter().enumerate() {
            let av = eff_args[ai];
            let aty = &arg_tys[ai];
            match loc {
                ArgLoc64::Gp(g) => {
                    let w = opsize_ty(aty, self.ctx.model, self.ctx.structs);
                    self.load_val(av, GP64[*g], w);
                }
                ArgLoc64::Xmm(x) => {
                    if aty.is_vector {
                        self.emit("movups", 0, vec![self.home_op(av), Operand::Reg(xmm_reg(*x))]);
                    } else if is_float_scalar(aty) {
                        self.load_float_val(av, xmm_reg(*x));
                    } else {
                        self.load_val(av, Reg::RAX, opsize_ty(aty, self.ctx.model, self.ctx.structs));
                        if opsize_ty(aty, self.ctx.model, self.ctx.structs) == 4 { self.emit("movd", 0, vec![Operand::Reg(Reg::RAX), Operand::Reg(xmm_reg(*x))]); }
                        else { self.emit("movq", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(xmm_reg(*x))]); }
                    }
                }
                ArgLoc64::Agg(pieces) => {
                    for (ci, (class, reg)) in pieces.iter().enumerate() {
                        match class {
                            RegClass::Int => self.emit("mov", 8, vec![self.home_off_op(av, (ci as i64) * 8), Operand::Reg(*reg)]),
                            RegClass::Float => self.emit("movsd", 0, vec![self.home_off_op(av, (ci as i64) * 8), Operand::Reg(*reg)]),
                        }
                    }
                }
                _ => {}
            }
        }
        self.load_imm(Reg::RAX, fp_next as i128, 4);
        if temp_hidden {
            // temp buffer above stack args: rdi = rsp + (total+pad)
            self.emit_dyn_total(&total_items);
            self.emit("mov", 8, vec![Operand::Reg(Reg::RSP), Operand::Reg(Reg::RDI)]);
            self.emit("add", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RDI)]);
        }
        if let Some(cv) = chain {
            self.emit("mov", 8, vec![self.home_op(cv), Operand::Reg(Reg::R10)]);
        }
        self.emit_call_target(callee);
        if temp_hidden {
            self.emit_dyn_total(&total_items);
            self.emit("mov", 8, vec![Operand::Reg(Reg::RSP), Operand::Reg(Reg::RCX)]);
            self.emit("add", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RCX)]);
            self.copy_ptr_reg_to_home(Reg::RCX, dst, ret_sz);
        } else if let Some(hv) = supplied_hidden {
            self.copy_ptr_to_home(hv, dst, ret_sz);
        } else if !self.hidden_needed_call(rty) {
            self.store_return_regs(dst, rty);
        }
        self.emit_dyn_total(&total_items);
        self.emit("add", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RSP)]);
    }

    pub(super) fn hidden_needed_call(&self, rty: &Type) -> bool {
        return_needs_hidden(rty, self.ctx.target, self.ctx.structs, self.ctx.model)
    }

    pub(super) fn gen_call_i386(&mut self, callee: ValueId, eff_args: &[ValueId], supplied_hidden: Option<ValueId>, temp_hidden: bool, dst: ValueId, rty: &Type, proto: &Option<(Type, Vec<Type>, bool)>) {
        let arg_tys: Vec<Type> = eff_args.iter().map(|v| self.val_ty_of(*v)).collect();
        let variadic_call = proto.as_ref().map(|p| p.2).unwrap_or(false);
        let regparm = if self.ctx.opts.regparm > 0 && !variadic_call {
            (self.ctx.opts.regparm as usize).min(3)
        } else {
            0
        };
        let hidden_call = self.hidden_needed_call(rty);
        let hidden_uses_reg = hidden_call && regparm > 0;
        let gp_start = if hidden_uses_reg { 1 } else { 0 };
        let locs = classify_args_i386(&arg_tys, self.ctx.model, self.ctx.structs, regparm, gp_start);
        let mut used_regs: Vec<Reg> = Vec::new();
        if hidden_uses_reg {
            used_regs.push(Reg::RAX);
        }
        for loc in &locs {
            if let ArgLocI386::Regs { r1, r2 } = loc {
                if !used_regs.contains(r1) { used_regs.push(*r1); }
                if let Some(r2) = r2 {
                    if !used_regs.contains(r2) { used_regs.push(*r2); }
                }
            }
        }
        let is_direct = self.callee_const_name(callee).is_some() || self.callee_mem_symbol(callee).is_some();
        let mut indirect_reg: Option<Reg> = None;
        let mut save_rbx = false;
        if !is_direct {
            let mut pick: Option<Reg> = None;
            for r in [Reg::RAX, Reg::RCX, Reg::RDX] {
                if !used_regs.contains(&r) { pick = Some(r); break; }
            }
            if pick.is_none() {
                // All three argument registers are occupied: use RBX as the
                // indirect call target holding register (saved around the
                // complete call setup so it does not disturb stack arguments).
                save_rbx = true;
                pick = Some(Reg::RBX);
            }
            indirect_reg = pick;
        }
        let hidden_slot = if hidden_call && !hidden_uses_reg { 4usize } else { 0 };
        let stack_bytes: usize = hidden_slot
            + locs.iter().map(|l| match l { ArgLocI386::Stack { size } => *size, _ => 0 }).sum::<usize>();
        let saved_rbx_bytes = if save_rbx { 4 } else { 0 };
        let ret_sz = ty_size(rty, self.ctx.model, self.ctx.structs);
        let temp_alloc = if temp_hidden { align_up(ret_sz.max(1), 16) } else { 0 };
        let align = if self.is64 { 16 } else { self.ctx.opts.stack_boundary.max(4) };
        let rem = (stack_bytes + temp_alloc + saved_rbx_bytes) % align;
        let pad = ((align as i64 - 8 - rem as i64).rem_euclid(align as i64)) as usize;
        let pre_sub = temp_alloc + pad;
        if save_rbx {
            self.emit("push", 4, vec![Operand::Reg(Reg::RBX)]);
        }
        if pre_sub > 0 {
            self.emit("sub", 4, vec![Operand::Imm(pre_sub as i64), Operand::Reg(Reg::RSP)]);
        }
        if temp_hidden && (!hidden_uses_reg || hidden_call) {
            self.emit("lea", 4, vec![mem_reg(Reg::RSP, pad as i64), Operand::Reg(Reg::RAX)]);
        }
        for (ai, av) in eff_args.iter().enumerate().rev() {
            let slot = match &locs[ai] {
                ArgLocI386::Stack { size } => *size,
                ArgLocI386::Regs { .. } => continue,
            };
            for (off, _w) in chunks_of(slot, 4).into_iter().rev() {
                self.emit("push", 4, vec![self.home_off_op(*av, off)]);
            }
        }
        if hidden_call && !hidden_uses_reg {
            if temp_hidden {
                self.emit("push", 4, vec![Operand::Reg(Reg::RAX)]);
            } else if let Some(hv) = supplied_hidden {
                self.emit("push", 4, vec![self.home_op(hv)]);
            }
        }
        // Load register-classified arguments, then the hidden pointer in EAX
        // and the indirect call target (in a register not used by arguments).
        for (ai, av) in eff_args.iter().enumerate() {
            if let ArgLocI386::Regs { r1, r2 } = locs[ai] {
                if let Some(r2) = r2 {
                    self.load_val(*av, r1, 4);
                    self.emit("mov", 4, vec![self.home_off_op(*av, 4), Operand::Reg(r2)]);
                } else {
                    let w = opsize_ty(&arg_tys[ai], self.ctx.model, self.ctx.structs).min(4).max(1);
                    self.load_val(*av, r1, w);
                }
            }
        }
        if hidden_uses_reg {
            if temp_hidden {
                // Pointer to the temporary return buffer prepared above in RAX.
            } else if let Some(hv) = supplied_hidden {
                self.load_val(hv, Reg::RAX, 4);
            }
        }
        if !is_direct {
            if let Some(r) = indirect_reg {
                self.load_val(callee, r, 4);
                self.emit("call", 0, vec![Operand::Reg(r)]);
            }
        } else {
            self.emit_call_target(callee);
        }
        if temp_hidden {
            self.emit("lea", 4, vec![mem_reg(Reg::RSP, (pad + stack_bytes) as i64), Operand::Reg(Reg::RAX)]);
            self.copy_ptr_reg_to_home(Reg::RAX, dst, ret_sz);
            let cleanup = pre_sub + stack_bytes;
            if cleanup > 0 { self.emit("add", 4, vec![Operand::Imm(cleanup as i64), Operand::Reg(Reg::RSP)]); }
        } else {
            let cleanup = pre_sub + stack_bytes;
            if cleanup > 0 { self.emit("add", 4, vec![Operand::Imm(cleanup as i64), Operand::Reg(Reg::RSP)]); }
            if let Some(hv) = supplied_hidden {
                self.copy_ptr_to_home(hv, dst, ret_sz);
            } else if !hidden_call {
                self.store_return_regs(dst, rty);
            }
        }
        if save_rbx {
            self.emit("pop", 4, vec![Operand::Reg(Reg::RBX)]);
        }
    }

    pub(super) fn gen_builtin(&mut self, key: &str, ins: &Instr, args: &[ValueId]) -> Result<(), String> {
        let dst = ins.id;
        let rty = ins.ty.clone();
        let rw = opsize_ty(&rty, self.ctx.model, self.ctx.structs);
        let base = key.strip_suffix("ll").unwrap_or(key);
        let base = base.strip_suffix('l').unwrap_or(base);
        match base {
            "ctz" => {
                let aty = args.first().map(|v| self.val_ty_of(*v)).unwrap_or_else(|| Type::int(32, false));
                let aw = opsize_ty(&aty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                let bits = (aw as i64) * 8;
                let a0 = args[0];
                self.load_val(a0, Reg::RAX, aw);
                let l_bsf = self.new_label("bsf");
                let l_done = self.new_label("bsfdone");
                self.emit("test", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.jcc("jne", &l_bsf);
                self.load_imm(Reg::RAX, bits as i128, rw);
                self.jmp(&l_done);
                self.items.push(AsmItem::Label(l_bsf));
                self.emit("bsf", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.items.push(AsmItem::Label(l_done));
                self.store_val(dst, Reg::RAX, rw);
            }
            "clz" => {
                let aty = args.first().map(|v| self.val_ty_of(*v)).unwrap_or_else(|| Type::int(32, false));
                let aw = opsize_ty(&aty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                let bits = (aw as i64) * 8;
                self.load_val(args[0], Reg::RAX, aw);
                let l_bsr = self.new_label("bsr");
                let l_done = self.new_label("bsrdone");
                self.emit("test", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.jcc("jne", &l_bsr);
                self.load_imm(Reg::RAX, bits as i128, rw);
                self.jmp(&l_done);
                self.items.push(AsmItem::Label(l_bsr));
                self.emit("bsr", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.load_imm(Reg::RCX, (bits - 1) as i128, 4);
                self.emit("sub", 4, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RCX)]);
                self.mov_rr(Reg::RAX, Reg::RCX, rw);
                self.items.push(AsmItem::Label(l_done));
                self.store_val(dst, Reg::RAX, rw);
            }
            "ffs" => {
                let aty = args.first().map(|v| self.val_ty_of(*v)).unwrap_or_else(|| Type::int(32, true));
                let aw = opsize_ty(&aty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                self.load_val(args[0], Reg::RAX, aw);
                let l_bsf = self.new_label("ffs");
                let l_done = self.new_label("ffsdone");
                self.emit("test", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.jcc("jne", &l_bsf);
                self.emit("xor", 4, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.jmp(&l_done);
                self.items.push(AsmItem::Label(l_bsf));
                self.emit("bsf", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.emit("add", rw, vec![Operand::Imm(1), Operand::Reg(Reg::RAX)]);
                self.items.push(AsmItem::Label(l_done));
                self.store_val(dst, Reg::RAX, rw);
            }
            "popcount" => {
                let aty = args.first().map(|v| self.val_ty_of(*v)).unwrap_or_else(|| Type::int(32, false));
                let aw = opsize_ty(&aty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                self.load_val(args[0], Reg::RAX, aw);
                self.emit("popcnt", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.store_val(dst, Reg::RAX, rw);
            }
            "parity" => {
                let aty = args.first().map(|v| self.val_ty_of(*v)).unwrap_or_else(|| Type::int(32, false));
                let aw = opsize_ty(&aty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                self.load_val(args[0], Reg::RAX, aw);
                self.emit("popcnt", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.emit("and", 4, vec![Operand::Imm(1), Operand::Reg(Reg::RAX)]);
                self.store_val(dst, Reg::RAX, rw);
            }
            "bswap" => {
                let aty = args.first().map(|v| self.val_ty_of(*v)).unwrap_or_else(|| Type::int(32, false));
                let aw = opsize_ty(&aty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                self.load_val(args[0], Reg::RAX, aw);
                if aw >= 2 { self.emit("bswap", aw, vec![Operand::Reg(Reg::RAX)]); }
                self.store_val(dst, Reg::RAX, rw);
            }
            "expect" | "launder" => {
                if let Some(a0) = args.first() { self.copy_val(*a0, dst); }
            }
            "assume_aligned" => {
                if let Some(a0) = args.first() { self.copy_val(*a0, dst); }
            }
            "object_size" => {
                self.load_imm(Reg::RAX, -1, rw);
                self.store_val(dst, Reg::RAX, rw);
            }
            "trap" | "unreachable" => {
                self.emit("ud2", 0, vec![]);
            }
            "frame_address" => {
                let pw = self.ptr_sz as u8;
                self.load_val(args[0], Reg::RCX, pw);
                self.mov_rr(Reg::RAX, Reg::RBP, pw);
                let l_loop = self.new_label("frloop");
                let l_done = self.new_label("frdone");
                self.items.push(AsmItem::Label(l_loop.clone()));
                self.emit("test", pw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.jcc("je", &l_done);
                self.emit("mov", pw, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RAX)]);
                self.emit("dec", pw, vec![Operand::Reg(Reg::RCX)]);
                self.jmp(&l_loop);
                self.items.push(AsmItem::Label(l_done));
                self.store_val(dst, Reg::RAX, pw);
            }
            "return_address" => {
                let pw = self.ptr_sz as u8;
                self.load_val(args[0], Reg::RCX, pw);
                self.mov_rr(Reg::RAX, Reg::RBP, pw);
                let l_loop = self.new_label("retloop");
                let l_done = self.new_label("retdone");
                self.items.push(AsmItem::Label(l_loop.clone()));
                self.emit("test", pw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.jcc("je", &l_done);
                self.emit("mov", pw, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RAX)]);
                self.emit("dec", pw, vec![Operand::Reg(Reg::RCX)]);
                self.jmp(&l_loop);
                self.items.push(AsmItem::Label(l_done));
                self.emit("mov", pw, vec![mem_reg(Reg::RAX, self.ptr_sz as i64), Operand::Reg(Reg::RAX)]);
                self.store_val(dst, Reg::RAX, pw);
            }
            _ => return Err(format!("codegen: unsupported builtin '@builtin.{}'", key)),
        }
        Ok(())
    }

    // ---- inline asm ----
}

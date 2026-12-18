use super::*;
use super::regcache::alloca_elem_ty;

impl<'a> FnGen<'a> {
    /// Store a 10-byte x87 constant into a value's home slot and zero the
    /// rest of the slot (16 bytes on x86-64, 12 on i386).
    pub(super) fn store_x87_const(&mut self, id: ValueId, ty: &Type, bytes: [u8; 10]) {
        let mut off = 0usize;
        while off < 10 {
            let w = if off + 4 <= 10 { 4 } else { 2 };
            let mut v: u32 = 0;
            for i in 0..w { v |= (bytes[off + i] as u32) << (8 * i); }
            self.emit("mov", w as u8, vec![Operand::Imm(v as i32 as i64), self.home_off_op(id, off as i64)]);
            off += w;
        }
        self.emit("xor", self.ptr_sz as u8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
        let sz = ty_size(ty, self.ctx.model, self.ctx.structs);
        let mut off = 10usize;
        while off < sz {
            let w = if sz - off >= self.ptr_sz { self.ptr_sz } else { sz - off };
            self.emit("mov", w as u8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, off as i64)]);
            off += w;
        }
    }

    pub(super) fn gen_instr(&mut self, ins: &Instr) -> Result<(), String> {
        let id = ins.id;
        if self.fold_ptr_ids.contains(&id.0) {
            return Ok(());
        }
        match &ins.kind {
            InstrKind::ConstInt(v) => {
                if !self.is64 && ty_size(&ins.ty, self.ctx.model, self.ctx.structs) == 8 {
                    self.emit("mov", 4, vec![Operand::Imm(trunc_imm(*v, 4)), self.home_off_op(id, 0)]);
                    self.emit("mov", 4, vec![Operand::Imm(trunc_imm(*v >> 32, 4)), self.home_off_op(id, 4)]);
                } else if self.is64 && ty_size(&ins.ty, self.ctx.model, self.ctx.structs) == 16 && ins.ty.is_integer() {
                    // __int128 constants: materialize both qwords.
                    self.load_imm(Reg::RAX, *v, 8);
                    self.store_val(id, Reg::RAX, 8);
                    self.load_imm(Reg::RAX, *v >> 64, 8);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 8)]);
                } else {
                    let w = opsize_ty(&ins.ty, self.ctx.model, self.ctx.structs);
                    if w <= 4 {
                        if w == 4 && *v == 0 {
                            self.emit("xor", 4, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                            self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_op(id)]);
                        } else {
                            self.emit("mov", w, vec![Operand::Imm(trunc_imm(*v, w)), self.home_op(id)]);
                        }
                    } else {
                        self.load_imm(Reg::RAX, *v, w);
                        self.store_val(id, Reg::RAX, w);
                    }
                }
            }
            InstrKind::ConstFloat(f) => {
                match float_bits(&ins.ty) {
                    Some(32) => {
                        let bits = (*f as f32).to_bits();
                        self.emit("mov", 4, vec![Operand::Imm(bits as i32 as i64), Operand::Reg(Reg::RAX)]);
                        self.emit("movd", 0, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM0)]);
                        self.store_float_val(id, Reg::XMM0);
                    }
                    Some(80) => {
                        // Store the 10-byte x87 encoding (same bytes
                        // emit_const uses for static initializers), then
                        // zero-fill the rest of the home slot.
                        let bytes = f64_to_x80(*f);
                        self.store_x87_const(id, &ins.ty, bytes);
                    }
                    _ => {
                        let bits = f.to_bits();
                        if self.is64 {
                            self.load_imm(Reg::RAX, bits as u64 as i128, 8);
                            self.emit("movq", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM0)]);
                            self.store_float_val(id, Reg::XMM0);
                        } else {
                            self.emit("mov", 4, vec![Operand::Imm(bits as u32 as i32 as i64), self.home_op(id)]);
                            self.emit("mov", 4, vec![Operand::Imm((bits >> 32) as u32 as i32 as i64), self.home_off_op(id, 4)]);
                        }
                    }
                }
            }
            InstrKind::ConstLongDouble(text) => {
                // Long double literals are rounded from their exact source
                // text, not from an f64 approximation.
                if float_bits(&ins.ty) == Some(80) {
                    let bytes = crate::fpconst::x87_bytes(text)
                        .unwrap_or_else(|| f64_to_x80(text.parse::<f64>().unwrap_or(f64::NAN)));
                    self.store_x87_const(id, &ins.ty, bytes);
                } else {
                    let f: f64 = text.parse().unwrap_or(f64::NAN);
                    let bits = f.to_bits();
                    if self.is64 {
                        self.load_imm(Reg::RAX, bits as u64 as i128, 8);
                        self.emit("movq", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM0)]);
                        self.store_float_val(id, Reg::XMM0);
                    } else {
                        self.emit("mov", 4, vec![Operand::Imm(bits as u32 as i32 as i64), self.home_op(id)]);
                        self.emit("mov", 4, vec![Operand::Imm((bits >> 32) as u32 as i32 as i64), self.home_off_op(id, 4)]);
                    }
                }
            }
            InstrKind::ConstGlobal(name, add) => {
                // @builtin.* pseudo-callees are intercepted in gen_call and
                // never materialized; emitting the lea would create an
                // undefined-reference reloc to a nonexistent symbol.
                if name.starts_with("@builtin.") { return Ok(()); }
                self.load_global_addr(name, *add, Reg::RAX);
                self.store_val(id, Reg::RAX, self.ptr_sz as u8);
            }
            InstrKind::ConstReg(name) => {
                let r = Reg::from_name(name).unwrap_or(Reg::RAX);
                let w = opsize_ty(&ins.ty, self.ctx.model, self.ctx.structs);
                self.emit("mov", w, vec![Operand::Reg(r), Operand::Reg(Reg::RAX)]);
                self.store_val(id, Reg::RAX, w);
            }
            InstrKind::ConstBlockAddr(fname, label) => {
                let lbl = resolve_block_addr(self.ctx.funcs, fname, label);
                if self.is64 {
                    self.emit("lea", 8, vec![mem_sym(Some(Reg::RIP), &lbl, 0, RelocHint::PcRel), Operand::Reg(Reg::RAX)]);
                } else {
                    self.emit("mov", 4, vec![Operand::ImmSym(lbl, 0, RelocHint::None), Operand::Reg(Reg::RAX)]);
                }
                self.store_val(id, Reg::RAX, self.ptr_sz as u8);
            }
            InstrKind::Undef => self.zero_val(id),
            InstrKind::BinOp(op, a, b) => self.gen_binop(*op, *a, *b, id, &ins.ty.clone()),
            InstrKind::UnOp(op, a) => self.gen_unop(*op, *a, id, &ins.ty.clone()),
            InstrKind::Cast(kind, a) => self.gen_cast(*kind, *a, id, &ins.ty.clone()),
            InstrKind::Load { ptr } => self.load_from_ptr_val(*ptr, id),
            InstrKind::Store { ptr, val } => self.store_to_ptr_val(*ptr, *val),
            InstrKind::PtrAdd(a, b) => {
                let pw = self.ptr_sz as u8;
                if let Some(imm) = self.const_imm(*b, pw).filter(|v| self.imm_fits(*v, pw)) {
                    self.load_val(*a, Reg::RAX, pw);
                    self.emit("add", pw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
                } else if let Some(mem_b) = self.mem_operand_for_binop(*b, pw) {
                    self.load_val(*a, Reg::RAX, pw);
                    self.emit("add", pw, vec![mem_b, Operand::Reg(Reg::RAX)]);
                } else if let Some(mem_a) = self.mem_operand_for_binop(*a, pw) {
                    self.load_val(*b, Reg::RAX, pw);
                    self.emit("add", pw, vec![mem_a, Operand::Reg(Reg::RAX)]);
                } else {
                    self.load_val(*a, Reg::RAX, pw);
                    self.load_val(*b, Reg::RCX, pw);
                    self.emit("add", pw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                }
                self.store_val(id, Reg::RAX, pw);
            }
            InstrKind::Call { callee, args, sizes, tail: _, chain } => self.gen_call(ins, *callee, args, sizes, *chain)?,
            InstrKind::Phi { .. } => {}
            InstrKind::Alloca { count } => self.gen_alloca(id, &ins.ty.clone(), *count),
            InstrKind::Select { cond, a, b } => {
                let else_lbl = self.new_label("sel");
                let end_lbl = self.new_label("selend");
                self.test_val_flags(*cond);
                self.jcc("je", &else_lbl);
                self.copy_val(*a, id);
                self.jmp(&end_lbl);
                self.items.push(AsmItem::Label(else_lbl));
                self.copy_val(*b, id);
                self.items.push(AsmItem::Label(end_lbl));
            }
            InstrKind::VaStart { ap, last_param } => self.gen_vastart(*ap, *last_param),
            InstrKind::VaCopy { dst, src } => {
                self.load_val(*src, Reg::RAX, self.ptr_sz as u8);
                self.load_val(*dst, Reg::RCX, self.ptr_sz as u8);
                let total = if self.is64 { 24 } else { 4 };
                for (off, w) in chunks_of(total, self.ptr_sz) {
                    self.emit("mov", w, vec![mem_reg(Reg::RAX, off), Operand::Reg(Reg::RDX)]);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RDX), mem_reg(Reg::RCX, off)]);
                }
            }
            InstrKind::VaEnd { .. } => {}
            InstrKind::VaArg { ap, size } => self.gen_vaarg(*ap, id, &ins.ty.clone(), *size),
            InstrKind::SaveRsp { slot } => {
                let pw = self.ptr_sz as u8;
                self.load_val(*slot, Reg::RAX, pw);
                self.emit("mov", pw, vec![Operand::Reg(Reg::RSP), mem_reg(Reg::RAX, 0)]);
            }
            InstrKind::RestoreRsp { slot } => {
                let pw = self.ptr_sz as u8;
                self.load_val(*slot, Reg::RAX, pw);
                self.emit("mov", pw, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RCX)]);
                if self.is64 {
                    self.emit("test", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                } else {
                    self.emit("test", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                }
                let done = self.new_label("rspok");
                self.jcc("jz", &done);
                self.emit("mov", pw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RSP)]);
                self.items.push(AsmItem::Label(done));
            }
            InstrKind::AggCopyFromValue { dst, src, size } => {
                // dst: pointer value; src: aggregate value (home holds bytes)
                self.load_val(*dst, Reg::RDI, self.ptr_sz as u8);
                self.emit("lea", 8, vec![self.home_op(*src), Operand::Reg(Reg::RAX)]);
                match size {
                    Some(sv) => self.load_val(*sv, Reg::R11, 8),
                    None => {
                        let sz = ty_size(&ins.ty, self.ctx.model, self.ctx.structs);
                        self.load_imm(Reg::R11, sz as i128, 8);
                    }
                }
                let loop_lbl = self.new_label("aggcpy");
                let done_lbl = self.new_label("aggcpyend");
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
            }
            InstrKind::AtomicLoad { ptr, order } => {
                let w = opsize_ty(&ins.ty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                self.load_val(*ptr, Reg::RAX, self.ptr_sz as u8);
                self.emit("mov", w, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RCX)]);
                self.store_val(id, Reg::RCX, w);
                if *order == AtomicOrder::SeqCst { self.emit("mfence", 0, vec![]); }
            }
            InstrKind::AtomicStore { ptr, val, order } => {
                let w = opsize_ty(&self.val_ty_of(*val), self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                if *order == AtomicOrder::SeqCst {
                    self.load_val(*val, Reg::RAX, w);
                    self.load_val(*ptr, Reg::RCX, self.ptr_sz as u8);
                    self.emitp("xchg", vec!["lock".to_string()], w, vec![Operand::Reg(Reg::RAX), mem_reg(Reg::RCX, 0)]);
                } else {
                    self.load_val(*val, Reg::RCX, w);
                    self.load_val(*ptr, Reg::RAX, self.ptr_sz as u8);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, 0)]);
                }
            }
            InstrKind::AtomicRmw { op, ptr, val, order: _ } => self.gen_atomic_rmw(*op, *ptr, *val, id, &ins.ty.clone()),
            InstrKind::AtomicCmpXchg { ptr, expected_ptr, new_val, order: _ } => self.gen_atomic_cmpxchg(*ptr, *expected_ptr, *new_val, id, &ins.ty.clone()),
            InstrKind::Fence { order } => {
                match order {
                    AtomicOrder::SeqCst | AtomicOrder::AcqRel => self.emit("mfence", 0, vec![]),
                    AtomicOrder::Acquire => self.emit("lfence", 0, vec![]),
                    AtomicOrder::Release => self.emit("sfence", 0, vec![]),
                    AtomicOrder::Relaxed => {}
                }
            }
            InstrKind::InlineAsm { template, outputs, inputs, clobbers, volatile_: _, targets } => {
                self.gen_inline_asm(template, outputs, inputs, clobbers, targets);
            }
        }
        Ok(())
    }

    pub(super) fn gen_alloca(&mut self, id: ValueId, rty: &Type, count: Option<ValueId>) {
        let pw = self.ptr_sz as u8;
        match count {
            None => {
                // Static allocas in non-entry blocks were already materialized
                // by the prologue (required for declarations skipped by
                // goto/switch). Entry-block allocas emit their address here.
                let in_entry = self.instr_pos.get(&id.0).map(|&(bi, _)| bi == 0).unwrap_or(true);
                if let Some(&(disp, al)) = self.over_aligned.get(&id.0) {
                    if !in_entry {
                        return;
                    }
                    self.emit("lea", pw, vec![mem_rbp(disp + al as i64 - 1), Operand::Reg(Reg::RAX)]);
                    self.emit("and", pw, vec![Operand::Imm(-(al as i64)), Operand::Reg(Reg::RAX)]);
                    self.store_val(id, Reg::RAX, pw);
                    return;
                }
                if self.alloca_storage.contains_key(&id.0) && !in_entry {
                    return;
                }
                if let Some(disp) = self.alloca_storage.get(&id.0).copied() {
                    self.emit("lea", pw, vec![mem_rbp(disp), Operand::Reg(Reg::RAX)]);
                } else {
                    self.emit("lea", pw, vec![self.home_op(id), Operand::Reg(Reg::RAX)]);
                }
                self.store_val(id, Reg::RAX, pw);
            }
            Some(cnt) => {
                let elem = alloca_elem_ty(rty);
                let esz = ty_size(&elem, self.ctx.model, self.ctx.structs).max(1);
                // Honor the element's alignment (over-aligned VLAs included).
                let al = align_of(&elem, self.ctx.model, self.ctx.structs).max(16) as i64;
                self.load_val(cnt, Reg::RAX, pw);
                self.load_imm(Reg::RCX, esz as i128, pw);
                self.emit("imul", pw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                self.emit("add", pw, vec![Operand::Imm(al - 1), Operand::Reg(Reg::RAX)]);
                self.emit("and", pw, vec![Operand::Imm(-al), Operand::Reg(Reg::RAX)]);
                self.emit("sub", pw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RSP)]);
                self.mov_rr(Reg::RAX, Reg::RSP, pw);
                self.store_val(id, Reg::RAX, pw);
            }
        }
    }

    pub(super) fn gen_binop(&mut self, op: BinOp, a: ValueId, b: ValueId, id: ValueId, rty: &Type) {
        let aty = self.val_ty_of(a);
        let bty = self.val_ty_of(b);
        // 80-bit long double is not covered by is_float_scalar (32/64 only)
        // and must not fall into integer paths keyed on 16-byte size.
        if float_bits(rty) == Some(80) || float_bits(&aty) == Some(80) || float_bits(&bty) == Some(80) {
            self.gen_ld_binop(op, a, b, id, rty);
            return;
        }
        if is_float_scalar(rty) || is_float_scalar(&aty) {
            self.gen_float_binop(op, a, b, id, rty, &aty);
            return;
        }
        let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs);
        let rsize = ty_size(rty, self.ctx.model, self.ctx.structs);
        let a_signed = signed_of(&aty, self.ctx.structs);
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                if rsize == 16 && (op == BinOp::Add || op == BinOp::Sub) {
                    // __int128 low/high qword pair
                    let mop = if op == BinOp::Add { "add" } else { "sub" };
                    self.emit("mov", 8, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![self.home_op(b), Operand::Reg(Reg::RCX)]);
                    self.emit(mop, 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    self.store_val(id, Reg::RAX, 8);
                    self.emit("mov", 8, vec![self.home_off_op(a, 8), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![self.home_off_op(b, 8), Operand::Reg(Reg::RCX)]);
                    let carry = if op == BinOp::Add { "adc" } else { "sbb" };
                    self.emit(carry, 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 8)]);
                    return;
                }
                if rsize == 16 && op == BinOp::Mul && self.is64 {
                    // Full low-128 product via 64-bit limbs:
                    // rdx:rax = a_lo*b_lo; rdx += a_lo*b_hi + a_hi*b_lo (low halves).
                    self.emit("mov", 8, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![self.home_op(b), Operand::Reg(Reg::RCX)]);
                    self.emit("mul", 8, vec![Operand::Reg(Reg::RCX)]);
                    self.store_val(id, Reg::RAX, 8);
                    // rdx += a_lo * b_hi
                    self.emit("mov", 8, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![self.home_off_op(b, 8), Operand::Reg(Reg::RCX)]);
                    self.emit("imul", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    self.emit("add", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RDX)]);
                    // rdx += a_hi * b_lo
                    self.emit("mov", 8, vec![self.home_off_op(a, 8), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![self.home_op(b), Operand::Reg(Reg::RCX)]);
                    self.emit("imul", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    self.emit("add", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RDX)]);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RDX), self.home_off_op(id, 8)]);
                    return;
                }
                if rsize == 16 && matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor) && self.is64 {
                    let mop = match op { BinOp::BitAnd => "and", BinOp::BitOr => "or", _ => "xor" };
                    for chunk in [0i64, 8] {
                        self.emit("mov", 8, vec![self.home_off_op(a, chunk), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 8, vec![self.home_off_op(b, chunk), Operand::Reg(Reg::RCX)]);
                        self.emit(mop, 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, chunk)]);
                    }
                    return;
                }
                if !self.is64 && rsize == 8 {
                    if op == BinOp::Mul {
                        // Full 64-bit product from 32-bit limbs:
                        // edx:eax = a_lo*b_lo; edx += a_lo*b_hi + a_hi*b_lo.
                        self.load_val(a, Reg::RAX, 4);
                        self.load_val(b, Reg::RCX, 4);
                        self.emit("mul", 4, vec![Operand::Reg(Reg::RCX)]);
                        self.store_val(id, Reg::RAX, 4);
                        self.emit("mov", 4, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![self.home_off_op(b, 4), Operand::Reg(Reg::RCX)]);
                        self.emit("imul", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit("add", 4, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RDX)]);
                        self.emit("mov", 4, vec![self.home_off_op(a, 4), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![self.home_op(b), Operand::Reg(Reg::RCX)]);
                        self.emit("imul", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit("add", 4, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RDX)]);
                        self.emit("mov", 4, vec![Operand::Reg(Reg::RDX), self.home_off_op(id, 4)]);
                        return;
                    }
                    let mop0 = match op { BinOp::Add => "add", BinOp::Sub => "sub", BinOp::BitAnd => "and", BinOp::BitOr => "or", _ => "xor" };
                    for chunk in [0i64, 4] {
                        self.emit("mov", 4, vec![self.home_off_op(a, chunk), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![self.home_off_op(b, chunk), Operand::Reg(Reg::RCX)]);
                        let mop = if chunk == 4 && op == BinOp::Add { "adc" } else if chunk == 4 && op == BinOp::Sub { "sbb" } else { mop0 };
                        self.emit(mop, 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, chunk)]);
                    }
                    return;
                }
                let mop = match op { BinOp::Add => "add", BinOp::Sub => "sub", BinOp::Mul => "imul", BinOp::BitAnd => "and", BinOp::BitOr => "or", _ => "xor" };
                let cb = self.const_imm(b, rw).filter(|v| self.imm_fits(*v, rw));
                let ca = if op != BinOp::Sub {
                    self.const_imm(a, rw).filter(|v| self.imm_fits(*v, rw))
                } else {
                    None
                };
                if let Some(imm) = cb {
                    self.load_val(a, Reg::RAX, rw);
                    self.emit(mop, rw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
                } else if let Some(imm) = ca {
                    self.load_val(b, Reg::RAX, rw);
                    self.emit(mop, rw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
                } else if let Some(mem_b) = self.mem_operand_for_binop(b, rw) {
                    self.load_val(a, Reg::RAX, rw);
                    self.emit(mop, rw, vec![mem_b, Operand::Reg(Reg::RAX)]);
                } else if op != BinOp::Sub {
                    if let Some(mem_a) = self.mem_operand_for_binop(a, rw) {
                        self.load_val(b, Reg::RAX, rw);
                        self.emit(mop, rw, vec![mem_a, Operand::Reg(Reg::RAX)]);
                    } else {
                        self.load_val(a, Reg::RAX, rw);
                        self.load_val(b, Reg::RCX, rw);
                        self.emit(mop, rw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    }
                } else {
                    self.load_val(a, Reg::RAX, rw);
                    self.load_val(b, Reg::RCX, rw);
                    self.emit(mop, rw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                }
                self.store_val(id, Reg::RAX, rw);
            }
            BinOp::Shl | BinOp::Shr => {
                if rsize == 16 && self.is64 {
                    // Full 128-bit shift: rax=a_lo, rsi=a_hi, rcx=count.
                    self.emit("mov", 8, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![self.home_off_op(a, 8), Operand::Reg(Reg::RSI)]);
                    self.load_val(b, Reg::RCX, opsize_ty(&bty, self.ctx.model, self.ctx.structs));
                    let big = self.new_label("sh128big");
                    let end = self.new_label("sh128end");
                    self.emit("cmp", 8, vec![Operand::Imm(64), Operand::Reg(Reg::RCX)]);
                    self.jcc("jae", &big);
                    if op == BinOp::Shl {
                        let done = self.new_label("sh128done");
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::R10)]);
                        self.emit("shl", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.store_val(id, Reg::RAX, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RSI), Operand::Reg(Reg::RDX)]);
                        self.emit("shl", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RDX)]);
                        self.emit("test", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                        self.jcc("je", &done);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::R11)]);
                        self.emit("mov", 4, vec![Operand::Imm(64), Operand::Reg(Reg::RCX)]);
                        self.emit("sub", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::RCX)]);
                        self.emit("shr", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::R10)]);
                        self.emit("or", 8, vec![Operand::Reg(Reg::R10), Operand::Reg(Reg::RDX)]);
                        self.items.push(AsmItem::Label(done));
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RDX), self.home_off_op(id, 8)]);
                    } else {
                        let done = self.new_label("sh128done");
                        let mop = if a_signed { "sar" } else { "shr" };
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RDX)]);
                        self.emit("shr", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RDX)]);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RSI), Operand::Reg(Reg::R10)]);
                        self.emit(mop, 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::R10)]);
                        self.emit("test", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                        self.jcc("je", &done);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::R11)]);
                        self.emit("mov", 4, vec![Operand::Imm(64), Operand::Reg(Reg::RCX)]);
                        self.emit("sub", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::RCX)]);
                        self.emit("shl", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RSI)]);
                        self.emit("or", 8, vec![Operand::Reg(Reg::RSI), Operand::Reg(Reg::RDX)]);
                        self.items.push(AsmItem::Label(done));
                        self.store_val(id, Reg::RDX, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::R10), self.home_off_op(id, 8)]);
                    }
                    self.jmp(&end);
                    self.items.push(AsmItem::Label(big));
                    let zero = self.new_label("sh128zero");
                    self.emit("cmp", 8, vec![Operand::Imm(128), Operand::Reg(Reg::RCX)]);
                    self.jcc("jae", &zero);
                    self.emit("sub", 8, vec![Operand::Imm(64), Operand::Reg(Reg::RCX)]);
                    if op == BinOp::Shl {
                        self.emit("shl", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RDX)]);
                        self.emit("xor", 4, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                        self.store_val(id, Reg::RAX, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RDX), self.home_off_op(id, 8)]);
                    } else if a_signed {
                        self.emit("sar", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RSI)]);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RSI), Operand::Reg(Reg::RAX)]);
                        self.store_val(id, Reg::RAX, 8);
                        self.emit("sar", 8, vec![Operand::Imm(63), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 8)]);
                    } else {
                        self.emit("shr", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RSI)]);
                        self.store_val(id, Reg::RSI, 8);
                        self.emit("xor", 4, vec![Operand::Reg(Reg::RSI), Operand::Reg(Reg::RSI)]);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RSI), self.home_off_op(id, 8)]);
                    }
                    self.jmp(&end);
                    self.items.push(AsmItem::Label(zero));
                    if op == BinOp::Shr && a_signed {
                        // all bits = sign of a_hi
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RSI), Operand::Reg(Reg::RAX)]);
                        self.emit("sar", 8, vec![Operand::Imm(63), Operand::Reg(Reg::RAX)]);
                        self.store_val(id, Reg::RAX, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 8)]);
                    } else {
                        self.emit("xor", 4, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                        self.store_val(id, Reg::RAX, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 8)]);
                    }
                    self.items.push(AsmItem::Label(end));
                    return;
                }
                if !self.is64 && rsize == 8 {
                    self.load_val(a, Reg::RAX, 4);
                    self.load_val(b, Reg::RCX, 4);
                    let mop = if op == BinOp::Shl { "shl" } else if a_signed { "sar" } else { "shr" };
                    // shift amount is in %cl; truncate to low 32 bits (64-bit i386 shifts approximate)
                    self.emit(mop, 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    self.store_val(id, Reg::RAX, 4);
                    return;
                }
                let bsz = opsize_ty(&bty, self.ctx.model, self.ctx.structs);
                let mop = if op == BinOp::Shl { "shl" } else if a_signed { "sar" } else { "shr" };
                if let Some(imm) = self.const_imm(b, bsz.min(rw)) {
                    self.load_val(a, Reg::RAX, rw);
                    self.emit(mop, rw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
                } else {
                    self.load_val(a, Reg::RAX, rw);
                    self.load_val(b, Reg::RCX, bsz);
                    self.emit(mop, rw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                }
                self.store_val(id, Reg::RAX, rw);
            }
            BinOp::Div | BinOp::Mod => {
                self.gen_divmod(op, a, b, id, rty, a_signed);
            }
            BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne => {
                // Wide compares (i686 long long, x86-64 __int128): compare the
                // high chunk first, then the low chunk if they tie. Keyed on
                // OPERAND size: the result type here is int, so rsize (result
                // size) would never select the wide path.
                let asize = ty_size(&aty, self.ctx.model, self.ctx.structs);
                let bsize = ty_size(&bty, self.ctx.model, self.ctx.structs);
                let wide = (self.is64 && asize == 16 && bsize == 16) || (!self.is64 && asize == 8 && bsize == 8);
                if wide {
                    let chunkw = self.ptr_sz as u8;
                    let hi_off = self.ptr_sz as i64;
                    let cc = match (op, a_signed) {
                        (BinOp::Lt, true) => "setl", (BinOp::Lt, false) => "setb",
                        (BinOp::Gt, true) => "setg", (BinOp::Gt, false) => "seta",
                        (BinOp::Le, true) => "setle", (BinOp::Le, false) => "setbe",
                        (BinOp::Ge, true) => "setge", (BinOp::Ge, false) => "setae",
                        (BinOp::Eq, _) => "sete", _ => "setne",
                    };
                    let done = self.new_label("cmpdone");
                    self.emit("xor", 4, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::RDX)]);
                    self.emit("mov", chunkw, vec![self.home_off_op(a, hi_off), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", chunkw, vec![self.home_off_op(b, hi_off), Operand::Reg(Reg::RCX)]);
                    self.emit("cmp", chunkw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    if matches!(op, BinOp::Eq | BinOp::Ne) {
                        let noteq = self.new_label("cmpnoteq");
                        // hi differs -> result is (op == Ne)
                        self.jcc("jne", &noteq);
                        self.emit("mov", chunkw, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", chunkw, vec![self.home_op(b), Operand::Reg(Reg::RCX)]);
                        self.emit("cmp", chunkw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit(cc, 1, vec![Operand::Reg(Reg::RDX)]);
                        self.jmp(&done);
                        self.items.push(AsmItem::Label(noteq));
                        if op == BinOp::Ne {
                            self.emit("mov", 4, vec![Operand::Imm(1), Operand::Reg(Reg::RDX)]);
                        }
                        self.items.push(AsmItem::Label(done));
                    } else {
                        // High chunks tie: the low chunk decides the order as
                        // an UNSIGNED quantity for both signed and unsigned
                        // comparisons (signed setcc on the low dword is wrong
                        // when its sign bit differs).
                        let cc_lo = match op {
                            BinOp::Lt => "setb", BinOp::Gt => "seta",
                            BinOp::Le => "setbe", BinOp::Ge => "setae",
                            _ => cc,
                        };
                        let sethi = self.new_label("cmpsethi");
                        self.jcc("jne", &sethi);
                        self.emit("mov", chunkw, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", chunkw, vec![self.home_op(b), Operand::Reg(Reg::RCX)]);
                        self.emit("cmp", chunkw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit(cc_lo, 1, vec![Operand::Reg(Reg::RDX)]);
                        self.jmp(&done);
                        self.items.push(AsmItem::Label(sethi));
                        self.emit(cc, 1, vec![Operand::Reg(Reg::RDX)]);
                        self.items.push(AsmItem::Label(done));
                    }
                    self.store_val(id, Reg::RDX, rw);
                    return;
                }
                let cw: u8 = opsize_ty(&aty, self.ctx.model, self.ctx.structs).max(opsize_ty(&bty, self.ctx.model, self.ctx.structs)).max(4).min(self.ptr_sz as u8);
                self.emit("xor", 4, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::RDX)]);
                let cb = self.const_imm(b, cw).filter(|v| self.imm_fits(*v, cw));
                let ca = if matches!(op, BinOp::Eq | BinOp::Ne) {
                    self.const_imm(a, cw).filter(|v| self.imm_fits(*v, cw))
                } else {
                    None
                };
                if let Some(imm) = cb {
                    self.load_val(a, Reg::RAX, cw);
                    self.emit("cmp", cw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
                } else if let Some(imm) = ca {
                    self.load_val(b, Reg::RAX, cw);
                    self.emit("cmp", cw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
                } else if let Some(mem_b) = self.mem_operand_for_binop(b, cw) {
                    self.load_val(a, Reg::RAX, cw);
                    self.emit("cmp", cw, vec![mem_b, Operand::Reg(Reg::RAX)]);
                } else if matches!(op, BinOp::Eq | BinOp::Ne) {
                    if let Some(mem_a) = self.mem_operand_for_binop(a, cw) {
                        self.load_val(b, Reg::RAX, cw);
                        self.emit("cmp", cw, vec![mem_a, Operand::Reg(Reg::RAX)]);
                    } else {
                        self.load_val(a, Reg::RAX, cw);
                        self.load_val(b, Reg::RCX, cw);
                        self.emit("cmp", cw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    }
                } else {
                    self.load_val(a, Reg::RAX, cw);
                    self.load_val(b, Reg::RCX, cw);
                    self.emit("cmp", cw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                }
                let cc = match (op, a_signed) {
                    (BinOp::Lt, true) => "setl", (BinOp::Lt, false) => "setb",
                    (BinOp::Gt, true) => "setg", (BinOp::Gt, false) => "seta",
                    (BinOp::Le, true) => "setle", (BinOp::Le, false) => "setbe",
                    (BinOp::Ge, true) => "setge", (BinOp::Ge, false) => "setae",
                    (BinOp::Eq, _) => "sete", _ => "setne",
                };
                self.emit(cc, 1, vec![Operand::Reg(Reg::RDX)]);
                self.store_val(id, Reg::RDX, rw);
            }
            BinOp::LogAnd | BinOp::LogOr => {
                self.emit("xor", 4, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::RDX)]);
                self.test_val_flags(a);
                self.emit("setne", 1, vec![Operand::Reg(Reg::RDX)]);
                self.emit("xor", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.test_val_flags(b);
                self.emit("setne", 1, vec![Operand::Reg(Reg::RCX)]);
                let mop = if op == BinOp::LogAnd { "and" } else { "or" };
                self.emit(mop, 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RDX)]);
                self.store_val(id, Reg::RDX, rw);
            }
        }
    }

    pub(super) fn gen_divmod(&mut self, op: BinOp, a: ValueId, b: ValueId, id: ValueId, rty: &Type, signed: bool) {
        let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs);
        let is_mod = op == BinOp::Mod;
        let rsize = ty_size(rty, self.ctx.model, self.ctx.structs);
        if self.is64 && rsize == 16 {
            self.gen_divmod_128(a, b, id, is_mod, signed);
            return;
        }
        if !self.is64 && rsize == 8 {
            // i386 64-bit division via libgcc helpers
            let helper = match (is_mod, signed) { (false, true) => "__divdi3", (false, false) => "__udivdi3", (true, true) => "__moddi3", _ => "__umoddi3" };
            // push divisor h/l then dividend h/l (last push = first arg low)
            self.emit("push", 4, vec![self.home_off_op(b, 4)]);
            self.emit("push", 4, vec![self.home_off_op(b, 0)]);
            self.emit("push", 4, vec![self.home_off_op(a, 4)]);
            self.emit("push", 4, vec![self.home_off_op(a, 0)]);
            self.emit("call", 0, vec![Operand::Sym(helper.to_string(), 0, RelocHint::PcRel)]);
            self.emit("add", 4, vec![Operand::Imm(16), Operand::Reg(Reg::RSP)]);
            self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_op(id)]);
            self.emit("mov", 4, vec![Operand::Reg(Reg::RDX), self.home_off_op(id, 4)]);
            return;
        }
        if self.is64 && rw == 8 {
            self.load_val(a, Reg::RAX, 8);
            self.load_val(b, Reg::RSI, 8);
            if signed {
                self.emit("cqo", 0, vec![]);
                self.emit("idiv", 8, vec![Operand::Reg(Reg::RSI)]);
            } else {
                self.emit("xor", 8, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::RDX)]);
                self.emit("div", 8, vec![Operand::Reg(Reg::RSI)]);
            }
            let src = if is_mod { Reg::RDX } else { Reg::RAX };
            self.store_val(id, src, 8);
            return;
        }
        // 32-bit (promoted) division
        self.load_val(a, Reg::RAX, 4);
        self.load_val(b, Reg::RCX, 4);
        if signed {
            self.emit("cltd", 0, vec![]);
            self.emit("idiv", 4, vec![Operand::Reg(Reg::RCX)]);
        } else {
            self.emit("xor", 4, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::RDX)]);
            self.emit("div", 4, vec![Operand::Reg(Reg::RCX)]);
        }
        let src = if is_mod { Reg::RDX } else { Reg::RAX };
        self.store_val(id, src, rw);
    }

    /// 128-bit division/modulo on x86-64. The divisor's high half is usually
    /// zero (e.g. numeric.c divides int128 by NBASE), so that case uses the
    /// hardware divider; otherwise a shift-subtract loop runs.
    fn gen_divmod_128(&mut self, a: ValueId, b: ValueId, id: ValueId, is_mod: bool, signed: bool) {
        // dividend: RAX(lo):RDX(hi), divisor: R10(lo):R11(hi),
        // quotient: RSI(lo):RDI(hi), remainder: R8(lo):R9(hi).
        self.emit("mov", 8, vec![self.home_off_op(a, 0), Operand::Reg(Reg::RAX)]);
        self.emit("mov", 8, vec![self.home_off_op(a, 8), Operand::Reg(Reg::RDX)]);
        self.emit("mov", 8, vec![self.home_off_op(b, 0), Operand::Reg(Reg::R10)]);
        self.emit("mov", 8, vec![self.home_off_op(b, 8), Operand::Reg(Reg::R11)]);
        if signed {
            let skip_a = self.new_label("divti_pa");
            let skip_b = self.new_label("divti_pb");
            self.emit("test", 8, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::RDX)]);
            self.jcc("jns", &skip_a);
            self.emit("not", 8, vec![Operand::Reg(Reg::RAX)]);
            self.emit("not", 8, vec![Operand::Reg(Reg::RDX)]);
            self.emit("add", 8, vec![Operand::Imm(1), Operand::Reg(Reg::RAX)]);
            self.emit("adc", 8, vec![Operand::Imm(0), Operand::Reg(Reg::RDX)]);
            self.items.push(AsmItem::Label(skip_a));
            self.emit("test", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::R11)]);
            self.jcc("jns", &skip_b);
            self.emit("not", 8, vec![Operand::Reg(Reg::R10)]);
            self.emit("not", 8, vec![Operand::Reg(Reg::R11)]);
            self.emit("add", 8, vec![Operand::Imm(1), Operand::Reg(Reg::R10)]);
            self.emit("adc", 8, vec![Operand::Imm(0), Operand::Reg(Reg::R11)]);
            self.items.push(AsmItem::Label(skip_b));
        }
        let slow = self.new_label("divti_slow");
        let done = self.new_label("divti_done");
        self.emit("test", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::R11)]);
        self.jcc("jne", &slow);
        // Fast path: divisor fits in 64 bits: two hardware divisions.
        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RSI)]);
        self.emit("mov", 8, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::RAX)]);
        self.emit("xor", 8, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::RDX)]);
        self.emit("div", 8, vec![Operand::Reg(Reg::R10)]);
        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RDI)]);
        self.emit("mov", 8, vec![Operand::Reg(Reg::RSI), Operand::Reg(Reg::RAX)]);
        self.emit("div", 8, vec![Operand::Reg(Reg::R10)]);
        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RSI)]);
        self.emit("mov", 8, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::R8)]);
        self.emit("xor", 8, vec![Operand::Reg(Reg::R9), Operand::Reg(Reg::R9)]);
        self.jmp(&done);
        // Slow path: 128 shift-subtract steps.
        self.items.push(AsmItem::Label(slow));
        self.emit("xor", 8, vec![Operand::Reg(Reg::RSI), Operand::Reg(Reg::RSI)]);
        self.emit("xor", 8, vec![Operand::Reg(Reg::RDI), Operand::Reg(Reg::RDI)]);
        self.emit("xor", 8, vec![Operand::Reg(Reg::R8), Operand::Reg(Reg::R8)]);
        self.emit("xor", 8, vec![Operand::Reg(Reg::R9), Operand::Reg(Reg::R9)]);
        self.load_imm(Reg::RCX, 128, 8);
        let top = self.new_label("divti_loop");
        let nosub = self.new_label("divti_nosub");
        let dosub = self.new_label("divti_sub");
        self.items.push(AsmItem::Label(top.clone()));
        self.emit("shl", 8, vec![Operand::Imm(1), Operand::Reg(Reg::RSI)]);
        self.emit("rcl", 8, vec![Operand::Imm(1), Operand::Reg(Reg::RDI)]);
        self.emit("shl", 8, vec![Operand::Imm(1), Operand::Reg(Reg::RAX)]);
        self.emit("rcl", 8, vec![Operand::Imm(1), Operand::Reg(Reg::RDX)]);
        self.emit("rcl", 8, vec![Operand::Imm(1), Operand::Reg(Reg::R8)]);
        self.emit("rcl", 8, vec![Operand::Imm(1), Operand::Reg(Reg::R9)]);
        self.emit("cmp", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::R9)]);
        self.jcc("jb", &nosub);
        self.jcc("ja", &dosub);
        self.emit("cmp", 8, vec![Operand::Reg(Reg::R10), Operand::Reg(Reg::R8)]);
        self.jcc("jb", &nosub);
        self.items.push(AsmItem::Label(dosub));
        self.emit("sub", 8, vec![Operand::Reg(Reg::R10), Operand::Reg(Reg::R8)]);
        self.emit("sbb", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::R9)]);
        self.emit("or", 8, vec![Operand::Imm(1), Operand::Reg(Reg::RSI)]);
        self.items.push(AsmItem::Label(nosub));
        self.emit("dec", 8, vec![Operand::Reg(Reg::RCX)]);
        self.jcc("jnz", &top);
        self.items.push(AsmItem::Label(done));
        if signed {
            // Quotient is negative when the operand signs differ, remainder
            // follows the dividend.
            let skip_q = self.new_label("divti_sq");
            let skip_r = self.new_label("divti_sr");
            self.emit("mov", 8, vec![self.home_off_op(a, 8), Operand::Reg(Reg::RAX)]);
            self.emit("mov", 8, vec![self.home_off_op(b, 8), Operand::Reg(Reg::RCX)]);
            self.emit("xor", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
            self.emit("test", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
            self.jcc("jns", &skip_q);
            self.emit("not", 8, vec![Operand::Reg(Reg::RSI)]);
            self.emit("not", 8, vec![Operand::Reg(Reg::RDI)]);
            self.emit("add", 8, vec![Operand::Imm(1), Operand::Reg(Reg::RSI)]);
            self.emit("adc", 8, vec![Operand::Imm(0), Operand::Reg(Reg::RDI)]);
            self.items.push(AsmItem::Label(skip_q));
            self.emit("mov", 8, vec![self.home_off_op(a, 8), Operand::Reg(Reg::RAX)]);
            self.emit("test", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
            self.jcc("jns", &skip_r);
            self.emit("not", 8, vec![Operand::Reg(Reg::R8)]);
            self.emit("not", 8, vec![Operand::Reg(Reg::R9)]);
            self.emit("add", 8, vec![Operand::Imm(1), Operand::Reg(Reg::R8)]);
            self.emit("adc", 8, vec![Operand::Imm(0), Operand::Reg(Reg::R9)]);
            self.items.push(AsmItem::Label(skip_r));
        }
        if is_mod {
            self.emit("mov", 8, vec![Operand::Reg(Reg::R8), self.home_off_op(id, 0)]);
            self.emit("mov", 8, vec![Operand::Reg(Reg::R9), self.home_off_op(id, 8)]);
        } else {
            self.emit("mov", 8, vec![Operand::Reg(Reg::RSI), self.home_off_op(id, 0)]);
            self.emit("mov", 8, vec![Operand::Reg(Reg::RDI), self.home_off_op(id, 8)]);
        }
    }

    pub(super) fn gen_ld_binop(&mut self, op: BinOp, a: ValueId, b: ValueId, id: ValueId, rty: &Type) {
        // 80-bit x87 path: values live as 10-byte x87 in the 16-byte homes.
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                // No m80real arithmetic opcodes exist: load b then a and use
                // the register pop forms (st(1) op= st(1) OP st(0), pop).
                self.emit("fldt", 0, vec![self.home_op(b)]);
                self.emit("fldt", 0, vec![self.home_op(a)]);
                let mop = match op { BinOp::Add => "faddp", BinOp::Sub => "fsubp", BinOp::Mul => "fmulp", _ => "fdivp" };
                self.emit(mop, 0, vec![Operand::Reg(Reg::ST1)]);
                self.emit("fstpt", 0, vec![self.home_op(id)]);
            }
            BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne => {
                // Load b first so st(0)=a, st(1)=b; FUCOMIP then sets flags
                // for a vs b exactly like UCOMISD would.
                self.emit("xor", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.emit("fldt", 0, vec![self.home_op(b)]);
                self.emit("fldt", 0, vec![self.home_op(a)]);
                self.emit("fucomip", 0, vec![Operand::Reg(Reg::ST1)]);
                let unord = self.new_label("ldfunord");
                let done = self.new_label("ldfdone");
                self.jcc("jp", &unord);
                let cc = match op { BinOp::Lt => "setb", BinOp::Gt => "seta", BinOp::Le => "setbe", BinOp::Ge => "setae", BinOp::Eq => "sete", _ => "setne" };
                self.emit(cc, 1, vec![Operand::Reg(Reg::RCX)]);
                let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs);
                self.store_val(id, Reg::RCX, rw);
                self.emit("fstp", 0, vec![Operand::Reg(Reg::ST0)]);
                self.emit("fstp", 0, vec![Operand::Reg(Reg::ST0)]);
                self.jmp(&done);
                self.items.push(AsmItem::Label(unord));
                let v: i64 = if op == BinOp::Ne { 1 } else { 0 };
                self.emit("mov", 4, vec![Operand::Imm(v), Operand::Reg(Reg::RCX)]);
                self.store_val(id, Reg::RCX, rw);
                self.emit("fstp", 0, vec![Operand::Reg(Reg::ST0)]);
                self.emit("fstp", 0, vec![Operand::Reg(Reg::ST0)]);
                self.items.push(AsmItem::Label(done));
            }
            _ => self.copy_val(a, id),
        }
    }

    pub(super) fn gen_float_binop(&mut self, op: BinOp, a: ValueId, b: ValueId, id: ValueId, rty: &Type, aty: &Type) {
        if float_bits(rty) == Some(80) || float_bits(aty) == Some(80) {
            self.gen_ld_binop(op, a, b, id, rty);
            return;
        }
        let is32 = float_bits(rty) == Some(32) || float_bits(aty) == Some(32);
        let (addop, subop) = if is32 { ("addss", "subss") } else { ("addsd", "subsd") };
        let (mulop, divop) = if is32 { ("mulss", "mulss") } else { ("mulsd", "divsd") };
        let _ = divop;
        let mulop2 = if is32 { "mulss" } else { "mulsd" };
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                self.load_float_val(a, Reg::XMM0);
                self.load_float_val(b, Reg::XMM1);
                let mop = match op { BinOp::Add => addop, BinOp::Sub => subop, BinOp::Mul => mulop2, _ => if is32 { "divss" } else { "divsd" } };
                let _ = mulop;
                self.emit(mop, 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM0)]);
                self.store_float_val(id, Reg::XMM0);
            }
            BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne => {
                self.load_float_val(a, Reg::XMM0);
                self.load_float_val(b, Reg::XMM1);
                let uop = if is32 { "ucomiss" } else { "ucomisd" };
                self.emit("xor", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.emit(uop, 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM0)]);
                let unord = self.new_label("funord");
                let done = self.new_label("fdone");
                self.jcc("jp", &unord);
                let cc = match op { BinOp::Lt => "setb", BinOp::Gt => "seta", BinOp::Le => "setbe", BinOp::Ge => "setae", BinOp::Eq => "sete", _ => "setne" };
                self.emit(cc, 1, vec![Operand::Reg(Reg::RCX)]);
                let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs);
                self.store_val(id, Reg::RCX, rw);
                self.jmp(&done);
                self.items.push(AsmItem::Label(unord));
                let v: i64 = if op == BinOp::Ne { 1 } else { 0 };
                self.emit("mov", 4, vec![Operand::Imm(v), Operand::Reg(Reg::RCX)]);
                self.store_val(id, Reg::RCX, rw);
                self.items.push(AsmItem::Label(done));
            }
            _ => {
                self.load_float_val(a, Reg::XMM0);
                self.store_float_val(id, Reg::XMM0);
            }
        }
    }

    pub(super) fn gen_unop(&mut self, op: UnOp, a: ValueId, id: ValueId, rty: &Type) {
        let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs);
        match op {
            UnOp::Neg => {
                if float_bits(rty) == Some(80) {
                    self.emit("fldt", 0, vec![self.home_op(a)]);
                    self.emit("fchs", 0, vec![]);
                    self.emit("fstpt", 0, vec![self.home_op(id)]);
                } else if is_float_scalar(rty) {
                    self.load_float_val(a, Reg::XMM0);
                    let bits: i128 = if float_bits(rty) == Some(32) { 0x8000_0000u64 as i128 } else { (0x8000_0000_0000_0000u64) as i128 };
                    self.load_imm(Reg::RAX, bits, 8);
                    if float_bits(rty) == Some(32) {
                        self.emit("movd", 0, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM1)]);
                        self.emit("xorps", 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM0)]);
                    } else {
                        self.emit("movq", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM1)]);
                        self.emit("xorpd", 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM0)]);
                    }
                    self.store_float_val(id, Reg::XMM0);
                } else if rty.is_integer() && ty_size(rty, self.ctx.model, self.ctx.structs) > self.ptr_sz {
                    // Wide negate: -(hi:lo) = (~hi:~lo) + 1. Negate the low
                    // chunk first (its borrow becomes the carry-in), then
                    // propagate through the higher chunks with not + adc.
                    let pw = self.ptr_sz as u8;
                    let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
                    let chunks = chunks_of(sz, self.ptr_sz);
                    self.emit("mov", pw, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.emit("neg", pw, vec![Operand::Reg(Reg::RAX)]);
                    self.emit("mov", pw, vec![Operand::Reg(Reg::RAX), self.home_op(id)]);
                    for (off, w) in chunks.iter().skip(1) {
                        self.emit("mov", *w, vec![self.home_off_op(a, *off), Operand::Reg(Reg::RAX)]);
                        self.emit("not", *w, vec![Operand::Reg(Reg::RAX)]);
                        // CF is set when the low chunk was zero: the high
                        // chunks need ~hi + (lo == 0), i.e. hi + 1 - CF.
                        self.emit("sbb", *w, vec![Operand::Imm(-1), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", *w, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, *off)]);
                    }
                } else if !self.is64 && ty_size(rty, self.ctx.model, self.ctx.structs) == 8 {
                    self.emit("mov", 4, vec![self.home_off_op(a, 4), Operand::Reg(Reg::RCX)]);
                    self.emit("neg", 4, vec![Operand::Reg(Reg::RCX)]);
                    self.emit("mov", 4, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.emit("neg", 4, vec![Operand::Reg(Reg::RAX)]);
                    self.emit("sbb", 4, vec![Operand::Imm(0), Operand::Reg(Reg::RCX)]);
                    self.store_val(id, Reg::RAX, 4);
                    self.emit("mov", 4, vec![Operand::Reg(Reg::RCX), self.home_off_op(id, 4)]);
                } else {
                    self.load_val(a, Reg::RAX, rw);
                    self.emit("neg", rw, vec![Operand::Reg(Reg::RAX)]);
                    self.store_val(id, Reg::RAX, rw);
                }
            }
            UnOp::Pos => self.copy_val(a, id),
            UnOp::Not => {
                self.emit("xor", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.test_val_flags(a);
                self.emit("sete", 1, vec![Operand::Reg(Reg::RCX)]);
                self.store_val(id, Reg::RCX, rw);
            }
            UnOp::BitNot => {
                if rty.is_integer() && ty_size(rty, self.ctx.model, self.ctx.structs) > self.ptr_sz {
                    let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
                    for (off, w) in chunks_of(sz, self.ptr_sz) {
                        self.emit("mov", w, vec![self.home_off_op(a, off), Operand::Reg(Reg::RAX)]);
                        self.emit("not", w, vec![Operand::Reg(Reg::RAX)]);
                        self.emit("mov", w, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, off)]);
                    }
                } else if !self.is64 && ty_size(rty, self.ctx.model, self.ctx.structs) == 8 {
                    for off in [0i64, 4] {
                        self.emit("mov", 4, vec![self.home_off_op(a, off), Operand::Reg(Reg::RAX)]);
                        self.emit("not", 4, vec![Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, off)]);
                    }
                } else {
                    self.load_val(a, Reg::RAX, rw);
                    self.emit("not", rw, vec![Operand::Reg(Reg::RAX)]);
                    self.store_val(id, Reg::RAX, rw);
                }
            }
            UnOp::Deref => self.load_from_ptr_val(a, id),
            UnOp::Addr => self.copy_val(a, id),
            UnOp::PreInc | UnOp::PreDec | UnOp::PostInc | UnOp::PostDec => {
                let inc = matches!(op, UnOp::PreInc | UnOp::PostInc);
                let post = matches!(op, UnOp::PostInc | UnOp::PostDec);
                let amount: i128 = if rty.is_pointer() {
                    match &rty.kind { TypeKind::Pointer(p) => ty_size(p, self.ctx.model, self.ctx.structs) as i128, _ => 1 }
                } else { 1 };
                let signed_amt = if inc { amount } else { -amount };
                if is_float_scalar(rty) {
                    self.copy_val(a, id);
                    return;
                }
                self.load_val(a, Reg::RAX, self.ptr_sz as u8);
                self.emit("mov", rw, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RCX)]);
                if post { self.mov_rr(Reg::RDX, Reg::RCX, rw); }
                let mop = if inc { "add" } else { "sub" };
                self.emit(mop, rw, vec![Operand::Imm(signed_amt as i64), Operand::Reg(Reg::RCX)]);
                self.emit("mov", rw, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, 0)]);
                let src = if post { Reg::RDX } else { Reg::RCX };
                self.store_val(id, src, rw);
            }
        }
    }

    pub(super) fn gen_cast(&mut self, kind: CastKind, a: ValueId, id: ValueId, rty: &Type) {
        let sty = self.val_ty_of(a);
        let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs);
        if !self.is64 && ty_size(rty, self.ctx.model, self.ctx.structs) == 8 && matches!(kind, CastKind::Trunc | CastKind::ExtS | CastKind::ExtU) {
            match kind {
                CastKind::Trunc => {
                    self.emit("mov", 4, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.store_val(id, Reg::RAX, 4);
                    self.emit("mov", 4, vec![self.home_off_op(a, 4), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 4)]);
                }
                CastKind::ExtS => {
                    self.load_val_internal(a, Reg::RAX, 4, Some(true));
                    self.store_val(id, Reg::RAX, 4);
                    self.mov_rr(Reg::RCX, Reg::RAX, 4);
                    self.emit("sar", 4, vec![Operand::Imm(31), Operand::Reg(Reg::RCX)]);
                    self.emit("mov", 4, vec![Operand::Reg(Reg::RCX), self.home_off_op(id, 4)]);
                }
                _ => {
                    self.load_val_internal(a, Reg::RAX, 4, Some(false));
                    self.store_val(id, Reg::RAX, 4);
                    self.emit("xor", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                    self.emit("mov", 4, vec![Operand::Reg(Reg::RCX), self.home_off_op(id, 4)]);
                }
            }
            return;
        }
        if self.is64 && ty_size(rty, self.ctx.model, self.ctx.structs) == 16 && matches!(kind, CastKind::Trunc | CastKind::ExtS | CastKind::ExtU) {
            match kind {
                CastKind::Trunc => {
                    self.emit("mov", 8, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.store_val(id, Reg::RAX, 8);
                    self.emit("mov", 8, vec![self.home_off_op(a, 8), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 8)]);
                }
                CastKind::ExtS => {
                    self.load_val_internal(a, Reg::RAX, 8, Some(true));
                    self.store_val(id, Reg::RAX, 8);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RCX)]);
                    self.emit("sar", 8, vec![Operand::Imm(63), Operand::Reg(Reg::RCX)]);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RCX), self.home_off_op(id, 8)]);
                }
                _ => {
                    self.load_val_internal(a, Reg::RAX, 8, Some(false));
                    self.store_val(id, Reg::RAX, 8);
                    self.emit("xor", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RCX), self.home_off_op(id, 8)]);
                }
            }
            return;
        }
        match kind {
            CastKind::Trunc => {
                self.load_val_trunc(a, Reg::RAX, rw);
                self.store_val(id, Reg::RAX, rw);
            }
            CastKind::ExtS => {
                self.load_val_internal(a, Reg::RAX, rw, Some(true));
                self.store_val(id, Reg::RAX, rw);
            }
            CastKind::ExtU => {
                self.load_val_internal(a, Reg::RAX, rw, Some(false));
                self.store_val(id, Reg::RAX, rw);
            }
            CastKind::FPToInt => {
                let unsigned_tgt = self.is64 && !signed_of(&rty, self.ctx.structs) && rty.is_integer();
                if float_bits(&sty) == Some(80) {
                    // x87: FISTPQ uses the current rounding mode (nearest by
                    // default) but C casts truncate: save CW, set round-to-
                    // zero (bits 10-11 = 11), convert into a stack scratch
                    // (never directly into the result home, whose slot may
                    // be narrower than 8 bytes), restore CW, copy out.
                    let pw = self.ptr_sz as u8;
                    self.emit("sub", pw, vec![Operand::Imm(40), Operand::Reg(Reg::RSP)]);
                    self.emit("fnstcw", 0, vec![mem_reg(Reg::RSP, 16)]);
                    self.emit("mov", 2, vec![mem_reg(Reg::RSP, 16), Operand::Reg(Reg::RAX)]);
                    self.emit("or", 2, vec![Operand::Imm(0x0C00), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 2, vec![Operand::Reg(Reg::RAX), mem_reg(Reg::RSP, 8)]);
                    self.emit("fldcw", 0, vec![mem_reg(Reg::RSP, 8)]);
                    self.emit("fldt", 0, vec![self.home_op(a)]);
                    self.emit("fistp", 8, vec![mem_reg(Reg::RSP, 0)]);
                    if unsigned_tgt {
                        // Values >= 2^63 fistp to INT64_MIN; redo via
                        // (src - 2^63) fistp then set the top bit.
                        // Materialize 2^63L at [rsp+24] (mantissa 0x80.., exp 0x403E).
                        self.load_imm(Reg::RAX, 0x8000_0000_0000_0000u64 as i128, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), mem_reg(Reg::RSP, 24)]);
                        self.load_imm(Reg::RAX, 0x403E, 4);
                        self.emit("mov", 2, vec![Operand::Reg(Reg::RAX), mem_reg(Reg::RSP, 32)]);
                        self.emit("fldt", 0, vec![mem_reg(Reg::RSP, 24)]);
                        self.emit("fldt", 0, vec![self.home_op(a)]);
                        self.emit("fucomi", 0, vec![Operand::Reg(Reg::ST1)]);
                        let l_cleanup = self.new_label("ld2uclean");
                        let l_end = self.new_label("ld2uend");
                        self.jcc("jb", &l_cleanup);
                        self.emit("fsubp", 0, vec![Operand::Reg(Reg::ST1)]);
                        self.emit("fistp", 8, vec![mem_reg(Reg::RSP, 0)]);
                        self.emit("mov", 8, vec![mem_reg(Reg::RSP, 0), Operand::Reg(Reg::RAX)]);
                        self.load_imm(Reg::RCX, 0x8000_0000_0000_0000u64 as i128, 8);
                        self.emit("xor", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), mem_reg(Reg::RSP, 0)]);
                        self.jmp(&l_end);
                        self.items.push(AsmItem::Label(l_cleanup));
                        self.emit("fstp", 0, vec![Operand::Reg(Reg::ST0)]);
                        self.emit("fstp", 0, vec![Operand::Reg(Reg::ST0)]);
                        self.items.push(AsmItem::Label(l_end));
                    }
                    self.emit("fldcw", 0, vec![mem_reg(Reg::RSP, 16)]);
                    if self.is64 {
                        self.emit("mov", 8, vec![mem_reg(Reg::RSP, 0), Operand::Reg(Reg::RAX)]);
                        self.store_val(id, Reg::RAX, rw);
                    } else {
                        self.emit("mov", 4, vec![mem_reg(Reg::RSP, 0), Operand::Reg(Reg::RAX)]);
                        self.store_val(id, Reg::RAX, rw.min(4));
                        if rw > 4 {
                            self.emit("mov", 4, vec![mem_reg(Reg::RSP, 4), Operand::Reg(Reg::RAX)]);
                            self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 4)]);
                        }
                    }
                    self.emit("add", pw, vec![Operand::Imm(40), Operand::Reg(Reg::RSP)]);
                } else {
                    self.load_float_val(a, Reg::XMM0);
                    let dw: u8 = if rw >= 8 && self.is64 { 8 } else { 4 };
                    let mop = if float_bits(&sty) == Some(32) { "cvttss2si" } else { "cvttsd2si" };
                    if unsigned_tgt {
                        // Convert via signed 64, then fix values >= 2^63 by
                        // biasing: (x - 2^63) cvtt, set top bit. Truncation
                        // to narrower unsigned targets happens at store.
                        self.emit(mop, 8, vec![Operand::Reg(Reg::XMM0), Operand::Reg(Reg::RAX)]);
                        self.load_imm(Reg::RCX, 0x43e0_0000_0000_0000u64 as i128, 8);
                        self.emit("movq", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::XMM1)]);
                        let is32f = float_bits(&sty) == Some(32);
                        if is32f {
                            self.emit("cvtsd2ss", 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM1)]);
                        }
                        let ucmp = if is32f { "ucomiss" } else { "ucomisd" };
                        let sop = if is32f { "subss" } else { "subsd" };
                        self.emit(ucmp, 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM0)]);
                        let done = self.new_label("f2u");
                        self.jcc("jb", &done);
                        self.emit(sop, 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM0)]);
                        self.emit(mop, 8, vec![Operand::Reg(Reg::XMM0), Operand::Reg(Reg::RAX)]);
                        self.load_imm(Reg::RCX, 0x8000_0000_0000_0000u64 as i128, 8);
                        self.emit("xor", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.items.push(AsmItem::Label(done));
                    } else {
                        self.emit(mop, dw, vec![Operand::Reg(Reg::XMM0), Operand::Reg(Reg::RAX)]);
                    }
                    self.store_val(id, Reg::RAX, rw);
                }
            }
            CastKind::IntToFP => {
                if float_bits(rty) == Some(80) {
                    // x87: extend source to 64 bits in RAX, spill into the
                    // result home as scratch, FILDQ then FSTPT back over it.
                    // Unsigned 64-bit sources >= 2^63: FILDQ reads them as
                    // negative; add 2^64 (materialized constant) to fix up.
                    let src_sz80 = opsize_ty(&sty, self.ctx.model, self.ctx.structs);
                    if self.is64 && !signed_of(&sty, self.ctx.structs) && src_sz80 == 8 {
                        self.load_val_trunc(a, Reg::RAX, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_op(id)]);
                        self.emit("fild", 8, vec![self.home_op(id)]);
                        let done = self.new_label("u64ld");
                        self.emit("test", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                        self.jcc("jns", &done);
                        let pw = self.ptr_sz as u8;
                        self.emit("sub", pw, vec![Operand::Imm(16), Operand::Reg(Reg::RSP)]);
                        self.load_imm(Reg::RAX, 0x8000_0000_0000_0000u64 as i128, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), mem_reg(Reg::RSP, 0)]);
                        self.load_imm(Reg::RAX, 0x403F, 4);
                        self.emit("mov", 2, vec![Operand::Reg(Reg::RAX), mem_reg(Reg::RSP, 8)]);
                        self.emit("fldt", 0, vec![mem_reg(Reg::RSP, 0)]);
                        self.emit("add", pw, vec![Operand::Imm(16), Operand::Reg(Reg::RSP)]);
                        self.emit("faddp", 0, vec![Operand::Reg(Reg::ST1)]);
                        self.items.push(AsmItem::Label(done));
                        self.emit("fstpt", 0, vec![self.home_op(id)]);
                        return;
                    }
                    if self.is64 {
                        self.load_val_internal(a, Reg::RAX, 8, Some(signed_of(&sty, self.ctx.structs)));
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_op(id)]);
                    } else {
                        self.load_val_internal(a, Reg::RAX, 4, Some(signed_of(&sty, self.ctx.structs)));
                        self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_op(id)]);
                        self.emit("sar", 4, vec![Operand::Imm(31), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 4)]);
                    }
                    self.emit("fild", 8, vec![self.home_op(id)]);
                    self.emit("fstpt", 0, vec![self.home_op(id)]);
                    return;
                }
                let is32 = float_bits(rty) == Some(32);
                let mop = if is32 { "cvtsi2ss" } else { "cvtsi2sd" };
                let src_sz = opsize_ty(&sty, self.ctx.model, self.ctx.structs);
                let unsigned64 = self.is64 && !signed_of(&sty, self.ctx.structs) && src_sz == 8;
                let unsigned32 = self.is64 && !signed_of(&sty, self.ctx.structs) && src_sz == 4;
                if unsigned32 {
                    // Zero-extend to 64 bits, then signed-convert (exact for
                    // all u32 values); a 32-bit signed cvtsi2ss would negate
                    // values >= 2^31 (floatunsisf-1.c).
                    self.load_val_trunc(a, Reg::RAX, 4);
                    self.emit(mop, 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM0)]);
                } else if unsigned64 {
                    self.load_val_trunc(a, Reg::RAX, 8);
                    self.emit(mop, 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM0)]);
                    let done = self.new_label("u64fp");
                    self.emit("test", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                    self.jcc("jns", &done);
                    self.load_imm(Reg::RAX, 0x43f0_0000_0000_0000u64 as i128, 8);
                    self.emit("movq", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM1)]);
                    let aop = if is32 { "addss" } else { "addsd" };
                    // convert the 2^64 constant in xmm1 to float32 if needed via cvtsd2ss when is32
                    if is32 {
                        self.emit("cvtsd2ss", 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM1)]);
                    }
                    self.emit(aop, 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM0)]);
                    self.items.push(AsmItem::Label(done));
                } else {
                    let dw: u8 = if src_sz < 4 { 4 } else { src_sz.min(self.ptr_sz as u8) };
                    self.load_val_internal(a, Reg::RAX, dw, None);
                    self.emit(mop, dw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM0)]);
                }
                self.store_float_val(id, Reg::XMM0);
            }
            CastKind::FPToFP => {
                let sb = float_bits(&sty).unwrap_or(64);
                let db = float_bits(rty).unwrap_or(64);
                if sb == 80 && db == 80 {
                    self.copy_val(a, id);
                } else if sb == 80 {
                    self.emit("fldt", 0, vec![self.home_op(a)]);
                    self.emit("fstp", if db == 32 { 4 } else { 8 }, vec![self.home_op(id)]);
                } else if db == 80 {
                    self.emit("fld", if sb == 32 { 4 } else { 8 }, vec![self.home_op(a)]);
                    self.emit("fstpt", 0, vec![self.home_op(id)]);
                } else if sb == db {
                    self.load_float_val(a, Reg::XMM0);
                    self.store_float_val(id, Reg::XMM0);
                } else if db == 64 {
                    self.load_float_val(a, Reg::XMM0);
                    self.emit("cvtss2sd", 0, vec![Operand::Reg(Reg::XMM0), Operand::Reg(Reg::XMM1)]);
                    self.emit("movsd", 0, vec![Operand::Reg(Reg::XMM1), self.home_op(id)]);
                } else {
                    self.load_float_val(a, Reg::XMM0);
                    self.emit("cvtsd2ss", 0, vec![Operand::Reg(Reg::XMM0), Operand::Reg(Reg::XMM1)]);
                    self.emit("movss", 0, vec![Operand::Reg(Reg::XMM1), self.home_op(id)]);
                }
            }
            CastKind::BitCast => {
                if is_float_scalar(rty) && is_float_scalar(&sty) {
                    self.copy_val(a, id);
                } else if is_float_scalar(rty) {
                    let w = opsize_ty(&sty, self.ctx.model, self.ctx.structs);
                    self.load_val_trunc(a, Reg::RAX, w);
                    if w == 4 || !self.is64 { self.emit("movd", 0, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM0)]); }
                    else { self.emit("movq", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM0)]); }
                    self.store_float_val(id, Reg::XMM0);
                } else if is_float_scalar(&sty) {
                    self.load_float_val(a, Reg::XMM0);
                    if rw == 4 || !self.is64 { self.emit("movd", 0, vec![Operand::Reg(Reg::XMM0), Operand::Reg(Reg::RAX)]); }
                    else { self.emit("movq", 8, vec![Operand::Reg(Reg::XMM0), Operand::Reg(Reg::RAX)]); }
                    self.store_val(id, Reg::RAX, rw);
                } else {
                    self.copy_val(a, id);
                }
            }
            CastKind::PtrToInt => {
                if rw <= self.ptr_sz as u8 {
                    self.load_val_trunc(a, Reg::RAX, rw);
                } else {
                    self.load_val_internal(a, Reg::RAX, rw, Some(false));
                }
                self.store_val(id, Reg::RAX, rw);
            }
            CastKind::IntToPtr => {
                self.load_val_internal(a, Reg::RAX, self.ptr_sz as u8, None);
                self.store_val(id, Reg::RAX, self.ptr_sz as u8);
            }
        }
    }

    pub(super) fn gen_atomic_rmw(&mut self, op: AtomicRmwOp, ptr: ValueId, val: ValueId, id: ValueId, rty: &Type) {
        let w = opsize_ty(rty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
        let ptr_reg = if self.is64 { Reg::RSI } else { Reg::RDX };
        self.load_val(ptr, ptr_reg, self.ptr_sz as u8);
        if op == AtomicRmwOp::Xchg {
            self.load_val(val, Reg::RAX, w);
            self.emitp("xchg", vec!["lock".to_string()], w, vec![Operand::Reg(Reg::RAX), mem_reg(ptr_reg, 0)]);
            self.store_val(id, Reg::RAX, w);
            return;
        }
        let loop_lbl = self.new_label("rmwloop");
        self.items.push(AsmItem::Label(loop_lbl.clone()));
        self.emit("mov", w, vec![mem_reg(ptr_reg, 0), Operand::Reg(Reg::RAX)]);
        self.mov_rr(Reg::RCX, Reg::RAX, w);
        match op {
            AtomicRmwOp::Add => self.emit("add", w, vec![self.home_op(val), Operand::Reg(Reg::RCX)]),
            AtomicRmwOp::Sub => self.emit("sub", w, vec![self.home_op(val), Operand::Reg(Reg::RCX)]),
            AtomicRmwOp::And => self.emit("and", w, vec![self.home_op(val), Operand::Reg(Reg::RCX)]),
            AtomicRmwOp::Or => self.emit("or", w, vec![self.home_op(val), Operand::Reg(Reg::RCX)]),
            AtomicRmwOp::Xor => self.emit("xor", w, vec![self.home_op(val), Operand::Reg(Reg::RCX)]),
            AtomicRmwOp::Nand => {
                self.emit("and", w, vec![self.home_op(val), Operand::Reg(Reg::RCX)]);
                self.emit("not", w, vec![Operand::Reg(Reg::RCX)]);
            }
            AtomicRmwOp::Xchg => unreachable!(),
        }
        self.emitp("cmpxchg", vec!["lock".to_string()], w, vec![Operand::Reg(Reg::RCX), mem_reg(ptr_reg, 0)]);
        self.jcc("jne", &loop_lbl);
        self.store_val(id, Reg::RAX, w);
    }

    pub(super) fn gen_atomic_cmpxchg(&mut self, ptr: ValueId, expected_ptr: ValueId, new_val: ValueId, id: ValueId, rty: &Type) {
        let w = self.pointee_size(ptr, rty);
        if self.is64 && w == 16 {
            // 16-byte compare-exchange via CMPXCHG16B: compare RDX:RAX with
            // [ptr], store RCX:RBX on success, load [ptr] into RDX:RAX on
            // failure (written back to *expected_ptr).
            let fail_lbl = self.new_label("cxfail");
            let done_lbl = self.new_label("cxdone");
            self.load_val(ptr, Reg::RSI, 8);
            self.load_val(expected_ptr, Reg::R10, 8);
            self.emit("mov", 8, vec![mem_reg(Reg::R10, 0), Operand::Reg(Reg::RAX)]);
            self.emit("mov", 8, vec![mem_reg(Reg::R10, 8), Operand::Reg(Reg::RDX)]);
            self.emit("mov", 8, vec![self.home_off_op(new_val, 0), Operand::Reg(Reg::RBX)]);
            self.emit("mov", 8, vec![self.home_off_op(new_val, 8), Operand::Reg(Reg::RCX)]);
            self.emitp("cmpxchg16b", vec!["lock".to_string()], 0, vec![mem_reg(Reg::RSI, 0)]);
            self.jcc("jne", &fail_lbl);
            self.load_imm(Reg::RCX, 1, 4);
            self.store_val(id, Reg::RCX, 4);
            self.jmp(&done_lbl);
            self.items.push(AsmItem::Label(fail_lbl));
            self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), mem_reg(Reg::R10, 0)]);
            self.emit("mov", 8, vec![Operand::Reg(Reg::RDX), mem_reg(Reg::R10, 8)]);
            self.load_imm(Reg::RCX, 0, 4);
            self.store_val(id, Reg::RCX, 4);
            self.items.push(AsmItem::Label(done_lbl));
            return;
        }
        let ww = opsize_of_size(w.max(1)).min(self.ptr_sz as u8);
        let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
        let (ptr_reg, new_reg, tmp_reg): (Reg, Reg, Reg) = if self.is64 { (Reg::RSI, Reg::RDX, Reg::R10) } else { (Reg::RDX, Reg::RCX, Reg::RCX) };
        self.load_val(expected_ptr, tmp_reg, self.ptr_sz as u8);
        self.emit("mov", ww, vec![mem_reg(tmp_reg, 0), Operand::Reg(Reg::RAX)]);
        self.load_val(new_val, new_reg, ww);
        self.load_val(ptr, ptr_reg, self.ptr_sz as u8);
        self.emitp("cmpxchg", vec!["lock".to_string()], ww, vec![Operand::Reg(new_reg), mem_reg(ptr_reg, 0)]);
        let fail_lbl = self.new_label("cxfail");
        let done_lbl = self.new_label("cxdone");
        self.jcc("jne", &fail_lbl);
        self.load_imm(Reg::RCX, 1, rw);
        self.store_val(id, Reg::RCX, rw);
        self.jmp(&done_lbl);
        self.items.push(AsmItem::Label(fail_lbl));
        self.load_val(expected_ptr, tmp_reg, self.ptr_sz as u8);
        self.emit("mov", ww, vec![Operand::Reg(Reg::RAX), mem_reg(tmp_reg, 0)]);
        self.load_imm(Reg::RCX, 0, rw);
        self.store_val(id, Reg::RCX, rw);
        self.items.push(AsmItem::Label(done_lbl));
    }

    // ---- variadic ----
    pub(super) fn gen_vastart(&mut self, ap: ValueId, last_param: usize) {
        if !self.is64 {
            // i386: *ap = address of first stack vararg
            let named: Vec<Type> = self.param_tys.iter().take(last_param + 1).cloned().collect();
            let mut off: usize = 8;
            for ty in &named { off += stack_slot_i386(ty, self.ctx.model, self.ctx.structs); }
            if self.hidden_needed { off += self.ptr_sz; }
            // stack varargs begin after saved ebp + retaddr + named stack params (+hidden handled above via offset base)
            // recompute precisely: rbp + 8 + hidden + named slots
            let mut disp: i64 = 8;
            if self.hidden_needed { disp += 4; }
            for ty in &named { disp += stack_slot_i386(ty, self.ctx.model, self.ctx.structs) as i64; }
            let _ = off;
            self.load_val(ap, Reg::RAX, 4);
            self.emit("lea", 4, vec![mem_rbp(disp), Operand::Reg(Reg::RCX)]);
            self.emit("mov", 4, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, 0)]);
            return;
        }
        let named: Vec<Type> = self.param_tys.iter().take(last_param + 1).cloned().collect();
        let init_gp = if self.hidden_needed { 1 } else { 0 };
        let (_locs, gp_next, fp_next, stack_used) = classify_args64(&named, self.ctx.target, self.ctx.structs, self.ctx.model, init_gp);
        let gp_off = (gp_next * 8).min(48) as i64;
        let fp_off = (48 + fp_next * 16).min(176) as i64;
        let overflow_disp = 16 + stack_used as i64;
        self.load_val(ap, Reg::RAX, 8);
        self.emit("mov", 4, vec![Operand::Imm(gp_off), mem_reg(Reg::RAX, 0)]);
        self.emit("mov", 4, vec![Operand::Imm(fp_off), mem_reg(Reg::RAX, 4)]);
        self.emit("lea", 8, vec![mem_rbp(overflow_disp), Operand::Reg(Reg::RCX)]);
        self.emit("mov", 8, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, 8)]);
        if let Some(rs) = self.regsave_disp {
            self.emit("lea", 8, vec![mem_rbp(rs), Operand::Reg(Reg::RCX)]);
        } else {
            self.emit("xor", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
        }
        self.emit("mov", 8, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, 16)]);
    }

}

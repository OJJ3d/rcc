use super::*;

impl<'a> FnGen<'a> {
    pub(super) fn build_known_addrs(&mut self) {
        if self.ctx.opts.opt_level == OptLevel::O0 { return; }
        if std::env::var_os("RCC_NO_ADDRFOLD").is_some() { return; }
        let ids: Vec<ValueId> = self.func.blocks.iter()
            .flat_map(|b| b.instrs.iter().map(|i| i.id))
            .collect();
        for id in ids {
            let mut visiting = std::collections::HashSet::new();
            self.resolve_known_addr(id, &mut visiting);
        }
    }

    pub(super) fn resolve_known_addr(&mut self, vid: ValueId, visiting: &mut HashSet<u32>) -> Option<KnownAddr> {
        if let Some(a) = self.known_addr.get(&vid.0) { return Some(a.clone()); }
        if !visiting.insert(vid.0) { return None; }
        let (kind, ty) = match self.find_instr(vid) {
            Some(ins) => (ins.kind.clone(), ins.ty.clone()),
            None => { visiting.remove(&vid.0); return None; }
        };
        let res = match kind {
            InstrKind::Alloca { count: None } => {
                self.alloca_storage.get(&vid.0).copied().map(|d| KnownAddr::Frame(d, 0))
            }
            InstrKind::ConstGlobal(name, add) => {
                if name.starts_with("@builtin.") || self.ctx.is_tls(&name) {
                    None
                } else {
                    Some(KnownAddr::Sym(name, add))
                }
            }
            InstrKind::Cast(CastKind::BitCast, a) => {
                if ty.is_pointer() { self.resolve_known_addr(a, visiting) } else { None }
            }
            InstrKind::UnOp(UnOp::Addr, a) => {
                if ty.is_pointer() { self.resolve_known_addr(a, visiting) } else { None }
            }
            InstrKind::PtrAdd(a, b) => {
                let base = self.resolve_known_addr(a, visiting);
                match base {
                    Some(ba) => {
                        let off = self.const_imm(b, self.ptr_sz as u8)
                            .filter(|v| self.imm_fits(*v, self.ptr_sz as u8));
                        match (ba, off) {
                            (KnownAddr::Frame(base, off0), Some(off)) => {
                                let total = off0.checked_add(off)?;
                                if self.addr_mem(&KnownAddr::Frame(base, 0), total).is_some() {
                                    Some(KnownAddr::Frame(base, total))
                                } else {
                                    None
                                }
                            }
                            (KnownAddr::Sym(name, add), Some(off)) => {
                                let ni = add.wrapping_add(off);
                                if self.sym_add_ok(ni) { Some(KnownAddr::Sym(name, ni)) } else { None }
                            }
                            _ => None,
                        }
                    }
                    None => None,
                }
            }
            _ => None,
        };
        visiting.remove(&vid.0);
        if let Some(a) = &res { self.known_addr.insert(vid.0, a.clone()); }
        res
    }

    /// Memory operand for a known address plus byte offset, when it can be
    /// encoded directly on this target (respecting PIC and relocation limits).
    pub(super) fn addr_mem(&self, a: &KnownAddr, off: i64) -> Option<Operand> {
        match a {
            KnownAddr::Frame(base, base_off) => {
                let disp = base.checked_add(*base_off)?.checked_add(off)?;
                if self.ctx.target.arch == Arch::X86_16 {
                    if disp < i16::MIN as i64 || disp > i16::MAX as i64 { return None; }
                } else if disp < i32::MIN as i64 || disp > i32::MAX as i64 {
                    return None;
                }
                Some(mem_rbp(disp))
            }
            KnownAddr::Sym(name, add) => {
                if self.ctx.is_tls(name) { return None; }
                let total = add.checked_add(off)?;
                if !self.sym_add_ok(total) { return None; }
                let local = self.ctx.defined_local(name);
                if self.ctx.opts.pic && !self.is64 && !local { return None; }
                if self.is64 {
                    if self.ctx.opts.pic && !local { return None; }
                    Some(mem_sym(Some(Reg::RIP), name, total, RelocHint::PcRel))
                } else {
                    Some(mem_sym(None, name, total, RelocHint::None))
                }
            }
        }
    }

    pub(super) fn known_addr_mem(&self, vid: ValueId, off: i64) -> Option<Operand> {
        let a = self.known_addr.get(&vid.0)?;
        self.addr_mem(a, off)
    }

    pub(super) fn addr_chunks(&self, vid: ValueId, size: usize) -> Option<Vec<(i64, u8, Operand)>> {
        let a = self.known_addr.get(&vid.0)?;
        let mut out = Vec::new();
        for (off, w) in chunks_of(size, self.ptr_sz) {
            let m = self.addr_mem(a, off)?;
            out.push((off, w, m));
        }
        Some(out)
    }

    /// Split a PtrAdd(base, constant) chain into its underlying pointer and
    /// combined byte offset when the total fits a signed x86 displacement.
    pub(super) fn peel_const_ptr(&self, vid: ValueId) -> Option<(ValueId, i64)> {
        let pw = self.ptr_sz as u8;
        let mut cur = vid;
        let mut off: i64 = 0;
        let mut depth = 0;
        loop {
            let Some(ins) = self.find_instr(cur) else { break };
            let InstrKind::PtrAdd(a, b) = &ins.kind else { break };
            let Some(o) = self.const_imm(*b, pw).filter(|v| self.imm_fits(*v, pw)) else { break };
            off = if self.ptr_sz == 4 {
                (((off as u32).wrapping_add(o as u32)) as i32) as i64
            } else {
                let s = off.checked_add(o)?;
                if s < i32::MIN as i64 || s > i32::MAX as i64 { return None; }
                s
            };
            cur = *a;
            depth += 1;
            if depth > 16 { return None; }
        }
        if depth == 0 {
            return None;
        }
        // The base is read from its home slot at the use point. A phi's home
        // slot is mutable: phi coalescing lets the next-iteration incoming
        // value overwrite it mid-block, and other edges copy into it. Reading
        // it lazily can therefore observe a later SSA value, so refuse to peel.
        if self.phi_homes.contains(&self.home_disp(cur)) {
            return None;
        }
        // A colored slot shared with another value can be overwritten between
        // this PtrAdd's definition and its use; loading the base lazily would
        // then read the wrong SSA value. Only peel dedicated home slots.
        if self.shared_homes.contains(&self.home_disp(cur)) {
            return None;
        }
        Some((cur, off))
    }

    /// Whether a symbol+addend fits the relocation field used for an absolute
    /// memory displacement on this target.
    pub(super) fn sym_add_ok(&self, add: i64) -> bool {
        if self.ctx.target.arch == Arch::X86_16 {
            add >= i16::MIN as i64 && add <= i16::MAX as i64
        } else {
            add >= i32::MIN as i64 && add <= i32::MAX as i64
        }
    }

    /// Mark PtrAdd-by-constant values whose every use is a direct Load/Store
    /// pointer, so they can be folded into the memory operand displacement and
    /// their own definition skipped.
    pub(super) fn build_fold_ptr_ids(&mut self) {
        if self.ctx.opts.opt_level == OptLevel::O0 { return; }
        if std::env::var_os("RCC_NO_ADDRFOLD").is_some() { return; }
        let mut total: HashMap<u32, usize> = HashMap::new();
        let mut ptr_uses: HashMap<u32, usize> = HashMap::new();
        for b in &self.func.blocks {
            for ins in &b.instrs {
                match &ins.kind {
                    InstrKind::Load { ptr } => {
                        *total.entry(ptr.0).or_insert(0) += 1;
                        *ptr_uses.entry(ptr.0).or_insert(0) += 1;
                    }
                    InstrKind::Store { ptr, val } => {
                        *total.entry(ptr.0).or_insert(0) += 1;
                        *ptr_uses.entry(ptr.0).or_insert(0) += 1;
                        *total.entry(val.0).or_insert(0) += 1;
                    }
                    _ => {
                        count_instr_operands(&ins.kind, &mut |v| {
                            *total.entry(v.0).or_insert(0) += 1;
                        });
                    }
                }
            }
            match &b.term {
                Terminator::CondBr { cond, .. } => { *total.entry(cond.0).or_insert(0) += 1; }
                Terminator::Switch { val, .. } => { *total.entry(val.0).or_insert(0) += 1; }
                Terminator::Ret(Some(v)) => { *total.entry(v.0).or_insert(0) += 1; }
                _ => {}
            }
        }
        for b in &self.func.blocks {
            for ins in &b.instrs {
                if let InstrKind::PtrAdd(_, _) = &ins.kind {
                    let tu = total.get(&ins.id.0).copied().unwrap_or(0);
                    let pu = ptr_uses.get(&ins.id.0).copied().unwrap_or(0);
                    if pu > 0 && pu == tu && self.peel_const_ptr(ins.id).is_some() {
                        self.fold_ptr_ids.insert(ins.id.0);
                    }
                }
            }
        }
    }

    /// Rematerialize constant integer values directly into a register instead
    /// of reading their materialized home slot.
    pub(super) fn try_load_const_int(&mut self, vid: ValueId, dst: Reg, width: u8, ext_signed: Option<bool>) -> bool {
        let Some(ins) = self.find_instr(vid) else { return false };
        let InstrKind::ConstInt(c) = &ins.kind else { return false };
        let ty = ins.ty.clone();
        let c = *c;
        if ty.is_float() || ty.is_vector || is_aggregate(&ty) { return false; }
        if !matches!(ty.kind, TypeKind::Int { .. } | TypeKind::Bool | TypeKind::Enum(_) | TypeKind::Pointer(_)) { return false; }
        let tsz = ty_size(&ty, self.ctx.model, self.ctx.structs);
        if tsz == 0 || tsz > 8 { return false; }
        let src_sz = opsize_ty(&ty, self.ctx.model, self.ctx.structs);
        if src_sz == 8 && !self.is64 { return false; }
        if !matches!(src_sz, 1 | 2 | 4 | 8) { return false; }
        if src_sz >= width {
            self.load_imm(dst, c, width);
            return true;
        }
        let signed = ext_signed.unwrap_or_else(|| signed_of(&ty, self.ctx.structs));
        let bits = (src_sz as u32) * 8;
        let mask = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
        let raw = (c as u128) & mask;
        let val: i128 = if signed {
            let signbit = 1u128 << (bits - 1);
            if raw & signbit != 0 { (raw | !mask) as i128 } else { raw as i128 }
        } else {
            raw as i128
        };
        self.load_imm(dst, val, width);
        true
    }

    /// A plain home memory operand for a value whose width matches `width`
    /// exactly (so no sign/zero extension is needed).
    pub(super) fn mem_operand_for_binop(&self, v: ValueId, width: u8) -> Option<Operand> {
        let ty = self.val_ty_of(v);
        if ty.is_float() || ty.is_void() || is_aggregate(&ty) {
            return None;
        }
        if float_bits(&ty).is_some() {
            return None;
        }
        if opsize_ty(&ty, self.ctx.model, self.ctx.structs) != width {
            return None;
        }
        if !self.homes.contains_key(&v.0) {
            return None;
        }
        Some(self.home_op(v))
    }

    pub(super) fn emit_cmp_flags(&mut self, plan: &FusedCond) -> String {
        let FusedCond::Cmp { op, a, b, signed, cw } = plan else {
            return "e".to_string();
        };
        let (op, a, b, signed, cw) = (*op, *a, *b, *signed, *cw);
        let imm_b = self.const_imm(b, cw).filter(|v| self.imm_fits(*v, cw));
        if let Some(imm) = imm_b {
            self.load_val(a, Reg::RAX, cw);
            self.emit("cmp", cw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
        } else if matches!(op, BinOp::Eq | BinOp::Ne) {
            if let Some(imm) = self.const_imm(a, cw).filter(|v| self.imm_fits(*v, cw)) {
                self.load_val(b, Reg::RAX, cw);
                self.emit("cmp", cw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
            } else if let Some(mem_b) = self.mem_operand_for_binop(b, cw) {
                self.load_val(a, Reg::RAX, cw);
                self.emit("cmp", cw, vec![mem_b, Operand::Reg(Reg::RAX)]);
            } else if let Some(mem_a) = self.mem_operand_for_binop(a, cw) {
                self.load_val(b, Reg::RAX, cw);
                self.emit("cmp", cw, vec![mem_a, Operand::Reg(Reg::RAX)]);
            } else {
                self.load_val(a, Reg::RAX, cw);
                self.load_val(b, Reg::RCX, cw);
                self.emit("cmp", cw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
            }
        } else if let Some(mem_b) = self.mem_operand_for_binop(b, cw) {
            self.load_val(a, Reg::RAX, cw);
            self.emit("cmp", cw, vec![mem_b, Operand::Reg(Reg::RAX)]);
        } else {
            self.load_val(a, Reg::RAX, cw);
            self.load_val(b, Reg::RCX, cw);
            self.emit("cmp", cw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
        }
        let cc = match (op, signed) {
            (BinOp::Lt, true) => "l", (BinOp::Lt, false) => "b",
            (BinOp::Gt, true) => "g", (BinOp::Gt, false) => "a",
            (BinOp::Le, true) => "le", (BinOp::Le, false) => "be",
            (BinOp::Ge, true) => "ge", (BinOp::Ge, false) => "ae",
            (BinOp::Eq, _) => "e",
            _ => "ne",
        };
        cc.to_string()
    }

    pub(super) fn emit_load_cond_flags(&mut self, ptr: ValueId, width: u8) {
        if let Some((name, add)) = self.callee_const_name(ptr) {
            if let Some(m) = self.direct_mem_for_symbol(&name, add) {
                self.emit("cmp", width, vec![Operand::Imm(0), m]);
                return;
            }
        }
        if let Some(m) = self.known_addr_mem(ptr, 0) {
            self.emit("cmp", width, vec![Operand::Imm(0), m]);
            return;
        }
        if let Some((base, off)) = self.peel_const_ptr(ptr) {
            self.load_val(base, Reg::RAX, self.ptr_sz as u8);
            self.emit("cmp", width, vec![Operand::Imm(0), mem_reg(Reg::RAX, off)]);
            return;
        }
        self.load_val(ptr, Reg::RAX, self.ptr_sz as u8);
        self.emit("cmp", width, vec![Operand::Imm(0), mem_reg(Reg::RAX, 0)]);
    }

    pub(super) fn emit_alu_flags(&mut self, op: BinOp, a: ValueId, b: ValueId, rty: &Type) {
        let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs);
        let mop = match op {
            BinOp::Add => "add",
            BinOp::Sub => "sub",
            BinOp::BitAnd => "and",
            BinOp::BitOr => "or",
            _ => "xor",
        };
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
    }

    pub(super) fn load_imm(&mut self, dst: Reg, v: i128, width: u8) {
        self.emit("mov", width, vec![Operand::Imm(trunc_imm(v, width)), Operand::Reg(dst)]);
    }

    pub(super) fn load_float_val(&mut self, vid: ValueId, xmm: Reg) {
        let ty = self.val_ty_of(vid);
        match float_bits(&ty) {
            Some(32) => self.emit("movss", 0, vec![self.home_op(vid), Operand::Reg(xmm)]),
            _ => self.emit("movsd", 0, vec![self.home_op(vid), Operand::Reg(xmm)]),
        }
    }

    pub(super) fn store_float_val(&mut self, vid: ValueId, xmm: Reg) {
        let ty = self.val_ty_of(vid);
        match float_bits(&ty) {
            Some(32) => self.emit("movss", 0, vec![Operand::Reg(xmm), self.home_op(vid)]),
            _ => self.emit("movsd", 0, vec![Operand::Reg(xmm), self.home_op(vid)]),
        }
    }

    pub(super) fn zero_val(&mut self, vid: ValueId) {
        let ty = self.val_ty_of(vid);
        let sz = ty_size(&ty, self.ctx.model, self.ctx.structs);
        self.emit("xor", self.ptr_sz as u8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
        for (off, w) in chunks_of(sz.max(1), self.ptr_sz) {
            self.emit("mov", w, vec![Operand::Reg(Reg::RAX), self.home_off_op(vid, off)]);
        }
    }

    pub(super) fn copy_val(&mut self, src: ValueId, dst: ValueId) {
        if src == dst { return; }
        let dty = self.val_ty_of(dst);
        let sz = ty_size(&dty, self.ctx.model, self.ctx.structs);
        if is_float_scalar(&dty) {
            self.load_float_val(src, Reg::XMM0);
            self.store_float_val(dst, Reg::XMM0);
        } else if !is_aggregate(&dty) && sz <= 8 && (self.is64 || sz <= 4) {
            let w = opsize_ty(&dty, self.ctx.model, self.ctx.structs);
            self.load_val(src, Reg::RAX, w);
            self.store_val(dst, Reg::RAX, w);
        } else {
            for (off, w) in chunks_of(sz, self.ptr_sz) {
                self.emit("mov", w, vec![self.home_off_op(src, off), Operand::Reg(Reg::RAX)]);
                self.emit("mov", w, vec![Operand::Reg(Reg::RAX), self.home_off_op(dst, off)]);
            }
        }
    }

    pub(super) fn copy_ptr_reg_to_home(&mut self, ptr_reg: Reg, dst: ValueId, size: usize) {
        for (off, w) in chunks_of(size, self.ptr_sz) {
            self.emit("mov", w, vec![mem_reg(ptr_reg, off), Operand::Reg(Reg::RCX)]);
            self.emit("mov", w, vec![Operand::Reg(Reg::RCX), self.home_off_op(dst, off)]);
        }
    }

    pub(super) fn copy_ptr_to_home(&mut self, ptr_vid: ValueId, dst: ValueId, size: usize) {
        self.load_val(ptr_vid, Reg::RAX, self.ptr_sz as u8);
        self.copy_ptr_reg_to_home(Reg::RAX, dst, size);
    }

    pub(super) fn copy_home_to_ptr(&mut self, src: ValueId, ptr_vid: ValueId, size: usize) {
        self.load_val(ptr_vid, Reg::RAX, self.ptr_sz as u8);
        for (off, w) in chunks_of(size, self.ptr_sz) {
            self.emit("mov", w, vec![self.home_off_op(src, off), Operand::Reg(Reg::RCX)]);
            self.emit("mov", w, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, off)]);
        }
    }

    pub(super) fn copy_home_to_ptr_disp(&mut self, src: ValueId, ptr_disp: i64, size: usize) {
        self.emit("mov", self.ptr_sz as u8, vec![mem_rbp(ptr_disp), Operand::Reg(Reg::RAX)]);
        for (off, w) in chunks_of(size, self.ptr_sz) {
            self.emit("mov", w, vec![self.home_off_op(src, off), Operand::Reg(Reg::RCX)]);
            self.emit("mov", w, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, off)]);
        }
    }

    pub(super) fn copy_stack_to_home(&mut self, stack_disp: i64, dst: ValueId, size: usize) {
        for (off, w) in chunks_of(size, self.ptr_sz) {
            self.emit("mov", w, vec![mem_rbp(stack_disp + off), Operand::Reg(Reg::RAX)]);
            self.emit("mov", w, vec![Operand::Reg(Reg::RAX), self.home_off_op(dst, off)]);
        }
    }

    pub(super) fn direct_mem_for_symbol(&self, name: &str, add: i64) -> Option<Operand> {
        if name.starts_with("@builtin.") || self.ctx.is_tls(name) { return None; }
        if !self.is64 && self.ctx.opts.pic { return None; }
        if self.is64 && self.ctx.opts.pic && !self.ctx.defined_local(name) { return None; }
        if add < i32::MIN as i64 || add > i32::MAX as i64 { return None; }
        if self.is64 {
            Some(mem_sym(Some(Reg::RIP), name, add, RelocHint::PcRel))
        } else {
            Some(mem_sym(None, name, add, RelocHint::None))
        }
    }

    pub(super) fn callee_mem_symbol(&self, callee: ValueId) -> Option<(String, i64)> {
        let ins = self.find_instr(callee)?;
        if let InstrKind::Load { ptr } = &ins.kind {
            let (name, add) = self.callee_const_name(*ptr)?;
            if self.direct_mem_for_symbol(&name, add).is_some() {
                return Some((name, add));
            }
        }
        None
    }

}

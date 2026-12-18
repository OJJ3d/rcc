use super::*;
use super::emit::{push_asm, negate_cc};

impl<'a> FnGen<'a> {
    pub(super) fn load_from_ptr_val(&mut self, ptr_vid: ValueId, dst: ValueId) {
        let dty = self.val_ty_of(dst);
        let sz = ty_size(&dty, self.ctx.model, self.ctx.structs);
        let direct = self.known_addr_mem(ptr_vid, 0);
        let indirect = if direct.is_none() { self.peel_const_ptr(ptr_vid) } else { None };
        if is_float_scalar(&dty) {
            let op = if float_bits(&dty) == Some(32) { "movss" } else { "movsd" };
            if let Some(m) = direct {
                self.emit(op, 0, vec![m, Operand::Reg(Reg::XMM0)]);
            } else if let Some((base, off)) = indirect {
                self.load_val(base, Reg::RAX, self.ptr_sz as u8);
                self.emit(op, 0, vec![mem_reg(Reg::RAX, off), Operand::Reg(Reg::XMM0)]);
            } else {
                self.load_val(ptr_vid, Reg::RAX, self.ptr_sz as u8);
                self.emit(op, 0, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::XMM0)]);
            }
            self.store_float_val(dst, Reg::XMM0);
        } else if is_aggregate(&dty) || sz > 8 || (!self.is64 && sz == 8) {
            if let Some(chunks) = self.addr_chunks(ptr_vid, sz) {
                for (off, w, m) in chunks {
                    self.emit("mov", w, vec![m, Operand::Reg(Reg::RAX)]);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RAX), self.home_off_op(dst, off)]);
                }
            } else if let Some((base, off0)) = indirect {
                self.load_val(base, Reg::RAX, self.ptr_sz as u8);
                for (off, w) in chunks_of(sz, self.ptr_sz) {
                    self.emit("mov", w, vec![mem_reg(Reg::RAX, off0 + off), Operand::Reg(Reg::RCX)]);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RCX), self.home_off_op(dst, off)]);
                }
            } else {
                self.copy_ptr_to_home(ptr_vid, dst, sz);
            }
        } else {
            let w = opsize_ty(&dty, self.ctx.model, self.ctx.structs);
            if let Some(m) = direct {
                self.emit("mov", w, vec![m, Operand::Reg(Reg::RCX)]);
            } else if let Some((base, off)) = indirect {
                self.load_val(base, Reg::RAX, self.ptr_sz as u8);
                self.emit("mov", w, vec![mem_reg(Reg::RAX, off), Operand::Reg(Reg::RCX)]);
            } else {
                self.load_val(ptr_vid, Reg::RAX, self.ptr_sz as u8);
                self.emit("mov", w, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RCX)]);
            }
            self.store_val(dst, Reg::RCX, w);
        }
    }

    pub(super) fn store_to_ptr_val(&mut self, ptr_vid: ValueId, src: ValueId) {
        let sty = self.val_ty_of(src);
        let sz = ty_size(&sty, self.ctx.model, self.ctx.structs);
        let direct = self.known_addr_mem(ptr_vid, 0);
        let indirect = if direct.is_none() { self.peel_const_ptr(ptr_vid) } else { None };
        if is_float_scalar(&sty) {
            self.load_float_val(src, Reg::XMM0);
            let op = if float_bits(&sty) == Some(32) { "movss" } else { "movsd" };
            if let Some(m) = direct {
                self.emit(op, 0, vec![Operand::Reg(Reg::XMM0), m]);
            } else if let Some((base, off)) = indirect {
                self.load_val(base, Reg::RAX, self.ptr_sz as u8);
                self.emit(op, 0, vec![Operand::Reg(Reg::XMM0), mem_reg(Reg::RAX, off)]);
            } else {
                self.load_val(ptr_vid, Reg::RAX, self.ptr_sz as u8);
                self.emit(op, 0, vec![Operand::Reg(Reg::XMM0), mem_reg(Reg::RAX, 0)]);
            }
        } else if is_aggregate(&sty) || sz > 8 || (!self.is64 && sz == 8) {
            if let Some(chunks) = self.addr_chunks(ptr_vid, sz) {
                for (off, w, m) in chunks {
                    self.emit("mov", w, vec![self.home_off_op(src, off), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RAX), m]);
                }
            } else if let Some((base, off0)) = indirect {
                self.load_val(base, Reg::RAX, self.ptr_sz as u8);
                for (off, w) in chunks_of(sz, self.ptr_sz) {
                    self.emit("mov", w, vec![self.home_off_op(src, off), Operand::Reg(Reg::RCX)]);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, off0 + off)]);
                }
            } else {
                self.copy_home_to_ptr(src, ptr_vid, sz);
            }
        } else {
            let w = opsize_ty(&sty, self.ctx.model, self.ctx.structs);
            if let Some(m) = direct {
                let imm = if w <= 4 { self.const_imm(src, w) } else { None };
                if let Some(v) = imm {
                    self.emit("mov", w, vec![Operand::Imm(v), m]);
                } else {
                    self.load_val(src, Reg::RCX, w);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RCX), m]);
                }
            } else if let Some((base, off)) = indirect {
                self.load_val(base, Reg::RAX, self.ptr_sz as u8);
                let imm = if w <= 4 { self.const_imm(src, w) } else { None };
                if let Some(v) = imm {
                    self.emit("mov", w, vec![Operand::Imm(v), mem_reg(Reg::RAX, off)]);
                } else {
                    self.load_val(src, Reg::RCX, w);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, off)]);
                }
            } else {
                self.load_val(src, Reg::RCX, w);
                self.load_val(ptr_vid, Reg::RAX, self.ptr_sz as u8);
                self.emit("mov", w, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, 0)]);
            }
        }
    }

    pub(super) fn pointee_size(&self, ptr_vid: ValueId, fallback: &Type) -> usize {
        let ty = self.val_ty_of(ptr_vid);
        match &ty.kind {
            TypeKind::Pointer(p) => ty_size(p, self.ctx.model, self.ctx.structs),
            _ => ty_size(fallback, self.ctx.model, self.ctx.structs),
        }
    }

    pub(super) fn pointee_ty(&self, ptr_vid: ValueId) -> Option<Type> {
        match &self.val_ty_of(ptr_vid).kind {
            TypeKind::Pointer(p) => Some((**p).clone()),
            _ => None,
        }
    }

    // ---- prologue / epilogue ----
    pub(super) fn emit_static_allocas(&mut self) {
        // Materialize static-alloca pointers at entry to the first block for
        // declarations in non-entry blocks (a declaration in a switch body or
        // jumped over by goto may never execute its Alloca instruction).
        // Emitting them after the entry label rather than before it lets the
        // straight-line optimizer drop dead address materializations.
        let pw = self.ptr_sz as u8;
        let mut static_allocas: Vec<(u32, i64)> = self
            .alloca_storage
            .iter()
            .filter(|(k, _)| self.instr_pos.get(*k).map(|&(bi, _)| bi != 0).unwrap_or(true))
            .map(|(k, v)| (*k, *v))
            .collect();
        // HashMap iteration order is randomized per process; sort so -O0
        // objects are reproducible and don't vary with the hash seed.
        static_allocas.sort_by_key(|&(bid, _)| bid);
        for (bid, disp) in static_allocas {
            self.emit("lea", pw, vec![mem_rbp(disp), Operand::Reg(Reg::RAX)]);
            self.store_val(ValueId(bid), Reg::RAX, pw);
        }
        // Over-aligned objects: the frame is only 16-byte aligned, so their
        // address is rounded up to the required alignment at runtime.
        let mut over: Vec<(u32, i64, usize)> = self
            .over_aligned
            .iter()
            .filter(|(k, _)| self.instr_pos.get(*k).map(|&(bi, _)| bi != 0).unwrap_or(true))
            .map(|(&k, &(d, al))| (k, d, al))
            .collect();
        over.sort_by_key(|&(bid, _, _)| bid);
        for (bid, disp, al) in over {
            self.emit("lea", pw, vec![mem_rbp(disp + al as i64 - 1), Operand::Reg(Reg::RAX)]);
            self.emit("and", pw, vec![Operand::Imm(-(al as i64)), Operand::Reg(Reg::RAX)]);
            self.store_val(ValueId(bid), Reg::RAX, pw);
        }
    }

    pub(super) fn prologue(&mut self) {
        let pw = self.ptr_sz as u8;
        self.emit("push", pw, vec![Operand::Reg(Reg::RBP)]);
        self.emit("mov", pw, vec![Operand::Reg(Reg::RSP), Operand::Reg(Reg::RBP)]);
        if self.frame_size > 0 {
            self.emit("sub", pw, vec![Operand::Imm(self.frame_size as i64), Operand::Reg(Reg::RSP)]);
        }
        if self.is64 {
            self.prologue_x64();
        } else {
            self.prologue_i386();
        }
        if self.ctx.opts.stack_protector {
            if let Some(cd) = self.canary_disp {
                if self.is64 {
                    self.emit("mov", 8, vec![mem_seg(0x64, 40), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), mem_rbp(cd)]);
                } else {
                    self.emit("mov", 4, vec![mem_seg(0x65, 20), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_rbp(cd)]);
                }
            }
        }
        if !self.is64 {
            if let Some(sd) = self.saved_ebx_disp {
                self.emit("mov", 4, vec![Operand::Reg(Reg::RBX), mem_rbp(sd)]);
                self.emit("call", 0, vec![Operand::Sym("__x86.get_pc_thunk.bx".to_string(), 0, RelocHint::PcRel)]);
                // load GOT base: _GLOBAL_OFFSET_TABLE_ relative to thunk result in ebx
                self.emit("add", 4, vec![Operand::ImmSym("_GLOBAL_OFFSET_TABLE_".to_string(), 0, RelocHint::PcRel), Operand::Reg(Reg::RBX)]);
            }
        }
    }

    pub(super) fn prologue_x64(&mut self) {
        if let Some(rs) = self.regsave_disp {
            let gp = [Reg::RDI, Reg::RSI, Reg::RDX, Reg::RCX, Reg::R8, Reg::R9];
            for (i, r) in gp.iter().enumerate() {
                self.emit("mov", 8, vec![Operand::Reg(*r), mem_rbp(rs + (i as i64) * 8)]);
            }
            if !self.ctx.opts.no_sse {
                for i in 0..8usize {
                    self.emit("movups", 0, vec![Operand::Reg(xmm_reg(i)), mem_rbp(rs + 48 + (i as i64) * 16)]);
                }
            }
            self.emit("mov", 1, vec![Operand::Reg(Reg::RAX), mem_rbp(rs + 176)]);
        }
        if self.hidden_needed {
            if let Some(hd) = self.hidden_disp {
                self.emit("mov", 8, vec![Operand::Reg(Reg::RDI), mem_rbp(hd)]);
            }
        }
        let init_gp = if self.hidden_needed { 1 } else { 0 };
        let (locs, _, _, _) = classify_args64(&self.param_tys.clone(), self.ctx.target, self.ctx.structs, self.ctx.model, init_gp);
        // register params first (direct reg->mem, no scratch clobber)
        for (i, loc) in locs.iter().enumerate() {
            let vid = ValueId(i as u32);
            let pty = self.param_tys[i].clone();
            match loc {
                ArgLoc64::Gp(g) => {
                    let r = GP64[*g];
                    let w = opsize_ty(&pty, self.ctx.model, self.ctx.structs);
                    self.emit("mov", w, vec![Operand::Reg(r), self.home_op(vid)]);
                }
                ArgLoc64::Xmm(x) => {
                    if pty.is_vector {
                        self.emit("movups", 0, vec![Operand::Reg(xmm_reg(*x)), self.home_op(vid)]);
                    } else {
                        let op = if float_bits(&pty) == Some(32) { "movss" } else { "movsd" };
                        self.emit(op, 0, vec![Operand::Reg(xmm_reg(*x)), self.home_op(vid)]);
                    }
                }
                ArgLoc64::Agg(pieces) => {
                    for (ci, (class, reg)) in pieces.iter().enumerate() {
                        match class {
                            RegClass::Int => self.emit("mov", 8, vec![Operand::Reg(*reg), self.home_off_op(vid, (ci as i64) * 8)]),
                            RegClass::Float => self.emit("movsd", 0, vec![Operand::Reg(*reg), self.home_off_op(vid, (ci as i64) * 8)]),
                        }
                    }
                }
                _ => {}
            }
        }
        // stack params after (scratch free to clobber)
        for (i, loc) in locs.iter().enumerate() {
            let vid = ValueId(i as u32);
            let pty = self.param_tys[i].clone();
            match loc {
                ArgLoc64::Stack(off) => {
                    let dsz = decayed_size(&pty, self.ctx.model, self.ctx.structs);
                    // Scalar homes are compact (raw type size), so only copy
                    // the parameter's own bytes from its 8-byte incoming slot.
                    let sz = if dsz > 8 { align_up(dsz, 8) } else { dsz.max(1) };
                    self.copy_stack_to_home(16 + *off as i64, vid, sz);
                }
                ArgLoc64::AggStack(off, sz) => {
                    self.copy_stack_to_home(16 + *off as i64, vid, align_up(*sz, 8));
                }
                _ => {}
            }
        }
    }

    pub(super) fn prologue_i386(&mut self) {
        let use_regparm = !self.is_variadic && self.ctx.opts.regparm > 0;
        if use_regparm {
            let regparm = (self.ctx.opts.regparm as usize).min(3);
            let gp_start = if self.hidden_needed { 1 } else { 0 };
            if self.hidden_needed {
                if let Some(hd) = self.hidden_disp {
                    // Hidden struct-return pointer is the first integer
                    // argument: EAX under -mregparm=N (N >= 1).
                    self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_rbp(hd)]);
                }
            }
            let locs = classify_args_i386(&self.param_tys, self.ctx.model, self.ctx.structs, regparm, gp_start);
            let mut off: i64 = 8;
            for (i, loc) in locs.iter().enumerate() {
                let vid = ValueId(i as u32);
                let pty = self.param_tys[i].clone();
                match loc {
                    ArgLocI386::Regs { r1, r2 } => {
                        if let Some(r2) = r2 {
                            self.emit("mov", 4, vec![Operand::Reg(*r1), self.home_op(vid)]);
                            self.emit("mov", 4, vec![Operand::Reg(*r2), self.home_off_op(vid, 4)]);
                        } else {
                            let w = opsize_ty(&pty, self.ctx.model, self.ctx.structs).min(4);
                            self.emit("mov", w, vec![Operand::Reg(*r1), self.home_op(vid)]);
                        }
                    }
                    ArgLocI386::Stack { size } => {
                        if self.homes.get(&vid.0).copied().unwrap_or(-1) < 0 {
                            self.copy_stack_to_home(off, vid, *size);
                        }
                        off += *size as i64;
                    }
                }
            }
            return;
        }
        let mut off: i64 = 8;
        if self.hidden_needed {
            if let Some(hd) = self.hidden_disp {
                self.emit("mov", 4, vec![mem_rbp(off), Operand::Reg(Reg::RAX)]);
                self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_rbp(hd)]);
            }
            off += 4;
        }
        for (i, pty) in self.param_tys.clone().iter().enumerate() {
            let vid = ValueId(i as u32);
            let slot = stack_slot_i386(pty, self.ctx.model, self.ctx.structs);
            if self.homes.get(&vid.0).copied().unwrap_or(-1) < 0 {
                self.copy_stack_to_home(off, vid, slot);
            }
            off += slot as i64;
        }
    }

    pub(super) fn epilogue(&mut self) {
        if self.ctx.opts.stack_protector {
            if let Some(cd) = self.canary_disp {
                let ok = self.new_label("chkok");
                if self.is64 {
                    self.emit("mov", 8, vec![mem_rbp(cd), Operand::Reg(Reg::R10)]);
                    self.emit("mov", 8, vec![mem_seg(0x64, 40), Operand::Reg(Reg::R11)]);
                    self.emit("cmp", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::R10)]);
                    self.jcc("je", &ok);
                    self.emit("call", 0, vec![Operand::Sym("__stack_chk_fail".to_string(), 0, RelocHint::Plt)]);
                    self.items.push(AsmItem::Label(ok));
                } else {
                    self.emit("push", 4, vec![Operand::Reg(Reg::RAX)]);
                    self.emit("push", 4, vec![Operand::Reg(Reg::RDX)]);
                    self.emit("mov", 4, vec![mem_rbp(cd), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 4, vec![mem_seg(0x65, 20), Operand::Reg(Reg::RDX)]);
                    self.emit("cmp", 4, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::RAX)]);
                    self.emit("pop", 4, vec![Operand::Reg(Reg::RDX)]);
                    self.emit("pop", 4, vec![Operand::Reg(Reg::RAX)]);
                    self.jcc("je", &ok);
                    self.emit("call", 0, vec![Operand::Sym("__stack_chk_fail".to_string(), 0, RelocHint::Plt)]);
                    self.items.push(AsmItem::Label(ok));
                }
            }
        }
        if !self.is64 {
            if let Some(sd) = self.saved_ebx_disp {
                self.emit("mov", 4, vec![mem_rbp(sd), Operand::Reg(Reg::RBX)]);
            }
        }
        self.emit("leave", 0, vec![]);
        self.emit("ret", 0, vec![]);
    }

    pub(super) fn emit_return_value(&mut self, v: Option<ValueId>) {
        if self.hidden_needed {
            if let (Some(vid), Some(hd)) = (v, self.hidden_disp) {
                let sz = ty_size(&self.ret_ty, self.ctx.model, self.ctx.structs);
                self.copy_home_to_ptr_disp(vid, hd, sz);
            }
            if let Some(hd) = self.hidden_disp {
                self.emit("mov", self.ptr_sz as u8, vec![mem_rbp(hd), Operand::Reg(Reg::RAX)]);
            }
            return;
        }
        let vid = match v { Some(x) => x, None => return };
        let rty = self.ret_ty.clone();
        if self.is64 {
            if is_aggregate(&rty) {
                if let AggClass::Regs(classes) = classify_agg(&rty, self.ctx.target, self.ctx.structs) {
                    let mut gi = 0usize;
                    let mut fi = 0usize;
                    for (ci, c) in classes.iter().enumerate() {
                        match c {
                            RegClass::Int => { let r = GP_RET64[gi.min(1)]; gi += 1; self.emit("mov", 8, vec![self.home_off_op(vid, (ci as i64) * 8), Operand::Reg(r)]); }
                            RegClass::Float => { let r = xmm_reg(fi); fi += 1; self.emit("movsd", 0, vec![self.home_off_op(vid, (ci as i64) * 8), Operand::Reg(r)]); }
                        }
                    }
                }
                return;
            }
            if ty_size(&rty, self.ctx.model, self.ctx.structs) == 16 && rty.is_integer() {
                self.emit("mov", 8, vec![self.home_op(vid), Operand::Reg(Reg::RAX)]);
                self.emit("mov", 8, vec![self.home_off_op(vid, 8), Operand::Reg(Reg::RDX)]);
                return;
            }
            if rty.is_vector {
                let sz = ty_size(&rty, self.ctx.model, self.ctx.structs);
                if sz <= 8 {
                    self.load_val(vid, Reg::RAX, 8);
                } else {
                    self.emit("movups", 0, vec![self.home_op(vid), Operand::Reg(Reg::XMM0)]);
                }
                return;
            }
            if is_float_scalar(&rty) {
                self.load_float_val(vid, Reg::XMM0);
                return;
            }
            if float_bits(&rty) == Some(80) {
                self.emit("fldt", 0, vec![self.home_op(vid)]);
                return;
            }
            self.load_val(vid, Reg::RAX, 8);
        } else {
            if is_aggregate(&rty) {
                let sz = ty_size(&rty, self.ctx.model, self.ctx.structs);
                if sz >= 1 && sz <= 8 {
                    self.emit("mov", 4, vec![self.home_op(vid), Operand::Reg(Reg::RAX)]);
                    if sz > 4 {
                        self.emit("mov", 4, vec![self.home_off_op(vid, 4), Operand::Reg(Reg::RDX)]);
                    }
                }
                return;
            }
            if is_float_scalar(&rty) {
                self.load_float_val(vid, Reg::XMM0);
                return;
            }
            if float_bits(&rty) == Some(80) {
                self.emit("fldt", 0, vec![self.home_op(vid)]);
                return;
            }
            let sz = ty_size(&rty, self.ctx.model, self.ctx.structs);
            if sz == 8 && rty.is_integer() {
                self.emit("mov", 4, vec![self.home_op(vid), Operand::Reg(Reg::RAX)]);
                self.emit("mov", 4, vec![self.home_off_op(vid, 4), Operand::Reg(Reg::RDX)]);
                return;
            }
            self.load_val(vid, Reg::RAX, 4);
        }
    }

    pub(super) fn collect_phi_copies(&self, pred: BlockId, succ: BlockId) -> Vec<(ValueId, ValueId)> {
        let mut copies: Vec<(ValueId, ValueId)> = Vec::new();
        if let Some(sb) = self.func.blocks.iter().find(|b| b.id == succ) {
            for ins in &sb.instrs {
                if let InstrKind::Phi { incoming } = &ins.kind {
                    for (val, blk) in incoming {
                        if *blk == pred && *val != ins.id {
                            copies.push((ins.id, *val));
                        }
                    }
                }
            }
        }
        copies
    }

    pub(super) fn has_phi_copies(&self, pred: BlockId, succ: BlockId) -> bool {
        let copies = self.collect_phi_copies(pred, succ);
        let pw = self.ptr_sz;
        for (dst, src) in copies {
            if dst == src { continue; }
            let dty = self.val_ty_of(dst);
            let sz = if dty.is_void() { pw } else { ty_size(&dty, self.ctx.model, self.ctx.structs).max(1) };
            let d = self.home_disp(dst);
            let s = self.home_disp(src);
            if d != s { return true; }
            for (off, _w) in chunks_of(sz, pw) {
                let _ = off;
            }
        }
        false
    }

    pub(super) fn emit_phi_copies_into(&mut self, pred: BlockId, succ: BlockId, out: &mut Vec<AsmItem>) {
        let copies = self.collect_phi_copies(pred, succ);
        if copies.is_empty() { return; }
        let line = self.cur_span.line;
        let file = self.cur_span.file;
        let pw = self.ptr_sz;
        let mut pending: Vec<(i64, i64, u8)> = Vec::new();
        for (dst, src) in copies {
            if dst == src { continue; }
            let dty = self.val_ty_of(dst);
            let sz = if dty.is_void() { pw } else { ty_size(&dty, self.ctx.model, self.ctx.structs).max(1) };
            let d = self.home_disp(dst);
            let s = self.home_disp(src);
            for (off, w) in chunks_of(sz, pw) {
                let (doff, soff) = (d + off, s + off);
                if doff != soff {
                    pending.push((doff, soff, w));
                }
            }
        }
        while !pending.is_empty() {
            // A destination not used as a source by any remaining copy can be
            // written directly (emit source->RAX->dest).
            let mut safe: Option<usize> = None;
            for i in 0..pending.len() {
                let d = pending[i].0;
                let mut used = false;
                for (j, &(_, s, _)) in pending.iter().enumerate() {
                    if j != i && s == d {
                        used = true;
                        break;
                    }
                }
                if !used {
                    safe = Some(i);
                    break;
                }
            }
            if let Some(i) = safe {
                let (d, s, w) = pending.remove(i);
                push_asm(out, "mov", w, vec![mem_rbp(s), Operand::Reg(Reg::RAX)], line, file);
                push_asm(out, "mov", w, vec![Operand::Reg(Reg::RAX), mem_rbp(d)], line, file);
                continue;
            }
            // A permutation cycle: save one destination's old value in RDX,
            // follow the chain overwriting each freed slot, then write the
            // saved value last.
            let i0 = 0usize;
            let (orig_d, _, w0) = pending[i0];
            let mut load_w = w0;
            for &(_, s, w) in pending.iter() {
                if s == orig_d && w > load_w { load_w = w; }
            }
            push_asm(out, "mov", load_w, vec![mem_rbp(orig_d), Operand::Reg(Reg::RDX)], line, file);
            let mut cur = i0;
            loop {
                if cur >= pending.len() { break; }
                let (d, s, w) = pending[cur];
                if s == orig_d {
                    push_asm(out, "mov", w, vec![Operand::Reg(Reg::RDX), mem_rbp(d)], line, file);
                    pending.remove(cur);
                    break;
                }
                push_asm(out, "mov", w, vec![mem_rbp(s), Operand::Reg(Reg::RAX)], line, file);
                push_asm(out, "mov", w, vec![Operand::Reg(Reg::RAX), mem_rbp(d)], line, file);
                pending.remove(cur);
                let Some(next) = pending.iter().position(|&(pd, _, _)| pd == s) else { break };
                cur = next;
            }
        }
    }

    pub(super) fn emit_phi_copies(&mut self, pred: BlockId, succ: BlockId) {
        let mut out = Vec::new();
        self.emit_phi_copies_into(pred, succ, &mut out);
        self.items.extend(out);
    }

    pub(super) fn emit_edge_trampoline(&mut self, pred: BlockId, succ: BlockId) -> String {
        let lbl = self.new_label("edge");
        let line = self.cur_span.line;
        let file = self.cur_span.file;
        let mut tr: Vec<AsmItem> = Vec::new();
        tr.push(AsmItem::Label(lbl.clone()));
        self.emit_phi_copies_into(pred, succ, &mut tr);
        let sl = self.block_label(succ);
        push_asm(&mut tr, "jmp", 0, vec![Operand::Label(sl)], line, file);
        self.trampolines.extend(tr);
        lbl
    }

    pub(super) fn edge_target(&mut self, pred: BlockId, succ: BlockId) -> String {
        if !self.has_phi_copies(pred, succ) {
            self.block_label(succ)
        } else {
            self.emit_edge_trampoline(pred, succ)
        }
    }

    pub(super) fn emit_cond_flags_pair(&mut self, block_id: BlockId, cond: ValueId) -> (String, String) {
        if let Some(plan) = self.branch_fusions.get(&block_id.0).cloned() {
            match plan {
                FusedCond::Cmp { .. } => {
                    let cc = self.emit_cmp_flags(&plan);
                    (format!("j{}", cc), format!("j{}", negate_cc(&cc)))
                }
                FusedCond::Load { ptr, width } => {
                    self.emit_load_cond_flags(ptr, width);
                    ("jne".to_string(), "je".to_string())
                }
                FusedCond::Alu { op, a, b, rty } => {
                    self.emit_alu_flags(op, a, b, &rty);
                    ("jne".to_string(), "je".to_string())
                }
            }
        } else {
            self.test_val_flags(cond);
            ("jne".to_string(), "je".to_string())
        }
    }

    pub(super) fn emit_cond_jump(&mut self, block_id: BlockId, cond: ValueId, want_true: bool, label: &str) {
        let (tcc, fcc) = self.emit_cond_flags_pair(block_id, cond);
        self.jcc(if want_true { &tcc } else { &fcc }, label);
    }

    pub(super) fn gen_term(&mut self, block: &crate::ir::Block, next: Option<BlockId>) -> Result<(), String> {
        match &block.term {
            Terminator::Br(t) => {
                self.emit_phi_copies(block.id, *t);
                if next != Some(*t) {
                    let l = self.block_label(*t);
                    self.jmp(&l);
                }
            }
            Terminator::CondBr { cond, t, f } => {
                if *t == *f {
                    self.emit_phi_copies(block.id, *t);
                    if next != Some(*t) {
                        let l = self.block_label(*t);
                        self.jmp(&l);
                    }
                } else if next == Some(*t) {
                    let ft = self.edge_target(block.id, *f);
                    self.emit_cond_jump(block.id, *cond, false, &ft);
                    self.emit_phi_copies(block.id, *t);
                } else if next == Some(*f) {
                    let tt = self.edge_target(block.id, *t);
                    self.emit_cond_jump(block.id, *cond, true, &tt);
                    self.emit_phi_copies(block.id, *f);
                } else {
                    let tt = self.edge_target(block.id, *t);
                    let ft = self.edge_target(block.id, *f);
                    let (tcc, fcc) = self.emit_cond_flags_pair(block.id, *cond);
                    let _ = fcc;
                    self.jcc(&tcc, &tt);
                    self.jmp(&ft);
                }
            }
            Terminator::Switch { val, default, cases } => {
                let vty = self.val_ty_of(*val);
                let vsz = ty_size(&vty, self.ctx.model, self.ctx.structs);
                if vsz > self.ptr_sz {
                    // Wide switch value (__int128): match iff every chunk matches.
                    let mut tramps: Vec<(String, BlockId)> = Vec::new();
                    let chunks = chunks_of(vsz, self.ptr_sz);
                    let nch = chunks.len();
                    for (cv, tgt) in cases {
                        let tl = self.new_label("swcase");
                        let next_lbl = self.new_label("swnext");
                        for (ci, (off, w)) in chunks.iter().enumerate() {
                            self.emit("mov", *w, vec![self.home_off_op(*val, *off), Operand::Reg(Reg::RAX)]);
                            let chunk_bits = ((*cv as u128) >> (off * 8)) as i128;
                            self.load_imm(Reg::RCX, chunk_bits, *w);
                            self.emit("cmp", *w, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                            if ci + 1 < nch {
                                self.jcc("jne", &next_lbl);
                            } else {
                                self.jcc("je", &tl);
                            }
                        }
                        self.items.push(AsmItem::Label(next_lbl));
                        tramps.push((tl, *tgt));
                    }
                    let dl = self.new_label("swdef");
                    self.jmp(&dl);
                    tramps.push((dl, *default));
                    for (tl, tgt) in tramps {
                        self.items.push(AsmItem::Label(tl));
                        self.emit_phi_copies(block.id, tgt);
                        let l = self.block_label(tgt);
                        self.jmp(&l);
                    }
                    return Ok(());
                }
                self.load_val(*val, Reg::RAX, self.ptr_sz as u8);
                for (cv, tgt) in cases {
                    let tl = self.edge_target(block.id, *tgt);
                    if *cv >= i32::MIN as i128 && *cv <= i32::MAX as i128 {
                        self.emit("cmp", self.ptr_sz as u8, vec![Operand::Imm(*cv as i64), Operand::Reg(Reg::RAX)]);
                    } else {
                        self.load_imm(Reg::RCX, *cv, self.ptr_sz as u8);
                        self.emit("cmp", self.ptr_sz as u8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    }
                    self.jcc("je", &tl);
                }
                if next == Some(*default) {
                    self.emit_phi_copies(block.id, *default);
                } else {
                    let dl = self.edge_target(block.id, *default);
                    self.jmp(&dl);
                }
            }
            Terminator::Ret(v) => {
                self.emit_return_value(*v);
                self.epilogue();
            }
            Terminator::Unreachable => {
                self.emit("ud2", 0, vec![]);
            }
        }
        Ok(())
    }

    // ---- global address ----
    fn load_tls_addr(&mut self, name: &str, add: i64, dst: Reg) {
        // x86-64 TLS models. In a PIE (or non-PIC executable) locally
        // defined TLS symbols have a link-time-fixed offset from the thread
        // pointer (local-exec); extern symbols go through an IE GOT slot.
        // Shared-object PIC uses general-dynamic through __tls_get_addr.
        let shared_pic = self.ctx.opts.pic && !self.ctx.opts.pie;
        if !shared_pic && self.ctx.defined_here(name) {
            self.emit("mov", 8, vec![mem_seg(0x64, 0), Operand::Reg(dst)]);
            self.emit("add", 8, vec![Operand::ImmSym(name.to_string(), 0, RelocHint::Tpoff), Operand::Reg(dst)]);
        } else if !shared_pic {
            self.emit("mov", 8, vec![mem_sym(Some(Reg::RIP), name, 0, RelocHint::GotTpOff), Operand::Reg(dst)]);
            self.emit("add", 8, vec![mem_seg(0x64, 0), Operand::Reg(dst)]);
        } else {
            self.emit("lea", 8, vec![mem_sym(Some(Reg::RIP), name, 0, RelocHint::TlsGd), Operand::Reg(Reg::RDI)]);
            self.emit("call", 0, vec![Operand::Sym("__tls_get_addr".to_string(), 0, RelocHint::Plt)]);
            if dst != Reg::RAX {
                self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(dst)]);
            }
        }
        if add != 0 {
            if add >= i32::MIN as i64 && add <= i32::MAX as i64 {
                self.emit("add", 8, vec![Operand::Imm(add), Operand::Reg(dst)]);
            } else {
                let scratch = if dst == Reg::RCX { Reg::RDX } else { Reg::RCX };
                self.load_imm(scratch, add as i128, 8);
                self.emit("add", 8, vec![Operand::Reg(scratch), Operand::Reg(dst)]);
            }
        }
    }

    pub(super) fn load_global_addr(&mut self, name: &str, add: i64, dst: Reg) {
        if self.is64 && self.ctx.is_tls(name) {
            self.load_tls_addr(name, add, dst);
            return;
        }
        let local = self.ctx.defined_local(name);
        // Offsets outside i32 range cannot be a PC32 addend (linker
        // truncation error): materialize the base, then add the wrapped
        // 64-bit offset at runtime (movabs + add), matching C's
        // modulo-2^64 pointer arithmetic for absurd indices.
        let big = self.is64 && (add < i32::MIN as i64 || add > i32::MAX as i64);
        if self.is64 {
            if self.ctx.opts.pic && !local {
                self.emit("mov", 8, vec![mem_sym(Some(Reg::RIP), name, 0, RelocHint::GotPcRel), Operand::Reg(dst)]);
            } else if big {
                // Let the linker fold symbol+addend modulo 2^64. The sum may
                // be a small constant (e.g. _text - __START_KERNEL_map on a
                // kernel link) even when the addend alone exceeds i32.
                self.emit("mov", 8, vec![Operand::ImmSym(name.to_string(), add, RelocHint::None), Operand::Reg(dst)]);
                return;
            } else {
                self.emit("lea", 8, vec![mem_sym(Some(Reg::RIP), name, add, RelocHint::PcRel), Operand::Reg(dst)]);
                return;
            }
        } else {
            if self.ctx.opts.pic && !local {
                self.emit("mov", 4, vec![mem_sym(Some(Reg::RBX), name, 0, RelocHint::GotPcRel), Operand::Reg(dst)]);
            } else {
                self.emit("mov", 4, vec![Operand::ImmSym(name.to_string(), add, RelocHint::None), Operand::Reg(dst)]);
                return;
            }
        }
        if add != 0 {
            if big {
                let scratch = if dst == Reg::RCX { Reg::RDX } else { Reg::RCX };
                self.load_imm(scratch, add as i128, 8);
                self.emit("add", 8, vec![Operand::Reg(scratch), Operand::Reg(dst)]);
            } else {
                self.emit("add", self.ptr_sz as u8, vec![Operand::Imm(add), Operand::Reg(dst)]);
            }
        }
    }

    // ---- instruction dispatch ----
}

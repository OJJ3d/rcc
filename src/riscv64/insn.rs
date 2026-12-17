//! RISC-V instruction encoding for the integrated assembler.

use super::asm::{
    parse_expr_str, Assembler, Expr, FixKind, RelocMod, Target,
};
use super::isa::*;

struct MemOp {
    expr: Option<Expr>,
    base: u8,
}

fn parse_rm(s: &str) -> Option<u32> {
    Some(match s.trim().to_ascii_lowercase().as_str() {
        "rne" => 0,
        "rtz" => 1,
        "rdn" => 2,
        "rup" => 3,
        "rmm" => 4,
        "dyn" => 7,
        _ => return None,
    })
}

fn fence_bits(s: &str) -> Option<u32> {
    let mut v = 0u32;
    for ch in s.trim().chars() {
        v |= match ch {
            'i' => 8,
            'o' => 4,
            'r' => 2,
            'w' => 1,
            _ => return None,
        };
    }
    Some(v)
}

fn vreg(name: &str) -> Option<u8> {
    let t = name.trim();
    let rest = t.strip_prefix('v')?;
    if rest.is_empty() || !rest.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let v: u32 = rest.parse().ok()?;
    if v < 32 { Some(v as u8) } else { None }
}

fn rv_type(name: &str) -> Option<(u32, u32, u32)> {
    // (opcode, funct3, funct7)
    Some(match name {
        "add" => (OPCODE_OP, 0, 0x00),
        "sub" => (OPCODE_OP, 0, 0x20),
        "sll" => (OPCODE_OP, 1, 0x00),
        "slt" => (OPCODE_OP, 2, 0x00),
        "sltu" => (OPCODE_OP, 3, 0x00),
        "xor" => (OPCODE_OP, 4, 0x00),
        "srl" => (OPCODE_OP, 5, 0x00),
        "sra" => (OPCODE_OP, 5, 0x20),
        "or" => (OPCODE_OP, 6, 0x00),
        "and" => (OPCODE_OP, 7, 0x00),
        "addw" => (OPCODE_OP32, 0, 0x00),
        "subw" => (OPCODE_OP32, 0, 0x20),
        "sllw" => (OPCODE_OP32, 1, 0x00),
        "srlw" => (OPCODE_OP32, 5, 0x00),
        "sraw" => (OPCODE_OP32, 5, 0x20),
        "mul" => (OPCODE_OP, 0, 0x01),
        "mulh" => (OPCODE_OP, 1, 0x01),
        "mulhsu" => (OPCODE_OP, 2, 0x01),
        "mulhu" => (OPCODE_OP, 3, 0x01),
        "div" => (OPCODE_OP, 4, 0x01),
        "divu" => (OPCODE_OP, 5, 0x01),
        "rem" => (OPCODE_OP, 6, 0x01),
        "remu" => (OPCODE_OP, 7, 0x01),
        "mulw" => (OPCODE_OP32, 0, 0x01),
        "divw" => (OPCODE_OP32, 4, 0x01),
        "divuw" => (OPCODE_OP32, 5, 0x01),
        "remw" => (OPCODE_OP32, 6, 0x01),
        "remuw" => (OPCODE_OP32, 7, 0x01),
        _ => return None,
    })
}

impl Assembler {
    fn ierr(&self, msg: impl AsRef<str>) -> String {
        self.err(msg)
    }

    fn farg(&self, s: &str) -> Result<u8, String> {
        freg(s).ok_or_else(|| self.err(format!("bad fp register '{}'", s)))
    }
    fn xarg(&self, s: &str) -> Result<u8, String> {
        xreg(s).ok_or_else(|| self.err(format!("bad integer register '{}'", s)))
    }
    fn opt_rm(&self, ops: &[String], idx: usize, default: u32) -> Result<u32, String> {
        if ops.len() > idx {
            parse_rm(&ops[idx]).ok_or_else(|| self.err(format!("bad rounding mode '{}'", ops[idx])))
        } else {
            Ok(default)
        }
    }

    fn need_ops(&self, mnem: &str, ops: &[String], n: usize) -> Result<(), String> {
        if ops.len() != n {
            return Err(self.ierr(format!(
                "instruction '{}' expects {} operands, got {}",
                mnem,
                n,
                ops.len()
            )));
        }
        Ok(())
    }

    fn parse_expr_arg(&mut self, s: &str) -> Result<Expr, String> {
        parse_expr_str(s, &mut self.numlabels).map_err(|e| self.err(e))
    }

    fn eval_at(&self, e: &Expr, pc_sec: usize, pc_off: u64) -> Result<Target, String> {
        super::asm::eval_expr(e, &self.symbols, pc_sec, pc_off).map_err(|m| self.err(m))
    }

    fn const_at(&self, e: &Expr, pc_off: u64) -> Result<i64, String> {
        match self.eval_at(e, self.cur, pc_off)? {
            Target::Const(v) => Ok(v),
            _ => Err(self.err("expected a constant expression")),
        }
    }

    fn parse_mem(&mut self, s: &str) -> Result<Option<MemOp>, String> {
        let t = s.trim();
        if !t.ends_with(')') {
            return Ok(None);
        }
        let bytes = t.as_bytes();
        let mut depth = 0i32;
        let mut open = None;
        for i in (0..bytes.len()).rev() {
            match bytes[i] {
                b')' => depth += 1,
                b'(' => {
                    depth -= 1;
                    if depth == 0 {
                        open = Some(i);
                        break;
                    }
                }
                _ => {}
            }
        }
        let Some(oi) = open else { return Ok(None) };
        let inside = t[oi + 1..t.len() - 1].trim();
        let Some(base) = xreg(inside) else {
            return Ok(None);
        };
        let prefix = t[..oi].trim();
        let expr = if prefix.is_empty() {
            None
        } else {
            Some(self.parse_expr_arg(prefix)?)
        };
        Ok(Some(MemOp { expr, base }))
    }

    fn imm12_expr(&mut self, e: &Expr, is_store: bool, start: u64) -> Result<i32, String> {
        match e {
            Expr::Reloc(RelocMod::Lo, inner) => {
                let kind = if is_store { FixKind::Lo12S } else { FixKind::Lo12I };
                self.add_fixup(kind, (**inner).clone(), start, self.cur, start);
                Ok(0)
            }
            Expr::Reloc(RelocMod::PcrelLo, inner) => {
                let kind = if is_store { FixKind::PcrelLo12S } else { FixKind::PcrelLo12I };
                self.add_fixup(kind, (**inner).clone(), start, self.cur, start);
                Ok(0)
            }
            Expr::Reloc(RelocMod::TprelLo, inner) => {
                let kind = if is_store { FixKind::TprelLo12S } else { FixKind::TprelLo12I };
                self.add_fixup(kind, (**inner).clone(), start, self.cur, start);
                Ok(0)
            }
            Expr::Reloc(_, _) => Err(self.err("invalid relocation modifier for 12-bit immediate")),
            _ => {
                let v = self.const_at(e, start)?;
                if !(-2048..=2047).contains(&v) {
                    return Err(self.err(format!("12-bit immediate out of range: {}", v)));
                }
                Ok(v as i32)
            }
        }
    }

    fn mem_imm(&mut self, mem: &MemOp, is_store: bool, start: u64) -> Result<i32, String> {
        match &mem.expr {
            None => Ok(0),
            Some(e) => self.imm12_expr(e, is_store, start),
        }
    }

    fn emit_branch(&mut self, f3: u32, rs1: u8, rs2: u8, target: &Expr, start: u64) -> Result<(), String> {
        self.emit_word(b_type(OPCODE_BRANCH, f3, rs1, rs2, 0))?;
        self.add_fixup(FixKind::Branch, target.clone(), start, self.cur, start);
        Ok(())
    }

    fn emit_jal(&mut self, rd: u8, target: &Expr, start: u64) -> Result<(), String> {
        self.emit_word(j_type(OPCODE_JAL, rd, 0))?;
        self.add_fixup(FixKind::Jal, target.clone(), start, self.cur, start);
        Ok(())
    }

    fn emit_call_pseudo(&mut self, rd: u8, target: &Expr, start: u64) -> Result<(), String> {
        self.emit_word(u_type(OPCODE_AUIPC, rd, 0))?;
        self.emit_word(i_type(OPCODE_JALR, 0, rd, rd, 0))?;
        self.add_fixup(FixKind::CallPlt, target.clone(), start, self.cur, start);
        Ok(())
    }

    fn emit_la_pseudo(&mut self, rd: u8, target: &Expr, start: u64, got: bool) -> Result<(), String> {
        let id = self.la_counter;
        self.la_counter += 1;
        let lbl = format!(".Lrcc_la_{}", id);
        self.define_label(&lbl)?;
        self.emit_word(u_type(OPCODE_AUIPC, rd, 0))?;
        self.add_fixup(
            if got { FixKind::GotHi20 } else { FixKind::PcrelHi20 },
            target.clone(),
            start,
            self.cur,
            start,
        );
        if got {
            self.emit_word(i_type(OPCODE_LOAD, 3, rd, rd, 0))?;
        } else {
            self.emit_word(i_type(OPCODE_OP_IMM, 0, rd, rd, 0))?;
        }
        self.add_fixup(
            FixKind::PcrelLo12I,
            Expr::Sym(lbl),
            start + 4,
            self.cur,
            start + 4,
        );
        Ok(())
    }

    pub(super) fn encode_insn(&mut self, mnem: &str, ops: &[String], start: u64) -> Result<(), String> {
        if mnem.starts_with("c.") {
            return self.encode_compressed(mnem, ops, start);
        }
        // The shared lowering expands __builtin_prefetch to x86 prefetch
        // pseudo-instructions; on RISC-V (no Zicbop in the kernel march) they
        // are pure hints and can be dropped.
        if matches!(
            mnem,
            "prefetchnta" | "prefetcht0" | "prefetcht1" | "prefetcht2" | "prefetchw"
        ) {
            return Ok(());
        }
        // Atomically suffixed instructions (lr.w.aq, sc.d.rl, amoadd.d.aqrl, ...)
        if mnem.starts_with("amo") || mnem.starts_with("lr.") || mnem.starts_with("sc.") {
            if let Some(res) = self.try_encode_atomic(mnem, ops, start) {
                return res;
            }
        }
        // Floating-point instructions with dotted names.
        if let Some(res) = self.try_encode_fp(mnem, ops, start) {
            return res;
        }
        if let Some(res) = self.try_encode_vec(mnem, ops, start) {
            return res;
        }

        // R-type arithmetic/logic.
        if let Some((opcode, f3, f7)) = rv_type(mnem) {
            self.need_ops(mnem, ops, 3)?;
            let rd = xreg(&ops[0]).ok_or_else(|| self.err(format!("bad rd '{}'", ops[0])))?;
            let rs1 = xreg(&ops[1]).ok_or_else(|| self.err(format!("bad rs1 '{}'", ops[1])))?;
            if matches!(mnem, "sll" | "srl" | "sra" | "sllw" | "srlw" | "sraw") {
                if let Some(rs2) = xreg(&ops[2]) {
                    self.emit_word(r_type(opcode, f3, f7, rd, rs1, rs2))?;
                    return Ok(());
                }
                // GNU as accepts the register-shift mnemonic with an
                // immediate shift count as an alias for *i.
                let sh = self.cimm(&ops[2], start)?;
                let is_w = mnem.ends_with('w');
                let max = if is_w { 31 } else { 63 };
                if !(0..=max).contains(&sh) {
                    return Err(self.err(format!("shift amount out of range: {}", sh)));
                }
                let imm_opcode = if is_w { OPCODE_OP_IMM32 } else { OPCODE_OP_IMM };
                let (if3, hi) = if mnem.starts_with("sll") {
                    (1u32, 0i32)
                } else if mnem.starts_with("sra") {
                    (5u32, 0x400i32)
                } else {
                    (5u32, 0i32)
                };
                self.emit_word(i_type(imm_opcode, if3, rd, rs1, hi | sh as i32))?;
                return Ok(());
            }
            let imm_alias = match mnem {
                "add" => Some((OPCODE_OP_IMM, 0u32)),
                "and" => Some((OPCODE_OP_IMM, 7)),
                "or" => Some((OPCODE_OP_IMM, 6)),
                "xor" => Some((OPCODE_OP_IMM, 4)),
                "addw" => Some((OPCODE_OP_IMM32, 0)),
                _ => None,
            };
            if let Some((opc, f3i)) = imm_alias {
                if xreg(&ops[2]).is_none() {
                    let e = self.parse_expr_arg(&ops[2])?;
                    let imm = self.imm12_expr(&e, false, start)?;
                    self.emit_word(i_type(opc, f3i, rd, rs1, imm))?;
                    return Ok(());
                }
            }
            let rs2 = xreg(&ops[2]).ok_or_else(|| self.err(format!("bad rs2 '{}'", ops[2])))?;
            self.emit_word(r_type(opcode, f3, f7, rd, rs1, rs2))?;
            return Ok(());
        }

        match mnem {
            // Zbb bit-manipulation instructions (kernel uses these in
            // `.option arch,+zbb` inline asm and assembly routines).
            "clz" | "clzw" | "ctz" | "ctzw" | "cpop" | "cpopw" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad rs"))?;
                let (opc, imm) = match mnem {
                    "clz" => (OPCODE_OP_IMM, 0x600),
                    "clzw" => (OPCODE_OP_IMM32, 0x600),
                    "ctz" => (OPCODE_OP_IMM, 0x601),
                    "ctzw" => (OPCODE_OP_IMM32, 0x601),
                    "cpop" => (OPCODE_OP_IMM, 0x602),
                    _ => (OPCODE_OP_IMM32, 0x602),
                };
                self.emit_word(i_type(opc, 1, rd, rs, imm))?;
                Ok(())
            }
            "orc.b" | "rev8" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad rs"))?;
                let imm = if mnem == "orc.b" { 0x287 } else { 0x6b8 };
                self.emit_word(i_type(OPCODE_OP_IMM, 5, rd, rs, imm))?;
                Ok(())
            }
            "ror" | "rol" | "rorw" | "rolw" => {
                self.need_ops(mnem, ops, 3)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs1 = xreg(&ops[1]).ok_or_else(|| self.err("bad rs1"))?;
                let rs2 = xreg(&ops[2]).ok_or_else(|| self.err("bad rs2"))?;
                let opc = if mnem.ends_with('w') { OPCODE_OP32 } else { OPCODE_OP };
                let f3 = if mnem.starts_with("rol") { 1 } else { 5 };
                self.emit_word(r_type(opc, f3, 0x30, rd, rs1, rs2))?;
                Ok(())
            }
            "rori" | "roriw" => {
                self.need_ops(mnem, ops, 3)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs1 = xreg(&ops[1]).ok_or_else(|| self.err("bad rs1"))?;
                let sh = self.cimm(&ops[2], start)?;
                let is_w = mnem == "roriw";
                let max = if is_w { 31 } else { 63 };
                if !(0..=max).contains(&sh) {
                    return Err(self.err(format!("shift amount out of range: {}", sh)));
                }
                let opc = if is_w { OPCODE_OP_IMM32 } else { OPCODE_OP_IMM };
                self.emit_word(i_type(opc, 5, rd, rs1, 0x600 | sh as i32))?;
                Ok(())
            }
            "andn" | "orn" | "xnor" => {
                self.need_ops(mnem, ops, 3)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs1 = xreg(&ops[1]).ok_or_else(|| self.err("bad rs1"))?;
                let rs2 = xreg(&ops[2]).ok_or_else(|| self.err("bad rs2"))?;
                let f3 = match mnem {
                    "andn" => 7,
                    "orn" => 6,
                    _ => 4,
                };
                self.emit_word(r_type(OPCODE_OP, f3, 0x20, rd, rs1, rs2))?;
                Ok(())
            }
            "min" | "max" | "minu" | "maxu" => {
                self.need_ops(mnem, ops, 3)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs1 = xreg(&ops[1]).ok_or_else(|| self.err("bad rs1"))?;
                let rs2 = xreg(&ops[2]).ok_or_else(|| self.err("bad rs2"))?;
                let f3 = match mnem {
                    "min" => 4,
                    "minu" => 5,
                    "max" => 6,
                    _ => 7,
                };
                self.emit_word(r_type(OPCODE_OP, f3, 0x05, rd, rs1, rs2))?;
                Ok(())
            }
            "sh1add" | "sh2add" | "sh3add" | "sh1add.uw" | "sh2add.uw" | "sh3add.uw" => {
                self.need_ops(mnem, ops, 3)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs1 = xreg(&ops[1]).ok_or_else(|| self.err("bad rs1"))?;
                let rs2 = xreg(&ops[2]).ok_or_else(|| self.err("bad rs2"))?;
                let f3 = match mnem.split('.').next().unwrap() {
                    "sh1add" => 2,
                    "sh2add" => 4,
                    _ => 6,
                };
                let opc = if mnem.ends_with(".uw") { OPCODE_OP32 } else { OPCODE_OP };
                self.emit_word(r_type(opc, f3, 0x10, rd, rs1, rs2))?;
                Ok(())
            }
            "add.uw" => {
                self.need_ops(mnem, ops, 3)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs1 = xreg(&ops[1]).ok_or_else(|| self.err("bad rs1"))?;
                let rs2 = xreg(&ops[2]).ok_or_else(|| self.err("bad rs2"))?;
                self.emit_word(r_type(OPCODE_OP32, 0, 0x04, rd, rs1, rs2))?;
                Ok(())
            }
            "slli.uw" => {
                self.need_ops(mnem, ops, 3)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs1 = xreg(&ops[1]).ok_or_else(|| self.err("bad rs1"))?;
                let sh = self.cimm(&ops[2], start)?;
                if !(0..=63).contains(&sh) {
                    return Err(self.err(format!("shift amount out of range: {}", sh)));
                }
                self.emit_word(i_type(OPCODE_OP_IMM32, 1, rd, rs1, 0x80 | sh as i32))?;
                Ok(())
            }
            "nop" => {
                self.need_ops(mnem, ops, 0)?;
                self.emit_word(0x0000_0013)?;
                Ok(())
            }
            "ret" => {
                self.need_ops(mnem, ops, 0)?;
                self.emit_word(i_type(OPCODE_JALR, 0, 0, 1, 0))?;
                Ok(())
            }
            "jr" => {
                self.need_ops(mnem, ops, 1)?;
                let rs = xreg(&ops[0]).ok_or_else(|| self.err("bad jr register"))?;
                self.emit_word(i_type(OPCODE_JALR, 0, 0, rs, 0))?;
                Ok(())
            }
            "jalr" => {
                if ops.len() == 1 {
                    let rs = xreg(&ops[0]).ok_or_else(|| self.err("bad jalr register"))?;
                    self.emit_word(i_type(OPCODE_JALR, 0, 1, rs, 0))?;
                } else if ops.len() == 2 {
                    let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad jalr rd"))?;
                    if let Some(m) = self.parse_mem(&ops[1])? {
                        let imm = self.mem_imm(&m, false, start)?;
                        self.emit_word(i_type(OPCODE_JALR, 0, rd, m.base, imm))?;
                    } else {
                        let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad jalr rs1"))?;
                        self.emit_word(i_type(OPCODE_JALR, 0, rd, rs, 0))?;
                    }
                } else if ops.len() == 3 {
                    let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad jalr rd"))?;
                    let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad jalr rs1"))?;
                    let e = self.parse_expr_arg(&ops[2])?;
                    let imm = self.imm12_expr(&e, false, start)?;
                    self.emit_word(i_type(OPCODE_JALR, 0, rd, rs, imm))?;
                } else {
                    return Err(self.err("bad jalr operands"));
                }
                Ok(())
            }
            "j" => {
                self.need_ops(mnem, ops, 1)?;
                let e = self.parse_expr_arg(&ops[0])?;
                self.emit_jal(0, &e, start)
            }
            "jal" => {
                if ops.len() == 1 {
                    let e = self.parse_expr_arg(&ops[0])?;
                    self.emit_jal(1, &e, start)
                } else if ops.len() == 2 {
                    let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad jal rd"))?;
                    let e = self.parse_expr_arg(&ops[1])?;
                    self.emit_jal(rd, &e, start)
                } else {
                    Err(self.err("bad jal operands"))
                }
            }
            "call" => {
                if ops.len() == 1 {
                    let e = self.parse_expr_arg(&ops[0])?;
                    self.emit_call_pseudo(1, &e, start)
                } else if ops.len() == 2 {
                    let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad call rd"))?;
                    let e = self.parse_expr_arg(&ops[1])?;
                    self.emit_call_pseudo(rd, &e, start)
                } else {
                    Err(self.err("bad call operands"))
                }
            }
            "tail" => {
                self.need_ops(mnem, ops, 1)?;
                let e = self.parse_expr_arg(&ops[0])?;
                self.emit_call_pseudo(6, &e, start)
            }
            "mv" | "move" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad rs"))?;
                self.emit_word(i_type(OPCODE_OP_IMM, 0, rd, rs, 0))?;
                Ok(())
            }
            "not" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad rs"))?;
                self.emit_word(i_type(OPCODE_OP_IMM, 4, rd, rs, -1))?;
                Ok(())
            }
            "neg" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad rs"))?;
                self.emit_word(r_type(OPCODE_OP, 0, 0x20, rd, 0, rs))?;
                Ok(())
            }
            "negw" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad rs"))?;
                self.emit_word(r_type(OPCODE_OP32, 0, 0x20, rd, 0, rs))?;
                Ok(())
            }
            "sext.w" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad rs"))?;
                self.emit_word(i_type(OPCODE_OP_IMM32, 0, rd, rs, 0))?;
                Ok(())
            }
            "zext.b" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad rs"))?;
                self.emit_word(i_type(OPCODE_OP_IMM, 7, rd, rs, 255))?;
                Ok(())
            }
            "zext.h" | "zext.w" | "sext.b" | "sext.h" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad rs"))?;
                let (sh, right_f3) = match mnem {
                    "zext.h" => (48u32, 5u32),
                    "zext.w" => (32, 5),
                    "sext.b" => (56, 5),
                    _ => (48, 5),
                };
                let right_imm = if mnem == "sext.b" || mnem == "sext.h" {
                    (0x400 | sh) as i32
                } else {
                    sh as i32
                };
                self.emit_word(i_type(OPCODE_OP_IMM, 1, rd, rs, sh as i32))?;
                self.emit_word(i_type(OPCODE_OP_IMM, right_f3, rd, rd, right_imm))?;
                Ok(())
            }
            "seqz" | "snez" | "sltz" | "sgtz" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad rs"))?;
                let w = match mnem {
                    "seqz" => i_type(OPCODE_OP_IMM, 3, rd, rs, 1),
                    "snez" => r_type(OPCODE_OP, 3, 0, rd, 0, rs),
                    "sltz" => r_type(OPCODE_OP, 2, 0, rd, rs, 0),
                    _ => r_type(OPCODE_OP, 2, 0, rd, 0, rs),
                };
                self.emit_word(w)?;
                Ok(())
            }
            "li" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let e = self.parse_expr_arg(&ops[1])?;
                let t = self.eval_at(&e, self.cur, start)?;
                match t {
                    Target::Const(v) => {
                        for w in super::asm::li_encode(rd, v) {
                            self.emit_word(w)?;
                        }
                    }
                    Target::Sym { .. } => {
                        for _ in 0..11 {
                            self.emit_word(0)?;
                        }
                        self.add_fixup(FixKind::Li { rd, slots: 11 }, e, start, self.cur, start);
                    }
                    Target::Loc { .. } => {
                        return Err(self.err("li requires an absolute constant"));
                    }
                }
                Ok(())
            }
            "la" | "lla" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let e = self.parse_expr_arg(&ops[1])?;
                self.emit_la_pseudo(rd, &e, start, false)
            }
            "lga" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let e = self.parse_expr_arg(&ops[1])?;
                self.emit_la_pseudo(rd, &e, start, true)
            }
            "lui" | "auipc" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let e = self.parse_expr_arg(&ops[1])?;
                let opcode = if mnem == "lui" { OPCODE_LUI } else { OPCODE_AUIPC };
                let imm20: u32 = match &e {
                    Expr::Reloc(RelocMod::Hi, inner) => {
                        self.add_fixup(FixKind::Hi20, (**inner).clone(), start, self.cur, start);
                        0
                    }
                    Expr::Reloc(RelocMod::PcrelHi, inner) if mnem == "auipc" => {
                        self.add_fixup(FixKind::PcrelHi20, (**inner).clone(), start, self.cur, start);
                        0
                    }
                    Expr::Reloc(RelocMod::GotPcrelHi, inner) if mnem == "auipc" => {
                        self.add_fixup(FixKind::GotHi20, (**inner).clone(), start, self.cur, start);
                        0
                    }
                    Expr::Reloc(RelocMod::TprelHi, inner) => {
                        self.add_fixup(FixKind::TprelHi20, (**inner).clone(), start, self.cur, start);
                        0
                    }
                    Expr::Reloc(_, _) => {
                        return Err(self.err(format!(
                            "unsupported relocation modifier for {}",
                            mnem
                        )))
                    }
                    _ => (self.const_at(&e, start)? as u32) & 0xfffff,
                };
                self.emit_word(u_type(opcode, rd, imm20))?;
                Ok(())
            }
            "addi" | "slti" | "sltiu" | "xori" | "ori" | "andi" => {
                self.need_ops(mnem, ops, 3)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad rs1"))?;
                let f3 = match mnem {
                    "addi" => 0,
                    "slti" => 2,
                    "sltiu" => 3,
                    "xori" => 4,
                    "ori" => 6,
                    _ => 7,
                };
                let e = self.parse_expr_arg(&ops[2])?;
                let imm = self.imm12_expr(&e, false, start)?;
                self.emit_word(i_type(OPCODE_OP_IMM, f3, rd, rs, imm))?;
                Ok(())
            }
            "addiw" => {
                self.need_ops(mnem, ops, 3)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad rs1"))?;
                let e = self.parse_expr_arg(&ops[2])?;
                let imm = self.imm12_expr(&e, false, start)?;
                self.emit_word(i_type(OPCODE_OP_IMM32, 0, rd, rs, imm))?;
                Ok(())
            }
            "slli" | "srli" | "srai" | "slliw" | "srliw" | "sraiw" => {
                self.need_ops(mnem, ops, 3)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad rs1"))?;
                let e = self.parse_expr_arg(&ops[2])?;
                let sh = self.const_at(&e, start)?;
                let is_w = mnem.ends_with('w') && mnem.starts_with('s') && mnem != "slli" && mnem != "srli" && mnem != "srai";
                let max = if is_w { 31 } else { 63 };
                if !(0..=max).contains(&sh) {
                    return Err(self.err(format!("shift amount out of range: {}", sh)));
                }
                let opcode = if is_w { OPCODE_OP_IMM32 } else { OPCODE_OP_IMM };
                let (f3, hi) = match mnem {
                    "slli" | "slliw" => (1u32, 0i32),
                    "srli" | "srliw" => (5u32, 0i32),
                    _ => (5u32, 0x400i32),
                };
                self.emit_word(i_type(opcode, f3, rd, rs, hi | sh as i32))?;
                Ok(())
            }
            "lb" | "lh" | "lw" | "ld" | "lbu" | "lhu" | "lwu" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let f3 = match mnem {
                    "lb" => 0,
                    "lh" => 1,
                    "lw" => 2,
                    "ld" => 3,
                    "lbu" => 4,
                    "lhu" => 5,
                    _ => 6,
                };
                if let Some(m) = self.parse_mem(&ops[1])? {
                    let imm = self.mem_imm(&m, false, start)?;
                    self.emit_word(i_type(OPCODE_LOAD, f3, rd, m.base, imm))?;
                    return Ok(());
                }
                // GNU as pseudo: `lw rd, symbol` loads from an absolute
                // (PC-relative-addressed) symbol.
                let e = self.parse_expr_arg(&ops[1])?;
                let id = self.la_counter;
                self.la_counter += 1;
                let lbl = format!(".Lrcc_la_{}", id);
                self.define_label(&lbl)?;
                self.emit_word(u_type(OPCODE_AUIPC, rd, 0))?;
                self.add_fixup(FixKind::PcrelHi20, e, start, self.cur, start);
                self.emit_word(i_type(OPCODE_LOAD, f3, rd, rd, 0))?;
                self.add_fixup(
                    FixKind::PcrelLo12I,
                    Expr::Sym(lbl),
                    start + 4,
                    self.cur,
                    start + 4,
                );
                Ok(())
            }
            "sb" | "sh" | "sw" | "sd" => {
                self.need_ops(mnem, ops, 2)?;
                let rs2 = xreg(&ops[0]).ok_or_else(|| self.err("bad rs2"))?;
                let m = self
                    .parse_mem(&ops[1])?
                    .ok_or_else(|| self.err("expected memory operand"))?;
                let f3 = match mnem {
                    "sb" => 0,
                    "sh" => 1,
                    "sw" => 2,
                    _ => 3,
                };
                let imm = self.mem_imm(&m, true, start)?;
                self.emit_word(s_type(OPCODE_STORE, f3, m.base, rs2, imm))?;
                Ok(())
            }
            "beq" | "bne" | "blt" | "bge" | "bltu" | "bgeu" => {
                self.need_ops(mnem, ops, 3)?;
                let rs1 = xreg(&ops[0]).ok_or_else(|| self.err("bad rs1"))?;
                let rs2 = xreg(&ops[1]).ok_or_else(|| self.err("bad rs2"))?;
                let f3 = match mnem {
                    "beq" => 0,
                    "bne" => 1,
                    "blt" => 4,
                    "bge" => 5,
                    "bltu" => 6,
                    _ => 7,
                };
                let e = self.parse_expr_arg(&ops[2])?;
                self.emit_branch(f3, rs1, rs2, &e, start)
            }
            "beqz" | "bnez" | "blez" | "bgez" | "bltz" | "bgtz" => {
                self.need_ops(mnem, ops, 2)?;
                let rs = xreg(&ops[0]).ok_or_else(|| self.err("bad rs"))?;
                let e = self.parse_expr_arg(&ops[1])?;
                let (f3, a, b) = match mnem {
                    "beqz" => (0, rs, 0),
                    "bnez" => (1, rs, 0),
                    "blez" => (5, 0, rs), // bge zero, rs
                    "bgez" => (5, rs, 0),
                    "bltz" => (4, rs, 0),
                    _ => (4, 0, rs), // blt zero, rs
                };
                self.emit_branch(f3, a, b, &e, start)
            }
            "bgt" | "ble" | "bgtu" | "bleu" => {
                self.need_ops(mnem, ops, 3)?;
                let rs1 = xreg(&ops[0]).ok_or_else(|| self.err("bad rs1"))?;
                let rs2 = xreg(&ops[1]).ok_or_else(|| self.err("bad rs2"))?;
                let e = self.parse_expr_arg(&ops[2])?;
                let f3 = match mnem {
                    "bgt" => 4,  // blt rs2, rs1
                    "ble" => 5,  // bge rs2, rs1
                    "bgtu" => 6, // bltu rs2, rs1
                    _ => 7,      // bgeu rs2, rs1
                };
                self.emit_branch(f3, rs2, rs1, &e, start)
            }
            "fence" => {
                if ops.is_empty() {
                    self.emit_word(0x0ff0_000f)?;
                } else if ops.len() == 2 {
                    let p = fence_bits(&ops[0]).ok_or_else(|| self.err("bad fence pred"))?;
                    let s = fence_bits(&ops[1]).ok_or_else(|| self.err("bad fence succ"))?;
                    self.emit_word((p << 24) | (s << 20) | 0x0f)?;
                } else if ops.len() == 1 {
                    // e.g. fence with implicit? treat as iorw,arg
                    let s = fence_bits(&ops[0]).ok_or_else(|| self.err("bad fence operand"))?;
                    self.emit_word((0xf << 24) | (s << 20) | 0x0f)?;
                } else {
                    return Err(self.err("bad fence operands"));
                }
                Ok(())
            }
            "fence.tso" => {
                self.need_ops(mnem, ops, 0)?;
                self.emit_word(0x8330_000f)?;
                Ok(())
            }
            "fence.i" => {
                self.need_ops(mnem, ops, 0)?;
                self.emit_word(0x0000_100f)?;
                Ok(())
            }
            "ecall" => {
                self.need_ops(mnem, ops, 0)?;
                self.emit_word(0x0000_0073)?;
                Ok(())
            }
            "ebreak" => {
                self.need_ops(mnem, ops, 0)?;
                self.emit_word(0x0010_0073)?;
                Ok(())
            }
            "ud2" => {
                // x86 trap placeholder emitted by shared lowering for
                // __builtin_trap(); RISC-V trap is ebreak.
                self.emit_word(0x0010_0073)?;
                Ok(())
            }
            "mret" => {
                self.need_ops(mnem, ops, 0)?;
                self.emit_word(0x3020_0073)?;
                Ok(())
            }
            "sret" => {
                self.need_ops(mnem, ops, 0)?;
                self.emit_word(0x1020_0073)?;
                Ok(())
            }
            "uret" => {
                self.need_ops(mnem, ops, 0)?;
                self.emit_word(0x0020_0073)?;
                Ok(())
            }
            "wfi" => {
                self.need_ops(mnem, ops, 0)?;
                self.emit_word(0x1050_0073)?;
                Ok(())
            }
            "unimp" => {
                self.emit_word(0xc000_1073)?;
                Ok(())
            }
            "pause" => {
                self.emit_word(0x0100_000f)?;
                Ok(())
            }
            "sfence.vma" => {
                let rs1 = if ops.len() >= 1 {
                    xreg(&ops[0]).ok_or_else(|| self.err("bad rs1"))?
                } else {
                    0
                };
                let rs2 = if ops.len() >= 2 {
                    xreg(&ops[1]).ok_or_else(|| self.err("bad rs2"))?
                } else {
                    0
                };
                if ops.len() > 2 {
                    return Err(self.err("bad sfence.vma operands"));
                }
                self.emit_word(r_type(OPCODE_SYSTEM, 0, 0x09, 0, rs1, rs2))?;
                Ok(())
            }
            "csrrw" | "csrrs" | "csrrc" => {
                self.need_ops(mnem, ops, 3)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let csr = self.parse_csr_operand(&ops[1])?;
                let rs1 = xreg(&ops[2]).ok_or_else(|| self.err("bad rs1"))?;
                let f3 = match mnem {
                    "csrrw" => 1,
                    "csrrs" => 2,
                    _ => 3,
                };
                self.emit_word(i_type(OPCODE_SYSTEM, f3, rd, rs1, csr as i32))?;
                Ok(())
            }
            "csrrwi" | "csrrsi" | "csrrci" => {
                self.need_ops(mnem, ops, 3)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let csr = self.parse_csr_operand(&ops[1])?;
                let e = self.parse_expr_arg(&ops[2])?;
                let zimm = self.const_at(&e, start)?;
                if !(0..=31).contains(&zimm) {
                    return Err(self.err("csr immediate out of range"));
                }
                let f3 = match mnem {
                    "csrrwi" => 5,
                    "csrrsi" => 6,
                    _ => 7,
                };
                self.emit_word(i_type(OPCODE_SYSTEM, f3, rd, zimm as u8, csr as i32))?;
                Ok(())
            }
            "csrr" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let csr = self.parse_csr_operand(&ops[1])?;
                self.emit_word(i_type(OPCODE_SYSTEM, 2, rd, 0, csr as i32))?;
                Ok(())
            }
            "csrw" | "csrs" | "csrc" => {
                self.need_ops(mnem, ops, 2)?;
                let csr = self.parse_csr_operand(&ops[0])?;
                let rs = xreg(&ops[1]).ok_or_else(|| self.err("bad rs"))?;
                let f3 = match mnem {
                    "csrw" => 1,
                    "csrs" => 2,
                    _ => 3,
                };
                self.emit_word(i_type(OPCODE_SYSTEM, f3, 0, rs, csr as i32))?;
                Ok(())
            }
            "csrwi" | "csrsi" | "csrci" => {
                self.need_ops(mnem, ops, 2)?;
                let csr = self.parse_csr_operand(&ops[0])?;
                let e = self.parse_expr_arg(&ops[1])?;
                let zimm = self.const_at(&e, start)?;
                if !(0..=31).contains(&zimm) {
                    return Err(self.err("csr immediate out of range"));
                }
                let f3 = match mnem {
                    "csrwi" => 5,
                    "csrsi" => 6,
                    _ => 7,
                };
                self.emit_word(i_type(OPCODE_SYSTEM, f3, 0, zimm as u8, csr as i32))?;
                Ok(())
            }
            "rdcycle" | "rdtime" | "rdinstret" | "rdfcsr" => {
                self.need_ops(mnem, ops, 1)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let csr = match mnem {
                    "rdcycle" => 0xc00u16,
                    "rdtime" => 0xc01,
                    "rdinstret" => 0xc02,
                    _ => 0x003,
                };
                self.emit_word(i_type(OPCODE_SYSTEM, 2, rd, 0, csr as i32))?;
                Ok(())
            }
            "frcsr" | "frrm" | "frflags" => {
                self.need_ops(mnem, ops, 1)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let csr = match mnem {
                    "frcsr" => 0x003,
                    "frrm" => 0x002,
                    _ => 0x001,
                };
                self.emit_word(i_type(OPCODE_SYSTEM, 2, rd, 0, csr))?;
                Ok(())
            }
            "fscsr" | "fsrm" | "fsflags" => {
                let (csr, rs) = match mnem {
                    "fscsr" => (
                        0x003,
                        if ops.len() == 1 {
                            xreg(&ops[0]).ok_or_else(|| self.err("bad rs"))?
                        } else if ops.len() == 2 {
                            xreg(&ops[1]).ok_or_else(|| self.err("bad rs"))?
                        } else {
                            return Err(self.err("bad fscsr operands"));
                        },
                    ),
                    "fsrm" => (
                        0x002,
                        if ops.len() == 1 {
                            xreg(&ops[0]).ok_or_else(|| self.err("bad rs"))?
                        } else {
                            return Err(self.err("bad fsrm operands"));
                        },
                    ),
                    _ => (
                        0x001,
                        if ops.len() == 1 {
                            xreg(&ops[0]).ok_or_else(|| self.err("bad rs"))?
                        } else {
                            return Err(self.err("bad fsflags operands"));
                        },
                    ),
                };
                if mnem == "fscsr" && ops.len() == 2 {
                    // fscsr rd, rs
                    let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                    self.emit_word(i_type(OPCODE_SYSTEM, 1, rd, rs, csr))?;
                } else {
                    self.emit_word(i_type(OPCODE_SYSTEM, 1, 0, rs, csr))?;
                }
                Ok(())
            }
            _ => Err(self.err(format!("unrecognized instruction '{}'", mnem))),
        }
    }

    fn parse_csr_operand(&mut self, s: &str) -> Result<u16, String> {
        if let Some(v) = csr(s) {
            return Ok(v);
        }
        let e = self.parse_expr_arg(s)?;
        let v = self.const_at(&e, 0)?;
        if !(0..4096).contains(&v) {
            return Err(self.err(format!("bad CSR '{}'", s)));
        }
        Ok(v as u16)
    }

    fn try_encode_atomic(&mut self, mnem: &str, ops: &[String], start: u64) -> Option<Result<(), String>> {
        let parts: Vec<&str> = mnem.split('.').collect();
        if parts.len() < 2 {
            return None;
        }
        let base = parts[0];
        let width = parts[1];
        let mut aq = false;
        let mut rl = false;
        if parts.len() > 2 {
            for p in &parts[2..] {
                match *p {
                    "aq" => aq = true,
                    "rl" => rl = true,
                    "aqrl" => {
                        aq = true;
                        rl = true;
                    }
                    _ => return None,
                }
            }
        }
        let funct5: u32 = match base {
            "amoadd" => 0x00,
            "amoswap" => 0x01,
            "lr" => 0x02,
            "sc" => 0x03,
            "amoxor" => 0x04,
            "amoor" => 0x08,
            "amoand" => 0x0c,
            "amomin" => 0x10,
            "amomax" => 0x14,
            "amominu" => 0x18,
            "amomaxu" => 0x1c,
            _ => return None,
        };
        let is64 = match width {
            "w" => false,
            "d" => true,
            _ => return None,
        };
        let f3 = if is64 { 3u32 } else { 2u32 };
        let f7 = (funct5 << 2) | ((aq as u32) << 1) | (rl as u32);
        let res = (|| -> Result<(), String> {
            if base == "lr" {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let m = self
                    .parse_mem(&ops[1])?
                    .ok_or_else(|| self.err("expected (rs1)"))?;
                if m.expr.is_some() {
                    if self.mem_imm(&m, false, start)? != 0 {
                        return Err(self.err("lr offset must be zero"));
                    }
                }
                self.emit_word(r_type(OPCODE_AMO, f3, f7, rd, m.base, 0))?;
            } else if base == "sc" {
                self.need_ops(mnem, ops, 3)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs2 = xreg(&ops[1]).ok_or_else(|| self.err("bad rs2"))?;
                let m = self
                    .parse_mem(&ops[2])?
                    .ok_or_else(|| self.err("expected (rs1)"))?;
                if m.expr.is_some() {
                    if self.mem_imm(&m, false, start)? != 0 {
                        return Err(self.err("sc offset must be zero"));
                    }
                }
                self.emit_word(r_type(OPCODE_AMO, f3, f7, rd, m.base, rs2))?;
            } else {
                self.need_ops(mnem, ops, 3)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad rd"))?;
                let rs2 = xreg(&ops[1]).ok_or_else(|| self.err("bad rs2"))?;
                let m = self
                    .parse_mem(&ops[2])?
                    .ok_or_else(|| self.err("expected (rs1)"))?;
                if m.expr.is_some() {
                    if self.mem_imm(&m, false, start)? != 0 {
                        return Err(self.err("amo offset must be zero"));
                    }
                }
                self.emit_word(r_type(OPCODE_AMO, f3, f7, rd, m.base, rs2))?;
            }
            Ok(())
        })();
        Some(res)
    }

    fn parse_vtype(&mut self, toks: &[String]) -> Result<u32, String> {
        if toks.is_empty() {
            return Ok(0);
        }
        if toks.len() == 1 {
            let t = toks[0].trim().to_string();
            let known = matches!(
                t.to_ascii_lowercase().as_str(),
                "e8" | "e16" | "e32" | "e64" | "m1" | "m2" | "m4" | "m8"
                    | "mf8" | "mf4" | "mf2" | "ta" | "tu" | "ma" | "mu"
            );
            if !known {
                if let Ok(e) = self.parse_expr_arg(&t) {
                    if let Ok(Target::Const(v)) = self.eval_at(&e, self.cur, self.cur_pos()) {
                        return Ok(v as u32 & 0x7ff);
                    }
                }
            }
        }
        let mut sew: u32 = 0;
        let mut lmul: u32 = 0;
        let mut vta: u32 = 0;
        let mut vma: u32 = 0;
        for tok in toks {
            match tok.trim().to_ascii_lowercase().as_str() {
                "e8" => sew = 0,
                "e16" => sew = 1,
                "e32" => sew = 2,
                "e64" => sew = 3,
                "m1" => lmul = 0,
                "m2" => lmul = 1,
                "m4" => lmul = 2,
                "m8" => lmul = 3,
                "mf8" => lmul = 5,
                "mf4" => lmul = 6,
                "mf2" => lmul = 7,
                "ta" => vta = 1,
                "tu" => vta = 0,
                "ma" => vma = 1,
                "mu" => vma = 0,
                other => {
                    return Err(self.err(format!("bad vtype operand '{}'", other)));
                }
            }
        }
        Ok(lmul | (sew << 3) | (vta << 6) | (vma << 7))
    }

    fn try_encode_vec(&mut self, mnem: &str, ops: &[String], start: u64) -> Option<Result<(), String>> {
        let is_vset = matches!(mnem, "vsetvli" | "vsetvl" | "vsetivli");
        let is_ldst = mnem.starts_with("vle") || mnem.starts_with("vse");
        let is_alu = matches!(mnem, "vxor.vv" | "vmv.v.i");
        if !is_vset && !is_ldst && !is_alu {
            return None;
        }
        let res = (|| -> Result<(), String> {
            match mnem {
                "vsetvli" => {
                    if ops.len() < 3 {
                        return Err(self.err("vsetvli expects at least 3 operands"));
                    }
                    let rd = self.xarg(&ops[0])?;
                    let rs1 = self.xarg(&ops[1])?;
                    let vtype = self.parse_vtype(&ops[2..])?;
                    self.emit_word(
                        ((vtype & 0x7ff) << 20)
                            | ((rs1 as u32) << 15)
                            | (7 << 12)
                            | ((rd as u32) << 7)
                            | 0x57,
                    )?;
                }
                "vsetvl" => {
                    self.need_ops(mnem, ops, 3)?;
                    let rd = self.xarg(&ops[0])?;
                    let rs1 = self.xarg(&ops[1])?;
                    let rs2 = self.xarg(&ops[2])?;
                    self.emit_word(
                        0x8000_0000
                            | ((rs2 as u32) << 20)
                            | ((rs1 as u32) << 15)
                            | (7 << 12)
                            | ((rd as u32) << 7)
                            | 0x57,
                    )?;
                }
                "vsetivli" => {
                    if ops.len() < 3 {
                        return Err(self.err("vsetivli expects at least 3 operands"));
                    }
                    let rd = self.xarg(&ops[0])?;
                    let uimm = self.cimm(&ops[1], start)?;
                    if !(0..=31).contains(&uimm) {
                        return Err(self.err("vsetivli uimm out of range"));
                    }
                    let vtype = self.parse_vtype(&ops[2..])?;
                    self.emit_word(
                        0xC000_0000
                            | ((vtype & 0x3ff) << 20)
                            | ((uimm as u32 & 31) << 15)
                            | (7 << 12)
                            | ((rd as u32) << 7)
                            | 0x57,
                    )?;
                }
                "vxor.vv" => {
                    self.need_ops(mnem, ops, 3)?;
                    let vd = vreg(&ops[0]).ok_or_else(|| self.err("bad vd"))?;
                    let vs2 = vreg(&ops[1]).ok_or_else(|| self.err("bad vs2"))?;
                    let vs1 = vreg(&ops[2]).ok_or_else(|| self.err("bad vs1"))?;
                    self.emit_word(
                        (0x0b << 26)
                            | (1 << 25)
                            | ((vs2 as u32) << 20)
                            | ((vs1 as u32) << 15)
                            | ((vd as u32) << 7)
                            | 0x57,
                    )?;
                }
                "vmv.v.i" => {
                    self.need_ops(mnem, ops, 2)?;
                    let vd = vreg(&ops[0]).ok_or_else(|| self.err("bad vd"))?;
                    let imm = self.cimm(&ops[1], start)?;
                    if !(-16..=15).contains(&imm) {
                        return Err(self.err("vmv.v.i immediate out of range"));
                    }
                    self.emit_word(
                        (0x17 << 26)
                            | (1 << 25)
                            | (((imm as u32) & 0x1f) << 15)
                            | (3 << 12)
                            | ((vd as u32) << 7)
                            | 0x57,
                    )?;
                }
                _ => {
                    let (is_store, rest) = if let Some(r) = mnem.strip_prefix("vle") {
                        (false, r)
                    } else {
                        (true, mnem.strip_prefix("vse").unwrap())
                    };
                    let width_str = rest.strip_suffix(".v").ok_or_else(|| {
                        self.err(format!("unsupported vector mnemonic '{}'", mnem))
                    })?;
                    let width = match width_str {
                        "8" => 0u32,
                        "16" => 5,
                        "32" => 6,
                        "64" => 7,
                        _ => return Err(self.err(format!("unsupported vector width '{}'", width_str))),
                    };
                    self.need_ops(mnem, ops, 2)?;
                    let vd = vreg(&ops[0]).ok_or_else(|| self.err("bad vector register"))?;
                    let m = self
                        .parse_mem(&ops[1])?
                        .ok_or_else(|| self.err("expected memory operand"))?;
                    if let Some(e) = m.expr {
                        if self.const_at(&e, start)? != 0 {
                            return Err(self.err("vector load/store offset must be zero"));
                        }
                    }
                    let opc = if is_store { 0x27u32 } else { 0x07u32 };
                    self.emit_word(
                        (1 << 25)
                            | ((m.base as u32) << 15)
                            | (width << 12)
                            | ((vd as u32) << 7)
                            | opc,
                    )?;
                }
            }
            Ok(())
        })();
        Some(res)
    }

    fn try_encode_fp(&mut self, mnem: &str, ops: &[String], start: u64) -> Option<Result<(), String>> {
        // Only handle mnemonics that start with 'f' and are in the FP table.
        if !mnem.starts_with('f') {
            return None;
        }
        if matches!(
            mnem,
            "fence"
                | "fence.i"
                | "fence.tso"
                | "frcsr"
                | "fscsr"
                | "frrm"
                | "fsrm"
                | "frflags"
                | "fsflags"
        ) {
            return None;
        }
        let res = (|| -> Result<(), String> {
            // FP load/store
            match mnem {
                "flw" | "fld" => {
                    self.need_ops(mnem, ops, 2)?;
                    let fd = self.farg(&ops[0])?;
                    let m = self.parse_mem(&ops[1])?.ok_or_else(|| self.err("expected memory operand"))?;
                    let f3 = if mnem == "flw" { 2 } else { 3 };
                    let imm = self.mem_imm(&m, false, start)?;
                    self.emit_word(i_type(OPCODE_LOAD_FP, f3, fd, m.base, imm))?;
                    return Ok(());
                }
                "fsw" | "fsd" => {
                    self.need_ops(mnem, ops, 2)?;
                    let fs2 = self.farg(&ops[0])?;
                    let m = self.parse_mem(&ops[1])?.ok_or_else(|| self.err("expected memory operand"))?;
                    let f3 = if mnem == "fsw" { 2 } else { 3 };
                    let imm = self.mem_imm(&m, true, start)?;
                    self.emit_word(s_type(OPCODE_STORE_FP, f3, m.base, fs2, imm))?;
                    return Ok(());
                }
                _ => {}
            }
            // Explicitly dotted mov/convert names.
            match mnem {
                "fmv.x.w" | "fmv.x.s" => {
                    self.need_ops(mnem, ops, 2)?;
                    let rd = self.xarg(&ops[0])?;
                    let fs = self.farg(&ops[1])?;
                    self.emit_word(r_type(OPCODE_OP_FP, 0, 0x70, rd, fs, 0))?;
                    return Ok(());
                }
                "fmv.w.x" | "fmv.s.x" => {
                    self.need_ops(mnem, ops, 2)?;
                    let fd = self.farg(&ops[0])?;
                    let rs = self.xarg(&ops[1])?;
                    self.emit_word(r_type(OPCODE_OP_FP, 0, 0x78, fd, rs, 0))?;
                    return Ok(());
                }
                "fmv.x.d" => {
                    self.need_ops(mnem, ops, 2)?;
                    let rd = self.xarg(&ops[0])?;
                    let fs = self.farg(&ops[1])?;
                    self.emit_word(r_type(OPCODE_OP_FP, 0, 0x71, rd, fs, 0))?;
                    return Ok(());
                }
                "fmv.d.x" => {
                    self.need_ops(mnem, ops, 2)?;
                    let fd = self.farg(&ops[0])?;
                    let rs = self.xarg(&ops[1])?;
                    self.emit_word(r_type(OPCODE_OP_FP, 0, 0x79, fd, rs, 0))?;
                    return Ok(());
                }
                _ => {}
            }
            if mnem.starts_with("fcvt.") {
                let parts: Vec<&str> = mnem.split('.').collect();
                if parts.len() != 3 {
                    return Err(self.err(format!("bad fcvt mnemonic '{}'", mnem)));
                }
                let dst = parts[1];
                let src = parts[2];
                let int_formats = ["w", "wu", "l", "lu"];
                let fp_formats = ["s", "d"];
                if let Some(di) = int_formats.iter().position(|x| *x == dst) {
                    if !fp_formats.contains(&src) {
                        return Err(self.err(format!("bad fcvt '{}'", mnem)));
                    }
                    self.need_ops(mnem, ops, 2).or_else(|_| self.need_ops(mnem, ops, 3))?;
                    let rd = self.xarg(&ops[0])?;
                    let fs = self.farg(&ops[1])?;
                    let rm = self.opt_rm(ops, 2, 7)?;
                    let f7 = if src == "s" { 0x60 } else { 0x61 };
                    self.emit_word(r_type(OPCODE_OP_FP, rm, f7, rd, fs, di as u8))?;
                } else if let Some(di) = int_formats.iter().position(|x| *x == src) {
                    if !fp_formats.contains(&dst) {
                        return Err(self.err(format!("bad fcvt '{}'", mnem)));
                    }
                    self.need_ops(mnem, ops, 2).or_else(|_| self.need_ops(mnem, ops, 3))?;
                    let fd = self.farg(&ops[0])?;
                    let rs = self.xarg(&ops[1])?;
                    let default_rm = if dst == "d" && (di == 0 || di == 1) { 0 } else { 7 };
                    let rm = self.opt_rm(ops, 2, default_rm)?;
                    let f7 = if dst == "s" { 0x68 } else { 0x69 };
                    self.emit_word(r_type(OPCODE_OP_FP, rm, f7, fd, rs, di as u8))?;
                } else if dst == "s" && src == "d" {
                    self.need_ops(mnem, ops, 2).or_else(|_| self.need_ops(mnem, ops, 3))?;
                    let fd = self.farg(&ops[0])?;
                    let fs = self.farg(&ops[1])?;
                    let rm = self.opt_rm(ops, 2, 7)?;
                    self.emit_word(r_type(OPCODE_OP_FP, rm, 0x20, fd, fs, 1))?;
                } else if dst == "d" && src == "s" {
                    self.need_ops(mnem, ops, 2)?;
                    let fd = self.farg(&ops[0])?;
                    let fs = self.farg(&ops[1])?;
                    self.emit_word(r_type(OPCODE_OP_FP, 0, 0x21, fd, fs, 0))?;
                } else {
                    return Err(self.err(format!("bad fcvt mnemonic '{}'", mnem)));
                }
                return Ok(());
            }
            // Split mnemonic into stem + format suffix.
            let (stem, fmt) = if let Some(s) = mnem.strip_suffix(".s") {
                (s, 0u32)
            } else if let Some(s) = mnem.strip_suffix(".d") {
                (s, 1u32)
            } else {
                return Err(self.err(format!("unsupported fp mnemonic '{}'", mnem)));
            };
            match stem {
                "fadd" | "fsub" | "fmul" | "fdiv" | "fmin" | "fmax" | "fsgnj" | "fsgnjn" | "fsgnjx"
                | "feq" | "flt" | "fle" => {
                    let is_cmp = matches!(stem, "feq" | "flt" | "fle");
                    self.need_ops(mnem, ops, 3)?;
                    let rd = if is_cmp { self.xarg(&ops[0])? } else { self.farg(&ops[0])? };
                    let rs1 = self.farg(&ops[1])?;
                    let rs2 = self.farg(&ops[2])?;
                    let w = match stem {
                        "fadd" => r_type(OPCODE_OP_FP, 7, if fmt == 0 { 0x00 } else { 0x01 }, rd, rs1, rs2),
                        "fsub" => r_type(OPCODE_OP_FP, 7, if fmt == 0 { 0x04 } else { 0x05 }, rd, rs1, rs2),
                        "fmul" => r_type(OPCODE_OP_FP, 7, if fmt == 0 { 0x08 } else { 0x09 }, rd, rs1, rs2),
                        "fdiv" => r_type(OPCODE_OP_FP, 7, if fmt == 0 { 0x0c } else { 0x0d }, rd, rs1, rs2),
                        "fsgnj" => r_type(OPCODE_OP_FP, 0, if fmt == 0 { 0x10 } else { 0x11 }, rd, rs1, rs2),
                        "fsgnjn" => r_type(OPCODE_OP_FP, 1, if fmt == 0 { 0x10 } else { 0x11 }, rd, rs1, rs2),
                        "fsgnjx" => r_type(OPCODE_OP_FP, 2, if fmt == 0 { 0x10 } else { 0x11 }, rd, rs1, rs2),
                        "fmin" => r_type(OPCODE_OP_FP, 0, if fmt == 0 { 0x14 } else { 0x15 }, rd, rs1, rs2),
                        "fmax" => r_type(OPCODE_OP_FP, 1, if fmt == 0 { 0x14 } else { 0x15 }, rd, rs1, rs2),
                        "feq" => r_type(OPCODE_OP_FP, 2, if fmt == 0 { 0x50 } else { 0x51 }, rd, rs1, rs2),
                        "flt" => r_type(OPCODE_OP_FP, 1, if fmt == 0 { 0x50 } else { 0x51 }, rd, rs1, rs2),
                        _ => r_type(OPCODE_OP_FP, 0, if fmt == 0 { 0x50 } else { 0x51 }, rd, rs1, rs2),
                    };
                    self.emit_word(w)?;
                    Ok(())
                }
                "fsqrt" => {
                    self.need_ops(mnem, ops, 2)?;
                    let fd = self.farg(&ops[0])?;
                    let fs1 = self.farg(&ops[1])?;
                    let rm = self.opt_rm(ops, 2, 7)?;
                    let f7 = if fmt == 0 { 0x2c } else { 0x2d };
                    self.emit_word(r_type(OPCODE_OP_FP, rm, f7, fd, fs1, 0))?;
                    Ok(())
                }
                "fmadd" | "fmsub" | "fnmsub" | "fnmadd" => {
                    self.need_ops(mnem, ops, 4)?;
                    let fd = self.farg(&ops[0])?;
                    let fs1 = self.farg(&ops[1])?;
                    let fs2 = self.farg(&ops[2])?;
                    let fs3 = self.farg(&ops[3])?;
                    let rm = self.opt_rm(ops, 4, 7)?;
                    let opcode = match stem {
                        "fmadd" => OPCODE_MADD,
                        "fmsub" => OPCODE_MSUB,
                        "fnmsub" => OPCODE_NMSUB,
                        _ => OPCODE_NMADD,
                    };
                    self.emit_word(r4_type(opcode, rm, fd, fs1, fs2, fmt, fs3))?;
                    Ok(())
                }
                "fmv" | "fabs" | "fneg" => {
                    self.need_ops(mnem, ops, 2)?;
                    let fd = self.farg(&ops[0])?;
                    let fs = self.farg(&ops[1])?;
                    let (f3, f7) = match (stem, fmt) {
                        ("fmv", 0) => (0u32, 0x10u32),
                        ("fmv", _) => (0, 0x11),
                        ("fneg", 0) => (1, 0x10),
                        ("fneg", _) => (1, 0x11),
                        ("fabs", 0) => (2, 0x10),
                        _ => (2, 0x11),
                    };
                    self.emit_word(r_type(OPCODE_OP_FP, f3, f7, fd, fs, fs))?;
                    Ok(())
                }
                "fclass" => {
                    self.need_ops(mnem, ops, 2)?;
                    let rd = self.xarg(&ops[0])?;
                    let fs = self.farg(&ops[1])?;
                    let f7 = if fmt == 0 { 0x70 } else { 0x71 };
                    self.emit_word(r_type(OPCODE_OP_FP, 1, f7, rd, fs, 0))?;
                    Ok(())
                }
                _ => {
                    // fall through to the explicitly-dotted mov/class forms below
                    Err(self.err(format!("unsupported fp mnemonic '{}'", mnem)))
                }
            }
        })();
        Some(res)
    }

    fn cprime(&self, s: &str) -> Result<u8, String> {
        let r = xreg(s).ok_or_else(|| self.err(format!("bad compressed register '{}'", s)))?;
        if (8..=15).contains(&r) {
            Ok(r - 8)
        } else {
            Err(self.err(format!("register '{}' is not in x8-x15", s)))
        }
    }

    fn cimm(&mut self, s: &str, start: u64) -> Result<i64, String> {
        let e = self.parse_expr_arg(s)?;
        self.const_at(&e, start)
    }

    fn encode_compressed(&mut self, mnem: &str, ops: &[String], start: u64) -> Result<(), String> {
        let h: u16 = match mnem {
            "c.nop" => {
                self.need_ops(mnem, ops, 0)?;
                0x0001
            }
            "c.ebreak" => {
                self.need_ops(mnem, ops, 0)?;
                0x9002
            }
            "c.addi" | "c.addiw" | "c.li" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad compressed rd"))?;
                let imm = self.cimm(&ops[1], start)?;
                if !(-32..=31).contains(&imm) {
                    return Err(self.err("compressed immediate out of range"));
                }
                if (mnem == "c.addiw" || mnem == "c.li") && rd == 0 {
                    return Err(self.err("compressed rd must be nonzero"));
                }
                let f3: u16 = match mnem {
                    "c.addi" => 0,
                    "c.addiw" => 1,
                    _ => 2,
                };
                (f3 << 13)
                    | ((((imm as u32) >> 5) & 1) as u16) << 12
                    | ((rd as u16) << 7)
                    | ((((imm as u32) & 31) as u16) << 2)
                    | 1
            }
            "c.lui" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad compressed rd"))?;
                if rd == 0 || rd == 2 {
                    return Err(self.err("c.lui rd cannot be x0 or sp"));
                }
                let imm = self.cimm(&ops[1], start)?;
                if imm == 0 || imm % 0x1000 != 0 || imm < -0x8000 || imm > 0x7f000 {
                    return Err(self.err("c.lui immediate out of range"));
                }
                let nz = (imm >> 12) as i32;
                if !(-32..=31).contains(&nz) {
                    return Err(self.err("c.lui immediate out of range"));
                }
                let u = nz as u32;
                0x6000
                    | ((((u >> 5) & 1) as u16) << 12)
                    | ((rd as u16) << 7)
                    | (((u & 31) as u16) << 2)
                    | 1
            }
            "c.addi16sp" => {
                self.need_ops(mnem, ops, 2)?;
                if xreg(&ops[0]) != Some(2) {
                    return Err(self.err("c.addi16sp requires sp"));
                }
                let imm = self.cimm(&ops[1], start)?;
                if imm == 0 || imm % 16 != 0 || !(-512..=496).contains(&imm) {
                    return Err(self.err("c.addi16sp immediate out of range"));
                }
                let u = ((imm >> 4) as u32) & 0x3ff;
                0x6101
                    | ((((u >> 9) & 1) as u16) << 12)
                    | ((((u >> 4) & 1) as u16) << 6)
                    | ((((u >> 6) & 1) as u16) << 5)
                    | ((((u >> 7) & 3) as u16) << 3)
                    | ((((u >> 5) & 1) as u16) << 2)
            }
            "c.srli" | "c.srai" | "c.andi" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = self.cprime(&ops[0])?;
                let imm = self.cimm(&ops[1], start)?;
                let sub: u16 = match mnem {
                    "c.srli" => 0,
                    "c.srai" => 0x400,
                    _ => 0x800,
                };
                if mnem == "c.andi" {
                    if !(-32..=31).contains(&imm) {
                        return Err(self.err("c.andi immediate out of range"));
                    }
                } else if !(0..=63).contains(&imm) {
                    return Err(self.err("compressed shift amount out of range"));
                }
                let u = imm as u32;
                0x8001
                    | sub
                    | ((rd as u16) << 7)
                    | ((((u >> 5) & 1) as u16) << 12)
                    | (((u & 31) as u16) << 2)
            }
            "c.sub" | "c.xor" | "c.or" | "c.and" | "c.subw" | "c.addw" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = self.cprime(&ops[0])?;
                let rs2 = self.cprime(&ops[1])?;
                let (sel, w): (u16, u16) = match mnem {
                    "c.sub" => (0, 0),
                    "c.xor" => (1, 0),
                    "c.or" => (2, 0),
                    "c.and" => (3, 0),
                    "c.subw" => (0, 1),
                    _ => (1, 1),
                };
                0x8c01
                    | ((w as u16) << 12)
                    | ((rd as u16) << 7)
                    | (sel << 5)
                    | ((rs2 as u16) << 2)
            }
            "c.slli" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad compressed rd"))?;
                if rd == 0 {
                    return Err(self.err("c.slli rd must be nonzero"));
                }
                let imm = self.cimm(&ops[1], start)?;
                if !(0..=63).contains(&imm) {
                    return Err(self.err("c.slli shift out of range"));
                }
                let u = imm as u32;
                ((((u >> 5) & 1) as u16) << 12)
                    | ((rd as u16) << 7)
                    | (((u & 31) as u16) << 2)
                    | 0x0002
            }
            "c.jr" => {
                self.need_ops(mnem, ops, 1)?;
                let rs1 = xreg(&ops[0]).ok_or_else(|| self.err("bad c.jr rs1"))?;
                if rs1 == 0 {
                    return Err(self.err("c.jr rs1 must be nonzero"));
                }
                0x8002 | ((rs1 as u16) << 7)
            }
            "c.jalr" => {
                self.need_ops(mnem, ops, 1)?;
                let rs1 = xreg(&ops[0]).ok_or_else(|| self.err("bad c.jalr rs1"))?;
                if rs1 == 0 {
                    return Err(self.err("c.jalr rs1 must be nonzero"));
                }
                0x9002 | ((rs1 as u16) << 7)
            }
            "c.mv" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad c.mv rd"))?;
                let rs2 = xreg(&ops[1]).ok_or_else(|| self.err("bad c.mv rs2"))?;
                if rd == 0 || rs2 == 0 {
                    return Err(self.err("c.mv requires nonzero registers"));
                }
                0x8002 | ((rd as u16) << 7) | ((rs2 as u16) << 2)
            }
            "c.add" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad c.add rd"))?;
                let rs2 = xreg(&ops[1]).ok_or_else(|| self.err("bad c.add rs2"))?;
                if rs2 == 0 {
                    return Err(self.err("c.add rs2 must be nonzero"));
                }
                0x9002 | ((rd as u16) << 7) | ((rs2 as u16) << 2)
            }
            "c.j" => {
                self.need_ops(mnem, ops, 1)?;
                let e = self.parse_expr_arg(&ops[0])?;
                self.emit_half(0xa001)?;
                self.add_fixup(FixKind::CJ, e, start, self.cur, start);
                return Ok(());
            }
            "c.beqz" | "c.bnez" => {
                self.need_ops(mnem, ops, 2)?;
                let rs1 = self.cprime(&ops[0])?;
                let e = self.parse_expr_arg(&ops[1])?;
                let base: u16 = if mnem == "c.beqz" { 0xc001 } else { 0xe001 };
                self.emit_half(base | ((rs1 as u16) << 7))?;
                self.add_fixup(FixKind::CBranch, e, start, self.cur, start);
                return Ok(());
            }
            "c.addi4spn" => {
                self.need_ops(mnem, ops, 3)?;
                let rd = self.cprime(&ops[0])?;
                if xreg(&ops[1]) != Some(2) {
                    return Err(self.err("c.addi4spn requires sp"));
                }
                let imm = self.cimm(&ops[2], start)?;
                if imm <= 0 || imm % 4 != 0 || imm > 1020 {
                    return Err(self.err("c.addi4spn immediate out of range"));
                }
                let u = imm as u32;
                ((((u >> 4) & 3) << 11)
                    | (((u >> 6) & 15) << 7)
                    | (((u >> 2) & 1) << 6)
                    | (((u >> 3) & 1) << 5)
                    | ((rd as u32) << 2)) as u16
            }
            "c.lw" | "c.ld" | "c.sw" | "c.sd" | "c.fld" | "c.fsd" => {
                self.need_ops(mnem, ops, 2)?;
                let is_store = mnem == "c.sw" || mnem == "c.sd" || mnem == "c.fsd";
                let m = self
                    .parse_mem(&ops[1])?
                    .ok_or_else(|| self.err("expected memory operand"))?;
                if let Some(e) = &m.expr {
                    let v = self.const_at(e, start)?;
                    let f3: u16 = match mnem {
                        "c.fld" => 1,
                        "c.lw" => 2,
                        "c.ld" => 3,
                        "c.fsd" => 5,
                        "c.sw" => 6,
                        _ => 7,
                    };
                    let is_word = mnem == "c.lw" || mnem == "c.sw";
                    let max = if is_word { 124 } else { 248 };
                    let step = if is_word { 4 } else { 8 };
                    if v < 0 || v > max || v % step != 0 {
                        return Err(self.err("compressed load/store offset out of range"));
                    }
                    let mut w: u16 = (f3 << 13) | ((m.base as u16 >> 3) << 7) | 0;
                    let u = v as u32;
                    if is_store {
                        let r = self.cprime(&ops[0])?;
                        w |= (r as u16) << 2;
                    } else {
                        let r = self.cprime(&ops[0])?;
                        w |= (r as u16) << 2;
                    }
                    if is_word {
                        w |= ((((u >> 3) & 7) as u16) << 10)
                            | ((((u >> 2) & 1) as u16) << 6)
                            | ((((u >> 6) & 1) as u16) << 5);
                    } else {
                        w |= ((((u >> 3) & 7) as u16) << 10)
                            | ((((u >> 6) & 3) as u16) << 5);
                    }
                    if !(8..=15).contains(&m.base) {
                        return Err(self.err("compressed base register must be x8-x15"));
                    }
                    w
                } else {
                    return Err(self.err("compressed load/store requires displacement(base)"));
                }
            }
            "c.lwsp" | "c.ldsp" | "c.fldsp" => {
                self.need_ops(mnem, ops, 2)?;
                let rd = xreg(&ops[0]).ok_or_else(|| self.err("bad compressed rd"))?;
                if rd == 0 {
                    return Err(self.err("compressed sp load rd must be nonzero"));
                }
                let m = self
                    .parse_mem(&ops[1])?
                    .ok_or_else(|| self.err("expected (sp)"))?;
                if m.base != 2 {
                    return Err(self.err("compressed sp load requires (sp)"));
                }
                let v = match &m.expr {
                    None => 0,
                    Some(e) => self.const_at(e, start)?,
                };
                let (f3, is_word, max) = match mnem {
                    "c.fldsp" => (1u16, false, 504),
                    "c.lwsp" => (2, true, 252),
                    _ => (3, false, 504),
                };
                let step = if is_word { 4 } else { 8 };
                if v < 0 || v > max || v % step != 0 {
                    return Err(self.err("compressed sp load offset out of range"));
                }
                let u = v as u32;
                let offbits: u16 = if is_word {
                    ((((u >> 5) & 1) as u16) << 12)
                        | ((((u >> 2) & 7) as u16) << 4)
                        | ((((u >> 6) & 3) as u16) << 2)
                } else {
                    ((((u >> 5) & 1) as u16) << 12)
                        | ((((u >> 3) & 3) as u16) << 5)
                        | ((((u >> 6) & 7) as u16) << 2)
                };
                (f3 << 13) | ((rd as u16) << 7) | offbits | 2
            }
            "c.swsp" | "c.sdsp" | "c.fsdsp" => {
                self.need_ops(mnem, ops, 2)?;
                let rs2 = xreg(&ops[0]).ok_or_else(|| self.err("bad compressed rs2"))?;
                let m = self
                    .parse_mem(&ops[1])?
                    .ok_or_else(|| self.err("expected (sp)"))?;
                if m.base != 2 {
                    return Err(self.err("compressed sp store requires (sp)"));
                }
                let v = match &m.expr {
                    None => 0,
                    Some(e) => self.const_at(e, start)?,
                };
                let (f3, is_word, max) = match mnem {
                    "c.fsdsp" => (5u16, false, 504),
                    "c.swsp" => (6, true, 252),
                    _ => (7, false, 504),
                };
                let step = if is_word { 4 } else { 8 };
                if v < 0 || v > max || v % step != 0 {
                    return Err(self.err("compressed sp store offset out of range"));
                }
                let u = v as u32;
                let offbits: u16 = if is_word {
                    ((((u >> 2) & 15) as u16) << 9)
                        | ((((u >> 6) & 3) as u16) << 7)
                } else {
                    ((((u >> 3) & 7) as u16) << 10)
                        | ((((u >> 6) & 7) as u16) << 7)
                };
                (f3 << 13) | offbits | ((rs2 as u16) << 2) | 2
            }
            _ => return Err(self.err(format!("unsupported compressed instruction '{}'", mnem))),
        };
        self.emit_half(h)
    }
}

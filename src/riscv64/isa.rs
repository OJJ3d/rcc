//! RISC-V RV64 ISA helpers: register names, CSR numbers, and raw encoders.
//! Shared by the integrated assembler and its unit tests.

pub const OPCODE_LUI: u32 = 0x37;
pub const OPCODE_AUIPC: u32 = 0x17;
pub const OPCODE_JAL: u32 = 0x6f;
pub const OPCODE_JALR: u32 = 0x67;
pub const OPCODE_BRANCH: u32 = 0x63;
pub const OPCODE_LOAD: u32 = 0x03;
pub const OPCODE_STORE: u32 = 0x23;
pub const OPCODE_OP_IMM: u32 = 0x13;
pub const OPCODE_OP_IMM32: u32 = 0x1b;
pub const OPCODE_OP: u32 = 0x33;
pub const OPCODE_OP32: u32 = 0x3b;
pub const OPCODE_MISC_MEM: u32 = 0x0f;
pub const OPCODE_SYSTEM: u32 = 0x73;
pub const OPCODE_AMO: u32 = 0x2f;
pub const OPCODE_LOAD_FP: u32 = 0x07;
pub const OPCODE_STORE_FP: u32 = 0x27;
pub const OPCODE_OP_FP: u32 = 0x53;
pub const OPCODE_MADD: u32 = 0x43;
pub const OPCODE_MSUB: u32 = 0x47;
pub const OPCODE_NMSUB: u32 = 0x4b;
pub const OPCODE_NMADD: u32 = 0x4f;

#[inline]
pub fn r_type(opcode: u32, f3: u32, f7: u32, rd: u8, rs1: u8, rs2: u8) -> u32 {
    ((f7 & 0x7f) << 25)
        | ((rs2 as u32 & 31) << 20)
        | ((rs1 as u32 & 31) << 15)
        | ((f3 & 7) << 12)
        | ((rd as u32 & 31) << 7)
        | (opcode & 0x7f)
}

#[inline]
pub fn r4_type(opcode: u32, rm: u32, rd: u8, rs1: u8, rs2: u8, fmt: u32, rs3: u8) -> u32 {
    ((rs3 as u32 & 31) << 27)
        | ((fmt & 3) << 25)
        | ((rs2 as u32 & 31) << 20)
        | ((rs1 as u32 & 31) << 15)
        | ((rm & 7) << 12)
        | ((rd as u32 & 31) << 7)
        | (opcode & 0x7f)
}

#[inline]
pub fn i_type(opcode: u32, f3: u32, rd: u8, rs1: u8, imm: i32) -> u32 {
    (((imm as u32) & 0xfff) << 20)
        | ((rs1 as u32 & 31) << 15)
        | ((f3 & 7) << 12)
        | ((rd as u32 & 31) << 7)
        | (opcode & 0x7f)
}

#[inline]
pub fn s_type(opcode: u32, f3: u32, rs1: u8, rs2: u8, imm: i32) -> u32 {
    let u = imm as u32;
    (((u >> 5) & 0x7f) << 25)
        | ((rs2 as u32 & 31) << 20)
        | ((rs1 as u32 & 31) << 15)
        | ((f3 & 7) << 12)
        | ((u & 0x1f) << 7)
        | (opcode & 0x7f)
}

/// B-type: imm is a signed byte offset, must be even and fit in [-4096, 4094].
#[inline]
pub fn b_type(opcode: u32, f3: u32, rs1: u8, rs2: u8, imm: i32) -> u32 {
    let u = imm as u32;
    let b12 = (u >> 12) & 1;
    let b11 = (u >> 11) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0xf;
    (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 as u32 & 31) << 20)
        | ((rs1 as u32 & 31) << 15)
        | ((f3 & 7) << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | (opcode & 0x7f)
}

/// U-type: imm20 is the 20-bit upper immediate placed in bits 31:12.
#[inline]
pub fn u_type(opcode: u32, rd: u8, imm20: u32) -> u32 {
    ((imm20 & 0xfffff) << 12) | ((rd as u32 & 31) << 7) | (opcode & 0x7f)
}

/// J-type: imm is a signed byte offset, must be even and fit in 21 signed bits.
#[inline]
pub fn j_type(opcode: u32, rd: u8, imm: i32) -> u32 {
    let u = imm as u32;
    let b20 = (u >> 20) & 1;
    let b10_1 = (u >> 1) & 0x3ff;
    let b11 = (u >> 11) & 1;
    let b19_12 = (u >> 12) & 0xff;
    (b20 << 31)
        | (b10_1 << 21)
        | (b11 << 20)
        | (b19_12 << 12)
        | ((rd as u32 & 31) << 7)
        | (opcode & 0x7f)
}

/// Parse an integer register name (x0..x31 or ABI mnemonic).
pub fn xreg(name: &str) -> Option<u8> {
    let n = name.trim();
    if let Some(rest) = n.strip_prefix('x') {
        if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()) {
            let v: u32 = rest.parse().ok()?;
            if v < 32 {
                return Some(v as u8);
            }
        }
    }
    Some(match n {
        "zero" => 0,
        "ra" => 1,
        "sp" => 2,
        "gp" => 3,
        "tp" => 4,
        "t0" => 5,
        "t1" => 6,
        "t2" => 7,
        "s0" | "fp" => 8,
        "s1" => 9,
        "a0" => 10,
        "a1" => 11,
        "a2" => 12,
        "a3" => 13,
        "a4" => 14,
        "a5" => 15,
        "a6" => 16,
        "a7" => 17,
        "s2" => 18,
        "s3" => 19,
        "s4" => 20,
        "s5" => 21,
        "s6" => 22,
        "s7" => 23,
        "s8" => 24,
        "s9" => 25,
        "s10" => 26,
        "s11" => 27,
        "t3" => 28,
        "t4" => 29,
        "t5" => 30,
        "t6" => 31,
        _ => return None,
    })
}

pub fn xreg_name(n: u8) -> &'static str {
    const NAMES: [&str; 32] = [
        "zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2", "a3",
        "a4", "a5", "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11",
        "t3", "t4", "t5", "t6",
    ];
    NAMES[(n & 31) as usize]
}

/// Parse a floating-point register name (f0..f31 or ABI mnemonic).
pub fn freg(name: &str) -> Option<u8> {
    let n = name.trim();
    if let Some(rest) = n.strip_prefix('f') {
        if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()) {
            let v: u32 = rest.parse().ok()?;
            if v < 32 {
                return Some(v as u8);
            }
        }
    }
    Some(match n {
        "ft0" => 0,
        "ft1" => 1,
        "ft2" => 2,
        "ft3" => 3,
        "ft4" => 4,
        "ft5" => 5,
        "ft6" => 6,
        "ft7" => 7,
        "fs0" => 8,
        "fs1" => 9,
        "fa0" => 10,
        "fa1" => 11,
        "fa2" => 12,
        "fa3" => 13,
        "fa4" => 14,
        "fa5" => 15,
        "fa6" => 16,
        "fa7" => 17,
        "fs2" => 18,
        "fs3" => 19,
        "fs4" => 20,
        "fs5" => 21,
        "fs6" => 22,
        "fs7" => 23,
        "fs8" => 24,
        "fs9" => 25,
        "fs10" => 26,
        "fs11" => 27,
        "ft8" => 28,
        "ft9" => 29,
        "ft10" => 30,
        "ft11" => 31,
        _ => return None,
    })
}

pub fn csr(name: &str) -> Option<u16> {
    let n = name.trim().to_ascii_lowercase();
    if let Some(hex) = n.strip_prefix("0x") {
        return u16::from_str_radix(hex, 16).ok().filter(|v| *v < 4096);
    }
    if n.bytes().all(|b| b.is_ascii_digit()) && !n.is_empty() {
        return n.parse::<u16>().ok().filter(|v| *v < 4096);
    }
    Some(match n.as_str() {
        "fflags" => 0x001,
        "frm" => 0x002,
        "fcsr" => 0x003,
        "unimp" => 0xc00, // placeholder, not a real CSR
        "sstatus" => 0x100,
        "sedeleg" => 0x102,
        "sideleg" => 0x103,
        "sie" => 0x104,
        "stvec" => 0x105,
        "scounteren" => 0x106,
        "senvcfg" => 0x10a,
        "sstateen0" => 0x10c,
        "sstateen1" => 0x10d,
        "sstateen2" => 0x10e,
        "sstateen3" => 0x10f,
        "scountinhibit" => 0x120,
        "sscratch" => 0x140,
        "sepc" => 0x141,
        "scause" => 0x142,
        "stval" => 0x143,
        "sip" => 0x144,
        "stimecmp" => 0x14d,
        "siselect" => 0x150,
        "sireg" => 0x151,
        "stopei" => 0x152,
        "stopi" => 0x15c,
        "satp" => 0x180,
        "srmcfg" => 0x181,
        "scontext" => 0x5a8,
        "mstatus" => 0x300,
        "misa" => 0x301,
        "medeleg" => 0x302,
        "mideleg" => 0x303,
        "mie" => 0x304,
        "mtvec" => 0x305,
        "mcounteren" => 0x306,
        "mstateen0" => 0x30c,
        "mstateen1" => 0x30d,
        "mstateen2" => 0x30e,
        "mstateen3" => 0x30f,
        "menvcfg" => 0x30a,
        "menvcfgh" => 0x31a,
        "mstatush" => 0x310,
        "mseccfg" => 0x747,
        "mseccfgh" => 0x757,
        "mcountinhibit" => 0x320,
        "mhpmevent3" => 0x323,
        "mscratch" => 0x340,
        "mepc" => 0x341,
        "mcause" => 0x342,
        "mtval" => 0x343,
        "mip" => 0x344,
        "mtinst" => 0x34a,
        "mtval2" => 0x34b,
        "mcycle" => 0xb00,
        "minstret" => 0xb02,
        "pmpcfg0" => 0x3a0,
        "pmpcfg1" => 0x3a1,
        "pmpcfg2" => 0x3a2,
        "pmpcfg3" => 0x3a3,
        "pmpcfg4" => 0x3a4,
        "pmpcfg5" => 0x3a5,
        "pmpcfg6" => 0x3a6,
        "pmpcfg7" => 0x3a7,
        "pmpcfg8" => 0x3a8,
        "pmpcfg9" => 0x3a9,
        "pmpcfg10" => 0x3aa,
        "pmpcfg11" => 0x3ab,
        "pmpcfg12" => 0x3ac,
        "pmpcfg13" => 0x3ad,
        "pmpcfg14" => 0x3ae,
        "pmpcfg15" => 0x3af,
        "tselect" => 0x7a0,
        "tdata1" => 0x7a1,
        "tdata2" => 0x7a2,
        "tdata3" => 0x7a3,
        "tinfo" => 0x7a4,
        "tcontrol" => 0x7a5,
        "mcontext" => 0x7a8,
        "dcsr" => 0x7b0,
        "dpc" => 0x7b1,
        "dscratch0" => 0x7b2,
        "dscratch1" => 0x7b3,
        "cycle" => 0xc00,
        "time" => 0xc01,
        "instret" => 0xc02,
        "vlenb" => 0xc22,
        "mconfigptr" => 0xf15,
        "mvendorid" => 0xf11,
        "marchid" => 0xf12,
        "mimpid" => 0xf13,
        "mhartid" => 0xf14,
        _ => {
            // pmpaddr0..pmpaddr63
            if let Some(rest) = n.strip_prefix("pmpaddr") {
                if let Ok(k) = rest.parse::<u16>() {
                    if k < 64 {
                        return Some(0x3b0 + k);
                    }
                }
            }
            if let Some(rest) = n.strip_prefix("mhpmcounter") {
                if let Ok(k) = rest.parse::<u16>() {
                    if (3..32).contains(&k) {
                        return Some(0xb00 + k);
                    }
                }
            }
            if let Some(rest) = n.strip_prefix("mhpmevent") {
                if let Ok(k) = rest.parse::<u16>() {
                    if (3..32).contains(&k) {
                        return Some(0x320 + k);
                    }
                }
            }
            if let Some(rest) = n.strip_prefix("hpmcounter") {
                if let Ok(k) = rest.parse::<u16>() {
                    if (3..32).contains(&k) {
                        return Some(0xc00 + k);
                    }
                }
            }
            return None;
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encodings_match_gnu_as() {
        // Expected words extracted from riscv64-linux-gnu-as encodings.
        assert_eq!(r_type(OPCODE_OP, 0, 0x00, 10, 11, 12), 0x00c58533); // add a0,a1,a2
        assert_eq!(r_type(OPCODE_OP, 0, 0x20, 10, 11, 12), 0x40c58533); // sub
        assert_eq!(r_type(OPCODE_OP, 1, 0x00, 10, 11, 12), 0x00c59533); // sll
        assert_eq!(r_type(OPCODE_OP, 5, 0x20, 10, 11, 12), 0x40c5d533); // sra
        assert_eq!(r_type(OPCODE_OP32, 0, 0x20, 10, 11, 12), 0x40c5853b); // subw
        assert_eq!(r_type(OPCODE_OP, 0, 0x01, 10, 11, 12), 0x02c58533); // mul
        assert_eq!(r_type(OPCODE_OP, 4, 0x01, 10, 11, 12), 0x02c5c533); // div
        assert_eq!(r_type(OPCODE_OP32, 5, 0x01, 10, 11, 12), 0x02c5d53b); // divuw
        assert_eq!(i_type(OPCODE_OP_IMM, 0, 10, 11, -123), 0xf8558513); // addi
        assert_eq!(i_type(OPCODE_OP_IMM, 1, 10, 11, 37), 0x02559513); // slli
        assert_eq!(i_type(OPCODE_OP_IMM32, 0, 10, 11, -123), 0xf855851b); // addiw
        assert_eq!(i_type(OPCODE_LOAD, 2, 10, 11, -123), 0xf855a503); // lw
        assert_eq!(i_type(OPCODE_LOAD, 3, 10, 11, -123), 0xf855b503); // ld
        assert_eq!(i_type(OPCODE_LOAD, 6, 10, 11, -123), 0xf855e503); // lwu
        assert_eq!(s_type(OPCODE_STORE, 3, 11, 10, -123), 0xf8a5b2a3); // sd
        assert_eq!(s_type(OPCODE_STORE, 0, 11, 10, -123), 0xf8a582a3); // sb
        assert_eq!(i_type(OPCODE_JALR, 0, 10, 11, -123), 0xf8558567); // jalr
        assert_eq!(u_type(OPCODE_LUI, 10, 0x12345), 0x12345537);
        assert_eq!(u_type(OPCODE_AUIPC, 10, 0x12345), 0x12345517);
        assert_eq!(j_type(OPCODE_JAL, 1, 0), 0x000000ef);
        // Branch immediate decode (beq a0,a1,+8): from hand encoding
        let beq = b_type(OPCODE_BRANCH, 0, 10, 11, 8);
        assert_eq!((beq >> 25) & 0x7f, 0);
        assert_eq!((beq >> 20) & 0x1f, 11);
        assert_eq!((beq >> 15) & 0x1f, 10);
        assert_eq!((beq >> 12) & 7, 0);
        assert_eq!((beq >> 8) & 0xf, 4); // bits [4:1] = 4 -> +8
        assert_eq!(beq & 0x7f, 0x63);
        // AMO: amoadd.d.aqrl a0,a2,(a1) = 0x06c5b52f
        assert_eq!(r_type(OPCODE_AMO, 3, 0x03, 10, 11, 12), 0x06c5b52f);
        // FP: fadd.s f0,f1,f2 = 0x0020f053 (rm = dyn)
        assert_eq!(r_type(OPCODE_OP_FP, 7, 0x00, 0, 1, 2), 0x0020f053);
        assert_eq!(r_type(OPCODE_OP_FP, 7, 0x01, 0, 1, 2), 0x0220f053);
        // fcvt.w.d a0,f1 = 0xc200f553 : f7=0x61, rs2=0, rm=7, rd=10
        assert_eq!(r_type(OPCODE_OP_FP, 7, 0x61, 10, 1, 0), 0xc200f553);
        // fcvt.d.w f0,a1 (rm=0) = 0xd2058053
        assert_eq!(r_type(OPCODE_OP_FP, 0, 0x69, 0, 11, 0), 0xd2058053);
        // fmv.x.w a0,f1 = 0xe0008553
        assert_eq!(r_type(OPCODE_OP_FP, 0, 0x70, 10, 1, 0), 0xe0008553);
        // feq.s a0,f1,f2 = 0xa020a553
        assert_eq!(r_type(OPCODE_OP_FP, 2, 0x50, 10, 1, 2), 0xa020a553);
        // fmadd.d f0,f1,f2,f3 = 0x1a20f043
        assert_eq!(r4_type(OPCODE_MADD, 7, 0, 1, 2, 1, 3), 0x1a20f043);
        // csrrw a0,0x300,a1 = 0x30059573
        assert_eq!(i_type(OPCODE_SYSTEM, 1, 10, 11, 0x300), 0x30059573);
        // lr.d a0,(a1) = 0x1005b52f (funct5=2 occupies bits 31:27 -> f7=8)
        assert_eq!(r_type(OPCODE_AMO, 3, 0x08, 10, 11, 0), 0x1005b52f);
        assert_eq!(xreg("a0"), Some(10));
        assert_eq!(xreg("sp"), Some(2));
        assert_eq!(xreg("x31"), Some(31));
        assert_eq!(freg("fa0"), Some(10));
        assert_eq!(csr("mstatus"), Some(0x300));
        assert_eq!(csr("satp"), Some(0x180));
    }
}

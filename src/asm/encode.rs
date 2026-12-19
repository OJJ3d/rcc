use super::*;
use super::assemble::FixKind;
use super::text::{is_cc_mnemonic, KNOWN_BASES};

pub(super) fn mkpp(pos: usize, size: u8, kind: FixKind, sym: String, add: i64) -> PPart {
    PPart { pos, size, kind, sym, add, pc_start: false }
}


#[derive(Clone, Debug)]
pub(super) struct Norm {
    full: String,          // lowercased mnemonic as written (prefix words removed)
    prefixes: Vec<String>,
    base: String,          // size-suffix-stripped form
    suffix: Option<u8>,
    code16: bool,          // .code16 directive: explicit 16-bit code
    code16gcc: bool,       // .code16gcc directive: 16-bit code for 32-bit C output
    addr16: bool,          // .code16/.code16gcc: default address size 16
    code32: bool,          // .code32 section in a 64-bit object
    code64: bool,          // .code64 section in a 16/32-bit object
    short_jump: bool,      // internal marker: encode jmp/jcc with rel8 form
    hw16: bool,            // instruction executes with a 16-bit code-segment default
    gcc16: bool,           // 16-bit mode with 32-bit C ABI defaults (call/ret)
}

pub(super) fn cc_code(s: &str) -> Option<u8> {
    Some(match s {
        "o" => 0, "no" => 1, "b" | "c" | "nae" => 2, "ae" | "nb" | "nc" => 3,
        "e" | "z" => 4, "ne" | "nz" => 5, "be" | "na" => 6, "a" | "nbe" => 7,
        "s" => 8, "ns" => 9, "p" | "pe" => 10, "np" | "po" => 11,
        "l" | "nge" => 12, "ge" | "nl" => 13, "le" | "ng" => 14, "g" | "nle" => 15,
        _ => return None,
    })
}

pub(super) fn suffix_size(c: char) -> Option<u8> {
    match c { 'b' => Some(1), 'w' => Some(2), 'l' => Some(4), 'q' => Some(8), _ => None }
}

pub(super) const NO_STRIP: &[&str] = &[
    "sbb", "movabs", "cmpxchg", "xchg", "xadd", "movbe", "imul", "mul", "div", "idiv",
    "pushf", "popf", "cbw", "cwd", "cdqe", "pushfq", "popfq", "pushfd", "popfd",
    "movsb", "movsw", "movsl", "movsq", "lodsb", "lodsw", "lodsl", "lodsq",
    "stosb", "stosw", "stosl", "stosq", "cmpsb", "cmpsw", "cmpsl", "cmpsq",
    "scasb", "scasw", "scasl", "scasq", "insb", "insw", "insl", "insq",
    "outsb", "outsw", "outsl", "outsq", "xlatb", "movsxd", "sal", "bswap",
    "pinsrb", "pextrb", "movslq",
];

pub(super) fn normalize(insn: &Insn) -> Norm {
    let raw = insn.op.trim().to_lowercase();
    let mut prefixes: Vec<String> = insn.prefixes.iter().map(|p| p.trim().trim_end_matches(':').to_lowercase()).collect();
    let mut words: Vec<&str> = raw.split_whitespace().collect();
    if words.is_empty() { words.push(""); }
    // strip prefix words from op text itself
    loop {
        if words.len() <= 1 { break; }
        let w0 = words[0];
        if is_prefix_word(w0) { prefixes.push(w0.to_string()); words.remove(0); }
        else if let Some(dot) = w0.find('.') {
            if is_prefix_word(&w0[..dot]) {
                prefixes.push(w0[..dot].to_string());
                let rest = w0[dot + 1..].to_string();
                words[0] = Box::leak(rest.into_boxed_str());
            } else { break; }
        } else { break; }
    }
    let full = words.join(" ");
    let full = full.split_whitespace().next().unwrap_or("").to_string();
    let mut base = full.clone();
    let mut suffix: Option<u8> = None;
    let no_strip = NO_STRIP.contains(&full.as_str()) || KNOWN_BASES.contains(&full.as_str()) || is_cc_mnemonic(&full);
    if !no_strip {
        if let Some(last) = full.chars().last() {
            if let Some(sz) = suffix_size(last) {
                if full.len() > 2 {
                    let stem = &full[..full.len() - 1];
                    // don't strip conditionals / sse endings here; dispatch tries full first
                    base = stem.to_string();
                    suffix = Some(sz);
                }
            }
        }
    }
    // Code-size mode tags pushed by the text parser (".code16" etc.).
    let code16 = prefixes.iter().any(|p| p == "__code16");
    let code16gcc = prefixes.iter().any(|p| p == "__code16gcc");
    let code32 = prefixes.iter().any(|p| p == "__code32");
    let code64 = prefixes.iter().any(|p| p == "__code64");
    let short_jump = prefixes.iter().any(|p| p == "__rcc_short");
    prefixes.retain(|p| !matches!(p.as_str(), "__code16" | "__code16gcc" | "__code32" | "__code64" | "__rcc_short"));
    Norm { full, prefixes, base, suffix, code16, code16gcc, addr16: code16 || code16gcc,
           code32, code64, short_jump, hw16: false, gcc16: false }
}

pub(super) fn is_prefix_word(w: &str) -> bool {
    matches!(w, "lock" | "rep" | "repz" | "repe" | "repnz" | "repne" | "bnd" | "notrack")
}

impl Norm {
    pub(super) fn has_prefix(&self, p: &str) -> bool { self.prefixes.iter().any(|x| x == p) }
    pub(super) fn eff_size(&self, insn: &Insn, is64: bool) -> u8 {
        if insn.size != 0 { insn.size } else if let Some(s) = self.suffix { s } else if is64 { 8 } else { 4 }
    }
}

// hi-byte register markers inserted by the text parser: "hi<argidx>:<code 4..7>"
pub(super) fn hi_code(insn: &Insn, argidx: usize) -> Option<u32> {
    let key = format!("hi{}:", argidx);
    for p in &insn.prefixes {
        if let Some(rest) = p.strip_prefix(&key) {
            if let Ok(c) = rest.trim().parse::<u32>() { return Some(c); }
        }
    }
    None
}

pub(super) fn reg_code(insn: &Insn, argidx: usize, r: Reg) -> (u32, bool) {
    if let Some(c) = hi_code(insn, argidx) { return (c, false); }
    (r.num() & 7, r.num() > 7)
}

pub(super) fn op_reg(op: &Operand) -> Option<Reg> {
    if let Operand::Reg(r) = op { Some(*r) } else { None }
}

pub(super) fn to_mem(op: &Operand) -> Option<Mem> {
    match op {
        Operand::Mem(m) => Some(m.clone()),
        Operand::Sym(name, add, hint) => Some(Mem { base: None, index: None, scale: 0, disp: *add,
            sym: Some((name.clone(), 0)), hint: *hint, seg: 0 }),
        Operand::Label(name) => Some(Mem { base: None, index: None, scale: 0, disp: 0,
            sym: Some((name.clone(), 0)), hint: RelocHint::None, seg: 0 }),
        _ => None,
    }
}

pub(super) fn is_memlike(op: &Operand) -> bool {
    matches!(op, Operand::Mem(_) | Operand::Sym(..) | Operand::Label(_))
}

#[derive(Clone, Debug)]
pub(super) struct RmPlan {
    modrm_head: u8, // mod + rm bits (reg field zero)
    sib: Option<u8>,
    disp: Vec<u8>,
    fix: Option<(FixKind, String, i64, u8)>,
    ext_b: bool,
    ext_x: bool,
    seg: u8,
    addr67: bool,
}

pub(super) fn w16(v: i16, n: usize) -> Vec<u8> { v.to_le_bytes()[..n].to_vec() }

pub(super) fn plan_rm16(m: &Mem) -> Option<RmPlan> {
    if !(m.scale == 0 || m.scale == 1) { return None; }
    let bn = m.base.map(|b| b.num());
    let inx = m.index.map(|b| b.num());
    let ok = |n: u32| matches!(n, 3 | 5 | 6 | 7);
    if bn.map_or(false, |n| !ok(n)) || inx.map_or(false, |n| !ok(n)) { return None; }
    if bn.is_none() && inx.is_none() {
        if let Some((name, add)) = &m.sym {
            return Some(RmPlan { modrm_head: 6, sib: None, disp: vec![0u8; 2],
                                 fix: Some((FixKind::Abs16, name.clone(), *add + m.disp, 2)),
                                 ext_b: false, ext_x: false, seg: m.seg, addr67: false });
        }
        if (-32768..=32767).contains(&m.disp) {
            return Some(RmPlan { modrm_head: 6, sib: None, disp: w16(m.disp as i16, 2), fix: None,
                                 ext_b: false, ext_x: false, seg: m.seg, addr67: false });
        }
        return None;
    }
    if m.sym.is_some() { return None; }
    let rm: u8 = match (bn, inx) {
        (Some(3), Some(6)) => 0, (Some(3), Some(7)) => 1,
        (Some(5), Some(6)) => 2, (Some(5), Some(7)) => 3,
        (None, Some(6)) => 4, (None, Some(7)) => 5,
        (Some(5), None) => 6, (Some(3), None) => 7,
        (Some(6), None) => 4, (Some(7), None) => 5,
        _ => return None,
    };
    let (modbits, disp): (u8, Vec<u8>) = if m.disp == 0 && rm != 6 {
        (0x00, Vec::new())
    } else if (-128..=127).contains(&m.disp) {
        (0x40, vec![m.disp as u8])
    } else if (-32768..=32767).contains(&m.disp) {
        (0x80, w16(m.disp as i16, 2))
    } else { return None; };
    Some(RmPlan { modrm_head: modbits | rm, sib: None, disp, fix: None,
                   ext_b: false, ext_x: false, seg: m.seg, addr67: false })
}

pub(super) fn plan_rm(insn: &Insn, argidx: usize, op: &Operand, ctx: Ctx) -> Result<RmPlan, String> {
    if let Operand::Reg(r) = op {
        let (code, ext) = reg_code(insn, argidx, *r);
        return Ok(RmPlan { modrm_head: 0xC0 | ((code & 7) as u8), sib: None, disp: Vec::new(), fix: None,
                           ext_b: ext, ext_x: false, seg: 0, addr67: false });
    }
    let m = to_mem(op).ok_or_else(|| format!("unsupported instruction '{}': bad rm operand", insn.op))?;
    let seg = m.seg;
    if let Some(b) = m.base { if b == Reg::RIP && !ctx.is64 { return Err("rip-relative addressing not available in i686 mode".to_string()); } }
    let rip_rel = ctx.is64 && m.base == Some(Reg::RIP);
    if rip_rel && m.index.is_some() { return Err("rip-relative addressing cannot have an index register".to_string()); }
    let mut addr67 = false;
    if ctx.addr16 && !rip_rel {
        if let Some(p) = plan_rm16(&m) { return Ok(p); }
        addr67 = true;
    }
    let base_none = m.base.is_none();
    let scale_bits: u8 = match m.scale { 0 | 1 => 0, 2 => 1, 4 => 2, 8 => 3,
        s => return Err(format!("invalid scale {}", s)) };
    // choose mod / disp size
    #[allow(clippy::type_complexity)]
    let (modbits, disp, fix): (u8, Vec<u8>, Option<(FixKind, String, i64, u8)>) = if rip_rel {
        if let Some((name, add)) = &m.sym {
            let kind = match m.hint {
                RelocHint::GotPcRel => FixKind::GotPcRel,
                RelocHint::GotTpOff => FixKind::GotTpOff,
                RelocHint::TlsGd => FixKind::TlsGd,
                RelocHint::TlsLd => FixKind::TlsLd,
                RelocHint::Gotoff => FixKind::Gotoff,
                RelocHint::Plt => FixKind::Plt32,
                _ => FixKind::Pc32,
            };
            (0x00, vec![0u8; 4], Some((kind, name.clone(), *add, 4)))
        } else {
            (0x00, (m.disp as i32).to_le_bytes().to_vec(), None)
        }
    } else if base_none && m.index.is_none() {
        // absolute 32-bit displacement
        if let Some((name, add)) = &m.sym {
            let kind = match m.hint {
                RelocHint::PcRel => FixKind::Pc32,
                RelocHint::GotPcRel => if ctx.is64 { FixKind::GotPcRel } else { FixKind::Got32 },
                RelocHint::Gotoff => FixKind::Gotoff,
                RelocHint::Plt => FixKind::Plt32,
                RelocHint::Tpoff => FixKind::Tpoff32,
                RelocHint::Dtpoff => FixKind::Dtpoff32,
                RelocHint::GotTpOff => FixKind::GotTpOff,
                RelocHint::TlsGd => FixKind::TlsGd,
                RelocHint::TlsLd => FixKind::TlsLd,
                RelocHint::None => FixKind::Abs32S,
            };
            (0x00, vec![0u8; 4], Some((kind, name.clone(), *add, 4)))
        } else {
            (0x00, (m.disp as i32).to_le_bytes().to_vec(), None)
        }
    } else if base_none {
        // index only, no base: mod=0, SIB base=5, disp32 always
        if let Some((name, add)) = &m.sym {
            let kind = match m.hint {
                RelocHint::Gotoff => FixKind::Gotoff,
                RelocHint::GotPcRel if !ctx.is64 => FixKind::Got32,
                RelocHint::Tpoff => FixKind::Tpoff32,
                RelocHint::Dtpoff => FixKind::Dtpoff32,
                _ => FixKind::Abs32S,
            };
            (0x00, vec![0u8; 4], Some((kind, name.clone(), *add, 4)))
        } else {
            (0x00, (m.disp as i32).to_le_bytes().to_vec(), None)
        }
    } else if let Some((name, add)) = &m.sym {
        let kind = match m.hint {
            RelocHint::PcRel => FixKind::Pc32,
            RelocHint::GotPcRel => if ctx.is64 { FixKind::Abs32S } else { FixKind::Got32 },
            RelocHint::Gotoff => FixKind::Gotoff,
            RelocHint::Plt => FixKind::Plt32,
            RelocHint::Tpoff => FixKind::Tpoff32,
            RelocHint::Dtpoff => FixKind::Dtpoff32,
            RelocHint::GotTpOff => FixKind::GotTpOff,
            RelocHint::TlsGd => FixKind::TlsGd,
            RelocHint::TlsLd => FixKind::TlsLd,
            RelocHint::None => FixKind::Abs32S,
        };
        (0x80, vec![0u8; 4], Some((kind, name.clone(), *add, 4)))
    } else {
        let basenum = m.base.unwrap().num() & 7;
        if m.disp == 0 && basenum != 5 { (0x00, Vec::new(), None) }
        else if (-128..=127).contains(&m.disp) { (0x40, vec![m.disp as u8], None) }
        else { (0x80, (m.disp as i32).to_le_bytes().to_vec(), None) }
    };
    let mut ext_b = false;
    let mut ext_x = false;
    let sib_needed;
    let rm_bits: u8;
    if rip_rel {
        sib_needed = false; rm_bits = 5;
    } else if base_none && m.index.is_none() && !rip_rel {
        if ctx.is64 {
            // SIB with no base: rm=4, scale=0, index=4 (none), base=5
            let plan_sib = 0x25u8;
            return Ok(RmPlan { modrm_head: modbits | 4, sib: Some(plan_sib), disp, fix,
                               ext_b: false, ext_x: false, seg, addr67: false });
        } else {
            sib_needed = false; rm_bits = 5;
        }
    } else {
        let basenum = m.base.map(|b| b.num()).unwrap_or(5);
        ext_b = basenum > 7;
        sib_needed = m.index.is_some() || (basenum & 7) == 4;
        rm_bits = if sib_needed { 4 } else { (basenum & 7) as u8 };
    }
    let mut sib = None;
    if sib_needed && !rip_rel {
        let idx_code: u8 = match m.index {
            None => 4,
            Some(r) => {
                let (c, e) = reg_code(insn, argidx, r);
                ext_x = e;
                if c == 4 && !e { return Err("rsp cannot be used as index register".to_string()); }
                (c & 7) as u8
            }
        };
        let base_code: u8 = match m.base { None => 5, Some(b) => (b.num() & 7) as u8 };
        sib = Some((scale_bits << 6) | (idx_code << 3) | base_code);
    }
    Ok(RmPlan { modrm_head: modbits | rm_bits, sib, disp, fix, ext_b, ext_x, seg, addr67 })
}

pub(super) fn emit_rm(out: &mut Vec<u8>, pparts: &mut Vec<PPart>, plan: &RmPlan, reg_field: u32) {
    out.push(plan.modrm_head | ((reg_field & 7) as u8) << 3);
    if let Some(s) = plan.sib { out.push(s); }
    if let Some((kind, name, add, fsz)) = &plan.fix {
        let pos = out.len();
        pparts.push(mkpp(pos, *fsz, *kind, name.clone(), *add));
    }
    out.extend_from_slice(&plan.disp);
}

pub(super) fn op16_for(norm: &Norm, sz: u8) -> bool {
    // In a 16-bit code segment the hardware default operand size is 16,
    // so 32-bit operands need a 0x66 prefix. In 32/64-bit modes the 0x66
    // prefix instead selects a 16-bit operand.
    if norm.hw16 { sz == 4 } else { sz == 2 }
}

pub(super) fn stack_op_size(insn: &Insn, norm: &Norm, ctx: Ctx) -> u8 {
    if insn.size != 0 { insn.size }
    else if let Some(sz) = norm.suffix { sz }
    else if ctx.is64 { 8 }
    else if norm.hw16 { 2 }
    else { 4 }
}

pub(super) fn emit_start(out: &mut Vec<u8>, norm: &Norm, seg: u8, mandatory: Option<u8>, op16: bool,
              w: bool, reg_ext: bool, plan: Option<&RmPlan>, force_rex: bool, ctx: Ctx) {
    if norm.has_prefix("lock") { out.push(0xF0); }
    if (norm.has_prefix("repnz") || norm.has_prefix("repne")) && mandatory != Some(0xF2) { out.push(0xF2); }
    else if norm.has_prefix("bnd") && mandatory != Some(0xF2) { out.push(0xF2); }
    if norm.has_prefix("rep") || norm.has_prefix("repz") || norm.has_prefix("repe") {
        if mandatory != Some(0xF3) { out.push(0xF3); }
    }
    if seg != 0 { out.push(seg); }
    if op16 || mandatory == Some(0x66) { out.push(0x66); }
    if mandatory == Some(0xF2) || mandatory == Some(0xF3) { out.push(mandatory.unwrap()); }
    if ctx.is64 {
        let (b, x) = plan.map(|p| (p.ext_b, p.ext_x)).unwrap_or((false, false));
        if w || reg_ext || b || x || force_rex {
            out.push(0x40 | ((w as u8) << 3) | ((reg_ext as u8) << 2) | ((x as u8) << 1) | (b as u8));
        }
    }
}

pub(super) fn byte_force_rex(insn: &Insn, size: u8) -> bool {
    if size != 1 { return false; }
    for (i, op) in insn.args.iter().enumerate() {
        if let Operand::Reg(r) = op {
            if !r.is_vec() && !r.is_st() && hi_code(insn, i).is_none() {
                let c = r.num() & 7;
                if (4..=7).contains(&c) || r.num() > 7 { return true; }
            }
        }
        if let Operand::Mem(m) = op {
            for br in [m.base, m.index].iter().flatten() {
                if br.num() > 7 { return true; }
            }
        }
    }
    false
}

pub(super) fn imm_bytes(out: &mut Vec<u8>, pparts: &mut Vec<PPart>, op: &Operand, field_size: u8,
             abs_kind: FixKind, pc_kind: FixKind) -> Result<(), String> {
    match op {
        Operand::Imm(v) => {
            let uv = *v as u64;
            for i in 0..field_size { out.push(((uv >> (8 * i)) & 0xff) as u8); }
            Ok(())
        }
        Operand::ImmSym(name, add, hint) => {
            let kind = match hint {
                RelocHint::PcRel => pc_kind,
                RelocHint::GotPcRel => FixKind::GotPcRel,
                RelocHint::Gotoff => FixKind::Gotoff,
                RelocHint::Plt => FixKind::Plt32,
                RelocHint::Tpoff => FixKind::Tpoff32,
                RelocHint::Dtpoff => FixKind::Dtpoff32,
                RelocHint::GotTpOff => FixKind::GotTpOff,
                RelocHint::TlsGd => FixKind::TlsGd,
                RelocHint::TlsLd => FixKind::TlsLd,
                RelocHint::None => abs_kind,
            };
            let pos = out.len();
            let mut p = mkpp(pos, field_size, kind, name.clone(), *add);
            if *hint == RelocHint::PcRel { p.pc_start = true; }
            pparts.push(p);
            out.extend_from_slice(&vec![0u8; field_size as usize]);
            Ok(())
        }
        _ => Err("expected immediate operand".to_string()),
    }
}

pub(super) fn const_imm(op: &Operand) -> Option<i64> {
    if let Operand::Imm(v) = op { Some(*v) } else { None }
}

pub(super) fn fits_i8(v: i64) -> bool { (-128..=127).contains(&v) }
pub(super) fn fits_i32(v: i64) -> bool { v >= i32::MIN as i64 && v <= i32::MAX as i64 }

pub(super) fn alu_idx(base: &str) -> Option<u8> {
    Some(match base { "add" => 0, "or" => 1, "adc" => 2, "sbb" => 3, "and" => 4, "sub" => 5, "xor" => 6, "cmp" => 7, _ => return None })
}

pub(super) fn shift_digit(base: &str) -> Option<u8> {
    Some(match base { "rol" => 0, "ror" => 1, "rcl" => 2, "rcr" => 3, "shl" | "sal" => 4, "shr" => 5, "sar" => 7, _ => return None })
}

pub(super) fn emit_rm_op(out: &mut Vec<u8>, pp: &mut Vec<PPart>, insn: &Insn, norm: &Norm, ctx: Ctx,
              mandatory: Option<u8>, sz: u8, reg_field_op: Option<(usize, Reg)>, rm_op_idx: usize,
              opcode: &[u8], digit: Option<u32>) -> Result<(), String> {
    emit_rm_op_force(out, pp, insn, norm, ctx, mandatory, sz, reg_field_op, rm_op_idx,
                     opcode, digit, false)
}

pub(super) fn emit_rm_op_force(out: &mut Vec<u8>, pp: &mut Vec<PPart>, insn: &Insn, norm: &Norm, ctx: Ctx,
              mandatory: Option<u8>, sz: u8, reg_field_op: Option<(usize, Reg)>, rm_op_idx: usize,
              opcode: &[u8], digit: Option<u32>, force_rex: bool) -> Result<(), String> {
    let plan = plan_rm(insn, rm_op_idx, &insn.args[rm_op_idx], ctx)?;
    let (reg_field, reg_ext) = match (reg_field_op, digit) {
        (Some((ai, r)), _) => { let (c, e) = reg_code(insn, ai, r); (c, e) }
        (_, Some(d)) => (d, false),
        _ => (0, false),
    };
    let w = ctx.is64 && sz == 8;
    let force = force_rex || byte_force_rex(insn, sz);
    let seg_eff = if plan.addr67 && plan.seg == 0 { 0x67 } else { plan.seg };
    if plan.addr67 && plan.seg != 0 { out.push(0x67); }
    emit_start(out, norm, seg_eff, mandatory, op16_for(norm, sz), w, reg_ext, Some(&plan), force, ctx);
    out.extend_from_slice(opcode);
    emit_rm(out, pp, &plan, reg_field);
    Ok(())
}

pub(super) fn try_string_ops(insn: &Insn, norm: &Norm, ctx: Ctx) -> Option<Result<(Vec<u8>, Vec<PPart>), String>> {
    let full = norm.full.as_str();
    let (stem, sz_from_name): (&str, Option<u8>) = if full.len() > 1 {
        let last = full.chars().last().unwrap();
        match suffix_size(last) {
            Some(sz) if ["movs", "lods", "stos", "cmps", "scas", "ins", "outs"].contains(&&full[..full.len() - 1]) => {
                (&full[..full.len() - 1], Some(sz))
            }
            _ => (full, None),
        }
    } else { (full, None) };
    let pair: Option<(u8, u8)> = match stem {
        "movs" => Some((0xA4, 0xA5)), "cmps" => Some((0xA6, 0xA7)), "stos" => Some((0xAA, 0xAB)),
        "lods" => Some((0xAC, 0xAD)), "scas" => Some((0xAE, 0xAF)),
        "ins" => Some((0x6C, 0x6D)), "outs" => Some((0x6E, 0x6F)),
        _ => None,
    };
    let mut out: Vec<u8> = Vec::new(); let pp: Vec<PPart> = Vec::new();
    if full == "xlat" || full == "xlatb" {
        emit_start(&mut out, norm, 0, None, false, false, false, None, false, ctx);
        out.push(0xD7);
        return Some(Ok((out, pp)));
    }
    let (bop, wop) = pair?;
    // ins/outs string forms are only the explicit insb/insl/... spellings, not inb/inl (io)
    if (stem == "ins" || stem == "outs") && sz_from_name.is_none() && !full.ends_with("sb") && !["insb", "insw", "insl", "insq", "outsb", "outsw", "outsl", "outsq"].contains(&full) {
        // "ins"/"outs" bare also fine as string ops; io forms are "in"/"out" handled elsewhere
    }
    let sz = sz_from_name.unwrap_or_else(|| if insn.size != 0 { insn.size } else { norm.eff_size(insn, ctx.is64) });
    emit_start(&mut out, norm, 0, None, op16_for(norm, sz), ctx.is64 && sz == 8, false, None, false, ctx);
    out.push(if sz == 1 { bop } else { wop });
    Some(Ok((out, pp)))
}

pub(super) fn branch_target(op: &Operand) -> Option<(String, i64, RelocHint)> {
    match op {
        Operand::Label(n) => Some((n.clone(), 0, RelocHint::None)),
        Operand::Sym(n, a, h) => Some((n.clone(), *a, *h)),
        Operand::ImmSym(n, a, h) => Some((n.clone(), *a, *h)),
        _ => None,
    }
}

pub(super) fn try_cc_ops(insn: &Insn, norm: &Norm, ctx: Ctx) -> Option<Result<(Vec<u8>, Vec<PPart>), String>> {
    // returns Some only when mnemonic is jcc/setcc/cmovcc form
    let candidates: Vec<String> = {
        let mut v = vec![norm.full.clone()];
        if norm.base != norm.full { v.push(norm.base.clone()); }
        v
    };
    for cand in &candidates {
        let (kind, cc): (&str, u8) = if let Some(rest) = cand.strip_prefix("set") {
            match cc_code(rest) { Some(c) => ("set", c), None => continue }
        } else if let Some(rest) = cand.strip_prefix("cmov") {
            match cc_code(rest) { Some(c) => ("cmov", c), None => continue }
        } else if cand.starts_with('j') && cand.len() >= 2 && cand != "jmp" {
            match cc_code(&cand[1..]) { Some(c) => ("j", c), None => continue }
        } else { continue };
        let mut out: Vec<u8> = Vec::new(); let mut pp: Vec<PPart> = Vec::new();
        let sz = norm.eff_size(insn, ctx.is64);
        let r: Result<(), String> = (|| {
            match kind {
                "j" => {
                    if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", norm.full)); }
                    let explicit = if insn.size != 0 { Some(insn.size) } else { norm.suffix };
                    let br_sz: u8 = match explicit {
                        Some(2) => 2, Some(4) => 4,
                        _ => if norm.hw16 { 2 } else { 4 },
                    };
                    if let Some((name, add, hint)) = branch_target(&insn.args[0]) {
                        if norm.short_jump && hint == RelocHint::None {
                            emit_start(&mut out, norm, 0, None, false, false, false, None, false, ctx);
                            out.push(0x70 + cc);
                            let pos = out.len();
                            pp.push(mkpp(pos, 1, FixKind::Pc8, name, add));
                            out.push(0);
                        } else {
                            emit_start(&mut out, norm, 0, None, op16_for(norm, br_sz), false, false, None, false, ctx);
                            out.extend_from_slice(&[0x0F, 0x80 + cc]);
                            let pos = out.len();
                            if br_sz == 2 {
                                pp.push(mkpp(pos, 2, FixKind::Pc16, name, add));
                                out.extend_from_slice(&[0, 0]);
                            } else {
                                let k = if hint == RelocHint::Plt { FixKind::Plt32 } else { FixKind::Pc32 };
                                pp.push(mkpp(pos, 4, k, name, add));
                                out.extend_from_slice(&[0, 0, 0, 0]);
                            }
                        }
                    } else if let Some(v) = const_imm(&insn.args[0]) {
                        emit_start(&mut out, norm, 0, None, op16_for(norm, br_sz), false, false, None, false, ctx);
                        out.extend_from_slice(&[0x0F, 0x80 + cc]);
                        if br_sz == 2 { out.extend_from_slice(&(v as i16).to_le_bytes()); }
                        else { out.extend_from_slice(&(v as i32).to_le_bytes()); }
                    } else { return Err(format!("unsupported instruction '{}': bad operands", norm.full)); }
                }
                "set" => {
                    if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", norm.full)); }
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 1, None, 0, &[0x0F, 0x90 + cc], None)?;
                }
                _ => { // cmov: AT&T [src, dst]
                    if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", norm.full)); }
                    let dst = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", norm.full))?;
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dst)), 0, &[0x0F, 0x40 + cc], None)?;
                }
            }
            Ok(())
        })();
        return Some(match r { Ok(()) => Ok((out, pp)), Err(e) => Err(e) });
    }
    None
}

pub(super) fn try_exact(insn: &Insn, norm: &Norm, ctx: Ctx) -> Option<Result<(Vec<u8>, Vec<PPart>), String>> {
    let full = norm.full.as_str();
    let mut out: Vec<u8> = Vec::new(); let mut pp: Vec<PPart> = Vec::new();
    let fixed: Option<&[u8]> = match full {
        "pause" => Some(&[0xF3, 0x90]),
        "endbr64" => Some(&[0xF3, 0x0F, 0x1E, 0xFA]),
        "endbr32" => Some(&[0xF3, 0x0F, 0x1E, 0xFB]),
        "mfence" => Some(&[0x0F, 0xAE, 0xF0]),
        "sfence" => Some(&[0x0F, 0xAE, 0xF8]),
        "lfence" => Some(&[0x0F, 0xAE, 0xE8]),
        "cld" => Some(&[0xFC]),
        "std" => Some(&[0xFD]),
        "clc" => Some(&[0xF8]),
        "stc" => Some(&[0xF9]),
        "cmc" => Some(&[0xF5]),
        "clac" => Some(&[0x0F, 0x01, 0xCA]),
        "stac" => Some(&[0x0F, 0x01, 0xCB]),
        "swapgs" => Some(&[0x0F, 0x01, 0xF8]),
        "rdtscp" => Some(&[0x0F, 0x01, 0xF9]),
        "monitor" => Some(&[0x0F, 0x01, 0xC8]),
        "mwait" => Some(&[0x0F, 0x01, 0xC9]),
        "vmcall" => Some(&[0x0F, 0x01, 0xC1]),
        "vmmcall" => Some(&[0x0F, 0x01, 0xD9]),
        "xgetbv" => Some(&[0x0F, 0x01, 0xD0]),
        "xsetbv" => Some(&[0x0F, 0x01, 0xD1]),
        "rdtsc" => Some(&[0x0F, 0x31]),
        "rdpmc" => Some(&[0x0F, 0x33]),
        "wbinvd" => Some(&[0x0F, 0x09]), "invd" => Some(&[0x0F, 0x08]),
        "cpuid" => Some(&[0x0F, 0xA2]),
        "wrmsr" => Some(&[0x0F, 0x30]),
        "rdmsr" => Some(&[0x0F, 0x32]),
        "syscall" => Some(&[0x0F, 0x05]),
        "sysenter" => Some(&[0x0F, 0x34]),
        "ud2" => Some(&[0x0F, 0x0B]),
        "cli" => Some(&[0xFA]), "sti" => Some(&[0xFB]), "hlt" => Some(&[0xF4]),
        "int3" => Some(&[0xCC]), "int1" => Some(&[0xF1]), "into" => Some(&[0xCE]),
        "fwait" => Some(&[0x9B]),
        "emms" => Some(&[0x0F, 0x77]),
        _ => None,
    };
    if let Some(b) = fixed {
        if norm.has_prefix("lock") { out.push(0xF0); }
        out.extend_from_slice(b);
        return Some(Ok((out, pp)));
    }
    let r: Result<(), String> = (|| {
        match full {
            "nop" => {
                if insn.args.is_empty() { out.push(0x90); }
                else if insn.args.len() == 1 && is_memlike(&insn.args[0]) || (insn.args.len() == 1 && op_reg(&insn.args[0]).is_some()) {
                    let sz = norm.eff_size(insn, ctx.is64);
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[0x0F, 0x1F], Some(0))?;
                } else if insn.args.len() == 1 && op_reg(&insn.args[0]).is_some() {
                    let sz = norm.eff_size(insn, ctx.is64);
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[0x0F, 0x1F], Some(0))?;
                } else { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            }
            "leave" => {
                let explicit = if insn.size != 0 { Some(insn.size) } else { norm.suffix };
                let lsz: u8 = match explicit {
                    Some(2) => 2, Some(4) => 4, Some(8) => 8,
                    _ => if norm.hw16 && !norm.gcc16 { 2 } else { 4 },
                };
                emit_start(&mut out, norm, 0, None, op16_for(norm, lsz), ctx.is64 && lsz == 8, false, None, false, ctx);
                out.push(0xC9);
            }
            "cbw" | "cbtw" | "cwde" | "cwtl" | "cwd" | "cwtd" | "cdq" | "cltd" => {
                let (opb, sz) = match full {
                    "cbw" | "cbtw" => (0x98u8, 2u8),
                    "cwde" | "cwtl" => (0x98, 4),
                    "cwd" | "cwtd" => (0x99, 2),
                    _ => (0x99, 4),
                };
                emit_start(&mut out, norm, 0, None, op16_for(norm, sz), false, false, None, false, ctx);
                out.push(opb);
            }
            "cdqe" | "cltq" => { emit_start(&mut out, norm, 0, None, false, ctx.is64, false, None, false, ctx); out.push(0x98); }
            "cqo" | "cqto" => { emit_start(&mut out, norm, 0, None, false, ctx.is64, false, None, false, ctx); out.push(0x99); }
            "pushf" | "pushfq" | "pushfd" | "pushfw" => {
                let sz = if full == "pushfq" { 8 } else { stack_op_size(insn, norm, ctx) };
                emit_start(&mut out, norm, 0, None, op16_for(norm, sz), ctx.is64 && sz == 8, false, None, false, ctx);
                out.push(0x9C);
            }
            "popf" | "popfq" | "popfd" | "popfw" => {
                let sz = if full == "popfq" { 8 } else { stack_op_size(insn, norm, ctx) };
                emit_start(&mut out, norm, 0, None, op16_for(norm, sz), ctx.is64 && sz == 8, false, None, false, ctx);
                out.push(0x9D);
            }
            "iret" | "iretq" | "iretd" => {
                // The text parser folds a trailing q suffix into insn.size,
                // leaving the mnemonic as "iret"; honor that size so iretq
                // gets REX.W (48 CF) rather than encoding a 32-bit iret.
                let w = ctx.is64 && (full == "iretq" || norm.suffix == Some(8) || insn.size == 8);
                emit_start(&mut out, norm, 0, None, false, w, false, None, false, ctx); out.push(0xCF);
            }
            "sysret" | "sysretq" | "sysretl" | "sysexit" | "sysexitq" | "sysexitl" => {
                let opb: u8 = if full.starts_with("sysret") { 0x07 } else { 0x35 };
                let w = ctx.is64 && (full.ends_with('q') || norm.suffix == Some(8) || insn.size == 8);
                emit_start(&mut out, norm, 0, None, false, w, false, None, false, ctx);
                out.extend_from_slice(&[0x0F, opb]);
            }
            "ud1" | "ud0" => {
                if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
                let opb: u8 = if full == "ud1" { 0xB9 } else { 0xFF };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, norm.eff_size(insn, ctx.is64), None, 0, &[0x0F, opb], Some(0))?;
            }
            _ => return Ok(()),
        }
        Ok(())
    })();
    match r {
        Ok(()) if !out.is_empty() => Some(Ok((out, pp))),
        Ok(()) => None,
        Err(e) => Some(Err(e)),
    }
}
/// Like emit_start, but the extension bit belongs to an opcode-embedded
/// register (REX.B) rather than the ModRM.reg field (REX.R). Used by the
/// mov-immediate opcodes B8+rd/B0+rb.
pub(super) fn emit_start_b(out: &mut Vec<u8>, norm: &Norm, mandatory: Option<u8>, op16: bool,
                 w: bool, ext_b: bool, force_rex: bool, ctx: Ctx) {
    if norm.has_prefix("lock") { out.push(0xF0); }
    if (norm.has_prefix("repnz") || norm.has_prefix("repne")) && mandatory != Some(0xF2) { out.push(0xF2); }
    else if norm.has_prefix("bnd") && mandatory != Some(0xF2) { out.push(0xF2); }
    if norm.has_prefix("rep") || norm.has_prefix("repz") || norm.has_prefix("repe") {
        if mandatory != Some(0xF3) { out.push(0xF3); }
    }
    if op16 || mandatory == Some(0x66) { out.push(0x66); }
    if mandatory == Some(0xF2) || mandatory == Some(0xF3) { out.push(mandatory.unwrap()); }
    if ctx.is64 && (w || ext_b || force_rex) {
        out.push(0x40 | ((w as u8) << 3) | (ext_b as u8));
    }
}

pub(super) fn mov_imm(insn: &Insn, norm: &Norm, ctx: Ctx, out: &mut Vec<u8>, pp: &mut Vec<PPart>, sz: u8) -> Result<(), String> {
    let src = &insn.args[0]; let dst = &insn.args[1];
    if let Some(r) = op_reg(dst) {
        // Only general-purpose registers have B8+/B0+ immediate mov forms.
        // Rejecting other register classes here prevents e.g. %fs (code 4)
        // from being silently encoded as %sp.
        let gp = matches!(r,
            Reg::RAX | Reg::RBX | Reg::RCX | Reg::RDX | Reg::RSI | Reg::RDI | Reg::RBP | Reg::RSP
            | Reg::R8 | Reg::R9 | Reg::R10 | Reg::R11 | Reg::R12 | Reg::R13 | Reg::R14 | Reg::R15);
        if !gp { return Err(format!("unsupported instruction '{}': immediate to non-GP register", norm.full)); }
        let (code, ext) = reg_code(insn, 1, r);
        match src {
            Operand::Imm(v) => {
                if sz == 8 && !fits_i32(*v) {
                    emit_start_b(out, norm, None, false, true, ext, false, ctx);
                    out.push(0xB8 | (code & 7) as u8);
                    out.extend_from_slice(&v.to_le_bytes());
                } else if sz == 8 {
                    emit_rm_op(out, pp, insn, norm, ctx, None, sz, None, 1, &[0xC7], Some(0))?;
                    out.extend_from_slice(&(*v as i32).to_le_bytes());
                } else if sz == 4 {
                    emit_start_b(out, norm, None, op16_for(norm, sz), false, ext, byte_force_rex(insn, sz), ctx);
                    out.push(0xB8 | (code & 7) as u8);
                    out.extend_from_slice(&(*v as i32).to_le_bytes());
                } else if sz == 2 {
                    emit_start_b(out, norm, None, op16_for(norm, sz), false, ext, false, ctx);
                    out.push(0xB8 | (code & 7) as u8);
                    out.extend_from_slice(&(*v as i16).to_le_bytes());
                } else {
                    emit_start_b(out, norm, None, false, false, ext, byte_force_rex(insn, sz), ctx);
                    out.push(0xB0 | (code & 7) as u8);
                    out.push(*v as u8);
                }
            }
            Operand::ImmSym(_, _, hint) => {
                if sz == 8 && *hint == RelocHint::None {
                    emit_start_b(out, norm, None, false, true, ext, false, ctx);
                    out.push(0xB8 | (code & 7) as u8);
                    imm_bytes(out, pp, src, 8, FixKind::Abs64, FixKind::Pc32)?;
                } else if sz == 8 {
                    emit_rm_op(out, pp, insn, norm, ctx, None, sz, None, 1, &[0xC7], Some(0))?;
                    imm_bytes(out, pp, src, 4, FixKind::Abs32S, FixKind::Pc32)?;
                } else if sz == 4 {
                    emit_start_b(out, norm, None, op16_for(norm, sz), false, ext, byte_force_rex(insn, sz), ctx);
                    out.push(0xB8 | (code & 7) as u8);
                    imm_bytes(out, pp, src, 4, FixKind::Abs32, FixKind::Pc32)?;
                } else if sz == 2 {
                    emit_start_b(out, norm, None, op16_for(norm, sz), false, ext, false, ctx);
                    out.push(0xB8 | (code & 7) as u8);
                    imm_bytes(out, pp, src, 2, FixKind::Abs16, FixKind::Pc16)?;
                } else {
                    emit_start_b(out, norm, None, false, false, ext, byte_force_rex(insn, sz), ctx);
                    out.push(0xB0 | (code & 7) as u8);
                    imm_bytes(out, pp, src, 1, FixKind::Abs8, FixKind::Pc8)?;
                }
            }
            _ => return Err(format!("unsupported instruction '{}': bad operands", norm.full)),
        }
        return Ok(());
    }
    if is_memlike(dst) {
        let opb: u8 = if sz == 1 { 0xC6 } else { 0xC7 };
        emit_rm_op(out, pp, insn, norm, ctx, None, sz, None, 1, &[opb], Some(0))?;
        let (fsz, ak, pk): (u8, FixKind, FixKind) = match sz {
            1 => (1, FixKind::Abs8, FixKind::Pc8),
            2 => (2, FixKind::Abs16, FixKind::Pc16),
            _ => (4, FixKind::Abs32S, FixKind::Pc32),
        };
        imm_bytes(out, pp, src, fsz, ak, pk)?;
        return Ok(());
    }
    Err(format!("unsupported instruction '{}': bad operands", norm.full))
}

pub(super) fn swapped_insn(insn: &Insn) -> Insn {
    let mut c = insn.clone();
    c.args = vec![insn.args[1].clone(), insn.args[0].clone()];
    for p in c.prefixes.iter_mut() {
        if let Some(rest) = p.strip_prefix("hi0:") { *p = format!("hi1:{}", rest); }
        else if let Some(rest) = p.strip_prefix("hi1:") { *p = format!("hi0:{}", rest); }
    }
    c
}

pub(super) fn enc_binary(insn: &Insn, norm: &Norm, ctx: Ctx, out: &mut Vec<u8>, pp: &mut Vec<PPart>) -> Result<(), String> {
    // Tolerate Intel-order [dst, imm] (AT&T immediates are always the source operand):
    // a reg/mem first operand with an immediate second can only mean that.
    if insn.args.len() == 2
        && matches!(insn.args[1], Operand::Imm(_) | Operand::ImmSym(..))
        && (op_reg(&insn.args[0]).is_some() || is_memlike(&insn.args[0])) {
        let sw = swapped_insn(insn);
        return enc_binary(&sw, norm, ctx, out, pp);
    }
    let base = norm.base.as_str();
    let is_mov = base == "mov";
    let is_test = base == "test";
    let alu = alu_idx(base);
    if !is_mov && !is_test && alu.is_none() { return Err(format!("unsupported instruction '{}'", norm.full)); }
    if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", norm.full)); }
    let sz = norm.eff_size(insn, ctx.is64);
    let src = &insn.args[0]; let dst = &insn.args[1];
    // immediate source
    if matches!(src, Operand::Imm(_) | Operand::ImmSym(..)) {
        if is_mov { return mov_imm(insn, norm, ctx, out, pp, sz); }
        let short = !is_test && sz != 1 && const_imm(src).is_some_and(fits_i8);
        let fsz = if short { 1 } else { sz.min(4) };
        if norm.hw16 && !short && op_reg(dst) == Some(Reg::RAX) {
            // Accumulator immediates omit ModR/M. Keep sign-extended imm8 when shorter.
            emit_start_b(out, norm, None, op16_for(norm, sz), false, false, false, ctx);
            let opcode = if is_test { 0xa8 } else { 0x04 + 8 * alu.unwrap() };
            out.push(opcode + u8::from(sz != 1));
        } else {
            let opcode = match (is_test, sz, short) {
                (true, 1, _) => 0xf6,
                (true, _, _) => 0xf7,
                (_, 1, _) => 0x80,
                (_, _, true) => 0x83,
                _ => 0x81,
            };
            emit_rm_op(out, pp, insn, norm, ctx, None, sz, None, 1, &[opcode], Some(alu.unwrap_or(0) as u32))?;
        }
        let (ak, pk) = match fsz { 1 => (FixKind::Abs8, FixKind::Pc8), 2 => (FixKind::Abs16, FixKind::Pc16), _ => (FixKind::Abs32S, FixKind::Pc32) };
        return imm_bytes(out, pp, src, fsz, ak, pk);
    }
    // Control/debug register mov: 0F 20/22 (CR), 0F 21/23 (DR).
    if is_mov {
        if let Some(cr) = op_reg(src).filter(|r| r.is_cr()) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((0, cr)), 1, &[0x0F, 0x20], None);
        }
        if let Some(dr) = op_reg(dst).filter(|r| r.is_cr()) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((1, dr)), 0, &[0x0F, 0x22], None);
        }
        if let Some(dr) = op_reg(src).filter(|r| r.is_dr()) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((0, dr)), 1, &[0x0F, 0x21], None);
        }
        if let Some(dr) = op_reg(dst).filter(|r| r.is_dr()) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((1, dr)), 0, &[0x0F, 0x23], None);
        }
    }
    // Segment-register mov: 8C (to reg/mem from seg) / 8E (to seg from reg/mem).
    if is_mov {
        if let Some(sr) = op_reg(src).filter(|r| r.seg_code().is_some()) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((0, sr)), 1, &[0x8C], None);
        }
        if let Some(dr) = op_reg(dst).filter(|r| r.seg_code().is_some()) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((1, dr)), 0, &[0x8E], None);
        }
    }
    // reg/mem forms. AT&T: [src, dst]
    let base_op: u8 = if is_mov { 0x88 } else if is_test { 0x84 } else { alu.unwrap() << 3 };
    let dir_op = base_op + if sz == 1 { 0 } else { 1 };       // reg=src, rm=dst
    let dir_op_r = base_op + if sz == 1 { 2 } else { 3 };     // reg=dst, rm=src
    if let Some(sr) = op_reg(src) {
        if op_reg(dst).is_some() || is_memlike(dst) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((0, sr)), 1, &[dir_op], None);
        }
    }
    if is_memlike(src) {
        if let Some(dr) = op_reg(dst) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((1, dr)), 0, &[dir_op_r], None);
        }
    }
    Err(format!("unsupported instruction '{}': bad operands", norm.full))
}

pub(super) fn enc_core_gp(insn: &Insn, norm: &Norm, ctx: Ctx) -> Option<Result<(Vec<u8>, Vec<PPart>), String>> {
    let base = norm.base.as_str();
    let full = norm.full.as_str();
    let mut out: Vec<u8> = Vec::new(); let mut pp: Vec<PPart> = Vec::new();
    macro_rules! done { ($r:expr) => { return Some(match $r { Ok(()) => Ok((out, pp)), Err(e) => Err(e) }) } }
    // binary ALU / mov / test
    if ["mov", "test"].contains(&base) || alu_idx(base).is_some() {
        // mov with xmm operands belongs to SSE path
        let has_xmm = insn.args.iter().any(|a| matches!(a, Operand::Reg(r) if r.is_xmm()));
        if !(base == "mov" && has_xmm) {
            done!(enc_binary(insn, norm, ctx, &mut out, &mut pp));
        }
    }
    let sz = norm.eff_size(insn, ctx.is64);
    match base {
        "push" => done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let psz = stack_op_size(insn, norm, ctx);
            let op16 = op16_for(norm, psz);
            match &insn.args[0] {
                Operand::Reg(r) if r.seg_code().is_some() => {
                    let (seg_opcodes, opcode): (&[u8], u8) = match r {
                        Reg::SEGES => (&[], 0x06),
                        Reg::SEGCS => (&[], 0x0E),
                        Reg::SEGSS => (&[], 0x16),
                        Reg::SEGDS => (&[], 0x1E),
                        Reg::SEGFS => (&[0x0F], 0xA0),
                        Reg::SEGGS => (&[0x0F], 0xA8),
                        _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
                    };
                    emit_start(&mut out, norm, 0, None, op16, false, false, None, false, ctx);
                    out.extend_from_slice(seg_opcodes);
                    out.push(opcode);
                }
                Operand::Reg(r) => {
                    let (c, e) = reg_code(insn, 0, *r);
                    emit_start_b(&mut out, norm, None, op16, false, e, false, ctx);
                    out.push(0x50 | (c & 7) as u8);
                }
                Operand::Imm(v) => {
                    emit_start(&mut out, norm, 0, None, op16, false, false, None, false, ctx);
                    if fits_i8(*v) { out.push(0x6A); out.push(*v as u8); }
                    else {
                        out.push(0x68);
                        if psz == 2 { out.extend_from_slice(&(*v as i16).to_le_bytes()); }
                        else { out.extend_from_slice(&(*v as i32).to_le_bytes()); }
                    }
                }
                Operand::ImmSym(name, add, hint) => {
                    if ctx.pic && ctx.is64 && !matches!(hint, RelocHint::GotPcRel | RelocHint::Plt) {
                        // PIC: push $sym needs R_X86_64_32S, rejected by ld
                        // in ET_DYN (vdso iret_to_self's `pushq $1f`).
                        // Materialize via lea sym(%rip),%rax; push %rax
                        // (clobbers rax; the kernel's label-push templates
                        // use it as a scratch at that point).
                        emit_start(&mut out, norm, 0, None, false, true, false, None, false, ctx);
                        out.extend_from_slice(&[0x8D, 0x05]);
                        let pos = out.len();
                        pp.push(mkpp(pos, 4, FixKind::Pc32, name.clone(), *add));
                        out.extend_from_slice(&[0, 0, 0, 0]);
                        out.push(0x50);
                    } else {
                        emit_start(&mut out, norm, 0, None, op16, false, false, None, false, ctx);
                        out.push(0x68);
                        if psz == 2 {
                            imm_bytes(&mut out, &mut pp, &insn.args[0], 2, FixKind::Abs16, FixKind::Pc16)?;
                        } else {
                            imm_bytes(&mut out, &mut pp, &insn.args[0], 4, FixKind::Abs32S, FixKind::Pc32)?;
                        }
                    }
                }
                op if is_memlike(op) => {
                    let rsz = if ctx.is64 { 4 } else { psz };
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, rsz, None, 0, &[0xFF], Some(6))?;
                }
                _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
            }
            Ok(())
        })()),
        "pop" => done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let psz = stack_op_size(insn, norm, ctx);
            let op16 = op16_for(norm, psz);
            match &insn.args[0] {
                Operand::Reg(r) if r.seg_code().is_some() => {
                    let (seg_opcodes, opcode): (&[u8], u8) = match r {
                        Reg::SEGES => (&[], 0x07),
                        Reg::SEGSS => (&[], 0x17),
                        Reg::SEGDS => (&[], 0x1F),
                        Reg::SEGFS => (&[0x0F], 0xA1),
                        Reg::SEGGS => (&[0x0F], 0xA9),
                        _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
                    };
                    emit_start(&mut out, norm, 0, None, op16, false, false, None, false, ctx);
                    out.extend_from_slice(seg_opcodes);
                    out.push(opcode);
                }
                Operand::Reg(r) => {
                    let (c, e) = reg_code(insn, 0, *r);
                    emit_start_b(&mut out, norm, None, op16, false, e, false, ctx);
                    out.push(0x58 | (c & 7) as u8);
                }
                op if is_memlike(op) => {
                    let rsz = if ctx.is64 { 4 } else { psz };
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, rsz, None, 0, &[0x8F], Some(0))?;
                }
                _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
            }
            Ok(())
        })()),
        "call" | "jmp" => done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let is_call = base == "call";
            let explicit = if insn.size != 0 { Some(insn.size) } else { norm.suffix };
            let br_sz: u8 = if is_call {
                match explicit {
                    Some(2) => 2, Some(4) => 4,
                    _ => if norm.hw16 { if norm.gcc16 { 4 } else { 2 } } else { 4 },
                }
            } else {
                match explicit {
                    Some(2) => 2, Some(4) => 4,
                    _ => if norm.hw16 { 2 } else { 4 },
                }
            };
            if let Some((name, add, hint)) = branch_target(&insn.args[0]) {
                if !is_call && norm.short_jump && hint == RelocHint::None {
                    emit_start(&mut out, norm, 0, None, false, false, false, None, false, ctx);
                    out.push(0xEB);
                    let pos = out.len();
                    pp.push(mkpp(pos, 1, FixKind::Pc8, name, add));
                    out.push(0);
                } else {
                    emit_start(&mut out, norm, 0, None, op16_for(norm, br_sz), false, false, None, false, ctx);
                    out.push(if is_call { 0xE8 } else { 0xE9 });
                    let pos = out.len();
                    if br_sz == 2 {
                        pp.push(mkpp(pos, 2, FixKind::Pc16, name, add));
                        out.extend_from_slice(&[0, 0]);
                    } else {
                        let k = if hint == RelocHint::Plt { FixKind::Plt32 } else { FixKind::Pc32 };
                        pp.push(mkpp(pos, 4, k, name, add));
                        out.extend_from_slice(&[0, 0, 0, 0]);
                    }
                }
            } else if let Some(v) = const_imm(&insn.args[0]) {
                emit_start(&mut out, norm, 0, None, op16_for(norm, br_sz), false, false, None, false, ctx);
                out.push(if is_call { 0xE8 } else { 0xE9 });
                if br_sz == 2 { out.extend_from_slice(&(v as i16).to_le_bytes()); }
                else { out.extend_from_slice(&(v as i32).to_le_bytes()); }
            } else if op_reg(&insn.args[0]).is_some() || matches!(insn.args[0], Operand::Mem(_)) {
                let digit = if is_call { 2 } else { 4 };
                let csz: u8 = if norm.hw16 { explicit.unwrap_or(4) } else { 4 };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, csz, None, 0, &[0xFF], Some(digit))?;
            } else if is_memlike(&insn.args[0]) {
                // Sym operand reaches branch_target above; Mem handled above. Label handled above.
                return Err(format!("unsupported instruction '{}': bad operands", full));
            } else { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            Ok(())
        })()),
        "ret" => done!((|| {
            let explicit = if insn.size != 0 { Some(insn.size) } else { norm.suffix };
            let ret_sz: u8 = match explicit {
                Some(2) => 2, Some(4) => 4,
                _ => if norm.hw16 && !norm.gcc16 { 2 } else { 4 },
            };
            let op16 = op16_for(norm, ret_sz);
            if insn.args.is_empty() {
                emit_start(&mut out, norm, 0, None, op16, false, false, None, false, ctx);
                out.push(0xC3);
            } else if insn.args.len() == 1 {
                emit_start(&mut out, norm, 0, None, op16, false, false, None, false, ctx);
                out.push(0xC2);
                imm_bytes(&mut out, &mut pp, &insn.args[0], 2, FixKind::Abs16, FixKind::Pc16)?;
            } else { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            Ok(())
        })()),
        "lret" => done!((|| {
            let szl: u8 = match full { "lretw" => 2, "lretl" => 4, "lretq" => 8, _ => norm.eff_size(insn, ctx.is64) };
            let w = ctx.is64 && szl == 8;
            emit_start(&mut out, norm, 0, None, op16_for(norm, szl), w, false, None, false, ctx);
            if insn.args.is_empty() {
                out.push(0xCB);
            } else if insn.args.len() == 1 {
                out.push(0xCA);
                imm_bytes(&mut out, &mut pp, &insn.args[0], 2, FixKind::Abs16, FixKind::Pc16)?;
            } else { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            Ok(())
        })()),
        "ljmp" | "lcall" => done!((|| {
            let is_call = base == "lcall";
            let szl: u8 = match full { "ljmpw" | "lcallw" => 2, "ljmpq" | "lcallq" => 8, _ => 4 };
            if insn.args.len() == 2 {
                // EA ptr: offset (szl bytes) then segment (2 bytes)
                let w = ctx.is64 && szl == 8;
                emit_start(&mut out, norm, 0, None, op16_for(norm, szl), w, false, None, false, ctx);
                out.push(0xEA);
                imm_bytes(&mut out, &mut pp, &insn.args[1], szl, FixKind::Abs32S, FixKind::Pc32)?;
                imm_bytes(&mut out, &mut pp, &insn.args[0], 2, FixKind::Abs16, FixKind::Pc16)?;
            } else if insn.args.len() == 1 && (op_reg(&insn.args[0]).is_some() || is_memlike(&insn.args[0])) {
                let digit = if is_call { 3 } else { 5 };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, szl, None, 0, &[0xFF], Some(digit))?;
            } else { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            Ok(())
        })()),
        "pusha" | "popa" | "pushad" | "popad" => done!((|| {
            if !insn.args.is_empty() { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let (opb, szl): (u8, u8) = match full {
                "pushaw" => (0x60, 2), "popaw" => (0x61, 2),
                "pushal" | "pushad" => (0x60, 4), "popal" | "popad" => (0x61, 4),
                _ if base == "pusha" => (0x60, norm.eff_size(insn, ctx.is64)),
                _ => (0x61, norm.eff_size(insn, ctx.is64)),
            };
            emit_start(&mut out, norm, 0, None, op16_for(norm, szl), false, false, None, false, ctx);
            out.push(opb);
            Ok(())
        })()),
        "loop" | "loope" | "loopz" | "loopne" | "loopnz" | "jcxz" | "jecxz" | "jrcxz" => done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let opb: u8 = match base { "loop" => 0xE2, "loope" | "loopz" => 0xE1, "loopne" | "loopnz" => 0xE0, _ => 0xE3 };
            if full == "jecxz" { out.push(0x67); }
            emit_start(&mut out, norm, 0, None, false, false, false, None, false, ctx);
            out.push(opb);
            if let Some((name, add, hint)) = branch_target(&insn.args[0]) {
                let _ = hint;
                let pos = out.len();
                pp.push(mkpp(pos, 1, FixKind::Pc8, name, add));
                out.push(0);
            } else if let Some(v) = const_imm(&insn.args[0]) { out.push(v as u8); }
            else { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            Ok(())
        })()),
        "enter" => done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            emit_start(&mut out, norm, 0, None, false, false, false, None, false, ctx);
            out.push(0xC8);
            imm_bytes(&mut out, &mut pp, &insn.args[0], 2, FixKind::Abs16, FixKind::Pc16)?;
            imm_bytes(&mut out, &mut pp, &insn.args[1], 1, FixKind::Abs8, FixKind::Pc8)?;
            Ok(())
        })()),
        "int" => done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            emit_start(&mut out, norm, 0, None, false, false, false, None, false, ctx);
            out.push(0xCD);
            imm_bytes(&mut out, &mut pp, &insn.args[0], 1, FixKind::Abs8, FixKind::Pc8)?;
            Ok(())
        })()),
        "lea" => done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            // AT&T: [mem, dstReg]; tolerate Intel [dstReg, mem]
            let (si, di) = if op_reg(&insn.args[0]).is_some() && is_memlike(&insn.args[1]) && op_reg(&insn.args[1]).is_none() { (1, 0) } else { (0, 1) };
            let dst = op_reg(&insn.args[di]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            if !is_memlike(&insn.args[si]) { return Err(format!("unsupported instruction '{}': lea source must be memory", full)); }
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((di, dst)), si, &[0x8D], None)?;
            Ok(())
        })()),
        "inc" | "dec" => done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let digit = if base == "inc" { 0 } else { 1 };
            let opb: u8 = if sz == 1 { 0xFE } else { 0xFF };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[opb], Some(digit))?;
            Ok(())
        })()),
        "neg" | "not" | "mul" | "div" | "idiv" => done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let digit: u32 = match base { "not" => 2, "neg" => 3, "mul" => 4, "div" => 6, _ => 7 };
            let opb: u8 = if sz == 1 { 0xF6 } else { 0xF7 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[opb], Some(digit))?;
            Ok(())
        })()),
        _ => {}
    }
    // ---- movabs ----
    if base == "movabs" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let dreg = op_reg(&insn.args[1]);
            let sreg = op_reg(&insn.args[0]);
            if sreg.is_some() && matches!(insn.args[1], Operand::Imm(_) | Operand::ImmSym(..)) && dreg.is_none() {
                // Intel-order [dst, imm] tolerance
                let r = sreg.unwrap();
                let (code, ext) = reg_code(insn, 0, r);
                emit_start_b(&mut out, norm, None, false, true, ext, false, ctx);
                out.push(0xB8 | (code & 7) as u8);
                match &insn.args[1] {
                    Operand::Imm(v) => out.extend_from_slice(&v.to_le_bytes()),
                    _ => { imm_bytes(&mut out, &mut pp, &insn.args[1], 8, FixKind::Abs64, FixKind::Pc32)?; }
                }
                return Ok(());
            }
            if dreg.is_some() && matches!(insn.args[0], Operand::Imm(_) | Operand::ImmSym(..)) {
                let r = dreg.unwrap();
                let (code, ext) = reg_code(insn, 1, r);
                emit_start_b(&mut out, norm, None, false, true, ext, false, ctx);
                out.push(0xB8 | (code & 7) as u8);
                match &insn.args[0] {
                    Operand::Imm(v) => out.extend_from_slice(&v.to_le_bytes()),
                    _ => { imm_bytes(&mut out, &mut pp, &insn.args[0], 8, FixKind::Abs64, FixKind::Pc32)?; }
                }
                return Ok(());
            }
            // memory forms behave as movq
            if let Some(sr) = sreg {
                if is_memlike(&insn.args[1]) {
                    return emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 8, Some((0, sr)), 1, &[0x89], None);
                }
            }
            if let Some(dr) = dreg {
                if is_memlike(&insn.args[0]) {
                    return emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 8, Some((1, dr)), 0, &[0x8B], None);
                }
            }
            Err(format!("unsupported instruction '{}': bad operands", full))
        })());
    }
    // ---- movzx / movsx / movsxd ----
    let mzx: Option<(bool, Option<u8>, Option<u8>)> = {
        let f = full;
        if f == "movsxd" || f == "movslq" { Some((true, Some(4), None)) }
        else if base == "movsx" {
            // Parser emits movsxb/movsxw for AT&T movsbl/movsbq/movswl/
            // movswq; normalize strips the trailing source-size letter.
            Some((true, norm.suffix, None))
        } else if f.len() == 6 && (f.starts_with("movz") || f.starts_with("movs")) {
            let b1 = f.as_bytes()[4] as char; let b2 = f.as_bytes()[5] as char;
            let src = match b1 { 'b' => Some(1), 'w' => Some(2), _ => None };
            let dst = suffix_size(b2);
            match src { Some(s) => Some((f.as_bytes()[3] == b's', Some(s), dst)), None => None }
        } else if base == "movz" || base == "movs" {
            // normalize() stripped the src-size letter: movzwl -> base
            // "movz" suffix 2; movzbl -> "movz" suffix 1.
            Some((base == "movs", norm.suffix, None))
        } else if f == "movzx" { Some((false, None, None)) }
        else if f == "movsx" { Some((true, None, None)) }
        else { None }
    };
    if let Some((sign, src_sz_opt, dst_sz_opt)) = mzx {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let dst = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            let src_sz = src_sz_opt.unwrap_or(if insn.size == 2 && is_memlike(&insn.args[0]) { 2 } else { 1 });
            let dsz = dst_sz_opt.unwrap_or(sz);
            let opcode: &[u8] = if sign && src_sz == 4 { &[0x63] }
                else if sign && src_sz == 1 { &[0x0F, 0xBE] }
                else if sign { &[0x0F, 0xBF] }
                else if src_sz == 1 { &[0x0F, 0xB6] }
                else { &[0x0F, 0xB7] };
            // A 1-byte register source needs REX to distinguish spl/bpl/sil/dil
            // from ah/ch/dh/bh; the byte-size heuristic sees only the destination size.
            let src_force_rex = src_sz == 1 && match &insn.args[0] {
                Operand::Reg(r) if hi_code(insn, 0).is_none() => {
                    let c = r.num() & 7;
                    (4..=7).contains(&c) || r.num() > 7
                }
                _ => false,
            };
            emit_rm_op_force(&mut out, &mut pp, insn, norm, ctx, None, dsz, Some((1, dst)), 0, opcode, None, src_force_rex)?;
            Ok(())
        })());
    }
    // ---- shifts ----
    if let Some(digit) = shift_digit(base) {
        done!((|| {
            if insn.args.is_empty() || insn.args.len() > 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            // determine (count_idx, dst_idx); AT&T is [count, dst], tolerate reversed imm form
            let (ci, di) = if insn.args.len() == 1 { (usize::MAX, 0) }
                else if matches!(insn.args[0], Operand::Imm(_) | Operand::ImmSym(..)) { (0, 1) }
                else if matches!(insn.args[1], Operand::Imm(_) | Operand::ImmSym(..)) { (1, 0) }
                else if op_reg(&insn.args[0]) == Some(Reg::RCX) { (0, 1) }
                else if op_reg(&insn.args[1]) == Some(Reg::RCX) { (1, 0) }
                else { (0, 1) };
            let (opcode, is_imm): (u8, bool) = if ci == usize::MAX { (if sz == 1 { 0xD0 } else { 0xD1 }, false) }
                else {
                    match &insn.args[ci] {
                        Operand::Imm(v) if *v == 1 => (if sz == 1 { 0xD0 } else { 0xD1 }, false),
                        Operand::Imm(_) | Operand::ImmSym(..) => (if sz == 1 { 0xC0 } else { 0xC1 }, true),
                        Operand::Reg(Reg::RCX) => (if sz == 1 { 0xD2 } else { 0xD3 }, false),
                        Operand::Reg(r) if r.num() == 1 => (if sz == 1 { 0xD2 } else { 0xD3 }, false),
                        _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
                    }
                };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, di, &[opcode], Some(digit as u32))?;
            if is_imm { imm_bytes(&mut out, &mut pp, &insn.args[ci], 1, FixKind::Abs8, FixKind::Pc8)?; }
            Ok(())
        })());
    }
    if base == "shld" || base == "shrd" {
        done!((|| {
            let is_shld = base == "shld";
            if insn.args.len() == 2 {
                // [src, dst] by CL
                let src = op_reg(&insn.args[0]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
                let opb: &[u8] = if is_shld { &[0x0F, 0xA5] } else { &[0x0F, 0xAD] };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((0, src)), 1, opb, None)?;
                return Ok(());
            }
            if insn.args.len() != 3 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let src = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            match &insn.args[0] {
                Operand::Reg(r) if r.num() == 1 => {
                    let opb: &[u8] = if is_shld { &[0x0F, 0xA5] } else { &[0x0F, 0xAD] };
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, src)), 2, opb, None)?;
                }
                Operand::Imm(_) | Operand::ImmSym(..) => {
                    let opb: &[u8] = if is_shld { &[0x0F, 0xA4] } else { &[0x0F, 0xAC] };
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, src)), 2, opb, None)?;
                    imm_bytes(&mut out, &mut pp, &insn.args[0], 1, FixKind::Abs8, FixKind::Pc8)?;
                }
                _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
            }
            Ok(())
        })());
    }
    // ---- bt family ----
    if ["bt", "bts", "btr", "btc"].contains(&base) {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let (si, di) = if matches!(insn.args[1], Operand::Imm(_) | Operand::ImmSym(..)) && !matches!(insn.args[0], Operand::Imm(_) | Operand::ImmSym(..)) { (1, 0) } else { (0, 1) };
            match &insn.args[si] {
                Operand::Reg(sr) => {
                    let opb: u8 = match base { "bt" => 0xA3, "bts" => 0xAB, "btr" => 0xB3, _ => 0xBB };
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((si, *sr)), di, &[0x0F, opb], None)?;
                }
                Operand::Imm(_) | Operand::ImmSym(..) => {
                    let digit: u32 = match base { "bt" => 4, "bts" => 5, "btr" => 6, _ => 7 };
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, di, &[0x0F, 0xBA], Some(digit))?;
                    imm_bytes(&mut out, &mut pp, &insn.args[si], 1, FixKind::Abs8, FixKind::Pc8)?;
                }
                _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
            }
            Ok(())
        })());
    }
    // ---- imul ----
    if base == "imul" {
        done!((|| {
            if insn.args.len() == 1 {
                let opb: u8 = if sz == 1 { 0xF6 } else { 0xF7 };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[opb], Some(5))?;
                return Ok(());
            }
            if insn.args.len() == 2 {
                // AT&T [src, dstReg]; tolerate [dstReg, imm]
                if matches!(insn.args[1], Operand::Imm(_) | Operand::ImmSym(..)) && op_reg(&insn.args[0]).is_some() {
                    let dst = op_reg(&insn.args[0]).unwrap();
                    let use8 = matches!(&insn.args[1], Operand::Imm(v) if fits_i8(*v));
                    let opb: u8 = if use8 { 0x6B } else { 0x69 };
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((0, dst)), 0, &[opb], None)?;
                    if use8 { imm_bytes(&mut out, &mut pp, &insn.args[1], 1, FixKind::Abs8, FixKind::Pc8)?; }
                    else { imm_bytes(&mut out, &mut pp, &insn.args[1], if sz == 2 { 2 } else { 4 }, FixKind::Abs32S, FixKind::Pc32)?; }
                    return Ok(());
                }
                let dst = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
                match &insn.args[0] {
                    Operand::Imm(v) => {
                        if fits_i8(*v) {
                            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dst)), 1, &[0x6B], None)?;
                            out.push(*v as u8);
                        } else {
                            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dst)), 1, &[0x69], None)?;
                            imm_bytes(&mut out, &mut pp, &insn.args[0], if sz == 2 { 2 } else { 4 }, FixKind::Abs32S, FixKind::Pc32)?;
                        }
                    }
                    Operand::ImmSym(..) => {
                        emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dst)), 1, &[0x69], None)?;
                        imm_bytes(&mut out, &mut pp, &insn.args[0], if sz == 2 { 2 } else { 4 }, FixKind::Abs32S, FixKind::Pc32)?;
                    }
                    op if op_reg(op).is_some() || is_memlike(op) => {
                        emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dst)), 0, &[0x0F, 0xAF], None)?;
                    }
                    _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
                }
                return Ok(());
            }
            if insn.args.len() == 3 {
                // [imm, srcRm, dstReg]
                let dst = op_reg(&insn.args[2]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
                let use8 = matches!(&insn.args[0], Operand::Imm(v) if fits_i8(*v));
                let opb: u8 = if use8 { 0x6B } else { 0x69 };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((2, dst)), 1, &[opb], None)?;
                if use8 { imm_bytes(&mut out, &mut pp, &insn.args[0], 1, FixKind::Abs8, FixKind::Pc8)?; }
                else { imm_bytes(&mut out, &mut pp, &insn.args[0], if sz == 2 { 2 } else { 4 }, FixKind::Abs32S, FixKind::Pc32)?; }
                return Ok(());
            }
            Err(format!("unsupported instruction '{}': bad operands", full))
        })());
    }
    // ---- xchg / bswap ----
    if base == "xchg" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let a = op_reg(&insn.args[0]); let b = op_reg(&insn.args[1]);
            if sz != 1 {
                if let (Some(aa), Some(bb)) = (a, b) {
                    if aa.num() == 0 || bb.num() == 0 {
                        let other = if aa.num() == 0 { bb } else { aa };
                        let oi = if aa.num() == 0 { 1 } else { 0 };
                        let (code, ext) = reg_code(insn, oi, other);
                        emit_start_b(&mut out, norm, None, op16_for(norm, sz), ctx.is64 && sz == 8, ext, false, ctx);
                        out.push(0x90 | (code & 7) as u8);
                        return Ok(());
                    }
                }
            }
            let (ri, di) = if a.is_some() { (0, 1) } else if b.is_some() { (1, 0) } else { return Err(format!("unsupported instruction '{}': bad operands", full)); };
            let sr = op_reg(&insn.args[ri]).unwrap();
            let opb: u8 = if sz == 1 { 0x86 } else { 0x87 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((ri, sr)), di, &[opb], None)?;
            Ok(())
        })());
    }
    if base == "bswap" {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let r = op_reg(&insn.args[0]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            let (code, ext) = reg_code(insn, 0, r);
            // Operand reg is in the opcode field: extension is REX.B.
            if op16_for(norm, sz) { out.push(0x66); }
            if ctx.is64 {
                let w = sz == 8;
                if w || ext { out.push(0x40 | ((w as u8) << 3) | (ext as u8)); }
            }
            out.extend_from_slice(&[0x0F, 0xC8 | code as u8]);
            Ok(())
        })());
    }
    // ---- rdrand/rdseed/rdpid: 0F C7 /6,/7 on register operand ----
    if base == "rdrand" || base == "rdseed" || base == "rdpid" {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let r = op_reg(&insn.args[0]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            let (code, ext) = reg_code(insn, 0, r);
            let field: u8 = if base == "rdrand" { 6 } else { 7 };
            // Hand-emit prefixes: the operand reg is the r/m field, so its
            // extension is REX.B (emit_start's reg_ext would be REX.R).
            if base == "rdpid" { out.push(0xF3); }
            if op16_for(norm, sz) && base != "rdpid" { out.push(0x66); }
            if ctx.is64 {
                let w = base != "rdpid" && sz == 8;
                if w || ext { out.push(0x40 | ((w as u8) << 3) | (ext as u8)); }
            }
            out.extend_from_slice(&[0x0F, 0xC7, 0xC0 | (field << 3) | code as u8]);
            Ok(())
        })());
    }
    // ---- cmpxchg8b/16b: 0F C7 /1 on memory operand ----
    if full == "cmpxchg8b" || full == "cmpxchg16b" || base == "cmpxchg8" || base == "cmpxchg16" {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let w16 = full.contains("16") || base.contains("16");
            let sz: u8 = if w16 && ctx.is64 { 8 } else { 4 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[0x0F, 0xC7], Some(1))?;
            Ok(())
        })());
    }
    // ---- cmpxchg / xadd / movbe / movnti / crc32 / popcnt family ----
    if ["cmpxchg", "xadd"].contains(&base) {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let sr = op_reg(&insn.args[0]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            let (b0, b1): (u8, u8) = if base == "cmpxchg" { (0xB0, 0xB1) } else { (0xC0, 0xC1) };
            let opb: u8 = if sz == 1 { b0 } else { b1 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((0, sr)), 1, &[0x0F, opb], None)?;
            Ok(())
        })());
    }
    if base == "movbe" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            if is_memlike(&insn.args[0]) && op_reg(&insn.args[1]).is_some() {
                let dr = op_reg(&insn.args[1]).unwrap();
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dr)), 0, &[0x0F, 0x38, 0xF0], None)?;
            } else if op_reg(&insn.args[0]).is_some() && is_memlike(&insn.args[1]) {
                let sr = op_reg(&insn.args[0]).unwrap();
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((0, sr)), 1, &[0x0F, 0x38, 0xF1], None)?;
            } else { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            Ok(())
        })());
    }
    if base == "movnti" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let sr = op_reg(&insn.args[0]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((0, sr)), 1, &[0x0F, 0xC3], None)?;
            Ok(())
        })());
    }
    if ["crc32", "popcnt", "lzcnt", "tzcnt"].contains(&base) || ((base == "bsr" || base == "bsf") && (norm.has_prefix("rep") || norm.has_prefix("repz"))) {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let dst = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            let (mand, opcode): (Option<u8>, &[u8]) = match base {
                "crc32" => (Some(0xF2), if sz == 1 { &[0x0F, 0x38, 0xF0][..] } else { &[0x0F, 0x38, 0xF1][..] }),
                "popcnt" => (Some(0xF3), &[0x0F, 0xB8][..]),
                "lzcnt" | "bsr" => (Some(0xF3), &[0x0F, 0xBD][..]),
                _ => (Some(0xF3), &[0x0F, 0xBC][..]),
            };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, sz, Some((1, dst)), 0, opcode, None)?;
            Ok(())
        })());
    }
    if base == "bsr" || base == "bsf" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let dst = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            let opb: u8 = if base == "bsr" { 0xBD } else { 0xBC };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dst)), 0, &[0x0F, opb], None)?;
            Ok(())
        })());
    }
    // ---- in / out ----
    if base == "in" || base == "out" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let is_in = base == "in";
            let port_op = if is_in { &insn.args[0] } else { &insn.args[1] };
            emit_start(&mut out, norm, 0, None, op16_for(norm, sz), false, false, None, false, ctx);
            match port_op {
                Operand::Imm(v) => {
                    out.push(match (is_in, sz == 1) { (true, true) => 0xE4, (true, false) => 0xE5, (false, true) => 0xE6, _ => 0xE7 });
                    out.push(*v as u8);
                }
                Operand::ImmSym(..) => {
                    out.push(match (is_in, sz == 1) { (true, true) => 0xE4, (true, false) => 0xE5, (false, true) => 0xE6, _ => 0xE7 });
                    imm_bytes(&mut out, &mut pp, port_op, 1, FixKind::Abs8, FixKind::Pc8)?;
                }
                Operand::Reg(Reg::RDX) => {
                    out.push(match (is_in, sz == 1) { (true, true) => 0xEC, (true, false) => 0xED, (false, true) => 0xEE, _ => 0xEF });
                }
                _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
            }
            Ok(())
        })());
    }
    // ---- system groups ----
    if ["lgdt", "lidt", "sgdt", "sidt", "lmsw", "smsw", "invlpg"].contains(&base) {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let digit: u32 = match base { "sgdt" => 0, "sidt" => 1, "lgdt" => 2, "lidt" => 3, "smsw" => 4, "lmsw" => 6, _ => 7 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[0x0F, 0x01], Some(digit))?;
            Ok(())
        })());
    }
    if base == "verr" || base == "verw" {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let digit: u32 = if base == "verr" { 4 } else { 5 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[0x0F, 0x00], Some(digit))?;
            Ok(())
        })());
    }
    if base == "lar" || base == "lsl" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let dst = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            let opb: u8 = if base == "lar" { 0x02 } else { 0x03 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dst)), 0, &[0x0F, opb], None)?;
            Ok(())
        })());
    }
    if ["fxsave", "fxsave64", "fxrstor", "fxrstor64", "xsave", "xsave64", "xrstor", "xsaveopt", "clflush", "clflushopt", "ldmxcsr", "stmxcsr"].contains(&full) {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let digit: u32 = match full {
                "fxsave" | "fxsave64" => 0, "fxrstor" | "fxrstor64" => 1,
                "ldmxcsr" => 2, "stmxcsr" => 3,
                "xsave" | "xsave64" => 4, "xrstor" => 5, "xsaveopt" => 6, _ => 7,
            };
            let mand = if full == "clflushopt" { Some(0x66) } else { None };
            let w = full.ends_with("64");
            // emit_rm_op derives W from sz==8; pass sz=8 when 64 form requested
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, if w { 8 } else { 4 }, None, 0, &[0x0F, 0xAE], Some(digit))?;
            Ok(())
        })());
    }
    if ["prefetchnta", "prefetcht0", "prefetcht1", "prefetcht2", "prefetchw"].contains(&full) {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            if full == "prefetchw" {
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 4, None, 0, &[0x0F, 0x0D], Some(1))?;
            } else {
                let digit: u32 = match full { "prefetchnta" => 0, "prefetcht0" => 1, "prefetcht1" => 2, _ => 3 };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 4, None, 0, &[0x0F, 0x18], Some(digit))?;
            }
            Ok(())
        })());
    }
    if ["rdfsbase", "rdgsbase", "wrfsbase", "wrgsbase"].contains(&base) {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            // Encodings verified against GNU as: reg field rdfs=0 rdgs=1 wrfs=2 wrgs=3.
            let digit: u32 = match base { "rdfsbase" => 0, "rdgsbase" => 1, "wrfsbase" => 2, _ => 3 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0xF3), sz, None, 0, &[0x0F, 0xAE], Some(digit))?;
            Ok(())
        })());
    }
    if base == "invpcid" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let dr = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), sz, Some((1, dr)), 0, &[0x0F, 0x38, 0x82], None)?;
            Ok(())
        })());
    }
    if ["sldt", "str", "lldt", "ltr", "verr", "verw"].contains(&base) {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let digit: u32 = match base { "sldt" => 0, "str" => 1, "lldt" => 2, "ltr" => 3, "verr" => 4, _ => 5 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[0x0F, 0x00], Some(digit))?;
            Ok(())
        })());
    }
    if base == "arpl" && !ctx.is64 {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let sr = op_reg(&insn.args[0]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((0, sr)), 1, &[0x63], None)?;
            Ok(())
        })());
    }

    None
}
pub(super) fn emit_vex_rm(out: &mut Vec<u8>, pparts: &mut Vec<PPart>, norm: &Norm, plan: &RmPlan,
               reg_field: u32, reg_ext: bool, pp: u8, map: u8, w: bool, l: bool,
               vvvv: u32, opcode: u8) -> Result<(), String> {
    if norm.hw16 {
        return Err("VEX instructions are not available in 16-bit mode".to_string());
    }
    if plan.addr67 { out.push(0x67); }
    if plan.seg != 0 { out.push(plan.seg); }
    let inv = |b: bool| (!b) as u8;
    let vvvv_bits = ((!vvvv) & 0xF) as u8;
    if map == 1 && !w && !plan.ext_x && !plan.ext_b {
        out.push(0xC5);
        out.push((inv(reg_ext) << 7) | (vvvv_bits << 3) | ((l as u8) << 2) | (pp & 3));
    } else {
        out.push(0xC4);
        out.push((inv(reg_ext) << 7) | (inv(plan.ext_x) << 6) | (inv(plan.ext_b) << 5) | (map & 0x1F));
        out.push(((w as u8) << 7) | (vvvv_bits << 3) | ((l as u8) << 2) | (pp & 3));
    }
    out.push(opcode);
    emit_rm(out, pparts, plan, reg_field);
    Ok(())
}

pub(super) fn try_vex(insn: &Insn, norm: &Norm, ctx: Ctx) -> Option<Result<(Vec<u8>, Vec<PPart>), String>> {
    let full = norm.full.as_str();
    // BMI2 variable shifts: shrx/shlx/sarx share opcode F7 in the 0F38 map.
    // The shift count travels in VEX.vvvv, the value in r/m and the
    // destination in ModRM.reg (AT&T order: count, value, dest).
    let shift_pp = match norm.base.as_str() {
        "shrx" => Some(3u8),
        "shlx" => Some(1u8),
        "sarx" => Some(2u8),
        _ => None,
    };
    if let Some(pp) = shift_pp {
        let mut out: Vec<u8> = Vec::new();
        let mut pparts: Vec<PPart> = Vec::new();
        let bad = || format!("unsupported instruction '{}': bad operands", full);
        let r: Result<(), String> = (|| {
            if insn.args.len() != 3 {
                return Err(bad());
            }
            let count = op_reg(&insn.args[0]).ok_or_else(bad)?;
            let dest = op_reg(&insn.args[2]).ok_or_else(bad)?;
            let w = norm.eff_size(insn, ctx.is64) == 8;
            let (code, ext) = reg_code(insn, 2, dest);
            let plan = plan_rm(insn, 1, &insn.args[1], ctx)?;
            emit_vex_rm(&mut out, &mut pparts, norm, &plan, code, ext, pp, 2, w, false, count.num(), 0xF7)
        })();
        return Some(match r {
            Ok(()) => Ok((out, pparts)),
            Err(e) => Err(e),
        });
    }
    // name -> (pp, map, load opcode, store opcode, scalar)
    let (pp, map, load, store, scalar): (u8, u8, u8, u8, bool) = match full {
        "vmovaps" => (0, 1, 0x28, 0x29, false),
        "vmovapd" => (1, 1, 0x28, 0x29, false),
        "vmovups" => (0, 1, 0x10, 0x11, false),
        "vmovupd" => (1, 1, 0x10, 0x11, false),
        "vmovdqa" => (1, 1, 0x6F, 0x7F, false),
        "vmovdqu" => (2, 1, 0x6F, 0x7F, false),
        "vmovss" => (2, 1, 0x10, 0x11, true),
        "vmovsd" => (3, 1, 0x10, 0x11, true),
        "vmovntps" => (0, 1, 0, 0x2B, false),
        "vmovntpd" => (1, 1, 0, 0x2B, false),
        "vmovntdq" => (1, 1, 0, 0xE7, false),
        "vmovntdqa" => (1, 2, 0x2A, 0, false),
        _ => return None,
    };
    let mut out: Vec<u8> = Vec::new();
    let mut pparts: Vec<PPart> = Vec::new();
    let err = || format!("unsupported instruction '{}': bad operands", full);
    let r: Result<(), String> = (|| {
        if insn.args.len() != 2 { return Err(err()); }
        if norm.has_prefix("lock") { out.push(0xF0); }
        let dst = &insn.args[1];
        let src = &insn.args[0];
        let dst_vec = op_reg(dst).filter(|r| r.is_vec());
        let src_vec = op_reg(src).filter(|r| r.is_vec());
        let dst_mem = is_memlike(dst) && op_reg(dst).is_none();
        let src_mem = is_memlike(src) && op_reg(src).is_none();
        if let Some(dr) = dst_vec {
            if load == 0 || !(src_vec.is_some() || src_mem) { return Err(err()); }
            if let Some(sr) = src_vec {
                if sr.is_ymm() != dr.is_ymm() { return Err(err()); }
            }
            let l = dr.is_ymm();
            if scalar && l { return Err(err()); }
            let (code, ext) = reg_code(insn, 1, dr);
            let plan = plan_rm(insn, 0, src, ctx)?;
            emit_vex_rm(&mut out, &mut pparts, norm, &plan, code, ext, pp, map, false, l, 0, load)?;
            return Ok(());
        }
        if dst_mem {
            let sr = src_vec.ok_or_else(err)?;
            if store == 0 { return Err(err()); }
            let l = sr.is_ymm();
            if scalar && l { return Err(err()); }
            let (code, ext) = reg_code(insn, 0, sr);
            let plan = plan_rm(insn, 1, dst, ctx)?;
            emit_vex_rm(&mut out, &mut pparts, norm, &plan, code, ext, pp, map, false, l, 0, store)?;
            return Ok(());
        }
        Err(err())
    })();
    Some(match r { Ok(()) => Ok((out, pparts)), Err(e) => Err(e) })
}

pub(super) fn try_sse(insn: &Insn, norm: &Norm, ctx: Ctx) -> Option<Result<(Vec<u8>, Vec<PPart>), String>> {
    let full = norm.full.as_str();
    let has_xmm = insn.args.iter().any(|a| matches!(a, Operand::Reg(r) if r.is_xmm()));
    // movss/movsd encoded as plain mov with xmm operands and explicit size
    let base_owned: String = if full == "mov" && has_xmm {
        let has_gp = insn.args.iter().any(|a| matches!(a, Operand::Reg(r) if !r.is_xmm()));
        if has_gp {
            // GP<->xmm moves are movq/movd, never movsd/movss.
            if insn.size == 8 { "movq".to_string() } else { "movd".to_string() }
        } else if insn.size == 8 { "movsd".to_string() } else { "movss".to_string() }
    } else { full.to_string() };
    let base: &str = &base_owned;
    // moves: name -> (mandatory, load opcode(s), store opcode(s))
    let move_entry: Option<(Option<u8>, &[u8], &[u8])> = match base {
        "movss" => Some((Some(0xF3), &[0x0F, 0x10], &[0x0F, 0x11])),
        "movsd" => Some((Some(0xF2), &[0x0F, 0x10], &[0x0F, 0x11])),
        "movaps" => Some((None, &[0x0F, 0x10], &[0x0F, 0x11])),
        "movapd" => Some((Some(0x66), &[0x0F, 0x10], &[0x0F, 0x11])),
        "movups" => Some((None, &[0x0F, 0x10], &[0x0F, 0x11])),
        "movupd" => Some((Some(0x66), &[0x0F, 0x10], &[0x0F, 0x11])),
        "movdqa" => Some((Some(0x66), &[0x0F, 0x6F], &[0x0F, 0x7F])),
        "movdqu" => Some((Some(0xF3), &[0x0F, 0x6F], &[0x0F, 0x7F])),
        "movhps" => Some((None, &[0x0F, 0x16], &[0x0F, 0x17])),
        "movhpd" => Some((Some(0x66), &[0x0F, 0x16], &[0x0F, 0x17])),
        "movlps" => Some((None, &[0x0F, 0x12], &[0x0F, 0x13])),
        "movlpd" => Some((Some(0x66), &[0x0F, 0x12], &[0x0F, 0x13])),
        "movntps" => Some((None, &[0x0F, 0x2B], &[0x0F, 0x2B])),
        "movntpd" => Some((Some(0x66), &[0x0F, 0x2B], &[0x0F, 0x2B])),
        "movntdq" => Some((Some(0x66), &[0x0F, 0xE7], &[0x0F, 0xE7])),
        _ => None,
    };
    // cvt table: name -> (mandatory, opcode byte 2)
    let cvt_entry: Option<(Option<u8>, u8)> = match base {
        "cvtss2sd" => Some((Some(0xF3), 0x5A)), "cvtsd2ss" => Some((Some(0xF2), 0x5A)),
        "cvtps2pd" => Some((None, 0x5A)), "cvtpd2ps" => Some((Some(0x66), 0x5A)),
        "cvtss2si" => Some((Some(0xF3), 0x2D)), "cvtsd2si" => Some((Some(0xF2), 0x2D)),
        "cvtsi2ss" => Some((Some(0xF3), 0x2A)), "cvtsi2sd" => Some((Some(0xF2), 0x2A)),
        "cvttss2si" => Some((Some(0xF3), 0x2C)), "cvttsd2si" => Some((Some(0xF2), 0x2C)),
        "cvtdq2ps" => Some((None, 0x5B)), "cvttps2dq" => Some((Some(0xF3), 0x5B)),
        "cvtps2dq" => Some((Some(0x66), 0x5B)),
        "cvtpd2dq" => Some((Some(0x66), 0xE6)), "cvttpd2dq" => Some((Some(0xF3), 0xE6)),
        "cvtdq2pd" => Some((Some(0x66), 0xE6)),
        _ => None,
    };
    // SSE2 integer binary ops: name -> opcode byte (66 mandatory)
    let int_entry: Option<u8> = match base {
        "pand" => Some(0xDB), "pandn" => Some(0xDF), "por" => Some(0xEB), "pxor" => Some(0xEF),
        "paddb" => Some(0xFC), "paddw" => Some(0xFD), "paddd" => Some(0xFE), "paddq" => Some(0xD4),
        "psubb" => Some(0xF8), "psubw" => Some(0xF9), "psubd" => Some(0xFA), "psubq" => Some(0xFB),
        "psubusb" => Some(0xD8), "psubusw" => Some(0xD9),
        "paddusb" => Some(0xDC), "paddusw" => Some(0xDD),
        "paddsb" => Some(0xEC), "paddsw" => Some(0xED),
        "psubsb" => Some(0xE8), "psubsw" => Some(0xE9),
        "pcmpeqb" => Some(0x74), "pcmpeqw" => Some(0x75), "pcmpeqd" => Some(0x76),
        "pcmpgtb" => Some(0x64), "pcmpgtw" => Some(0x65), "pcmpgtd" => Some(0x66),
        "pmulhw" => Some(0xE5), "pmullw" => Some(0xD5), "pmuludq" => Some(0xF4),
        "packsswb" => Some(0x63), "packssdw" => Some(0x6B), "packuswb" => Some(0x67),
        "punpcklbw" => Some(0x60), "punpcklwd" => Some(0x61), "punpckldq" => Some(0x62),
        "punpckhbw" => Some(0x68), "punpckhwd" => Some(0x69), "punpckhdq" => Some(0x6A),
        "psadbw" => Some(0xF6), "pavgb" => Some(0xE0), "pavgw" => Some(0xE3),
        "pmaxub" => Some(0xDE), "pminub" => Some(0xDA), "pmaxsw" => Some(0xEE), "pminsw" => Some(0xEA),
        "maskmovq" => Some(0xF7), "maskmovdqu" => Some(0xF7),
        _ => None,
    };
    // scalar/packed fp arithmetic by suffix
    let (fp_stem, fp_suf): (Option<&str>, Option<&str>) = {
        let sufs = ["ss", "sd", "ps", "pd"];
        let mut found: Option<(&str, &str)> = None;
        for sfx in sufs {
            if let Some(stem) = base.strip_suffix(sfx) {
                if ["add", "sub", "mul", "div", "min", "max", "and", "andn", "or", "xor", "sqrt", "rsqrt", "rcp"].contains(&stem) {
                    found = Some((stem, sfx)); break;
                }
            }
        }
        match found { Some((a, b)) => (Some(a), Some(b)), None => (None, None) }
    };
    let is_sse = move_entry.is_some() || cvt_entry.is_some() || int_entry.is_some() || fp_stem.is_some()
        || ["movq", "movd", "movmskps", "movmskpd", "pmovmskb", "ptest", "ucomiss", "ucomisd", "comiss", "comisd",
            "movlhps", "movhlps", "movddup", "movsldup", "movshdup", "shufps", "shufpd", "unpcklps", "unpckhps",
            "unpcklpd", "unpckhpd", "haddps", "hsubps", "haddpd", "hsubpd", "pshufd", "pshufhw", "pshuflw", "pshufw",
            "pinsrb", "pinsrw", "pinsrd", "pinsrq", "pextrb", "pextrw", "pextrd", "pextrq", "pmulld", "pmulhrsw",
            "movntdqa", "unpcklqdq", "unpckhqdq",
            "aesdec", "aesdeclast", "aesenc", "aesenclast", "aesimc", "aeskeygenassist", "pclmulqdq"].contains(&base)
        || (base.starts_with("cmp") && (base.ends_with("ps") || base.ends_with("pd") || base.ends_with("ss") || base.ends_with("sd")));
    if !is_sse { return None; }
    let mut out: Vec<u8> = Vec::new(); let mut pp: Vec<PPart> = Vec::new();
    let err = || format!("unsupported instruction '{}': bad operands", full);
    let r: Result<(), String> = (|| {
        if let Some((mand, load, store)) = move_entry {
            if insn.args.len() != 2 { return Err(err()); }
            let dst_is_mem = matches!(insn.args[1], Operand::Mem(_)) || is_memlike(&insn.args[1]) && op_reg(&insn.args[1]).is_none();
            let dst_xmm = op_reg(&insn.args[1]).map(|r| r.is_xmm()).unwrap_or(false);
            if dst_is_mem && !dst_xmm {
                let sr = op_reg(&insn.args[0]).ok_or_else(err)?;
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((0, sr)), 1, store, None)?;
            } else {
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, load, None)?;
            }
            return Ok(());
        }
        match base {
            "movq" | "movd" => {
                if insn.args.len() != 2 { return Err(err()); }
                let is_q = base == "movq";
                let dst_xmm = op_reg(&insn.args[1]).map(|r| r.is_xmm()).unwrap_or(false);
                let src_xmm = op_reg(&insn.args[0]).map(|r| r.is_xmm()).unwrap_or(false);
                if dst_xmm {
                    let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                    if is_q && is_memlike(&insn.args[0]) && op_reg(&insn.args[0]).is_none() {
                        emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0xF3), 4, Some((1, dr)), 0, &[0x0F, 0x7E], None)?;
                    } else {
                        emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), if is_q { 8 } else { 4 }, Some((1, dr)), 0, &[0x0F, 0x6E], None)?;
                    }
                } else if src_xmm {
                    let sr = op_reg(&insn.args[0]).ok_or_else(err)?;
                    let dst_is_mem = matches!(insn.args[1], Operand::Mem(_)) || is_memlike(&insn.args[1]) && op_reg(&insn.args[1]).is_none();
                    if dst_is_mem {
                        // movq/movd mem <- xmm: reg field = xmm source.
                        if is_q {
                            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), 8, Some((0, sr)), 1, &[0x0F, 0xD6], None)?;
                        } else {
                            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), 4, Some((0, sr)), 1, &[0x0F, 0x7E], None)?;
                        }
                    } else {
                        // movq/movd GP <- xmm: 0F 7E, reg field = GP dest, rm = xmm src
                        // (0F D6's r/m is an xmm register, trailing mm forms aside -
                        // encoding GP there silently moves xmm->xmm).
                        let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                        emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), if is_q { 8 } else { 4 }, Some((1, dr)), 0, &[0x0F, 0x7E], None)?;
                    }
                } else { return Err(err()); }
                return Ok(());
            }
            "movmskps" | "movmskpd" | "pmovmskb" => {
                if insn.args.len() != 2 { return Err(err()); }
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                let (mand, opb): (Option<u8>, &[u8]) = match base {
                    "movmskpd" => (Some(0x66), &[0x0F, 0x50][..]),
                    "pmovmskb" => (Some(0x66), &[0x0F, 0xD7][..]),
                    _ => (None, &[0x0F, 0x50][..]),
                };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, opb, None)?;
                return Ok(());
            }
            "ptest" | "pmulhrsw" | "pmulld" | "pshufb" => {
                if insn.args.len() != 2 { return Err(err()); }
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                let opcode: &[u8] = match base {
                    "ptest" => &[0x0F, 0x38, 0x17], "pmulhrsw" => &[0x0F, 0x38, 0x0B],
                    "pmulld" => &[0x0F, 0x38, 0x40], _ => &[0x0F, 0x38, 0x00],
                };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), 4, Some((1, dr)), 0, opcode, None)?;
                return Ok(());
            }
            "aesdec" | "aesdeclast" | "aesenc" | "aesenclast" | "aesimc" => {
                if insn.args.len() != 2 { return Err(err()); }
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                let opb: u8 = match base {
                    "aesimc" => 0xDB, "aesenc" => 0xDC, "aesenclast" => 0xDD,
                    "aesdec" => 0xDE, _ => 0xDF,
                };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), 4, Some((1, dr)), 0, &[0x0F, 0x38, opb], None)?;
                return Ok(());
            }
            "aeskeygenassist" | "pclmulqdq" => {
                if insn.args.len() != 3 { return Err(err()); }
                let dr = op_reg(&insn.args[2]).ok_or_else(err)?;
                let opb: u8 = if base == "pclmulqdq" { 0x44 } else { 0xDF };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), 4, Some((2, dr)), 1, &[0x0F, 0x3A, opb], None)?;
                imm_bytes(&mut out, &mut pp, &insn.args[0], 1, FixKind::Abs8, FixKind::Pc8)?;
                return Ok(());
            }
            "ucomiss" | "comiss" | "ucomisd" | "comisd" => {
                if insn.args.len() != 2 { return Err(err()); }
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                let is_d = base.ends_with('d');
                let opb: u8 = if base.starts_with("ucomi") { 0x2E } else { 0x2F };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, if is_d { Some(0x66) } else { None }, 4, Some((1, dr)), 0, &[0x0F, opb], None)?;
                return Ok(());
            }
            "movlhps" | "movhlps" => {
                if insn.args.len() != 2 { return Err(err()); }
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                let opb: u8 = if base == "movlhps" { 0x16 } else { 0x12 };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 4, Some((1, dr)), 0, &[0x0F, opb], None)?;
                return Ok(());
            }
            "movddup" | "movsldup" | "movshdup" | "movntdqa" => {
                if insn.args.len() != 2 { return Err(err()); }
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                let (mand, opb): (Option<u8>, &[u8]) = match base {
                    "movddup" => (Some(0xF2), &[0x0F, 0x12][..]),
                    "movsldup" => (Some(0xF3), &[0x0F, 0x12][..]),
                    "movshdup" => (Some(0xF3), &[0x0F, 0x16][..]),
                    _ => (Some(0x66), &[0x0F, 0x38, 0x2A][..]),
                };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, opb, None)?;
                return Ok(());
            }
            "pinsrb" | "pinsrw" | "pinsrd" | "pinsrq" => {
                if insn.args.len() != 3 { return Err(err()); }
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                let (opcode, is_q): (&[u8], bool) = match base {
                    "pinsrb" => (&[0x0F, 0x3A, 0x20][..], false),
                    "pinsrw" => (&[0x0F, 0xC4][..], false),
                    "pinsrq" => (&[0x0F, 0x3A, 0x22][..], true),
                    _ => (&[0x0F, 0x3A, 0x22][..], false),
                };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), if is_q { 8 } else { 4 }, Some((1, dr)), 0, opcode, None)?;
                imm_bytes(&mut out, &mut pp, &insn.args[2], 1, FixKind::Abs8, FixKind::Pc8)?;
                return Ok(());
            }
            "pextrb" | "pextrw" | "pextrd" | "pextrq" => {
                if insn.args.len() != 3 { return Err(err()); }
                let sr = op_reg(&insn.args[0]).ok_or_else(err)?;
                let (opcode, is_q): (&[u8], bool) = match base {
                    "pextrb" => (&[0x0F, 0x3A, 0x14][..], false),
                    "pextrw" => (&[0x0F, 0xC5][..], false),
                    "pextrq" => (&[0x0F, 0x3A, 0x16][..], true),
                    _ => (&[0x0F, 0x3A, 0x16][..], false),
                };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), if is_q { 8 } else { 4 }, Some((0, sr)), 1, opcode, None)?;
                imm_bytes(&mut out, &mut pp, &insn.args[2], 1, FixKind::Abs8, FixKind::Pc8)?;
                return Ok(());
            }
            "shufps" | "shufpd" | "pshufd" | "pshufhw" | "pshuflw" | "pshufw" => {
                let (mand, opb): (Option<u8>, u8) = match base {
                    "shufpd" => (Some(0x66), 0xC6), "pshufd" => (Some(0x66), 0x70),
                    "pshufhw" => (Some(0xF3), 0x70), "pshuflw" => (Some(0xF2), 0x70),
                    "pshufw" => (None, 0x70), _ => (None, 0xC6),
                };
                if insn.args.len() == 3 {
                    let dr = op_reg(&insn.args[2]).ok_or_else(err)?;
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((2, dr)), 1, &[0x0F, opb], None)?;
                    imm_bytes(&mut out, &mut pp, &insn.args[0], 1, FixKind::Abs8, FixKind::Pc8)?;
                } else if insn.args.len() == 2 {
                    let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, &[0x0F, opb], None)?;
                    out.push(0);
                } else { return Err(err()); }
                return Ok(());
            }
            _ => {}
        }
        if let Some((mand, opb)) = cvt_entry {
            if insn.args.len() != 2 { return Err(err()); }
            let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
            let sz = if base.ends_with("si") || base.starts_with("cvtsi2") { norm.eff_size(insn, ctx.is64) } else { 4 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, sz, Some((1, dr)), 0, &[0x0F, opb], None)?;
            return Ok(());
        }
        if let Some(opb) = int_entry {
            if insn.args.len() != 2 { return Err(err()); }
            let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
            let mand = if base == "maskmovq" { None } else { Some(0x66) };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, &[0x0F, opb], None)?;
            return Ok(());
        }
        if let (Some(stem), Some(suf)) = (fp_stem, fp_suf) {
            if insn.args.len() != 2 { return Err(err()); }
            let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
            let opb: u8 = match stem {
                "add" => 0x58, "mul" => 0x59, "sub" => 0x5C, "min" => 0x5D, "div" => 0x5E,
                "max" => 0x5F, "and" => 0x54, "andn" => 0x55, "or" => 0x56, "xor" => 0x57,
                "sqrt" => 0x51, "rsqrt" => 0x52, _ => 0x53,
            };
            let mand: Option<u8> = match suf { "ss" => Some(0xF3), "sd" => Some(0xF2), "pd" => Some(0x66), _ => None };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, &[0x0F, opb], None)?;
            return Ok(());
        }
        if base.starts_with("cmp") && (base.ends_with("ps") || base.ends_with("pd") || base.ends_with("ss") || base.ends_with("sd")) {
            let suf = &base[base.len() - 2..];
            let mand: Option<u8> = match suf { "ss" => Some(0xF3), "sd" => Some(0xF2), "pd" => Some(0x66), _ => None };
            // predicate from middle: cmpltps etc.
            let pred: u8 = {
                let mid = &base[3..base.len() - 2];
                match mid { "lt" => 1, "le" => 2, "un" => 3, "neq" | "ne" => 4, "nlt" => 5, "nle" => 6, "ord" => 7, _ => 0 }
            };
            if insn.args.len() == 3 {
                let dr = op_reg(&insn.args[2]).ok_or_else(err)?;
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((2, dr)), 1, &[0x0F, 0xC2], None)?;
                imm_bytes(&mut out, &mut pp, &insn.args[0], 1, FixKind::Abs8, FixKind::Pc8)?;
            } else if insn.args.len() == 2 {
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, &[0x0F, 0xC2], None)?;
                out.push(pred);
            } else { return Err(err()); }
            return Ok(());
        }
        if ["unpcklps", "unpckhps", "unpcklpd", "unpckhpd", "unpcklqdq", "unpckhqdq", "haddps", "hsubps", "haddpd", "hsubpd"].contains(&base) {
            if insn.args.len() != 2 { return Err(err()); }
            let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
            let (mand, opb): (Option<u8>, u8) = match base {
                "unpcklps" => (None, 0x14), "unpckhps" => (None, 0x15),
                "unpcklpd" => (Some(0x66), 0x14), "unpckhpd" => (Some(0x66), 0x15),
                "unpcklqdq" => (Some(0x66), 0x62), "unpckhqdq" => (Some(0x66), 0x6D),
                "haddps" => (Some(0x66), 0x7C), "hsubps" => (Some(0xF2), 0x7C),
                "haddpd" => (Some(0x66), 0x7C), _ => (Some(0xF2), 0x7D),
            };
            let opcode = [0x0F, opb];
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, &opcode, None)?;
            return Ok(());
        }
        Err(format!("unsupported instruction '{}'", full))
    })();
    Some(match r { Ok(()) => Ok((out, pp)), Err(e) => Err(e) })
}

pub(super) fn try_x87(insn: &Insn, norm: &Norm, ctx: Ctx) -> Option<Result<(Vec<u8>, Vec<PPart>), String>> {
    let full = norm.full.as_str();
    let base = norm.base.as_str();
    let fixed: Option<&[u8]> = match full {
        "fninit" | "finit" => Some(&[0xDB, 0xE3]),
        "fnclex" | "fclex" => Some(&[0xDB, 0xE2]),
        "fnstsw" => None,
        "fyl2x" => Some(&[0xD9, 0xE9]),
        "fld1" => Some(&[0xD9, 0xE8]),
        "fldl2e" => Some(&[0xD9, 0xEA]),
        "fchs" => Some(&[0xD9, 0xE0]),
        "fabs" => Some(&[0xD9, 0xE1]),
        "ftst" => Some(&[0xD9, 0xE4]),
        "fxam" => Some(&[0xD9, 0xE5]),
        "f2xm1" => Some(&[0xD9, 0xF0]),
        "fptan" => Some(&[0xD9, 0xF2]),
        "fpatan" => Some(&[0xD9, 0xF3]),
        "fsqrt" => Some(&[0xD9, 0xFA]),
        "fprem1" => Some(&[0xD9, 0xF5]),
        "fyl2xp1" => Some(&[0xD9, 0xF9]),
        "fscale" => Some(&[0xD9, 0xFD]),
        "fsin" => Some(&[0xD9, 0xFE]),
        "fcos" => Some(&[0xD9, 0xFF]),
        "frndint" => Some(&[0xD9, 0xFC]),
        "fxtract" => Some(&[0xD9, 0xF4]),
        "fprem" => Some(&[0xD9, 0xF8]),
        "fdecstp" => Some(&[0xD9, 0xF6]),
        "fincstp" => Some(&[0xD9, 0xF7]),
        _ => None,
    };
    if let Some(b) = fixed { return Some(Ok((b.to_vec(), Vec::new()))); }
    let is_fld_family = ["fld", "fst", "fstp", "fild", "fist", "fistp", "fadd", "fmul", "fcom", "fcomp", "fsub", "fsubr", "fdiv", "fdivr", "fucom", "fucomp", "fstsw"].contains(&base)
        || matches!(full, "fldt" | "fstpt" | "fldl" | "fstpl" | "flds" | "fstps" | "fildl" | "filds" | "fildq" | "fistpl" | "fistps" | "fistpq" | "fucomip" | "fnstcw" | "fldcw" | "fnstsw" | "fstsw" | "fnsave" | "fsave" | "frstor" | "fldenv" | "fnstenv");
    let has_st = insn.args.iter().any(|a| matches!(a, Operand::Reg(r) if r.is_st()));
    if !is_fld_family && !has_st { return None; }
    let mut out: Vec<u8> = Vec::new(); let mut pp: Vec<PPart> = Vec::new();
    let sz = norm.eff_size(insn, ctx.is64);
    let r: Result<(), String> = (|| {
        // st-register forms
        if insn.args.len() == 1 {
            if let Operand::Reg(rg) = &insn.args[0] {
                if rg.is_st() {
                    let i = rg.num() as u8;
                    match base {
                        "fld" => { out.extend_from_slice(&[0xD9, 0xC0 + i]); return Ok(()); }
                        "fxch" => { out.extend_from_slice(&[0xD9, 0xC8 + i]); return Ok(()); }
                        "fst" => { out.extend_from_slice(&[0xD9, 0xD0 + i]); return Ok(()); }
                        "fstp" => { out.extend_from_slice(&[0xD9, 0xD8 + i]); return Ok(()); }
                        "fucom" => { out.extend_from_slice(&[0xDA, 0xE8 + i]); return Ok(()); }
                        "fucomp" => { out.extend_from_slice(&[0xDA, 0xE9 + i]); return Ok(()); }
                        "fucomip" => { out.extend_from_slice(&[0xDF, 0xE8 + i]); return Ok(()); }
                        "fucomi" => { out.extend_from_slice(&[0xDB, 0xE8 + i]); return Ok(()); }
                        "fucompp" => { out.extend_from_slice(&[0xDF, 0xE9]); return Ok(()); }
                        "fadd" | "fmul" | "fcom" | "fcomp" | "fsub" | "fsubr" | "fdiv" | "fdivr" => {
                            let d: u8 = match base { "fadd" => 0, "fmul" => 1, "fcom" => 2, "fcomp" => 3, "fsub" => 4, "fsubr" => 5, "fdiv" => 6, _ => 7 };
                            out.extend_from_slice(&[0xD8, 0xC0 + (d << 3) + i]);
                            return Ok(());
                        }
                        "faddp" => { out.extend_from_slice(&[0xDE, 0xC0 + i]); return Ok(()); }
                        "fmulp" => { out.extend_from_slice(&[0xDE, 0xC8 + i]); return Ok(()); }
                        "fsubp" => { out.extend_from_slice(&[0xDE, 0xE0 + i]); return Ok(()); }
                        "fsubrp" => { out.extend_from_slice(&[0xDE, 0xE8 + i]); return Ok(()); }
                        "fdivp" => { out.extend_from_slice(&[0xDE, 0xF0 + i]); return Ok(()); }
                        "fdivrp" => { out.extend_from_slice(&[0xDE, 0xF8 + i]); return Ok(()); }
                        _ => {}
                    }
                }
            }
        }
        if full == "fnstsw" || full == "fstsw" {
            if insn.args.len() == 1 && op_reg(&insn.args[0]) == Some(Reg::RAX) { out.extend_from_slice(&[0xDF, 0xE0]); return Ok(()); }
            if insn.args.len() == 1 && is_memlike(&insn.args[0]) {
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 2, None, 0, &[0xDD], Some(7))?;
                return Ok(());
            }
            return Err(format!("unsupported instruction '{}': bad operands", full));
        }
        // two-operand st-register forms (`fsubp %st,%st(1)`)
        if insn.args.len() == 2 {
            if let (Operand::Reg(a), Operand::Reg(b)) = (&insn.args[0], &insn.args[1]) {
                if a.is_st() && b.is_st() {
                    let j = b.num() as u8;
                    match base {
                        "faddp" => { out.extend_from_slice(&[0xDE, 0xC0 + j]); return Ok(()); }
                        "fmulp" => { out.extend_from_slice(&[0xDE, 0xC8 + j]); return Ok(()); }
                        "fsubp" => { out.extend_from_slice(&[0xDE, 0xE0 + j]); return Ok(()); }
                        "fsubrp" => { out.extend_from_slice(&[0xDE, 0xE8 + j]); return Ok(()); }
                        "fdivp" => { out.extend_from_slice(&[0xDE, 0xF0 + j]); return Ok(()); }
                        "fdivrp" => { out.extend_from_slice(&[0xDE, 0xF8 + j]); return Ok(()); }
                        "fucomip" => { out.extend_from_slice(&[0xDF, 0xE8 + j]); return Ok(()); }
                        "fucom" => { out.extend_from_slice(&[0xDA, 0xE8 + j]); return Ok(()); }
                        "fucomp" => { out.extend_from_slice(&[0xDA, 0xE9 + j]); return Ok(()); }
                        "fxch" => { out.extend_from_slice(&[0xD9, 0xC8 + j]); return Ok(()); }
                        _ => {}
                    }
                    if b.num() == 0 {
                        let i = a.num() as u8;
                        match base {
                            "fadd" => { out.extend_from_slice(&[0xD8, 0xC0 + i]); return Ok(()); }
                            "fmul" => { out.extend_from_slice(&[0xD8, 0xC8 + i]); return Ok(()); }
                            "fsub" => { out.extend_from_slice(&[0xD8, 0xE0 + i]); return Ok(()); }
                            "fsubr" => { out.extend_from_slice(&[0xD8, 0xE8 + i]); return Ok(()); }
                            "fdiv" => { out.extend_from_slice(&[0xD8, 0xF0 + i]); return Ok(()); }
                            "fdivr" => { out.extend_from_slice(&[0xD8, 0xF8 + i]); return Ok(()); }
                            "fst" => { out.extend_from_slice(&[0xD9, 0xD0 + i]); return Ok(()); }
                            "fstp" => { out.extend_from_slice(&[0xD9, 0xD8 + i]); return Ok(()); }
                            "fld" => { out.extend_from_slice(&[0xD9, 0xC0 + i]); return Ok(()); }
                            _ => {}
                        }
                    }
                }
            }
        }
        // memory forms
        if insn.args.len() != 1 || op_reg(&insn.args[0]).is_some() {
            return Err(format!("unsupported instruction '{}': bad operands", full));
        }
        if full == "fsave" {
            out.push(0x9B);
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 4, None, 0, &[0xDD], Some(6))?;
            return Ok(());
        }
        let (opcode, digit): (u8, u32) = if full == "fldt" { (0xDB, 5) }
            else if full == "fstpt" { (0xDB, 7) }
            else if full == "fldcw" { (0xD9, 5) }
            else if full == "fnstcw" { (0xD9, 7) }
            else if full == "fnsave" { (0xDD, 6) }
            else if full == "frstor" { (0xDD, 4) }
            else if full == "fldenv" { (0xD9, 4) }
            else if full == "fnstenv" { (0xD9, 6) }

            else {
                match base {
                    "fld" => (if sz == 8 { 0xDD } else { 0xD9 }, 0),
                    "fst" => (if sz == 8 { 0xDD } else { 0xD9 }, 2),
                    "fstp" => (if sz == 8 { 0xDD } else { 0xD9 }, 3),
                    "fild" => (match sz { 2 => 0xDA, 8 => 0xDF, _ => 0xDB }, match sz { 8 => 5, _ => 0 }),
                    "fist" => (match sz { 2 => 0xDA, 8 => 0xDF, _ => 0xDB }, match sz { 8 => 3, _ => 2 }),
                    "fistp" => (match sz { 2 => 0xDA, 8 => 0xDF, _ => 0xDB }, match sz { 8 => 7, _ => 3 }),
                    "fadd" => (if sz == 8 { 0xDC } else { 0xD8 }, 0),
                    "fmul" => (if sz == 8 { 0xDC } else { 0xD8 }, 1),
                    "fcom" => (if sz == 8 { 0xDC } else { 0xD8 }, 2),
                    "fcomp" => (if sz == 8 { 0xDC } else { 0xD8 }, 3),
                    "fsub" => (if sz == 8 { 0xDC } else { 0xD8 }, 4),
                    "fsubr" => (if sz == 8 { 0xDC } else { 0xD8 }, 5),
                    "fdiv" => (if sz == 8 { 0xDC } else { 0xD8 }, 6),
                    "fdivr" => (if sz == 8 { 0xDC } else { 0xD8 }, 7),
                    _ => return Err(format!("unsupported instruction '{}'", full)),
                }
            };
        emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 4, None, 0, &[opcode], Some(digit))?;
        Ok(())
    })();
    Some(match r { Ok(()) => Ok((out, pp)), Err(e) => Err(e) })
}

pub(super) fn encode_insn(insn: &Insn, ctx_in: Ctx) -> Result<(Vec<u8>, Vec<PPart>), String> {
    let mut norm = normalize(insn);
    let mut ctx = ctx_in;
    if norm.code64 { ctx.is64 = true; ctx.addr16 = false; }
    else if norm.code16 || norm.addr16 || norm.code32 { ctx.is64 = false; }
    if norm.code32 { ctx.addr16 = false; }
    if norm.addr16 { ctx.addr16 = true; }
    // Structured instructions targeting X86_16 (the -m16 C ABI) carry no
    // .code16gcc prefix; treat them exactly like GCC's .code16gcc output.
    let hw16 = !ctx.is64 && !norm.code32 && !norm.code64 && (ctx.addr16 || norm.code16 || norm.code16gcc);
    norm.hw16 = hw16;
    norm.gcc16 = hw16 && (norm.code16gcc || (!norm.code16 && ctx.addr16));
    if let Some(r) = try_string_ops(insn, &norm, ctx) { return r; }
    if let Some(r) = try_cc_ops(insn, &norm, ctx) { return r; }
    if let Some(r) = try_exact(insn, &norm, ctx) { return r; }
    if let Some(r) = enc_core_gp(insn, &norm, ctx) { return r; }
    if let Some(r) = try_vex(insn, &norm, ctx) { return r; }
    if let Some(r) = try_sse(insn, &norm, ctx) { return r; }
    if let Some(r) = try_x87(insn, &norm, ctx) { return r; }
    Err(format!("unsupported instruction '{}'", norm.full))
}
// ============================ emit_asm_text ============================

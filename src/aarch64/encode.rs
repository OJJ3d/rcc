//! AArch64 instruction encoder for GNU assembly syntax.
//!
//! `encode` turns one mnemonic + operand string into a 32-bit instruction word
//! plus at most one relocation fixup. The assembler resolves local branches
//! itself and turns the remaining fixups into ELF relocations.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reg {
    X(u8),
    W(u8),
    Sp,
    Wsp,
    S(u8),
    D(u8),
    Q(u8),
}

impl Reg {
    pub fn num(self) -> u8 {
        match self {
            Reg::X(n) | Reg::W(n) | Reg::S(n) | Reg::D(n) | Reg::Q(n) => n,
            Reg::Sp | Reg::Wsp => 31,
        }
    }
    pub fn is64(self) -> bool {
        matches!(self, Reg::X(_) | Reg::Sp)
    }
    pub fn bits(self) -> u32 {
        match self {
            Reg::X(_) | Reg::Sp => 64,
            Reg::W(_) | Reg::Wsp | Reg::S(_) => 32,
            Reg::D(_) => 64,
            Reg::Q(_) => 128,
        }
    }
    pub fn is_gp(self) -> bool {
        matches!(self, Reg::X(_) | Reg::W(_) | Reg::Sp | Reg::Wsp)
    }
    pub fn is_sp(self) -> bool {
        matches!(self, Reg::Sp | Reg::Wsp)
    }
    pub fn is_zr(self) -> bool {
        matches!(self, Reg::X(31) | Reg::W(31))
    }
    pub fn is_fp(self) -> bool {
        matches!(self, Reg::S(_) | Reg::D(_) | Reg::Q(_))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymRef {
    pub sym: Option<String>,
    pub add: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FixKind {
    Jump26,
    Call26,
    CondBr19,
    TestBr14,
    AdrPrelLo21,
    AdrPrelPgHi21,
    LdrLiteral19,
    AddAbsLo12,
    LdstAbsLo12,
    MovwUabs { shift: u8, nc: bool },
    MovwPrel { shift: u8, nc: bool },
    MovwSabs { shift: u8 },
    GotPage,
    GotLo12,
    TprelHi12,
    TprelLo12,
}

#[derive(Clone, Debug)]
pub struct Fixup {
    pub kind: FixKind,
    pub target: SymRef,
    /// log2 of accessed element size for LdstAbsLo12 (0..4).
    pub size_log2: u8,
}

#[derive(Clone, Debug)]
pub struct Encoded {
    pub word: u32,
    pub fixup: Option<Fixup>,
}

impl Encoded {
    fn plain(word: u32) -> Self {
        Self { word, fixup: None }
    }
    fn with_fix(word: u32, kind: FixKind, target: SymRef) -> Self {
        Self { word, fixup: Some(Fixup { kind, target, size_log2: 0 }) }
    }
}

type R<T> = Result<T, String>;

// ---------------------------------------------------------------------------
// Parsing helpers
// ---------------------------------------------------------------------------

fn split_top(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for c in s.chars() {
        match c {
            '[' | '{' | '(' => {
                depth += 1;
                cur.push(c);
            }
            ']' | '}' | ')' => {
                depth -= 1;
                cur.push(c);
            }
            ',' if depth == 0 => {
                out.push(cur.trim().to_string());
                cur = String::new();
            }
            _ => cur.push(c),
        }
    }
    if !cur.trim().is_empty() || !out.is_empty() {
        out.push(cur.trim().to_string());
    }
    out
}

pub fn parse_reg(s: &str) -> Option<Reg> {
    let s = s.trim().trim_start_matches('%').to_ascii_lowercase();
    match s.as_str() {
        "sp" => return Some(Reg::Sp),
        "wsp" => return Some(Reg::Wsp),
        "xzr" => return Some(Reg::X(31)),
        "wzr" => return Some(Reg::W(31)),
        "lr" => return Some(Reg::X(30)),
        "fp" => return Some(Reg::X(29)),
        "ip0" => return Some(Reg::X(16)),
        "ip1" => return Some(Reg::X(17)),
        _ => {}
    }
    let mut it = s.chars();
    let p = it.next()?;
    let rest: String = it.collect();
    if rest.is_empty() || !rest.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let n: u32 = rest.parse().ok()?;
    match p {
        'x' if n <= 30 => Some(Reg::X(n as u8)),
        'w' if n <= 30 => Some(Reg::W(n as u8)),
        's' if n <= 31 => Some(Reg::S(n as u8)),
        'd' if n <= 31 => Some(Reg::D(n as u8)),
        'q' if n <= 31 => Some(Reg::Q(n as u8)),
        _ => None,
    }
}

fn expect_reg(s: &str) -> R<Reg> {
    parse_reg(s).ok_or_else(|| format!("expected register, got '{}'", s.trim()))
}

/// Evaluate a constant integer expression (no symbols).
pub fn eval_const(s: &str) -> Option<i64> {
    let mut p = CExpr { b: s.as_bytes(), i: 0 };
    let v = p.expr()?;
    p.ws();
    if p.i != p.b.len() {
        return None;
    }
    Some(v)
}

struct CExpr<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> CExpr<'a> {
    fn ws(&mut self) {
        while self.i < self.b.len() && (self.b[self.i] as char).is_whitespace() {
            self.i += 1;
        }
    }
    fn peek(&mut self) -> Option<u8> {
        self.ws();
        self.b.get(self.i).copied()
    }
    fn expr(&mut self) -> Option<i64> {
        let mut v = self.bitor()?;
        loop {
            self.ws();
            if self.i < self.b.len() && self.b[self.i] == b'?' {
                break;
            }
            if self.i < self.b.len() && self.b[self.i] == b'+' {
                self.i += 1;
                v = v.wrapping_add(self.bitor()?);
            } else if self.i < self.b.len() && self.b[self.i] == b'-' {
                self.i += 1;
                v = v.wrapping_sub(self.bitor()?);
            } else {
                break;
            }
        }
        Some(v)
    }
    fn bitor(&mut self) -> Option<i64> {
        let mut v = self.bitxor()?;
        loop {
            self.ws();
            if self.i < self.b.len() && self.b[self.i] == b'|' && self.b.get(self.i + 1) != Some(&b'|') {
                self.i += 1;
                v |= self.bitxor()?;
            } else {
                break;
            }
        }
        Some(v)
    }
    fn bitxor(&mut self) -> Option<i64> {
        let mut v = self.bitand()?;
        loop {
            self.ws();
            if self.i < self.b.len() && self.b[self.i] == b'^' {
                self.i += 1;
                v ^= self.bitand()?;
            } else {
                break;
            }
        }
        Some(v)
    }
    fn bitand(&mut self) -> Option<i64> {
        let mut v = self.shift()?;
        loop {
            self.ws();
            if self.i < self.b.len() && self.b[self.i] == b'&' && self.b.get(self.i + 1) != Some(&b'&') {
                self.i += 1;
                v &= self.shift()?;
            } else {
                break;
            }
        }
        Some(v)
    }
    fn shift(&mut self) -> Option<i64> {
        let mut v = self.adds()?;
        loop {
            self.ws();
            if self.i + 1 < self.b.len() && self.b[self.i] == b'<' && self.b[self.i + 1] == b'<' {
                self.i += 2;
                let sh = self.adds()?;
                v = ((v as u64) << (sh as u32 & 63)) as i64;
            } else if self.i + 1 < self.b.len() && self.b[self.i] == b'>' && self.b[self.i + 1] == b'>' {
                self.i += 2;
                let sh = self.adds()?;
                v = ((v as u64) >> (sh as u32 & 63)) as i64;
            } else {
                break;
            }
        }
        Some(v)
    }
    fn adds(&mut self) -> Option<i64> {
        let mut v = self.mul()?;
        loop {
            self.ws();
            if self.i < self.b.len() && self.b[self.i] == b'*' {
                self.i += 1;
                v = v.wrapping_mul(self.mul()?);
            } else if self.i < self.b.len() && self.b[self.i] == b'/' {
                self.i += 1;
                let d = self.mul()?;
                if d == 0 {
                    return None;
                }
                v /= d;
            } else if self.i < self.b.len() && self.b[self.i] == b'%' {
                self.i += 1;
                let d = self.mul()?;
                if d == 0 {
                    return None;
                }
                v %= d;
            } else {
                break;
            }
        }
        Some(v)
    }
    fn mul(&mut self) -> Option<i64> {
        self.unary()
    }
    fn unary(&mut self) -> Option<i64> {
        let c = self.peek()?;
        match c {
            b'-' => {
                self.i += 1;
                Some(self.unary()?.wrapping_neg())
            }
            b'+' => {
                self.i += 1;
                self.unary()
            }
            b'~' => {
                self.i += 1;
                Some(!self.unary()?)
            }
            b'!' => {
                self.i += 1;
                Some(if self.unary()? == 0 { 1 } else { 0 })
            }
            b'(' => {
                self.i += 1;
                let v = self.expr()?;
                self.ws();
                if self.b.get(self.i) != Some(&b')') {
                    return None;
                }
                self.i += 1;
                Some(v)
            }
            _ => self.primary(),
        }
    }
    fn primary(&mut self) -> Option<i64> {
        self.ws();
        if self.i >= self.b.len() {
            return None;
        }
        if self.b[self.i] == b'\'' {
            // character literal
            self.i += 1;
            if self.i >= self.b.len() {
                return None;
            }
            let mut c = self.b[self.i];
            self.i += 1;
            if c == b'\\' {
                c = match self.b.get(self.i).copied()? {
                    b'n' => b'\n',
                    b't' => b'\t',
                    b'r' => b'\r',
                    b'0' => 0,
                    b'\\' => b'\\',
                    b'\'' => b'\'',
                    x => x,
                };
                self.i += 1;
            }
            if self.b.get(self.i) != Some(&b'\'') {
                return None;
            }
            self.i += 1;
            return Some(c as i64);
        }
        let start = self.i;
        while self.i < self.b.len() {
            let c = self.b[self.i];
            if c.is_ascii_alphanumeric() || c == b'_' || c == b'x' || c == b'b' {
                self.i += 1;
            } else {
                break;
            }
        }
        if start == self.i {
            return None;
        }
        let tok = std::str::from_utf8(&self.b[start..self.i]).ok()?;
        let low = tok.to_ascii_lowercase();
        let (radix, digits) = if let Some(h) = low.strip_prefix("0x") {
            (16, h)
        } else if let Some(h) = low.strip_prefix("0b") {
            (2, h)
        } else if let Some(h) = low.strip_prefix("0o") {
            (8, h)
        } else if low.len() > 1 && low.starts_with('0') && low.chars().all(|c| c.is_ascii_digit()) {
            (8, low.as_str())
        } else {
            (10, low.as_str())
        };
        u64::from_str_radix(digits, radix).ok().map(|v| v as i64)
    }
}

/// Parse either a plain constant or a symbol+addend expression.
pub fn parse_sym_ref(s: &str) -> R<SymRef> {
    let s = s.trim();
    if let Some(v) = eval_const(s) {
        return Ok(SymRef { sym: None, add: v });
    }
    // strip balanced outer parens
    if s.starts_with('(') && s.ends_with(')') {
        let inner = &s[1..s.len() - 1];
        // only if the parens match each other
        let mut depth = 0i32;
        let mut whole = true;
        for (i, c) in s.char_indices() {
            match c {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 && i + 1 != s.len() {
                        whole = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if whole && depth == 0 {
            return parse_sym_ref(inner);
        }
    }
    // fall back to infix split at +/- outside ()
    let b = s.as_bytes();
    let mut depth = 0i32;
    let mut split: Option<(usize, u8)> = None;
    for i in 0..b.len() {
        match b[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b'+' | b'-' if depth == 0 && i > 0 => {
                split = Some((i, b[i]));
                break;
            }
            _ => {}
        }
    }
    if let Some((pos, sign)) = split {
        let (lhs, rhs) = (&s[..pos].trim(), &s[pos + 1..].trim());
        let mut base = parse_sym_ref(lhs)?;
        if let Some(rv) = eval_const(rhs) {
            base.add = base.add.wrapping_add(if sign == b'+' { rv } else { rv.wrapping_neg() });
            return Ok(base);
        }
        // constant lhs + symbol rhs is unusual; unsupported
        return Err(format!("cannot parse symbol expression '{}'", s));
    }
    if s.is_empty() {
        return Err("empty expression".to_string());
    }
    if let Some(neg) = s.strip_prefix('-') {
        // handled above only when eval_const failed
        let _ = neg;
    }
    Ok(SymRef { sym: Some(s.trim_start_matches('%').to_string()), add: 0 })
}

fn parse_imm(s: &str) -> R<i64> {
    let s = s.trim();
    let s = s.strip_prefix('#').unwrap_or(s);
    eval_const(s).ok_or_else(|| format!("expected immediate, got '{}'", s))
}

fn parse_reg_operand(s: &str) -> R<Reg> {
    expect_reg(s)
}

// ---------------------------------------------------------------------------
// Register fields / conditions / shifts
// ---------------------------------------------------------------------------

pub fn cond_code(s: &str) -> Option<u32> {
    Some(match s.trim().to_ascii_lowercase().as_str() {
        "eq" => 0,
        "ne" => 1,
        "cs" | "hs" => 2,
        "cc" | "lo" | "ul" => 3,
        "mi" => 4,
        "pl" => 5,
        "vs" => 6,
        "vc" => 7,
        "hi" => 8,
        "ls" => 9,
        "ge" => 10,
        "lt" => 11,
        "gt" => 12,
        "le" => 13,
        "al" => 14,
        "nv" => 15,
        _ => return None,
    })
}

fn shift_kind(s: &str) -> Option<u32> {
    Some(match s.trim().to_ascii_lowercase().as_str() {
        "lsl" => 0,
        "lsr" => 1,
        "asr" => 2,
        "ror" => 3,
        _ => return None,
    })
}

fn extend_kind(s: &str) -> Option<(u32, bool)> {
    // returns (option, default_shift_is_width)
    Some(match s.trim().to_ascii_lowercase().as_str() {
        "uxtb" => (0, false),
        "uxth" => (1, false),
        "uxtw" => (2, true),
        "uxtx" => (3, true),
        "sxtb" => (4, false),
        "sxth" => (5, false),
        "sxtw" => (6, true),
        "sxtx" => (7, true),
        _ => return None,
    })
}

fn parse_shift_spec(s: &str) -> R<Option<(u32, u32)>> {
    let s = s.trim();
    if s.is_empty() {
        return Ok(None);
    }
    let mut parts = s.split_whitespace();
    let kw = parts.next().unwrap();
    let Some(k) = shift_kind(kw) else { return Ok(None) };
    let rest: String = parts.collect::<Vec<_>>().join(" ");
    if rest.is_empty() {
        return Ok(Some((k, 0)));
    }
    let n = parse_imm(&rest)?;
    Ok(Some((k, n as u32)))
}

fn parse_ext_spec(s: &str) -> R<Option<(u32, u32)>> {
    let s = s.trim();
    if s.is_empty() {
        return Ok(None);
    }
    let mut parts = s.split_whitespace();
    let kw = parts.next().unwrap();
    let Some((k, _)) = extend_kind(kw) else { return Ok(None) };
    let rest: String = parts.collect::<Vec<_>>().join(" ");
    let n = if rest.is_empty() { 0 } else { parse_imm(&rest)? as u32 };
    Ok(Some((k, n)))
}

fn is_shift_word(s: &str) -> bool {
    let w = s.trim().split_whitespace().next().unwrap_or("");
    shift_kind(w).is_some()
}

fn is_extend_word(s: &str) -> bool {
    let w = s.trim().split_whitespace().next().unwrap_or("");
    extend_kind(w).is_some()
}

fn gp_word(reg: Reg) -> u32 {
    reg.bits() >> 5 // 32->1? bits 32>>5=1, 64>>5=2; we use shift: (bits==64)
}

fn sf_bit(reg: Reg) -> u32 {
    if reg.is64() {
        1 << 31
    } else {
        0
    }
}

fn fmt_word(reg: Reg) -> u32 {
    if reg.is64() {
        1 << 31
    } else {
        0
    }
}

fn check_gp(r: Reg, src: &str) -> R<()> {
    if r.is_gp() {
        Ok(())
    } else {
        Err(format!("expected general-purpose register, got '{}'", src.trim()))
    }
}

fn no_sp(r: Reg, src: &str) -> R<u8> {
    check_gp(r, src)?;
    if r.is_sp() {
        return Err(format!("stack pointer not allowed here: '{}'", src.trim()));
    }
    Ok(r.num())
}

// ---------------------------------------------------------------------------
// Logical immediate encoding
// ---------------------------------------------------------------------------

fn ror_esize(x: u64, r: u32, esize: u32) -> u64 {
    let mask = if esize == 64 { u64::MAX } else { (1u64 << esize) - 1 };
    let r = r % esize;
    if r == 0 {
        return x & mask;
    }
    ((x >> r) | (x << (esize - r))) & mask
}

pub fn logical_imm_bits(value: u64, is64: bool) -> Option<u32> {
    let width = if is64 { 64u32 } else { 32u32 };
    let v = if is64 { value } else { value & 0xffff_ffff };
    let mut len_bits = 1u32;
    while len_bits <= 6 {
        let esize = 1u32 << len_bits;
        if esize > width {
            break;
        }
        let mask = if esize == 64 { u64::MAX } else { (1u64 << esize) - 1 };
        let pattern = v & mask;
        let mut repeated = 0u64;
        let mut rep = 0;
        while rep < width / esize {
            repeated |= pattern << (rep * esize);
            rep += 1;
        }
        if repeated == v && pattern != 0 && pattern != mask {
            for len in 1..esize {
                let ones = (1u64 << len) - 1;
                for r in 0..esize {
                    if ror_esize(ones, r, esize) == pattern {
                        let n = if esize == 64 { 1u32 } else { 0 };
                        let imms = if esize == 64 {
                            len - 1
                        } else {
                            ((!(esize * 2 - 1)) & 0x3f) | (len - 1)
                        };
                        return Some((n << 22) | (r << 16) | (imms << 10));
                    }
                }
            }
            // all-ones pattern within element that is not full width is
            // represented with a larger esize/len; continue searching
        }
        len_bits += 1;
    }
    None
}

// ---------------------------------------------------------------------------
// Instruction encoding
// ---------------------------------------------------------------------------

fn enc_addsub_imm(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() < 3 {
        return Err(format!("{}: expected 3 operands", m));
    }
    let rd = expect_reg(&ops[0])?;
    let rn = expect_reg(&ops[1])?;
    check_gp(rd, &ops[0])?;
    check_gp(rn, &ops[1])?;
    let (op, s): (u32, u32) = match m {
        "add" => (0, 0),
        "adds" => (0, 1),
        "sub" => (1, 0),
        "subs" => (1, 1),
        other => return Err(format!("{}: bad mnemonic", other)),
    };
    let sf = sf_bit(rd);
    if rd.is64() != rn.is64() {
        return Err(format!("{}: operand width mismatch", m));
    }
    let imm_txt = ops[2].trim();
    let imm_txt = imm_txt.strip_prefix('#').unwrap_or(imm_txt);
    let mut sh = 0u32;
    if ops.len() >= 4 {
        let spec = ops[3].trim();
        let parts: Vec<&str> = spec.split_whitespace().collect();
        if parts.len() == 2 && parts[0].eq_ignore_ascii_case("lsl") {
            let n = parse_imm(parts[1])?;
            if n != 12 {
                return Err(format!("{}: only lsl #12 is valid here", m));
            }
            sh = 1;
        } else {
            return Err(format!("{}: bad shift '{}'", m, spec));
        }
    }
    // relocation modifier?
    if let Some(rest) = imm_txt.strip_prefix(':') {
        if let Some(symtxt) = rest.strip_prefix("lo12:") {
            let target = parse_sym_ref(symtxt)?;
            let word = sf | (op << 30) | (s << 29) | 0x1100_0000 | (sh << 22)
                | ((rn.num() as u32) << 5) | rd.num() as u32;
            let mut e = Encoded::with_fix(word, FixKind::AddAbsLo12, target);
            if let Some(f) = &mut e.fixup {
                f.size_log2 = 0;
            }
            return Ok(e);
        }
        return Err(format!("{}: unsupported relocation modifier '{}'", m, imm_txt));
    }
    let imm = parse_imm(imm_txt)?;
    let mut imm12 = imm;
    if sh == 0 && imm > 4095 {
        if imm >= 0 && imm % 4096 == 0 && imm / 4096 <= 4095 {
            sh = 1;
            imm12 = imm / 4096;
        } else {
            return Err(format!("{}: immediate {} out of range", m, imm));
        }
    }
    if imm12 < 0 || imm12 > 4095 {
        return Err(format!("{}: immediate {} out of range", m, imm));
    }
    let word = sf | (op << 30) | (s << 29) | 0x1100_0000 | (sh << 22)
        | ((imm12 as u32) << 10) | ((rn.num() as u32) << 5) | rd.num() as u32;
    Ok(Encoded::plain(word))
}

fn enc_addsub_reg(m: &str, ops: &[String], allow_ext: bool) -> R<Encoded> {
    // m in add/adds/sub/subs; ops: Rd, Rn, Rm[, shift|extend]
    if ops.len() < 3 {
        return Err(format!("{}: expected at least 3 operands", m));
    }
    let rd = expect_reg(&ops[0])?;
    let rn = expect_reg(&ops[1])?;
    check_gp(rd, &ops[0])?;
    check_gp(rn, &ops[1])?;
    let (op, s): (u32, u32) = match m {
        "add" => (0, 0),
        "adds" => (0, 1),
        "sub" => (1, 0),
        "subs" => (1, 1),
        other => return Err(format!("{}: bad mnemonic", other)),
    };
    let sf = sf_bit(rd);
    if rd.is64() != rn.is64() {
        return Err(format!("{}: operand width mismatch", m));
    }
    // Extended register form?
    let mut ext: Option<(u32, u32)> = None;
    if ops.len() >= 4 {
        if !allow_ext {
            return Err(format!("{}: shift/extend not allowed", m));
        }
        if let Some(e) = parse_ext_spec(&ops[3])? {
            ext = Some(e);
        }
    }
    if let Some((option, imm3)) = ext {
        let rm = expect_reg(&ops[2])?;
        check_gp(rm, &ops[2])?;
        if imm3 > 4 {
            return Err(format!("{}: extend amount {} out of range", m, imm3));
        }
        if rd.is_zr() || rn.is_zr() {
            return Err(format!("{}: xzr not allowed in extended-register form", m));
        }
        let word = sf | (op << 30) | (s << 29) | 0x0b20_0000 | ((rm.num() as u32) << 16)
            | (option << 13) | (imm3 << 10) | ((rn.num() as u32) << 5) | rd.num() as u32;
        return Ok(Encoded::plain(word));
    }
    let rm = expect_reg(&ops[2])?;
    check_gp(rm, &ops[2])?;
    if ops.len() == 3 && (rd.is_sp() || rn.is_sp()) {
        // GNU canonicalizes `add sp, sp, xN` to the extended-register form.
        if !rd.is64() || !rn.is64() || !rm.is64() || rm.is_sp() {
            return Err(format!("{}: sp operand requires 64-bit extended form", m));
        }
        let word = sf | (op << 30) | (s << 29) | 0x0b20_0000 | ((rm.num() as u32) << 16)
            | (3 << 13) | ((rn.num() as u32) << 5) | rd.num() as u32;
        return Ok(Encoded::plain(word));
    }
    if rd.is_sp() || rn.is_sp() || rm.is_sp() {
        return Err(format!("{}: sp not allowed in shifted-register form", m));
    }
    if rm.is64() != rd.is64() {
        return Err(format!("{}: register width mismatch", m));
    }
    let (st, amount) = if ops.len() >= 4 {
        match parse_shift_spec(&ops[3])? {
            Some((st, n)) => (st, n),
            None => return Err(format!("{}: bad shift/extend '{}'", m, ops[3])),
        }
    } else {
        (0, 0)
    };
    if st == 3 {
        return Err(format!("{}: ror not allowed in shifted-register form", m));
    }
    let max = if rd.is64() { 63 } else { 31 };
    if amount > max {
        return Err(format!("{}: shift {} out of range", m, amount));
    }
    let word = sf | (op << 30) | (s << 29) | 0x0b00_0000 | (st << 22) | (amount << 10)
        | ((rm.num() as u32) << 16) | ((rn.num() as u32) << 5) | rd.num() as u32;
    Ok(Encoded::plain(word))
}

fn enc_logical(m: &str, ops: &[String]) -> R<Encoded> {
    // and/orr/eor/ands (imm or shifted), bic/orn/eon/bics (shifted, N=1)
    if ops.len() < 2 {
        return Err(format!("{}: expected at least 2 operands", m));
    }
    let (base_opc, invert): (u32, bool) = match m {
        "and" => (0, false),
        "orr" => (1, false),
        "eor" => (2, false),
        "ands" => (3, false),
        "bic" => (0, true),
        "orn" => (1, true),
        "eon" => (2, true),
        "bics" => (3, true),
        other => return Err(format!("{}: bad mnemonic", other)),
    };
    let rd = expect_reg(&ops[0])?;
    let rn = expect_reg(&ops[1])?;
    check_gp(rd, &ops[0])?;
    check_gp(rn, &ops[1])?;
    if rd.is_sp() || rn.is_sp() {
        return Err(format!("{}: sp not allowed", m));
    }
    if rd.is64() != rn.is64() {
        return Err(format!("{}: operand width mismatch", m));
    }
    let sf = sf_bit(rd);
    if ops.len() < 3 {
        return Err(format!("{}: expected 3 operands", m));
    }
    let rhs = ops[2].trim();
    let third_is_imm = rhs.starts_with('#') || eval_const(rhs).is_some();
    if third_is_imm {
        if ops.len() > 3 {
            return Err(format!("{}: unexpected extra operand", m));
        }
        let v = parse_imm(rhs)?;
        let enc_v = if invert { !v } else { v };
        let fields = logical_imm_bits(enc_v as u64, rd.is64())
            .ok_or_else(|| format!("{}: immediate {} cannot be encoded as logical immediate", m, v))?;
        let word = sf | (base_opc << 29) | 0x1200_0000 | fields
            | ((rn.num() as u32) << 5) | rd.num() as u32;
        return Ok(Encoded::plain(word));
    }
    let rm = expect_reg(&ops[2])?;
    check_gp(rm, &ops[2])?;
    if rm.is_sp() || rm.is64() != rd.is64() {
        return Err(format!("{}: bad register operand", m));
    }
    let (st, amount) = if ops.len() >= 4 {
        parse_shift_spec(&ops[3])?.ok_or_else(|| format!("{}: bad shift '{}'", m, ops[3]))?
    } else {
        (0, 0)
    };
    let max = if rd.is64() { 63 } else { 31 };
    if amount > max {
        return Err(format!("{}: shift {} out of range", m, amount));
    }
    let word = sf | (base_opc << 29) | 0x0a00_0000 | ((invert as u32) << 21) | (st << 22)
        | (amount << 10) | ((rm.num() as u32) << 16) | ((rn.num() as u32) << 5) | rd.num() as u32;
    Ok(Encoded::plain(word))
}

fn enc_tst(ops: &[String]) -> R<Encoded> {
    if ops.len() < 2 {
        return Err("tst: expected 2+ operands".to_string());
    }
    let rn = expect_reg(&ops[0])?;
    check_gp(rn, &ops[0])?;
    let mut v = Vec::new();
    v.push(if rn.is64() {
        "xzr".to_string()
    } else {
        "wzr".to_string()
    });
    v.push(ops[0].clone());
    for o in &ops[1..] {
        v.push(o.clone());
    }
    enc_logical("ands", &v)
}

fn enc_cmp(m: &str, ops: &[String]) -> R<Encoded> {
    // cmp/cmn Rn, rhs
    if ops.len() < 2 {
        return Err(format!("{}: expected 2 operands", m));
    }
    let rn = expect_reg(&ops[0])?;
    check_gp(rn, &ops[0])?;
    if rn.is_sp() {
        return Err(format!("{}: sp not allowed", m));
    }
    let zr = if rn.is64() { "xzr" } else { "wzr" };
    let ins = if m == "cmp" { "subs" } else { "adds" };
    let mut v = vec![zr.to_string(), ops[0].clone()];
    let rhs = ops[1].trim();
    if rhs.starts_with('#') || eval_const(rhs).is_some() || rhs.starts_with(":lo12:") {
        v.push(ops[1].clone());
        if ops.len() >= 3 {
            v.push(ops[2].clone());
        }
        return enc_addsub_imm(ins, &v);
    }
    // register: maybe shifted/extended
    let mut regops = vec![zr.to_string(), ops[0].clone()];
    for o in &ops[1..] {
        regops.push(o.clone());
    }
    enc_addsub_reg(ins, &regops, true)
}

fn parse_v_arr(s: &str) -> Option<(u8, bool)> {
    let t = s.trim().to_ascii_lowercase();
    let rest = t.strip_prefix('v')?;
    let dot = rest.find('.')?;
    let n: u8 = rest[..dot].parse().ok()?;
    if n > 31 {
        return None;
    }
    let q = match &rest[dot + 1..] {
        "8b" => false,
        "16b" => true,
        _ => return None,
    };
    Some((n, q))
}

fn enc_mov(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() == 2 {
        if let (Some((rd, qd)), Some((rn, qn))) = (parse_v_arr(&ops[0]), parse_v_arr(&ops[1])) {
            if qd != qn {
                return Err(format!("{}: vector arrangement mismatch", m));
            }
            let word = (if qd { 0x4ea0_1c00u32 } else { 0x0ea0_1c00u32 })
                | ((rn as u32) << 16)
                | ((rn as u32) << 5)
                | rd as u32;
            return Ok(Encoded::plain(word));
        }
    }
    if ops.len() < 2 {
        return Err(format!("{}: expected 2 operands", m));
    }
    let rd = expect_reg(&ops[0])?;
    check_gp(rd, &ops[0])?;
    // mov reg, #imm
    let rhs = ops[1].trim();
    if rhs.starts_with('#') || (eval_const(rhs).is_some() && parse_reg(rhs).is_none() && !rhs.starts_with(":lo12:")) {
        if ops.len() > 2 {
            return Err(format!("{}: extra operands", m));
        }
        if rd.is_sp() {
            return Err(format!("{}: sp with immediate not supported", m));
        }
        let v = parse_imm(rhs)?;
        let is64 = rd.is64();
        let width_mask: u64 = if is64 { u64::MAX } else { 0xffff_ffff };
        let val = (v as u64) & width_mask;
        // movz?
        for hw in 0..(if is64 { 4 } else { 2 }) {
            let chunk = (val >> (16 * hw)) & 0xffff;
            let mut rest = val & !(0xffffu64 << (16 * hw));
            let _ = &mut rest;
            if rest == 0 {
                let word = sf_bit(rd) | 0x5280_0000 | ((hw as u32) << 21)
                    | ((chunk as u32) << 5) | rd.num() as u32;
                return Ok(Encoded::plain(word));
            }
        }
        // movn?
        for hw in 0..(if is64 { 4 } else { 2 }) {
            let chunk = ((!val) >> (16 * hw)) & 0xffff;
            let formed = (!(chunk << (16 * hw))) & width_mask;
            if formed == val {
                let word = sf_bit(rd) | 0x1280_0000 | ((hw as u32) << 21)
                    | ((chunk as u32) << 5) | rd.num() as u32;
                return Ok(Encoded::plain(word));
            }
        }
        // logical immediate via orr
        if let Some(fields) = logical_imm_bits(val, is64) {
            let opc = if is64 { 0xb200_0000u32 } else { 0x3200_0000u32 };
            let word = opc | fields | (31 << 5) | rd.num() as u32;
            return Ok(Encoded::plain(word));
        }
        return Err(format!("{}: immediate 0x{:x} cannot be encoded in one instruction", m, val));
    }
    let rm = expect_reg(rhs)?;
    check_gp(rm, rhs)?;
    if rd.is_sp() || rm.is_sp() {
        // mov sp, xN / mov xN, sp  => add Rd, Rn, #0
        let word = sf_bit(rd) | 0x1100_0000 | ((rm.num() as u32) << 5) | rd.num() as u32;
        return Ok(Encoded::plain(word));
    }
    if rd.is64() != rm.is64() {
        return Err(format!("{}: register width mismatch", m));
    }
    if ops.len() == 2 {
        // ORR Rd, ZR, Rm
        let word = sf_bit(rd) | 0x2a00_0000 | ((rm.num() as u32) << 16) | (31 << 5) | rd.num() as u32;
        return Ok(Encoded::plain(word));
    }
    // shifted mov: orr Rd, ZR, Rm, shift #n
    let mut v = vec![ops[0].clone(), "xzr".to_string()];
    if !rd.is64() {
        v[1] = "wzr".to_string();
    }
    v.push(ops[1].clone());
    v.push(ops[2].clone());
    enc_logical("orr", &v)
}

fn enc_mvn(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() < 2 {
        return Err(format!("{}: expected 2 operands", m));
    }
    let rd = expect_reg(&ops[0])?;
    check_gp(rd, &ops[0])?;
    let mut v = vec![
        ops[0].clone(),
        if rd.is64() { "xzr".to_string() } else { "wzr".to_string() },
    ];
    for o in &ops[1..] {
        v.push(o.clone());
    }
    enc_logical("orn", &v)
}

fn enc_neg(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() < 2 {
        return Err(format!("{}: expected 2 operands", m));
    }
    let rd = expect_reg(&ops[0])?;
    check_gp(rd, &ops[0])?;
    let ins = if m == "negs" { "subs" } else { "sub" };
    let mut v = vec![
        ops[0].clone(),
        if rd.is64() { "xzr".to_string() } else { "wzr".to_string() },
    ];
    for o in &ops[1..] {
        v.push(o.clone());
    }
    enc_addsub_reg(ins, &v, true)
}

fn enc_movw(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() < 2 {
        return Err(format!("{}: expected 2 operands", m));
    }
    let rd = expect_reg(&ops[0])?;
    check_gp(rd, &ops[0])?;
    if rd.is_sp() {
        return Err(format!("{}: sp not allowed", m));
    }
    let sf = sf_bit(rd);
    let (opc, keyword): (u32, &str) = match m {
        "movz" => (2, "abs"),
        "movn" => (0, "abs"),
        "movk" => (3, "abs"),
        other => return Err(format!("{}: bad mnemonic", other)),
    };
    // shift operand
    let mut hw = 0u32;
    if ops.len() >= 3 {
        let parts: Vec<&str> = ops[2].split_whitespace().collect();
        if parts.len() == 2 && parts[0].eq_ignore_ascii_case("lsl") {
            let n = parse_imm(parts[1])?;
            if n % 16 != 0 || n < 0 || n > if rd.is64() { 48 } else { 16 } {
                return Err(format!("{}: bad shift #{}", m, n));
            }
            hw = (n / 16) as u32;
        } else {
            return Err(format!("{}: bad shift '{}'", m, ops[2]));
        }
    }
    let rhs = ops[1].trim();
    let rhs = rhs.strip_prefix('#').unwrap_or(rhs).trim();
    if let Some(modtxt) = rhs.strip_prefix(':') {
        // :mod:sym
        let Some(colon) = modtxt.find(':') else {
            return Err(format!("{}: bad relocation modifier '{}'", m, rhs));
        };
        let name = &modtxt[..colon];
        let symtxt = &modtxt[colon + 1..];
        let target = parse_sym_ref(symtxt)?;
        let (shift, nc, kindfn): (u8, bool, fn(u8, bool) -> FixKind) = match name {
            "abs_g0" => (0, false, |s, nc| FixKind::MovwUabs { shift: s, nc }),
            "abs_g0_nc" => (0, true, |s, nc| FixKind::MovwUabs { shift: s, nc }),
            "abs_g1" => (16, false, |s, nc| FixKind::MovwUabs { shift: s, nc }),
            "abs_g1_nc" => (16, true, |s, nc| FixKind::MovwUabs { shift: s, nc }),
            "abs_g2" => (32, false, |s, nc| FixKind::MovwUabs { shift: s, nc }),
            "abs_g2_nc" => (32, true, |s, nc| FixKind::MovwUabs { shift: s, nc }),
            "abs_g3" => (48, true, |s, nc| FixKind::MovwUabs { shift: s, nc }),
            "abs_g0_s" => (0, false, |s, _nc| FixKind::MovwSabs { shift: s }),
            "abs_g1_s" => (16, false, |s, _nc| FixKind::MovwSabs { shift: s }),
            "abs_g2_s" => (32, false, |s, _nc| FixKind::MovwSabs { shift: s }),
            "prel_g0" => (0, false, |s, nc| FixKind::MovwPrel { shift: s, nc }),
            "prel_g0_nc" => (0, true, |s, nc| FixKind::MovwPrel { shift: s, nc }),
            "prel_g1" => (16, false, |s, nc| FixKind::MovwPrel { shift: s, nc }),
            "prel_g1_nc" => (16, true, |s, nc| FixKind::MovwPrel { shift: s, nc }),
            "prel_g2" => (32, false, |s, nc| FixKind::MovwPrel { shift: s, nc }),
            "prel_g2_nc" => (32, true, |s, nc| FixKind::MovwPrel { shift: s, nc }),
            "prel_g3" => (48, true, |s, nc| FixKind::MovwPrel { shift: s, nc }),
            _ => return Err(format!("{}: unsupported relocation modifier ':{}:'", m, name)),
        };
        // keyword variable kept for clarity/unused warnings
        let _ = keyword;
        // For abs_g1 etc the hw field normally matches shift; trust explicit lsl if present,
        // else derive from modifier.
        if ops.len() < 3 {
            hw = (shift / 16) as u32;
        }
        let word = sf | (opc << 29) | 0x1280_0000 | (hw << 21) | (rd.num() as u32);
        return Ok(Encoded::with_fix(word, kindfn(shift, nc), target));
    }
    let imm = parse_imm(rhs)?;
    if imm < 0 || imm > 0xffff {
        return Err(format!("{}: immediate {} out of range", m, imm));
    }
    let word = sf | (opc << 29) | 0x1280_0000 | (hw << 21)
        | ((imm as u32) << 5) | rd.num() as u32;
    Ok(Encoded::plain(word))
}

// ---------------------------------------------------------------------------
// Branches / system
// ---------------------------------------------------------------------------

fn cond_of_branch_suffix(s: &str) -> Option<u32> {
    let sl = s.to_ascii_lowercase();
    Some(match sl.as_str() {
        "eq" => 0,
        "ne" => 1,
        "cs" | "hs" => 2,
        "cc" | "lo" => 3,
        "mi" => 4,
        "pl" => 5,
        "vs" => 6,
        "vc" => 7,
        "hi" => 8,
        "ls" => 9,
        "ge" => 10,
        "lt" => 11,
        "gt" => 12,
        "le" => 13,
        "al" => 14,
        _ => return None,
    })
}

fn enc_branch(m: &str, ops: &[String]) -> R<Encoded> {
    // b / bl / b.cond / beq...
    let mut cond: Option<u32> = None;
    let mut is_call = false;
    if m == "b" {
    } else if m == "bl" {
        is_call = true;
    } else if let Some(c) = m.strip_prefix("b.") {
        cond = Some(cond_of_branch_suffix(c).ok_or_else(|| format!("bad condition '{}'", m))?);
    } else if let Some(c) = m.strip_prefix('b') {
        if m.starts_with("bic") || m.starts_with("bfm") || m.starts_with("bic") || m == "br" || m == "blr" {
            return Err(format!("unhandled branch mnemonic '{}'", m));
        }
        cond = Some(cond_of_branch_suffix(c).ok_or_else(|| format!("bad branch mnemonic '{}'", m))?);
    } else {
        return Err(format!("bad branch mnemonic '{}'", m));
    }
    if ops.len() != 1 {
        return Err(format!("{}: expected 1 operand", m));
    }
    let target = parse_sym_ref(&ops[0])?;
    let word = if let Some(c) = cond {
        0x5400_0000 | c
    } else if is_call {
        0x9400_0000
    } else {
        0x1400_0000
    };
    let kind = if cond.is_some() {
        FixKind::CondBr19
    } else if is_call {
        FixKind::Call26
    } else {
        FixKind::Jump26
    };
    Ok(Encoded::with_fix(word, kind, target))
}

fn enc_cbz(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() != 2 {
        return Err(format!("{}: expected 2 operands", m));
    }
    let rt = expect_reg(&ops[0])?;
    check_gp(rt, &ops[0])?;
    let target = parse_sym_ref(&ops[1])?;
    let base = match (m, rt.is64()) {
        ("cbz", true) => 0xb400_0000u32,
        ("cbz", false) => 0x3400_0000u32,
        ("cbnz", true) => 0xb500_0000u32,
        ("cbnz", false) => 0x3500_0000u32,
        _ => return Err(format!("{}: bad mnemonic", m)),
    };
    Ok(Encoded::with_fix(base | rt.num() as u32, FixKind::CondBr19, target))
}

fn enc_tbz(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() != 3 {
        return Err(format!("{}: expected 3 operands", m));
    }
    let rt = expect_reg(&ops[0])?;
    check_gp(rt, &ops[0])?;
    let bit = parse_imm(&ops[1])?;
    if bit < 0 || bit >= rt.bits() as i64 {
        return Err(format!("{}: bit {} out of range", m, bit));
    }
    let target = parse_sym_ref(&ops[2])?;
    let op = if m == "tbnz" { 1u32 } else { 0u32 };
    let b5 = ((bit as u32) >> 5) & 1;
    let b40 = (bit as u32) & 0x1f;
    let word = 0x3600_0000 | (b5 << 31) | (op << 24) | (b40 << 19) | rt.num() as u32;
    Ok(Encoded::with_fix(word, FixKind::TestBr14, target))
}

fn enc_adr(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() != 2 {
        return Err(format!("{}: expected 2 operands", m));
    }
    let rd = expect_reg(&ops[0])?;
    check_gp(rd, &ops[0])?;
    if !rd.is64() || rd.is_sp() || rd.is_zr() {
        return Err(format!("{}: destination must be a 64-bit GPR", m));
    }
    let target = parse_sym_ref(&ops[1])?;
    let (word, kind) = if m == "adr" {
        (0x1000_0000u32, FixKind::AdrPrelLo21)
    } else {
        (0x9000_0000u32, FixKind::AdrPrelPgHi21)
    };
    Ok(Encoded::with_fix(word | rd.num() as u32, kind, target))
}

fn enc_ldr_literal(m: &str, ops: &[String]) -> R<Encoded> {
    // ldr Rt, label  (literal load; =expr handled by assembler)
    if ops.len() != 2 {
        return Err(format!("{}: expected 2 operands", m));
    }
    let rt = expect_reg(&ops[0])?;
    let target = parse_sym_ref(&ops[1])?;
    let mut fix_kind = FixKind::LdrLiteral19;
    let base = match (m, rt) {
        ("ldr", Reg::W(_)) => 0x1800_0000u32,
        ("ldr", Reg::X(_)) => 0x5800_0000u32,
        ("ldr", Reg::S(_)) => 0x1c00_0000u32,
        ("ldr", Reg::D(_)) => 0x5c00_0000u32,
        ("ldr", Reg::Q(_)) => 0x9c00_0000u32,
        ("ldrsw", _) => 0x9800_0000u32,
        ("ldrsb", Reg::W(_)) => 0x1880_0000u32,
        ("ldrsb", Reg::X(_)) => 0x9880_0000u32,
        ("ldrsh", Reg::W(_)) => 0x5880_0000u32,
        ("ldrsh", Reg::X(_)) => 0x9880_0000u32,
        _ => return Err(format!("{}: bad literal load operand", m)),
    };
    let _ = &mut fix_kind;
    Ok(Encoded::with_fix(base | rt.num() as u32, FixKind::LdrLiteral19, target))
}

fn barrier_code(s: &str) -> R<u32> {
    let s = s.trim();
    if s.is_empty() {
        return Ok(15); // sy
    }
    if let Ok(v) = parse_imm(s) {
        if (0..=15).contains(&v) {
            return Ok(v as u32);
        }
        return Err(format!("barrier option '{}' out of range", s));
    }
    Ok(match s.to_ascii_lowercase().as_str() {
        "oshld" => 1,
        "oshst" => 2,
        "osh" => 3,
        "nshld" => 5,
        "nshst" => 6,
        "nsh" => 7,
        "ishld" => 9,
        "ishst" => 10,
        "ish" => 11,
        "ld" => 13,
        "st" => 14,
        "sy" => 15,
        _ => return Err(format!("unknown barrier option '{}'", s)),
    })
}

fn enc_system0(m: &str, ops: &[String]) -> R<Encoded> {
    let word = match m {
        "nop" => 0xd503_201f,
        "yield" => 0xd503_203f,
        "wfe" => 0xd503_205f,
        "wfi" => 0xd503_207f,
        "sev" => 0xd503_209f,
        "sevl" => 0xd503_20bf,
        "eret" => 0xd69f_03e0,
        "clrex" => 0xd503_3f5f,
        "isb" => {
            let opt = if ops.is_empty() { 15 } else { barrier_code(&ops[0])? };
            0xd503_30df | (opt << 8)
        }
        "dmb" | "dsb" => {
            let opt = if ops.is_empty() { 15 } else { barrier_code(&ops[0])? };
            let base = if m == "dmb" { 0xd503_30bf } else { 0xd503_309f };
            base | (opt << 8)
        }
        "svc" | "hvc" | "smc" | "brk" | "hlt" => {
            let imm = if ops.is_empty() { 0 } else { parse_imm(&ops[0])? };
            if imm < 0 || imm > 0xffff {
                return Err(format!("{}: immediate out of range", m));
            }
            let base = match m {
                "svc" => 0xd400_0001u32,
                "hvc" => 0xd400_0002u32,
                "smc" => 0xd400_0003u32,
                "brk" => 0xd420_0000u32,
                "hlt" => 0xd440_0000u32,
                _ => unreachable!(),
            };
            base | ((imm as u32) << 5)
        }
        _ => return Err(format!("unknown system instruction '{}'", m)),
    };
    Ok(Encoded::plain(word))
}

// ---------------------------------------------------------------------------
// Multiply / divide / bitfield / misc data processing
// ---------------------------------------------------------------------------

fn enc_mul(m: &str, ops: &[String]) -> R<Encoded> {
    match m {
        "mul" | "mneg" => {
            if ops.len() != 3 {
                return Err(format!("{}: expected 3 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            let rm = expect_reg(&ops[2])?;
            check_gp(rd, &ops[0])?;
            check_gp(rn, &ops[1])?;
            check_gp(rm, &ops[2])?;
            if rd.is64() != rn.is64() || rd.is64() != rm.is64() {
                return Err(format!("{}: width mismatch", m));
            }
            let sf = sf_bit(rd);
            let sub = if m == "mneg" { 0x8000u32 } else { 0 };
            let ra = if rd.is64() { 31u32 } else { 31u32 };
            Ok(Encoded::plain(
                sf | 0x1b00_0000 | ((rm.num() as u32) << 16) | (ra << 10) | (sub)
                    | ((rn.num() as u32) << 5) | rd.num() as u32,
            ))
        }
        "madd" | "msub" => {
            if ops.len() != 4 {
                return Err(format!("{}: expected 4 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            let rm = expect_reg(&ops[2])?;
            let ra = expect_reg(&ops[3])?;
            for (r, s) in [(rd, &ops[0]), (rn, &ops[1]), (rm, &ops[2]), (ra, &ops[3])] {
                check_gp(r, s)?;
                if r.is64() != rd.is64() {
                    return Err(format!("{}: width mismatch", m));
                }
            }
            let sub = if m == "msub" { 0x8000u32 } else { 0 };
            Ok(Encoded::plain(
                sf_bit(rd) | 0x1b00_0000 | ((rm.num() as u32) << 16) | ((ra.num() as u32) << 10)
                    | sub | ((rn.num() as u32) << 5) | rd.num() as u32,
            ))
        }
        "smaddl" | "umaddl" | "smsubl" | "umsubl" => {
            if ops.len() != 4 {
                return Err(format!("{}: expected 4 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            let rm = expect_reg(&ops[2])?;
            let ra = expect_reg(&ops[3])?;
            if !rd.is64() || rn.is64() || rm.is64() || !ra.is64() {
                return Err(format!("{}: expected xd, wn, wm, xa", m));
            }
            let (base, sub) = match m {
                "smaddl" => (0x9b20_0000u32, 0u32),
                "umaddl" => (0x9ba0_0000u32, 0u32),
                "smsubl" => (0x9b20_0000u32, 0x8000u32),
                _ => (0x9ba0_0000u32, 0x8000u32),
            };
            Ok(Encoded::plain(
                base | ((rm.num() as u32) << 16) | ((ra.num() as u32) << 10) | sub
                    | ((rn.num() as u32) << 5) | rd.num() as u32,
            ))
        }
        "smull" | "umull" => {
            if ops.len() != 3 {
                return Err(format!("{}: expected 3 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            let rm = expect_reg(&ops[2])?;
            if !rd.is64() || rn.is64() || rm.is64() {
                return Err(format!("{}: expected xd, wn, wm", m));
            }
            // alias for smaddl/umaddl with xzr
            let base = if m == "smull" { 0x9b20_0000u32 } else { 0x9ba0_0000u32 };
            Ok(Encoded::plain(
                base | ((rm.num() as u32) << 16) | (31 << 10) | ((rn.num() as u32) << 5)
                    | rd.num() as u32,
            ))
        }
        "smulh" | "umulh" => {
            if ops.len() != 3 {
                return Err(format!("{}: expected 3 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            let rm = expect_reg(&ops[2])?;
            if !rd.is64() || !rn.is64() || !rm.is64() {
                return Err(format!("{}: expected 64-bit registers", m));
            }
            let base = if m == "smulh" { 0x9b40_7c00u32 } else { 0x9bc0_7c00u32 };
            Ok(Encoded::plain(
                base | ((rm.num() as u32) << 16) | ((rn.num() as u32) << 5) | rd.num() as u32,
            ))
        }
        "sdiv" | "udiv" => {
            if ops.len() != 3 {
                return Err(format!("{}: expected 3 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            let rm = expect_reg(&ops[2])?;
            if rd.is64() != rn.is64() || rd.is64() != rm.is64() {
                return Err(format!("{}: width mismatch", m));
            }
            let base = if m == "sdiv" { 0x1ac0_0c00u32 } else { 0x1ac0_0800u32 };
            Ok(Encoded::plain(
                sf_bit(rd) | base | ((rm.num() as u32) << 16) | ((rn.num() as u32) << 5)
                    | rd.num() as u32,
            ))
        }
        "lslv" | "lsrv" | "asrv" | "rorv" => {
            if ops.len() != 3 {
                return Err(format!("{}: expected 3 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            let rm = expect_reg(&ops[2])?;
            if rd.is64() != rn.is64() || rd.is64() != rm.is64() {
                return Err(format!("{}: width mismatch", m));
            }
            let base = match m {
                "lslv" => 0x1ac0_2000u32,
                "lsrv" => 0x1ac0_2400u32,
                "asrv" => 0x1ac0_2800u32,
                _ => 0x1ac0_2c00u32,
            };
            Ok(Encoded::plain(
                sf_bit(rd) | base | ((rm.num() as u32) << 16) | ((rn.num() as u32) << 5)
                    | rd.num() as u32,
            ))
        }
        _ => Err(format!("unknown multiply mnemonic '{}'", m)),
    }
}

fn enc_bitfield(m: &str, ops: &[String]) -> R<Encoded> {
    match m {
        "ubfm" | "sbfm" | "bfm" => {
            if ops.len() != 4 {
                return Err(format!("{}: expected 4 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            check_gp(rd, &ops[0])?;
            check_gp(rn, &ops[1])?;
            if rd.is64() != rn.is64() {
                return Err(format!("{}: width mismatch", m));
            }
            let immr = parse_imm(&ops[2])?;
            let imms = parse_imm(&ops[3])?;
            let max = if rd.is64() { 63 } else { 31 };
            if immr < 0 || immr > max || imms < 0 || imms > max {
                return Err(format!("{}: bitfield immediate out of range", m));
            }
            let base = match (m, rd.is64()) {
                ("sbfm", true) => 0x9340_0000u32,
                ("sbfm", false) => 0x1300_0000u32,
                ("bfm", true) => 0xb340_0000u32,
                ("bfm", false) => 0x3300_0000u32,
                ("ubfm", true) => 0xd340_0000u32,
                _ => 0x5300_0000u32,
            };
            Ok(Encoded::plain(
                base | ((immr as u32) << 16) | ((imms as u32) << 10)
                    | ((rn.num() as u32) << 5) | rd.num() as u32,
            ))
        }
        "lsl" | "lsr" | "asr" | "ror" => {
            if ops.len() != 3 {
                return Err(format!("{}: expected 3 operands (reg form?)", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            check_gp(rd, &ops[0])?;
            check_gp(rn, &ops[1])?;
            if rd.is64() != rn.is64() {
                return Err(format!("{}: width mismatch", m));
            }
            let sh = parse_imm(&ops[2])?;
            let width = if rd.is64() { 64i64 } else { 32i64 };
            if sh < 0 || sh >= width {
                return Err(format!("{}: shift {} out of range", m, sh));
            }
            let sf = sf_bit(rd);
            let word = if m == "ror" {
                let base = if rd.is64() { 0x93c0_0000u32 } else { 0x1380_0000u32 };
                base | ((rn.num() as u32) << 16) | ((sh as u32) << 10)
                    | ((rn.num() as u32) << 5) | rd.num() as u32
            } else {
                let (base, immr, imms): (u32, i64, i64) = match m {
                    "lsl" => (
                        if rd.is64() { 0xd340_0000 } else { 0x5300_0000 },
                        (width - sh) % width,
                        width - 1 - sh,
                    ),
                    "lsr" => (
                        if rd.is64() { 0xd340_0000 } else { 0x5300_0000 },
                        sh,
                        width - 1,
                    ),
                    _ => (
                        if rd.is64() { 0x9340_0000 } else { 0x1300_0000 },
                        sh,
                        width - 1,
                    ),
                };
                let _ = sf;
                base | ((immr as u32) << 16) | ((imms as u32) << 10)
                    | ((rn.num() as u32) << 5) | rd.num() as u32
            };
            Ok(Encoded::plain(word))
        }
        "ubfx" | "sbfx" => {
            if ops.len() != 4 {
                return Err(format!("{}: expected 4 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            check_gp(rd, &ops[0])?;
            check_gp(rn, &ops[1])?;
            if rd.is64() != rn.is64() {
                return Err(format!("{}: width mismatch", m));
            }
            let lsb = parse_imm(&ops[2])?;
            let width = parse_imm(&ops[3])?;
            let regw = if rd.is64() { 64 } else { 32 };
            if lsb < 0 || width <= 0 || lsb + width > regw {
                return Err(format!("{}: bit range out of range", m));
            }
            let base = match (m, rd.is64()) {
                ("sbfx", true) => 0x9340_0000u32,
                ("sbfx", false) => 0x1300_0000u32,
                (_, true) => 0xd340_0000u32,
                _ => 0x5300_0000u32,
            };
            Ok(Encoded::plain(
                base | ((lsb as u32) << 16) | (((lsb + width - 1) as u32) << 10)
                    | ((rn.num() as u32) << 5) | rd.num() as u32,
            ))
        }
        "ubfiz" | "sbfiz" => {
            if ops.len() != 4 {
                return Err(format!("{}: expected 4 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            check_gp(rd, &ops[0])?;
            check_gp(rn, &ops[1])?;
            if rd.is64() != rn.is64() {
                return Err(format!("{}: width mismatch", m));
            }
            let lsb = parse_imm(&ops[2])?;
            let width = parse_imm(&ops[3])?;
            let regw = if rd.is64() { 64 } else { 32 };
            if lsb < 0 || width <= 0 || lsb + width > regw {
                return Err(format!("{}: bit range out of range", m));
            }
            let base = match (m, rd.is64()) {
                ("sbfiz", true) => 0x9340_0000u32,
                ("sbfiz", false) => 0x1300_0000u32,
                (_, true) => 0xd340_0000u32,
                _ => 0x5300_0000u32,
            };
            let immr = (regw - lsb) % regw;
            Ok(Encoded::plain(
                base | ((immr as u32) << 16) | (((width - 1) as u32) << 10)
                    | ((rn.num() as u32) << 5) | rd.num() as u32,
            ))
        }
        "bfi" | "bfxil" => {
            if ops.len() != 4 {
                return Err(format!("{}: expected 4 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            check_gp(rd, &ops[0])?;
            check_gp(rn, &ops[1])?;
            if rd.is64() != rn.is64() {
                return Err(format!("{}: width mismatch", m));
            }
            let lsb = parse_imm(&ops[2])?;
            let width = parse_imm(&ops[3])?;
            let regw = if rd.is64() { 64 } else { 32 };
            if lsb < 0 || width <= 0 || lsb + width > regw {
                return Err(format!("{}: bit range out of range", m));
            }
            let base = if rd.is64() { 0xb340_0000u32 } else { 0x3300_0000u32 };
            let (immr, imms) = if m == "bfi" {
                (((regw - lsb) % regw), width - 1)
            } else {
                (lsb, lsb + width - 1)
            };
            Ok(Encoded::plain(
                base | ((immr as u32) << 16) | ((imms as u32) << 10)
                    | ((rn.num() as u32) << 5) | rd.num() as u32,
            ))
        }
        "extr" => {
            if ops.len() != 4 {
                return Err(format!("{}: expected 4 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            let rm = expect_reg(&ops[2])?;
            check_gp(rd, &ops[0])?;
            check_gp(rn, &ops[1])?;
            check_gp(rm, &ops[2])?;
            if rd.is64() != rn.is64() || rd.is64() != rm.is64() {
                return Err(format!("{}: width mismatch", m));
            }
            let sh = parse_imm(&ops[3])?;
            let max = if rd.is64() { 63 } else { 31 };
            if sh < 0 || sh > max {
                return Err(format!("{}: shift out of range", m));
            }
            let base = if rd.is64() { 0x93c0_0000u32 } else { 0x1380_0000u32 };
            Ok(Encoded::plain(
                base | ((rm.num() as u32) << 16) | ((sh as u32) << 10)
                    | ((rn.num() as u32) << 5) | rd.num() as u32,
            ))
        }
        _ => Err(format!("unknown bitfield mnemonic '{}'", m)),
    }
}

fn enc_extend(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() != 2 {
        return Err(format!("{}: expected 2 operands", m));
    }
    let rd = expect_reg(&ops[0])?;
    let rn = expect_reg(&ops[1])?;
    check_gp(rd, &ops[0])?;
    check_gp(rn, &ops[1])?;
    if rn.is64() && m != "sxtw" && m != "uxtw" {
        // sxtb/sxth/uxtb/uxth accept W source; X source is same bitfield width
        // but GNU generally writes Wn. Encode anyway using rn width.
    }
    let (base, imms): (u32, u32) = match m {
        "sxtb" => (if rd.is64() { 0x9340_0000 } else { 0x1300_0000 }, 7),
        "sxth" => (if rd.is64() { 0x9340_0000 } else { 0x1300_0000 }, 15),
        "sxtw" => {
            if !rd.is64() {
                return Err("sxtw: destination must be x register".to_string());
            }
            (0x9340_0000, 31)
        }
        "uxtb" => (if rd.is64() { 0xd340_0000 } else { 0x5300_0000 }, 7),
        "uxth" => (if rd.is64() { 0xd340_0000 } else { 0x5300_0000 }, 15),
        "uxtw" => {
            if !rd.is64() {
                return Err("uxtw: destination must be x register".to_string());
            }
            (0xd340_0000, 31)
        }
        _ => return Err(format!("unknown extend mnemonic '{}'", m)),
    };
    Ok(Encoded::plain(
        base | (imms << 10) | ((rn.num() as u32) << 5) | rd.num() as u32,
    ))
}

fn enc_shift_ext(m: &str, ops: &[String]) -> R<Encoded> {
    // sxtb/sxth/sxtw/uxtb/uxth/uxtw
    enc_extend(m, ops)
}

fn enc_rev(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() != 2 {
        return Err(format!("{}: expected 2 operands", m));
    }
    let rd = expect_reg(&ops[0])?;
    let rn = expect_reg(&ops[1])?;
    check_gp(rd, &ops[0])?;
    check_gp(rn, &ops[1])?;
    if rd.is64() != rn.is64() {
        return Err(format!("{}: width mismatch", m));
    }
    let is64 = rd.is64();
    let word = match m {
        "rbit" => (if is64 { 0xdac0_0000u32 } else { 0x5ac0_0000u32 }) | rnfields(rn, rd),
        "rev16" => (if is64 { 0xdac0_0400u32 } else { 0x5ac0_0400u32 }) | rnfields(rn, rd),
        "rev32" => {
            if !is64 {
                return Err("rev32 requires x registers".to_string());
            }
            0xdac0_0800u32 | rnfields(rn, rd)
        }
        "rev" => (if is64 { 0xdac0_0c00u32 } else { 0x5ac0_0800u32 }) | rnfields(rn, rd),
        "clz" => (if is64 { 0xdac0_1000u32 } else { 0x5ac0_1000u32 }) | rnfields(rn, rd),
        "cls" => (if is64 { 0xdac0_1400u32 } else { 0x5ac0_1400u32 }) | rnfields(rn, rd),
        _ => return Err(format!("unknown bit-reverse mnemonic '{}'", m)),
    };
    Ok(Encoded::plain(word))
}

fn rnfields(rn: Reg, rd: Reg) -> u32 {
    ((rn.num() as u32) << 5) | rd.num() as u32
}

fn enc_adc(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() != 3 {
        return Err(format!("{}: expected 3 operands", m));
    }
    let rd = expect_reg(&ops[0])?;
    let rn = expect_reg(&ops[1])?;
    let rm = expect_reg(&ops[2])?;
    for (r, s) in [(rd, &ops[0]), (rn, &ops[1]), (rm, &ops[2])] {
        check_gp(r, s)?;
        if r.is64() != rd.is64() {
            return Err(format!("{}: width mismatch", m));
        }
    }
    let base = match m {
        "adc" => 0x1a00_0000u32,
        "adcs" => 0x3a00_0000u32,
        "sbc" => 0x5a00_0000u32,
        "sbcs" => 0x7a00_0000u32,
        _ => return Err(format!("unknown adc mnemonic '{}'", m)),
    };
    Ok(Encoded::plain(
        sf_bit(rd) | base | ((rm.num() as u32) << 16) | ((rn.num() as u32) << 5)
            | rd.num() as u32,
    ))
}

fn enc_ngc(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() != 2 {
        return Err(format!("{}: expected 2 operands", m));
    }
    let rd = expect_reg(&ops[0])?;
    let zr = if rd.is64() { "xzr" } else { "wzr" };
    let ins = if m == "ngcs" { "sbcs" } else { "sbc" };
    enc_adc(ins, &[ops[0].clone(), zr.to_string(), ops[1].clone()])
}

fn invert_cond(c: u32) -> u32 {
    c ^ 1
}

fn enc_csel(m: &str, ops: &[String]) -> R<Encoded> {
    match m {
        "csel" | "csinc" | "csinv" | "csneg" => {
            if ops.len() != 4 {
                return Err(format!("{}: expected 4 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            let rm = expect_reg(&ops[2])?;
            for (r, s) in [(rd, &ops[0]), (rn, &ops[1]), (rm, &ops[2])] {
                check_gp(r, s)?;
                if r.is64() != rd.is64() {
                    return Err(format!("{}: width mismatch", m));
                }
            }
            let cond = cond_code(&ops[3]).ok_or_else(|| format!("{}: bad condition '{}'", m, ops[3]))?;
            let base = match m {
                "csel" => 0x1a80_0000u32,
                "csinc" => 0x1a80_0400u32,
                "csinv" => 0x5a80_0000u32,
                _ => 0x5a80_0400u32,
            };
            Ok(Encoded::plain(
                sf_bit(rd) | base | ((rm.num() as u32) << 16) | (cond << 12)
                    | ((rn.num() as u32) << 5) | rd.num() as u32,
            ))
        }
        "cset" | "csetm" => {
            if ops.len() != 2 {
                return Err(format!("{}: expected 2 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            check_gp(rd, &ops[0])?;
            let cond = cond_code(&ops[1]).ok_or_else(|| format!("{}: bad condition '{}'", m, ops[1]))?;
            let (base, inv) = if m == "cset" {
                (0x1a80_0400u32, invert_cond(cond))
            } else {
                (0x5a80_0000u32, invert_cond(cond))
            };
            let zr = 31u32;
            Ok(Encoded::plain(
                sf_bit(rd) | base | (zr << 16) | (inv << 12) | (zr << 5) | rd.num() as u32,
            ))
        }
        "cinc" | "cinv" | "cneg" => {
            if ops.len() != 3 {
                return Err(format!("{}: expected 3 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            for (r, s) in [(rd, &ops[0]), (rn, &ops[1])] {
                check_gp(r, s)?;
                if r.is64() != rd.is64() {
                    return Err(format!("{}: width mismatch", m));
                }
            }
            let cond = cond_code(&ops[2]).ok_or_else(|| format!("{}: bad condition '{}'", m, ops[2]))?;
            let (base, inv) = match m {
                "cinc" => (0x1a80_0400u32, invert_cond(cond)),
                "cinv" => (0x5a80_0000u32, invert_cond(cond)),
                _ => (0x5a80_0400u32, invert_cond(cond)),
            };
            Ok(Encoded::plain(
                sf_bit(rd) | base | ((rn.num() as u32) << 16) | (inv << 12)
                    | ((rn.num() as u32) << 5) | rd.num() as u32,
            ))
        }
        _ => Err(format!("unknown csel mnemonic '{}'", m)),
    }
}

fn enc_ccmp(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() != 4 {
        return Err(format!("{}: expected 4 operands", m));
    }
    let rn = expect_reg(&ops[0])?;
    check_gp(rn, &ops[0])?;
    let nzcv = parse_imm(&ops[2])?;
    if nzcv < 0 || nzcv > 15 {
        return Err(format!("{}: nzcv out of range", m));
    }
    let cond = cond_code(&ops[3]).ok_or_else(|| format!("{}: bad condition", m))?;
    let base = match (m, rn.is64()) {
        ("ccmp", true) => 0xfa40_0000u32,
        ("ccmp", false) => 0x7a40_0000u32,
        ("ccmn", true) => 0xba40_0000u32,
        ("ccmn", false) => 0x3a40_0000u32,
        _ => return Err(format!("{}: bad mnemonic", m)),
    };
    let rhs = ops[1].trim();
    if rhs.starts_with('#') || eval_const(rhs).is_some() {
        let imm = parse_imm(rhs)?;
        if imm < 0 || imm > 31 {
            return Err(format!("{}: immediate out of range", m));
        }
        Ok(Encoded::plain(
            base | ((imm as u32) << 16) | (cond << 12) | (1 << 11) | ((rn.num() as u32) << 5)
                | (nzcv as u32),
        ))
    } else {
        let rm = expect_reg(rhs)?;
        check_gp(rm, rhs)?;
        if rm.is64() != rn.is64() {
            return Err(format!("{}: width mismatch", m));
        }
        Ok(Encoded::plain(
            base | ((rm.num() as u32) << 16) | (cond << 12) | ((rn.num() as u32) << 5)
                | (nzcv as u32),
        ))
    }
}

// ---------------------------------------------------------------------------
// Loads / stores
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct MemOp {
    base: Reg,
    offset: Option<i64>,
    reg: Option<Reg>,
    shift: Option<(String, u32)>, // ("lsl"/"uxtw"/"sxtw"/"sxtx"/..., amount)
    sym_lo12: Option<SymRef>,
    pre_index: bool,
    post: Option<String>,
}

fn parse_mem(op: &str, post_op: Option<&str>) -> R<MemOp> {
    let s = op.trim();
    if !s.starts_with('[') {
        return Err(format!("expected memory operand, got '{}'", op));
    }
    let close = s.rfind(']').ok_or_else(|| format!("bad memory operand '{}'", op))?;
    let inner = &s[1..close];
    let after = s[close + 1..].trim();
    let pre_index = after == "!";
    if !after.is_empty() && !pre_index {
        return Err(format!("bad memory operand suffix '{}'", after));
    }
    let parts = split_top(inner);
    if parts.is_empty() {
        return Err(format!("missing base register in '{}'", op));
    }
    let base = expect_reg(&parts[0])?;
    check_gp(base, &parts[0])?;
    if !base.is64() {
        return Err(format!("memory base must be a 64-bit register, got '{}'", parts[0]));
    }
    let mut m = MemOp {
        base,
        offset: None,
        reg: None,
        shift: None,
        sym_lo12: None,
        pre_index,
        post: post_op.map(|s| s.trim().to_string()),
    };
    match parts.len() {
        1 => {}
        2 => {
            let p = parts[1].trim();
            let p_nohash = p.strip_prefix('#').unwrap_or(p).trim();
            if let Some(modtxt) = p_nohash.strip_prefix(':') {
                if let Some(symtxt) = modtxt.strip_prefix("lo12:") {
                    m.sym_lo12 = Some(parse_sym_ref(symtxt)?);
                } else if let Some(symtxt) = modtxt.strip_prefix("got_lo12:") {
                    let t = parse_sym_ref(symtxt)?;
                    m.sym_lo12 = Some(t);
                    // handled as got lo12 by caller via kind marker? use special prefix in sym name
                } else {
                    return Err(format!("unsupported relocation modifier in '{}'", op));
                }
            } else if let Some(r) = parse_reg(p) {
                m.reg = Some(r);
            } else {
                m.offset = Some(parse_imm(p)?);
            }
        }
        3 => {
            let p = parts[1].trim();
            if let Some(r) = parse_reg(p) {
                m.reg = Some(r);
            } else {
                return Err(format!("bad memory operand '{}'", op));
            }
            let spec = parts[2].trim();
            let mut it = spec.split_whitespace();
            let kw = it.next().unwrap_or("").to_ascii_lowercase();
            let rest: String = it.collect::<Vec<_>>().join(" ");
            let amount = if rest.is_empty() { 0 } else { parse_imm(&rest)? as u32 };
            if !(kw == "lsl" || extend_kind(&kw).is_some()) {
                return Err(format!("bad index shift '{}'", spec));
            }
            m.shift = Some((kw, amount));
        }
        _ => return Err(format!("bad memory operand '{}'", op)),
    }
    Ok(m)
}

/// Integer load/store descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LdstKind {
    Ldr, Str,
    Ldrb, Strb,
    Ldrh, Strh,
    Ldrsb, Ldrsh, Ldrsw,
    // pair
    Ldp, Stp, Ldnp, Stnp,
    // exclusive / atomic
    Ldxr, Ldaxr, Stxr, Stlxr, Ldar, Stlr,
}

fn parse_ldst_mnemonic(m: &str) -> Option<(LdstKind, bool /*unscaled explicit*/)> {
    Some(match m {
        "ldr" => (LdstKind::Ldr, false),
        "str" => (LdstKind::Str, false),
        "ldrb" => (LdstKind::Ldrb, false),
        "strb" => (LdstKind::Strb, false),
        "ldrh" => (LdstKind::Ldrh, false),
        "strh" => (LdstKind::Strh, false),
        "ldrsb" => (LdstKind::Ldrsb, false),
        "ldrsh" => (LdstKind::Ldrsh, false),
        "ldrsw" => (LdstKind::Ldrsw, false),
        "ldur" => (LdstKind::Ldr, true),
        "stur" => (LdstKind::Str, true),
        "ldurb" => (LdstKind::Ldrb, true),
        "sturb" => (LdstKind::Strb, true),
        "ldurh" => (LdstKind::Ldrh, true),
        "sturh" => (LdstKind::Strh, true),
        "ldursb" => (LdstKind::Ldrsb, true),
        "ldursh" => (LdstKind::Ldrsh, true),
        "ldursw" => (LdstKind::Ldrsw, true),
        "ldp" => (LdstKind::Ldp, false),
        "stp" => (LdstKind::Stp, false),
        "ldnp" => (LdstKind::Ldnp, false),
        "stnp" => (LdstKind::Stnp, false),
        "ldxr" => (LdstKind::Ldxr, false),
        "ldaxr" => (LdstKind::Ldaxr, false),
        "stxr" => (LdstKind::Stxr, false),
        "stlxr" => (LdstKind::Stlxr, false),
        "ldar" => (LdstKind::Ldar, false),
        "stlr" => (LdstKind::Stlr, false),
        "ldxrb" | "ldaxrb" | "stxrb" | "stlxrb" | "ldarb" | "stlrb" => {
            let k = match m {
                "ldxrb" => LdstKind::Ldxr,
                "ldaxrb" => LdstKind::Ldaxr,
                "stxrb" => LdstKind::Stxr,
                "stlxrb" => LdstKind::Stlxr,
                "ldarb" => LdstKind::Ldar,
                _ => LdstKind::Stlr,
            };
            (k, false)
        }
        "ldxrh" | "ldaxrh" | "stxrh" | "stlxrh" | "ldarh" | "stlrh" => {
            let k = match m {
                "ldxrh" => LdstKind::Ldxr,
                "ldaxrh" => LdstKind::Ldaxr,
                "stxrh" => LdstKind::Stxr,
                "stlxrh" => LdstKind::Stlxr,
                "ldarh" => LdstKind::Ldar,
                _ => LdstKind::Stlr,
            };
            (k, false)
        }
        _ => return None,
    })
}

fn ldst_size_info(kind: LdstKind, rt: Reg) -> R<(u32, u32, bool /*sign ext*/, bool /*to64*/)> {
    // returns (size_field 0..3, access bytes, signed, dst64)
    let is64 = rt.is64();
    Ok(match kind {
        LdstKind::Ldr | LdstKind::Str => {
            if rt.is_fp() {
                return Err("use FP load/store path".to_string());
            }
            (if is64 { 3 } else { 2 }, if is64 { 8 } else { 4 }, false, is64)
        }
        LdstKind::Ldrb | LdstKind::Strb => (0, 1, false, is64),
        LdstKind::Ldrh | LdstKind::Strh => (1, 2, false, is64),
        LdstKind::Ldrsb => (0, 1, true, is64),
        LdstKind::Ldrsh => (1, 2, true, is64),
        LdstKind::Ldrsw => (2, 4, true, true),
        _ => return Err("not a scalar ldst".to_string()),
    })
}

fn ldst_opc(kind: LdstKind, rt: Reg) -> R<u32> {
    Ok(match kind {
        LdstKind::Str | LdstKind::Strb | LdstKind::Strh => 0,
        LdstKind::Ldr | LdstKind::Ldrb | LdstKind::Ldrh => 1,
        LdstKind::Ldrsb | LdstKind::Ldrsh | LdstKind::Ldrsw => {
            if rt.is64() {
                2
            } else {
                3
            }
        }
        _ => return Err("not a scalar ldst".to_string()),
    })
}

fn fp_ldst_fields(rt: Reg, load: bool) -> R<(u32, u32)> {
    // returns (size_field<<30 bits, opc<<22)
    Ok(match rt {
        Reg::S(_) => (0x8000_0000u32, if load { 0x0040_0000 } else { 0 }),
        Reg::D(_) => (0xc000_0000u32, if load { 0x0040_0000 } else { 0 }),
        Reg::Q(_) => (
            0,
            if load { 0x00c0_0000 } else { 0x0080_0000 },
        ),
        _ => return Err("expected FP register".to_string()),
    })
}

fn enc_ldst_scalar(m: &str, kind: LdstKind, unscaled_mnem: bool, ops: &[String]) -> R<Encoded> {
    if ops.len() < 2 {
        return Err(format!("{}: expected at least 2 operands", m));
    }
    let rt = expect_reg(&ops[0])?;
    let mut mem = parse_mem(&ops[1], if ops.len() >= 3 { Some(&ops[2]) } else { None })?;
    if ops.len() > 3 {
        return Err(format!("{}: too many operands", m));
    }
    if mem.post.is_some() && ops.len() < 3 {
        // no post operand
    }
    if mem.reg.is_some() && (mem.pre_index || mem.post.is_some()) {
        return Err(format!("{}: register offset cannot be pre/post-indexed", m));
    }
    let load = matches!(
        kind,
        LdstKind::Ldr | LdstKind::Ldrb | LdstKind::Ldrh | LdstKind::Ldrsb | LdstKind::Ldrsh | LdstKind::Ldrsw
    );
    if rt.is_fp() {
        if !matches!(kind, LdstKind::Ldr | LdstKind::Str) {
            return Err(format!("{}: FP register requires ldr/str", m));
        }
        if mem.base.is_sp() && !mem.pre_index && mem.post.is_none() && mem.offset.is_none() && mem.reg.is_none() {
            // sp base is fine
        }
        let (size_bits, opc) = fp_ldst_fields(rt, load)?;
        let rn = mem.base.num() as u32;
        let vbit = 1u32 << 26;
        if let Some(sym) = mem.sym_lo12 {
            if mem.pre_index || mem.post.is_some() || mem.offset.is_some() || mem.reg.is_some() {
                return Err(format!("{}: bad :lo12: addressing", m));
            }
            let word = size_bits | 0x3800_0000 | vbit | 0x0100_0000 | opc | (rn << 5) | rt.num() as u32;
            let log2 = match rt {
                Reg::S(_) => 2,
                Reg::D(_) => 3,
                Reg::Q(_) => 4,
                _ => unreachable!(),
            };
            return Ok(Encoded {
                word,
                fixup: Some(Fixup { kind: FixKind::LdstAbsLo12, target: sym, size_log2: log2 }),
            });
        }
        if let Some(idx) = mem.reg {
            check_gp(idx, &ops[1])?;
            let (kw, amount) = mem.shift.clone().unwrap_or_else(|| ("lsl".to_string(), 0));
            let scale_log2 = (rt.bits() / 8).trailing_zeros();
            let (option, s) = index_option(&kw, amount, idx, scale_log2)?;
            let word = size_bits | 0x3800_0000 | vbit | opc | (1 << 21)
                | ((idx.num() as u32) << 16) | (option << 13) | (s << 12) | (2 << 10)
                | (rn << 5) | rt.num() as u32;
            return Ok(Encoded::plain(word));
        }
        let off = mem.offset.unwrap_or(0);
        let size = (rt.bits() / 8) as i64;
        if mem.pre_index || mem.post.is_some() {
            let p_off = if mem.pre_index { off } else { parse_imm(mem.post.as_deref().unwrap())? };
            if p_off < -256 || p_off > 255 {
                return Err(format!("{}: index offset out of range", m));
            }
            let mode = if mem.pre_index { 0xc00u32 } else { 0x400u32 };
            let word = size_bits | 0x3800_0000 | vbit | opc
                | (((p_off as u32) & 0x1ff) << 12) | mode | (rn << 5) | rt.num() as u32;
            return Ok(Encoded::plain(word));
        }
        if !unscaled_mnem && off >= 0 && off % size == 0 && off / size <= 4095 {
            let word = size_bits | 0x3800_0000 | vbit | 0x0100_0000 | opc
                | (((off / size) as u32) << 10) | (rn << 5) | rt.num() as u32;
            return Ok(Encoded::plain(word));
        }
        if off >= -256 && off <= 255 {
            let word = size_bits | 0x3800_0000 | vbit | opc
                | (((off as u32) & 0x1ff) << 12) | (rn << 5) | rt.num() as u32;
            return Ok(Encoded::plain(word));
        }
        return Err(format!("{}: offset {} out of range", m, off));
    }
    check_gp(rt, &ops[0])?;
    if rt.is_sp() {
        return Err(format!("{}: sp not allowed as data register", m));
    }
    if rt.is_zr() && load {
        // ldr xzr is valid encoding-wise; allow
    }
    let (size_field, size_bytes, _signed, _dst64) = ldst_size_info(kind, rt)?;
    let opc = ldst_opc(kind, rt)?;
    let rn = mem.base.num() as u32;
    if let Some(sym) = mem.sym_lo12 {
        if mem.pre_index || mem.post.is_some() || mem.offset.is_some() || mem.reg.is_some() {
            return Err(format!("{}: bad :lo12: addressing", m));
        }
        let word = (size_field << 30) | 0x3800_0000 | 0x0100_0000 | (opc << 22) | (rn << 5)
            | rt.num() as u32;
        let log2 = match size_bytes {
            1 => 0,
            2 => 1,
            4 => 2,
            8 => 3,
            _ => return Err("bad ldst size".to_string()),
        };
        return Ok(Encoded {
            word,
            fixup: Some(Fixup { kind: FixKind::LdstAbsLo12, target: sym, size_log2: log2 }),
        });
    }
    if let Some(idx) = mem.reg {
        check_gp(idx, &ops[1])?;
        let (kw, amount) = mem.shift.clone().unwrap_or_else(|| ("lsl".to_string(), 0));
        let (option, s) = index_option(&kw, amount, idx, size_bytes.trailing_zeros())?;
        let word = (size_field << 30) | 0x3800_0000 | (opc << 22) | (1 << 21)
            | ((idx.num() as u32) << 16) | (option << 13) | (s << 12) | (2 << 10)
            | (rn << 5) | rt.num() as u32;
        return Ok(Encoded::plain(word));
    }
    let off = mem.offset.unwrap_or(0);
    let scale = size_bytes as i64;
    if mem.pre_index || mem.post.is_some() {
        let p_off = if mem.pre_index { off } else { parse_imm(mem.post.as_deref().unwrap())? };
        if p_off < -256 || p_off > 255 {
            return Err(format!("{}: index offset {} out of range", m, p_off));
        }
        let mode = if mem.pre_index { 0xc00u32 } else { 0x400u32 };
        let word = (size_field << 30) | 0x3800_0000 | (opc << 22)
            | (((p_off as u32) & 0x1ff) << 12) | mode | (rn << 5) | rt.num() as u32;
        return Ok(Encoded::plain(word));
    }
    if !unscaled_mnem && off >= 0 && off % scale == 0 && off / scale <= 4095 {
        let word = (size_field << 30) | 0x3800_0000 | 0x0100_0000 | (opc << 22)
            | (((off / scale) as u32) << 10) | (rn << 5) | rt.num() as u32;
        return Ok(Encoded::plain(word));
    }
    if off >= -256 && off <= 255 {
        let word = (size_field << 30) | 0x3800_0000 | (opc << 22)
            | (((off as u32) & 0x1ff) << 12) | (rn << 5) | rt.num() as u32;
        return Ok(Encoded::plain(word));
    }
    Err(format!("{}: offset {} out of range", m, off))
}

fn index_option(kw: &str, amount: u32, idx: Reg, size_log2: u32) -> R<(u32, u32)> {
    let kwl = kw.to_ascii_lowercase();
    let (option, natural) = match kwl.as_str() {
        "lsl" => {
            if !idx.is64() {
                return Err("lsl index must be a 64-bit register".to_string());
            }
            (3u32, true)
        }
        "uxtx" => {
            if !idx.is64() {
                return Err("uxtx index must be a 64-bit register".to_string());
            }
            (3, true)
        }
        "uxtw" => {
            if idx.is64() || idx.is_sp() {
                return Err("uxtw index must be a 32-bit register".to_string());
            }
            (2, true)
        }
        "sxtw" => {
            if idx.is64() || idx.is_sp() {
                return Err("sxtw index must be a 32-bit register".to_string());
            }
            (6, true)
        }
        "sxtx" => {
            if !idx.is64() {
                return Err("sxtx index must be a 64-bit register".to_string());
            }
            (7, true)
        }
        _ => return Err(format!("bad index option '{}'", kw)),
    };
    if amount == 0 {
        Ok((option, 0))
    } else if amount == size_log2 && natural {
        Ok((option, 1))
    } else {
        Err(format!("bad index shift amount {}", amount))
    }
}

fn enc_crc32(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() != 3 {
        return Err(format!("{}: expected 3 operands", m));
    }
    let rd = expect_reg(&ops[0])?;
    let rn = expect_reg(&ops[1])?;
    let rm = expect_reg(&ops[2])?;
    if !matches!(rd, Reg::W(_)) || !matches!(rn, Reg::W(_)) {
        return Err(format!("{}: destination and first source must be W registers", m));
    }
    let (opc, is_x) = match m {
        "crc32b" => (0u32, false),
        "crc32h" => (1, false),
        "crc32w" => (2, false),
        "crc32x" => (3, true),
        "crc32cb" => (4, false),
        "crc32ch" => (5, false),
        "crc32cw" => (6, false),
        "crc32cx" => (7, true),
        _ => return Err(format!("{}: bad crc32 mnemonic", m)),
    };
    if is_x {
        if !matches!(rm, Reg::X(_)) {
            return Err(format!("{}: third source must be an X register", m));
        }
    } else if !matches!(rm, Reg::W(_)) {
        return Err(format!("{}: third source must be a W register", m));
    }
    let word = (if is_x { 1u32 << 31 } else { 0 })
        | 0x1ac0_4000
        | (opc << 10)
        | ((rm.num() as u32) << 16)
        | ((rn.num() as u32) << 5)
        | rd.num() as u32;
    Ok(Encoded::plain(word))
}

fn enc_ldtr_unpriv(m: &str, ops: &[String]) -> R<Encoded> {
    let kind = match m {
        "ldtr" => LdstKind::Ldr,
        "ldtrb" => LdstKind::Ldrb,
        "ldtrh" => LdstKind::Ldrh,
        "ldtrsb" => LdstKind::Ldrsb,
        "ldtrsh" => LdstKind::Ldrsh,
        "ldtrsw" => LdstKind::Ldrsw,
        "sttr" => LdstKind::Str,
        "sttrb" => LdstKind::Strb,
        "sttrh" => LdstKind::Strh,
        _ => return Err(format!("unknown unprivileged load/store '{}'", m)),
    };
    let mut enc = enc_ldst_scalar(m, kind, true, ops)?;
    if enc.fixup.is_none() {
        enc.word |= 0x800;
    }
    Ok(enc)
}

fn enc_ldst_exclusive(m: &str, kind: LdstKind, ops: &[String]) -> R<Encoded> {
    let (rs, rt, mem_idx) = if matches!(kind, LdstKind::Stxr | LdstKind::Stlxr) {
        if ops.len() != 3 {
            return Err(format!("{}: expected 3 operands", m));
        }
        (Some(expect_reg(&ops[0])?), expect_reg(&ops[1])?, 2usize)
    } else {
        if ops.len() != 2 {
            return Err(format!("{}: expected 2 operands", m));
        }
        (None, expect_reg(&ops[0])?, 1usize)
    };
    check_gp(rt, &ops[mem_idx - 1])?;
    if let Some(r) = rs {
        check_gp(r, &ops[0])?;
        if r.is64() || r.is_sp() {
            return Err(format!("{}: status register must be w", m));
        }
    }
    let mem = parse_mem(&ops[mem_idx], None)?;
    if mem.offset.is_some() || mem.reg.is_some() || mem.pre_index || mem.post.is_some() {
        return Err(format!("{}: no offset allowed", m));
    }
    let size = if m.ends_with('b') {
        0u32
    } else if m.ends_with('h') {
        1u32
    } else {
        match rt.bits() {
            32 => 2u32,
            64 => 3u32,
            _ => return Err(format!("{}: bad register width", m)),
        }
    };
    let rn = mem.base.num() as u32;
    let word = match kind {
        LdstKind::Ldxr | LdstKind::Ldaxr => {
            let acq = if matches!(kind, LdstKind::Ldaxr) { 0x8000u32 } else { 0 };
            (size << 30) | 0x085f_7c00 | acq | (rn << 5) | rt.num() as u32
        }
        LdstKind::Stxr | LdstKind::Stlxr => {
            let rel = if matches!(kind, LdstKind::Stlxr) { 0x8000u32 } else { 0 };
            (size << 30) | 0x0800_7c00 | rel | ((rs.unwrap().num() as u32) << 16) | (rn << 5)
                | rt.num() as u32
        }
        LdstKind::Ldar => (size << 30) | 0x08df_fc00 | (rn << 5) | rt.num() as u32,
        LdstKind::Stlr => (size << 30) | 0x089f_fc00 | (rn << 5) | rt.num() as u32,
        _ => return Err(format!("{}: bad exclusive mnemonic", m)),
    };
    Ok(Encoded::plain(word))
}

fn enc_ldst_pair(m: &str, kind: LdstKind, ops: &[String]) -> R<Encoded> {
    if ops.len() < 3 || ops.len() > 4 {
        return Err(format!("{}: expected 3 or 4 operands", m));
    }
    let rt = expect_reg(&ops[0])?;
    let rt2 = expect_reg(&ops[1])?;
    let mem = parse_mem(&ops[2], if ops.len() == 4 { Some(&ops[3]) } else { None })?;
    if mem.reg.is_some() || mem.sym_lo12.is_some() {
        return Err(format!("{}: bad pair addressing", m));
    }
    let load = matches!(kind, LdstKind::Ldp | LdstKind::Ldnp);
    let (opc_bits, scale): (u32, i64) = if rt.is_fp() {
        if !rt2.is_fp() || rt.bits() != rt2.bits() {
            return Err(format!("{}: register mismatch", m));
        }
        let opc = match rt {
            Reg::S(_) => 0x0000_0000u32,
            Reg::D(_) => 0x4000_0000u32,
            Reg::Q(_) => 0x8000_0000u32,
            _ => unreachable!(),
        };
        (opc | (1 << 26), (rt.bits() / 8) as i64)
    } else {
        check_gp(rt, &ops[0])?;
        check_gp(rt2, &ops[1])?;
        if rt.is64() != rt2.is64() || rt.is_sp() || rt2.is_sp() {
            return Err(format!("{}: register mismatch", m));
        }
        (if rt.is64() { 0x8000_0000u32 } else { 0 }, if rt.is64() { 8 } else { 4 })
    };
    let mode_bits = match kind {
        LdstKind::Stp | LdstKind::Ldp => {
            if mem.post.is_some() {
                0x0080_0000u32
            } else if mem.pre_index {
                0x0180_0000u32
            } else {
                0x0100_0000u32
            }
        }
        LdstKind::Ldnp | LdstKind::Stnp => 0u32,
        _ => unreachable!(),
    };
    let base = 0x2800_0000u32 | opc_bits | mode_bits | (if load { 0x0040_0000 } else { 0 });
    let off = if let Some(p) = &mem.post {
        parse_imm(p)?
    } else {
        mem.offset.unwrap_or(0)
    };
    let imm7 = if off >= 0 && off % scale == 0 && off / scale <= 63 {
        off / scale
    } else if off < 0 && (-off) % scale == 0 && (-off) / scale <= 64 {
        off / scale
    } else {
        return Err(format!("{}: offset {} out of range or unaligned", m, off));
    };
    let imm7_bits = ((imm7 as i64 as u32) & 0x7f) << 15;
    let word = base | imm7_bits | ((rt2.num() as u32) << 10) | ((mem.base.num() as u32) << 5)
        | rt.num() as u32;
    Ok(Encoded::plain(word))
}

// ---------------------------------------------------------------------------
// Floating-point / SIMD scalar instructions
// ---------------------------------------------------------------------------

fn encode_const_float_zero(s: &str) -> Option<bool> {
    if let Some(v) = eval_const(s) {
        return Some(v == 0);
    }
    let t = s.trim().to_ascii_lowercase();
    let t = t.strip_suffix('f').unwrap_or(&t);
    t.parse::<f64>().ok().map(|v| v == 0.0)
}

fn fp_reg(s: &str) -> R<Reg> {
    let r = expect_reg(s)?;
    if !r.is_fp() {
        return Err(format!("expected floating-point/SIMD register, got '{}'", s.trim()));
    }
    Ok(r)
}

fn fp_sd(r: Reg) -> R<(bool /*is_d*/, u8)> {
    match r {
        Reg::S(n) => Ok((false, n)),
        Reg::D(n) => Ok((true, n)),
        _ => Err("expected s or d register".to_string()),
    }
}

fn enc_fp(m: &str, ops: &[String]) -> R<Encoded> {
    match m {
        "fmov" => {
            if ops.len() != 2 {
                return Err("fmov: expected 2 operands".to_string());
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            let word = match (rd, rn) {
                (Reg::S(d), Reg::S(s)) => 0x1e20_4000u32 | ((s as u32) << 5) | d as u32,
                (Reg::D(d), Reg::D(s)) => 0x1e60_4000u32 | ((s as u32) << 5) | d as u32,
                (Reg::S(d), Reg::W(s)) => 0x1e27_0000u32 | ((s as u32) << 5) | d as u32,
                (Reg::D(d), Reg::X(s)) => 0x9e67_0000u32 | ((s as u32) << 5) | d as u32,
                (Reg::W(d), Reg::S(s)) => 0x1e26_0000u32 | ((s as u32) << 5) | d as u32,
                (Reg::X(d), Reg::D(s)) => 0x9e66_0000u32 | ((s as u32) << 5) | d as u32,
                _ => return Err("fmov: unsupported operand combination".to_string()),
            };
            Ok(Encoded::plain(word))
        }
        "fadd" | "fsub" | "fmul" | "fdiv" => {
            if ops.len() != 3 {
                return Err(format!("{}: expected 3 operands", m));
            }
            let rd = fp_reg(&ops[0])?;
            let rn = fp_reg(&ops[1])?;
            let rm = fp_reg(&ops[2])?;
            let (is_d, d) = fp_sd(rd)?;
            let (dn, n) = fp_sd(rn)?;
            let (dm, mm) = fp_sd(rm)?;
            if is_d != dn || is_d != dm {
                return Err(format!("{}: register size mismatch", m));
            }
            let base = match (m, is_d) {
                ("fadd", false) => 0x1e20_2800u32,
                ("fadd", true) => 0x1e60_2800u32,
                ("fsub", false) => 0x1e20_3800u32,
                ("fsub", true) => 0x1e60_3800u32,
                ("fmul", false) => 0x1e20_0800u32,
                ("fmul", true) => 0x1e60_0800u32,
                ("fdiv", false) => 0x1e20_1800u32,
                ("fdiv", true) => 0x1e60_1800u32,
                _ => unreachable!(),
            };
            Ok(Encoded::plain(
                base | ((mm as u32) << 16) | ((n as u32) << 5) | d as u32,
            ))
        }
        "fsqrt" | "fneg" | "fabs" => {
            if ops.len() != 2 {
                return Err(format!("{}: expected 2 operands", m));
            }
            let rd = fp_reg(&ops[0])?;
            let rn = fp_reg(&ops[1])?;
            let (is_d, d) = fp_sd(rd)?;
            let (dn, n) = fp_sd(rn)?;
            if is_d != dn {
                return Err(format!("{}: register size mismatch", m));
            }
            let base = match (m, is_d) {
                ("fsqrt", false) => 0x1e21_c000u32,
                ("fsqrt", true) => 0x1e61_c000u32,
                ("fneg", false) => 0x1e21_4000u32,
                ("fneg", true) => 0x1e61_4000u32,
                ("fabs", false) => 0x1e20_c000u32,
                ("fabs", true) => 0x1e60_c000u32,
                _ => unreachable!(),
            };
            Ok(Encoded::plain(base | ((n as u32) << 5) | d as u32))
        }
        "fmadd" | "fmsub" | "fnmadd" | "fnmsub" => {
            if ops.len() != 4 {
                return Err(format!("{}: expected 4 operands", m));
            }
            let rd = fp_reg(&ops[0])?;
            let rn = fp_reg(&ops[1])?;
            let rm = fp_reg(&ops[2])?;
            let ra = fp_reg(&ops[3])?;
            let (is_d, d) = fp_sd(rd)?;
            let (_, n) = fp_sd(rn)?;
            let (_, mm) = fp_sd(rm)?;
            let (_, a) = fp_sd(ra)?;
            let base = match m {
                "fmadd" => 0x1f00_0000u32,
                "fmsub" => 0x1f00_8000u32,
                "fnmadd" => 0x1f20_0000u32,
                _ => 0x1f20_8000u32,
            } | if is_d { 0x0040_0000 } else { 0 };
            Ok(Encoded::plain(
                base | ((mm as u32) << 16) | ((a as u32) << 10) | ((n as u32) << 5) | d as u32,
            ))
        }
        "fcmp" | "fcmpe" => {
            if ops.len() != 2 {
                return Err(format!("{}: expected 2 operands", m));
            }
            let rn = fp_reg(&ops[0])?;
            let (is_d, n) = fp_sd(rn)?;
            let base = if is_d { 0x1e60_2000u32 } else { 0x1e20_2000u32 };
            let ebit = if m == "fcmpe" { 0x10u32 } else { 0 };
            let rhs = ops[1].trim();
            if rhs.starts_with('#') {
                let txt = rhs.trim_start_matches('#').trim();
                let is_zero = if let Some(v) = encode_const_float_zero(txt) {
                    v
                } else {
                    return Err(format!("{}: bad immediate '{}'", m, rhs));
                };
                if !is_zero {
                    return Err(format!("{}: only #0.0 immediate supported", m));
                }
                return Ok(Encoded::plain(base | ebit | 8 | ((n as u32) << 5)));
            }
            let rm = fp_reg(rhs)?;
            let (dm, mm) = fp_sd(rm)?;
            if dm != is_d {
                return Err(format!("{}: register size mismatch", m));
            }
            Ok(Encoded::plain(
                base | ebit | ((mm as u32) << 16) | ((n as u32) << 5),
            ))
        }
        "fcsel" => {
            if ops.len() != 4 {
                return Err("fcsel: expected 4 operands".to_string());
            }
            let rd = fp_reg(&ops[0])?;
            let rn = fp_reg(&ops[1])?;
            let rm = fp_reg(&ops[2])?;
            let (is_d, d) = fp_sd(rd)?;
            let (_, n) = fp_sd(rn)?;
            let (dm, mm) = fp_sd(rm)?;
            if dm != is_d {
                return Err("fcsel: register size mismatch".to_string());
            }
            let cond = cond_code(&ops[3]).ok_or_else(|| "fcsel: bad condition".to_string())?;
            let base = if is_d { 0x1e60_0c00u32 } else { 0x1e20_0c00u32 };
            Ok(Encoded::plain(
                base | ((mm as u32) << 16) | (cond << 12) | ((n as u32) << 5) | d as u32,
            ))
        }
        "fcvt" => {
            if ops.len() != 2 {
                return Err("fcvt: expected 2 operands".to_string());
            }
            let rd = fp_reg(&ops[0])?;
            let rn = fp_reg(&ops[1])?;
            let word = match (rd, rn) {
                (Reg::D(d), Reg::S(s)) => 0x1e22_c000u32 | ((s as u32) << 5) | d as u32,
                (Reg::S(d), Reg::D(s)) => 0x1e62_4000u32 | ((s as u32) << 5) | d as u32,
                _ => return Err("fcvt: conversion not supported".to_string()),
            };
            Ok(Encoded::plain(word))
        }
        "scvtf" | "ucvtf" => {
            if ops.len() != 2 {
                return Err(format!("{}: expected 2 operands", m));
            }
            let rd = fp_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            check_gp(rn, &ops[1])?;
            let (is_d, d) = fp_sd(rd)?;
            let (src64, n) = match rn {
                Reg::W(x) => (false, x),
                Reg::X(x) => (true, x),
                _ => return Err(format!("{}: source must be w or x", m)),
            };
            let mut base: u32 = if is_d { 0x1e62_0000 } else { 0x1e22_0000 };
            if m == "ucvtf" {
                base += 0x0001_0000;
            }
            if src64 {
                base |= 0x8000_0000;
            }
            Ok(Encoded::plain(base | ((n as u32) << 5) | d as u32))
        }
        "fcvtzs" | "fcvtzu" | "fcvtas" | "fcvtau" | "fcvtms" | "fcvtmu" | "fcvtns"
        | "fcvtnu" | "fcvtps" | "fcvtpu" => {
            if ops.len() != 2 {
                return Err(format!("{}: expected 2 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = fp_reg(&ops[1])?;
            check_gp(rd, &ops[0])?;
            let (dst64, d) = match rd {
                Reg::W(x) => (false, x),
                Reg::X(x) => (true, x),
                _ => return Err(format!("{}: destination must be w or x", m)),
            };
            let (src_d, n) = fp_sd(rn)?;
            let base = match m {
                "fcvtzs" => 0x1e38_0000u32,
                "fcvtzu" => 0x1e39_0000u32,
                "fcvtas" => 0x1e24_0000u32,
                "fcvtau" => 0x1e25_0000u32,
                "fcvtms" => 0x1e30_0000u32,
                "fcvtmu" => 0x1e31_0000u32,
                "fcvtns" => 0x1e20_0000u32,
                "fcvtnu" => 0x1e21_0000u32,
                "fcvtps" => 0x1e28_0000u32,
                "fcvtpu" => 0x1e29_0000u32,
                _ => unreachable!(),
            };
            let mut w = base;
            if src_d {
                w |= 0x0040_0000;
            }
            if dst64 {
                w |= 0x8000_0000;
            }
            Ok(Encoded::plain(w | ((n as u32) << 5) | d as u32))
        }
        _ => Err(format!("unknown fp instruction '{}'", m)),
    }
}

// ---------------------------------------------------------------------------
// LSE atomics, exclusives, PRFM, hint/PAC, system ops
// ---------------------------------------------------------------------------

fn lse_base(m: &str) -> Option<(&'static str, bool /*is_cas*/)> {
    const BASES: &[(&str, bool)] = &[
        ("ldsmax", false),
        ("ldsmin", false),
        ("ldumax", false),
        ("ldumin", false),
        ("ldadd", false),
        ("ldclr", false),
        ("ldset", false),
        ("ldeor", false),
        ("stadd", false),
        ("stclr", false),
        ("stset", false),
        ("steor", false),
        ("swp", false),
        ("cas", true),
    ];
    for (b, cas) in BASES {
        if m.starts_with(b) {
            return Some((b, *cas));
        }
    }
    None
}

fn enc_lse(m: &str, ops: &[String]) -> R<Encoded> {
    let (base, is_cas) = lse_base(m).ok_or_else(|| format!("unknown atomic mnemonic '{}'", m))?;
    let suffix = &m[base.len()..];
    let mut acq = false;
    let mut rel = false;
    let mut size_ovr: Option<u32> = None;
    for ch in suffix.chars() {
        match ch {
            'a' => acq = true,
            'l' => rel = true,
            'b' => size_ovr = Some(0),
            'h' => size_ovr = Some(1),
            _ => return Err(format!("{}: bad suffix '{}'", m, suffix)),
        }
    }
    let mem_idx = ops.len().saturating_sub(1);
    if ops.is_empty() {
        return Err(format!("{}: missing operands", m));
    }
    let mem = parse_mem(&ops[mem_idx], None)?;
    if mem.offset.is_some() || mem.reg.is_some() || mem.pre_index || mem.post.is_some() {
        return Err(format!("{}: memory operand must be [Xn]", m));
    }
    let rn = mem.base.num() as u32;
    if is_cas {
        if ops.len() != 3 {
            return Err(format!("{}: expected 3 operands", m));
        }
        let rs = expect_reg(&ops[0])?;
        let rt = expect_reg(&ops[1])?;
        check_gp(rs, &ops[0])?;
        check_gp(rt, &ops[1])?;
        let size = size_ovr.unwrap_or(if rs.is64() { 3 } else { 2 });
        if rt.is64() != rs.is64() && size_ovr.is_none() {
            return Err(format!("{}: register width mismatch", m));
        }
        let word = (size << 30)
            | 0x08a0_7c00
            | ((acq as u32) << 22)
            | ((rel as u32) << 15)
            | ((rs.num() as u32) << 16)
            | (rn << 5)
            | rt.num() as u32;
        return Ok(Encoded::plain(word));
    }
    let is_store_form = base.starts_with("st");
    let op: u32 = match base {
        "ldadd" | "stadd" => 0,
        "ldclr" | "stclr" => 1,
        "ldeor" | "steor" => 2,
        "ldset" | "stset" => 3,
        "ldsmax" => 4,
        "ldsmin" => 5,
        "ldumax" => 6,
        "ldumin" => 7,
        "swp" => 8,
        _ => unreachable!(),
    };
    let rs = expect_reg(&ops[0])?;
    check_gp(rs, &ops[0])?;
    let size = size_ovr.unwrap_or(if rs.is64() { 3 } else { 2 });
    let rt_num: u32;
    if is_store_form {
        if ops.len() != 2 {
            return Err(format!("{}: expected 2 operands", m));
        }
        rt_num = 31;
    } else {
        if ops.len() != 3 {
            return Err(format!("{}: expected 3 operands", m));
        }
        let rt = expect_reg(&ops[1])?;
        check_gp(rt, &ops[1])?;
        if size_ovr.is_none() && rt.is64() != rs.is64() {
            return Err(format!("{}: register width mismatch", m));
        }
        rt_num = rt.num() as u32;
    }
    let word = (size << 30)
        | 0x3820_0000
        | ((acq as u32) << 23)
        | ((rel as u32) << 22)
        | ((rs.num() as u32) << 16)
        | (op << 12)
        | (rn << 5)
        | rt_num;
    Ok(Encoded::plain(word))
}

fn enc_ldxp(m: &str, ops: &[String]) -> R<Encoded> {
    match m {
        "ldxp" | "ldaxp" => {
            if ops.len() != 3 {
                return Err(format!("{}: expected 3 operands", m));
            }
            let rt = expect_reg(&ops[0])?;
            let rt2 = expect_reg(&ops[1])?;
            check_gp(rt, &ops[0])?;
            check_gp(rt2, &ops[1])?;
            let mem = parse_mem(&ops[2], None)?;
            if mem.offset.is_some() || mem.reg.is_some() || mem.pre_index || mem.post.is_some() {
                return Err(format!("{}: memory operand must be [Xn]", m));
            }
            let size = if rt.is64() { 3u32 } else { 2 };
            let word = (size << 30)
                | 0x087f_0000
                | (if m == "ldaxp" { 0x8000 } else { 0 })
                | ((rt2.num() as u32) << 10)
                | ((mem.base.num() as u32) << 5)
                | rt.num() as u32;
            Ok(Encoded::plain(word))
        }
        "stxp" | "stlxp" => {
            if ops.len() != 4 {
                return Err(format!("{}: expected 4 operands", m));
            }
            let rs = expect_reg(&ops[0])?;
            let rt = expect_reg(&ops[1])?;
            let rt2 = expect_reg(&ops[2])?;
            check_gp(rs, &ops[0])?;
            check_gp(rt, &ops[1])?;
            check_gp(rt2, &ops[2])?;
            let mem = parse_mem(&ops[3], None)?;
            if mem.offset.is_some() || mem.reg.is_some() || mem.pre_index || mem.post.is_some() {
                return Err(format!("{}: memory operand must be [Xn]", m));
            }
            let size = if rt.is64() { 3u32 } else { 2 };
            let word = (size << 30)
                | 0x0820_0000
                | (if m == "stlxp" { 0x8000 } else { 0 })
                | ((rs.num() as u32) << 16)
                | ((rt2.num() as u32) << 10)
                | ((mem.base.num() as u32) << 5)
                | rt.num() as u32;
            Ok(Encoded::plain(word))
        }
        _ => Err(format!("unknown exclusive-pair mnemonic '{}'", m)),
    }
}

fn enc_ldapr(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() != 2 {
        return Err(format!("{}: expected 2 operands", m));
    }
    let rt = expect_reg(&ops[0])?;
    check_gp(rt, &ops[0])?;
    let mem = parse_mem(&ops[1], None)?;
    if mem.offset.is_some() || mem.reg.is_some() || mem.pre_index || mem.post.is_some() {
        return Err(format!("{}: memory operand must be [Xn]", m));
    }
    let size = match m {
        "ldaprb" => 0u32,
        "ldaprh" => 1,
        _ => {
            if rt.is64() {
                3
            } else {
                2
            }
        }
    };
    let word = (size << 30)
        | 0x38bf_c000
        | ((mem.base.num() as u32) << 5)
        | rt.num() as u32;
    Ok(Encoded::plain(word))
}

fn enc_ldapur_stlur(m: &str, ops: &[String]) -> R<Encoded> {
    if ops.len() != 2 {
        return Err(format!("{}: expected 2 operands", m));
    }
    let rt = expect_reg(&ops[0])?;
    check_gp(rt, &ops[0])?;
    let mem = parse_mem(&ops[1], None)?;
    if mem.reg.is_some() || mem.pre_index || mem.post.is_some() || mem.sym_lo12.is_some() {
        return Err(format!("{}: unsupported memory operand", m));
    }
    let off = mem.offset.unwrap_or(0);
    if !(-256..=255).contains(&off) {
        return Err(format!("{}: offset {} out of range", m, off));
    }
    let is_load = m.starts_with("ld");
    let size: u32 = if m.ends_with('b') {
        0
    } else if m.ends_with('h') {
        1
    } else if rt.is64() {
        3
    } else {
        2
    };
    let base = if is_load { 0x1940_0000u32 } else { 0x1900_0000u32 };
    let imm = (off as u32) & 0x1ff;
    let word = (size << 30)
        | base
        | (imm << 12)
        | ((mem.base.num() as u32) << 5)
        | rt.num() as u32;
    Ok(Encoded::plain(word))
}

fn parse_prfop(s: &str) -> R<u32> {
    let t = s.trim();
    if let Some(v) = eval_const(t.trim_start_matches('#')) {
        if (0..=31).contains(&v) {
            return Ok(v as u32);
        }
        return Err(format!("prfm: prefetch op {} out of range", v));
    }
    let name = t.to_ascii_lowercase();
    Ok(match name.as_str() {
        "pldl1keep" => 0,
        "pldl1strm" => 1,
        "pldl2keep" => 2,
        "pldl2strm" => 3,
        "pldl3keep" => 4,
        "pldl3strm" => 5,
        "plil1keep" => 8,
        "plil1strm" => 9,
        "plil2keep" => 10,
        "plil2strm" => 11,
        "plil3keep" => 12,
        "plil3strm" => 13,
        "pstl1keep" => 16,
        "pstl1strm" => 17,
        "pstl2keep" => 18,
        "pstl2strm" => 19,
        "pstl3keep" => 20,
        "pstl3strm" => 21,
        _ => return Err(format!("prfm: unknown prefetch operation '{}'", s)),
    })
}

fn enc_prfm(ops: &[String]) -> R<Encoded> {
    if ops.len() != 2 {
        return Err("prfm: expected 2 operands".to_string());
    }
    let prfop = parse_prfop(&ops[0])?;
    let mem = parse_mem(&ops[1], None)?;
    let rn = mem.base.num() as u32;
    if let Some(idx) = mem.reg {
        let (kw, amount) = mem.shift.clone().unwrap_or_else(|| ("lsl".to_string(), 0));
        let (option, s) = index_option(&kw, amount, idx, 3)?;
        let word = 0xf8a0_0800
            | ((idx.num() as u32) << 16)
            | (option << 13)
            | (s << 12)
            | (rn << 5)
            | prfop;
        return Ok(Encoded::plain(word));
    }
    if let Some(sym) = mem.sym_lo12 {
        let word = 0xf980_0000 | (rn << 5) | prfop;
        return Ok(Encoded {
            word,
            fixup: Some(Fixup { kind: FixKind::LdstAbsLo12, target: sym, size_log2: 3 }),
        });
    }
    let off = mem.offset.unwrap_or(0);
    if off >= 0 && off % 8 == 0 && off / 8 <= 4095 {
        let word = 0xf980_0000 | (((off / 8) as u32) << 10) | (rn << 5) | prfop;
        Ok(Encoded::plain(word))
    } else {
        Err(format!("prfm: offset {} out of range or unaligned", off))
    }
}

fn enc_misc_sys(m: &str, ops: &[String]) -> R<Encoded> {
    let plain = |w: u32| Ok(Encoded::plain(w));
    match m {
        "hint" => {
            let imm = if ops.is_empty() { 0 } else { parse_imm(&ops[0])? };
            if imm < 0 || imm > 127 {
                return Err(format!("hint: immediate {} out of range", imm));
            }
            plain(0xd503_201f | ((imm as u32) << 5))
        }
        "bti" => {
            let w = if ops.is_empty() {
                0xd503_241f
            } else {
                match ops[0].trim().to_ascii_lowercase().as_str() {
                    "c" => 0xd503_245f,
                    "j" => 0xd503_249f,
                    "jc" => 0xd503_24df,
                    other => return Err(format!("bti: bad option '{}'", other)),
                }
            };
            plain(w)
        }
        "sb" => plain(0xd503_30ff),
        "csdb" => plain(0xd503_229f),
        "esb" => plain(0xd503_221f),
        "paciasp" => plain(0xd503_233f),
        "autiasp" => plain(0xd503_23bf),
        "pacibsp" => plain(0xd503_237f),
        "autibsp" => plain(0xd503_23ff),
        "xpaclri" => plain(0xd503_20ff),
        "pacia1716" => plain(0xd503_211f),
        "autia1716" => plain(0xd503_219f),
        "pacib1716" => plain(0xd503_215f),
        "autib1716" => plain(0xd503_21df),
        "retaa" => plain(0xd65f_0bff),
        "retab" => plain(0xd65f_0fff),
        "eretaa" => plain(0xd69f_0bff),
        "eretab" => plain(0xd69f_0fff),
        "xpaci" => {
            if ops.len() != 1 {
                return Err("xpaci: expected 1 operand".to_string());
            }
            let rd = expect_reg(&ops[0])?;
            check_gp(rd, &ops[0])?;
            plain(0xdac1_43e0 | rd.num() as u32)
        }
        "pacia" | "autia" | "pacib" | "autib" => {
            if ops.len() != 2 {
                return Err(format!("{}: expected 2 operands", m));
            }
            let rd = expect_reg(&ops[0])?;
            let rn = expect_reg(&ops[1])?;
            check_gp(rd, &ops[0])?;
            check_gp(rn, &ops[1])?;
            let base = match m {
                "pacia" => 0xdac1_0000u32,
                "pacib" => 0xdac1_0400,
                "autia" => 0xdac1_1000,
                _ => 0xdac1_1400,
            };
            plain(base | ((rn.num() as u32) << 5) | rd.num() as u32)
        }
        "braa" | "brab" | "blraa" | "blrab" => {
            if ops.len() != 2 {
                return Err(format!("{}: expected 2 operands", m));
            }
            let rn = expect_reg(&ops[0])?;
            let rm = expect_reg(&ops[1])?;
            check_gp(rn, &ops[0])?;
            check_gp(rm, &ops[1])?;
            let base = match m {
                "braa" => 0xd71f_0800u32,
                "brab" => 0xd71f_0c00,
                "blraa" => 0xd73f_0800,
                _ => 0xd73f_0c00,
            };
            plain(base | ((rn.num() as u32) << 5) | rm.num() as u32)
        }
        "sys" => {
            if ops.len() < 4 || ops.len() > 5 {
                return Err("sys: expected 4 or 5 operands".to_string());
            }
            let op1 = parse_imm(&ops[0])?;
            let parse_cr = |s: &str| -> R<u32> {
                let t = s.trim().trim_start_matches('#').to_ascii_lowercase();
                let d = t.strip_prefix('c').ok_or_else(|| format!("sys: bad CR field '{}'", s))?;
                let v: i64 = d.parse().map_err(|_| format!("sys: bad CR field '{}'", s))?;
                if !(0..=15).contains(&v) {
                    return Err(format!("sys: CR field '{}' out of range", s));
                }
                Ok(v as u32)
            };
            let crn = parse_cr(&ops[1])?;
            let crm = parse_cr(&ops[2])?;
            let op2 = parse_imm(&ops[3])?;
            if !(0..=7).contains(&op1) || !(0..=7).contains(&op2) {
                return Err("sys: op1/op2 out of range".to_string());
            }
            let rt = if ops.len() == 5 {
                let r = expect_reg(&ops[4])?;
                check_gp(r, &ops[4])?;
                r.num() as u32
            } else {
                31
            };
            let word = 0xd508_0000
                | ((op1 as u32) << 16)
                | (crn << 12)
                | (crm << 8)
                | ((op2 as u32) << 5)
                | rt;
            plain(word)
        }
        "dc" | "ic" | "at" | "tlbi" => {
            if ops.is_empty() {
                return Err(format!("{}: missing operation operand", m));
            }
            let name = ops[0].trim().to_ascii_lowercase();
            let ent = crate::aarch64::sysregs::SYS_OPS
                .iter()
                .find(|(mn, op, _, _, _, _, _)| *mn == m && *op == name)
                .ok_or_else(|| format!("{}: unknown operand '{}'", m, ops[0]))?;
            let (needs_reg, o1, crn, crm, o2) = (ent.2, ent.3, ent.4, ent.5, ent.6);
            let rt = if ops.len() >= 2 {
                let r = expect_reg(&ops[1])?;
                check_gp(r, &ops[1])?;
                r.num() as u32
            } else if needs_reg {
                return Err(format!("{} {}: missing register operand", m, name));
            } else {
                31
            };
            if ops.len() > 2 {
                return Err(format!("{}: too many operands", m));
            }
            let word = 0xd508_0000
                | ((o1 as u32) << 16)
                | ((crn as u32) << 12)
                | ((crm as u32) << 8)
                | ((o2 as u32) << 5)
                | rt;
            plain(word)
        }
        _ => Err(format!("unknown system mnemonic '{}'", m)),
    }
}

// ---------------------------------------------------------------------------
// System registers (mrs/msr)
// ---------------------------------------------------------------------------

fn parse_sysreg(s: &str) -> R<(u8, u8, u8, u8, u8)> {
    let sl = s.trim().to_ascii_lowercase();
    if let Some(rest) = sl.strip_prefix('s') {
        // S<op0>_<op1>_C<CRn>_C<CRm>_<op2>
        let parts: Vec<&str> = rest.split('_').collect();
        if parts.len() == 5 {
            let p0 = parts[0].parse::<u8>();
            let p1 = parts[1].parse::<u8>();
            let crn = parts[2].strip_prefix('c').and_then(|x| x.parse::<u8>().ok());
            let crm = parts[3].strip_prefix('c').and_then(|x| x.parse::<u8>().ok());
            let p2 = parts[4].parse::<u8>();
            if let (Ok(o0), Ok(o1), Some(n), Some(m), Ok(o2)) = (p0, p1, crn, crm, p2) {
                if n < 16 && m < 16 && o1 < 8 && o2 < 8 && o0 <= 3 {
                    return Ok((o0, o1, n, m, o2));
                }
            }
        }
    }
    for (name, o0, o1, cn, cm, o2) in crate::aarch64::sysregs::SYSREGS {
        if *name == sl {
            return Ok((*o0, *o1, *cn, *cm, *o2));
        }
    }
    // Common aliases.
    match sl.as_str() {
        "daif" => Ok((3, 3, 4, 2, 1)),
        "nzcv" => Ok((3, 3, 4, 2, 0)),
        "currentel" => Ok((3, 0, 4, 2, 2)),
        "spsel" => Ok((3, 0, 4, 1, 0)),
        "fpsr" => Ok((3, 3, 4, 4, 0)),
        "fpcr" => Ok((3, 3, 4, 4, 1)),
        _ => Err(format!("unknown system register '{}'", s.trim())),
    }
}

fn pstate_field(name: &str) -> Option<(u8, u8)> {
    Some(match name.trim().to_ascii_lowercase().as_str() {
        "spsel" => (0, 5),
        "pan" => (0, 4),
        "uao" => (0, 3),
        "allint" => (1, 0),
        "pm" => (1, 1),
        "dit" => (3, 2),
        "tco" => (3, 4),
        "daifset" => (3, 6),
        "daifclr" => (3, 7),
        "ssbs" => (3, 1),
        _ => return None,
    })
}

fn enc_sysreg(m: &str, ops: &[String]) -> R<Encoded> {
    if m == "mrs" {
        if ops.len() != 2 {
            return Err("mrs: expected 2 operands".to_string());
        }
        let rt = expect_reg(&ops[0])?;
        match rt {
            Reg::X(_) => {}
            _ => return Err("mrs: destination must be an X register".to_string()),
        }
        let (o0, o1, cn, cm, o2) = parse_sysreg(&ops[1])?;
        let word = 0xd530_0000u32
            | (((o0 & 1) as u32) << 19)
            | ((o1 as u32) << 16)
            | ((cn as u32) << 12)
            | ((cm as u32) << 8)
            | ((o2 as u32) << 5)
            | rt.num() as u32;
        Ok(Encoded::plain(word))
    } else {
        if ops.len() != 2 {
            return Err("msr: expected 2 operands".to_string());
        }
        let name = ops[0].trim();
        if let Some((o1, o2)) = pstate_field(name) {
            let rhs = ops[1].trim();
            if !rhs.starts_with('#') && eval_const(rhs).is_none() {
                return Err(format!("msr {}: expected immediate", name));
            }
            let imm = parse_imm(rhs)?;
            if imm < 0 || imm > 15 {
                return Err(format!("msr {}: immediate out of range", name));
            }
            let word = 0xd500_401fu32
                | ((o1 as u32) << 16)
                | ((imm as u32) << 8)
                | ((o2 as u32) << 5);
            return Ok(Encoded::plain(word));
        }
        let (o0, o1, cn, cm, o2) = parse_sysreg(name)?;
        let rt = expect_reg(&ops[1])?;
        match rt {
            Reg::X(_) => {}
            _ => return Err("msr: source must be an X register".to_string()),
        }
        let word = 0xd510_0000u32
            | (((o0 & 1) as u32) << 19)
            | ((o1 as u32) << 16)
            | ((cn as u32) << 12)
            | ((cm as u32) << 8)
            | ((o2 as u32) << 5)
            | rt.num() as u32;
        Ok(Encoded::plain(word))
    }
}

// ---------------------------------------------------------------------------
// Top-level encoder
// ---------------------------------------------------------------------------

pub fn needs_literal_pool(m: &str, ops: &str) -> bool {
    if m != "ldr" && m != "ldrsw" {
        return false;
    }
    let parts = split_top(ops);
    parts.len() == 2 && parts[1].trim().starts_with('=')
}

pub fn encode(mnemonic: &str, operands: &str) -> R<Encoded> {
    let m = mnemonic.trim().to_ascii_lowercase();
    let ops = split_top(operands);

    // branches
    if m == "b" || m == "bl" || m.starts_with("b.") || (m.starts_with('b') && m.len() >= 3 && cond_of_branch_suffix(&m[1..]).is_some() && !matches!(m.as_str(), "bic" | "bics" | "bfm" | "bfi" | "bfxil" | "br" | "blr" | "brk" | "bic") && !m.starts_with("bic")) {
        // Careful: "br", "brk", "bic", "bfi", ... do not parse as condition suffixes.
        return enc_branch(&m, &ops);
    }
    if m == "cbz" || m == "cbnz" {
        return enc_cbz(&m, &ops);
    }
    if m == "tbz" || m == "tbnz" {
        return enc_tbz(&m, &ops);
    }
    if m == "br" || m == "blr" || m == "ret" {
        let rn = if ops.is_empty() {
            if m == "ret" {
                Reg::X(30)
            } else {
                return Err(format!("{}: missing register", m));
            }
        } else {
            let r = expect_reg(&ops[0])?;
            check_gp(r, &ops[0])?;
            r
        };
        let base = match m.as_str() {
            "br" => 0xd61f_0000u32,
            "blr" => 0xd63f_0000u32,
            _ => 0xd65f_0000u32,
        };
        return Ok(Encoded::plain(base | ((rn.num() as u32) << 5)));
    }
    if m == "adr" || m == "adrp" {
        return enc_adr(&m, &ops);
    }
    if m == "nop" || m == "yield" || m == "wfe" || m == "wfi" || m == "sev" || m == "sevl"
        || m == "eret" || m == "clrex" || m == "isb" || m == "dmb" || m == "dsb"
        || m == "svc" || m == "hvc" || m == "smc" || m == "brk" || m == "hlt"
    {
        return enc_system0(&m, &ops);
    }
    if m == "mrs" || m == "msr" {
        return enc_sysreg(&m, &ops);
    }
    if m == "prfm" {
        return enc_prfm(&ops);
    }
    if matches!(m.as_str(), "ldxp" | "ldaxp" | "stxp" | "stlxp") {
        return enc_ldxp(&m, &ops);
    }
    if matches!(m.as_str(), "ldapr" | "ldaprb" | "ldaprh") {
        return enc_ldapr(&m, &ops);
    }
    if matches!(
        m.as_str(),
        "stlur" | "stlurb" | "stlurh" | "ldapur" | "ldapurb" | "ldapurh"
    ) {
        return enc_ldapur_stlur(&m, &ops);
    }
    if lse_base(&m).is_some() {
        return enc_lse(&m, &ops);
    }
    if matches!(
        m.as_str(),
        "hint" | "bti" | "sb" | "csdb" | "esb" | "paciasp" | "autiasp" | "pacibsp"
            | "autibsp" | "xpaclri" | "pacia1716" | "autia1716" | "pacib1716" | "autib1716"
            | "retaa" | "retab" | "eretaa" | "eretab" | "xpaci" | "pacia" | "autia"
            | "pacib" | "autib" | "braa" | "brab" | "blraa" | "blrab" | "sys" | "dc" | "ic"
            | "at" | "tlbi"
    ) {
        return enc_misc_sys(&m, &ops);
    }
    if m == "mov" {
        return enc_mov(&m, &ops);
    }
    if m == "mvn" {
        return enc_mvn(&m, &ops);
    }
    if m == "neg" || m == "negs" {
        return enc_neg(&m, &ops);
    }
    if m == "movz" || m == "movn" || m == "movk" {
        return enc_movw(&m, &ops);
    }
    if m == "cmp" || m == "cmn" {
        return enc_cmp(&m, &ops);
    }
    if m == "tst" {
        return enc_tst(&ops);
    }
    if m == "add" || m == "adds" || m == "sub" || m == "subs" {
        if ops.len() >= 3 && ops.len() <= 4 {
            let rhs = ops[2].trim();
            let is_imm = rhs.starts_with('#') || rhs.starts_with(":lo12:") || (parse_reg(rhs).is_none() && eval_const(rhs).is_some());
            if is_imm {
                return enc_addsub_imm(&m, &ops);
            }
            return enc_addsub_reg(&m, &ops, true);
        }
        return enc_addsub_imm(&m, &ops);
    }
    if m == "and" || m == "orr" || m == "eor" || m == "ands" || m == "bic" || m == "orn"
        || m == "eon" || m == "bics"
    {
        return enc_logical(&m, &ops);
    }
    if m == "mul" || m == "mneg" || m == "madd" || m == "msub" || m == "smull" || m == "umull"
        || m == "smaddl" || m == "umaddl" || m == "smsubl" || m == "umsubl" || m == "smulh"
        || m == "umulh" || m == "sdiv" || m == "udiv" || m == "lslv" || m == "lsrv"
        || m == "asrv" || m == "rorv"
    {
        return enc_mul(&m, &ops);
    }
    if m == "lsl" || m == "lsr" || m == "asr" || m == "ror" {
        // register form has a register third operand
        if ops.len() == 3 {
            let third = ops[2].trim();
            if parse_reg(third).is_some() {
                let v = format!("{}v", m);
                return enc_mul(&v, &ops);
            }
        }
        return enc_bitfield(&m, &ops);
    }
    if m == "ubfm" || m == "sbfm" || m == "bfm" || m == "ubfx" || m == "sbfx" || m == "ubfiz"
        || m == "sbfiz" || m == "bfi" || m == "bfxil" || m == "extr"
    {
        return enc_bitfield(&m, &ops);
    }
    if m == "sxtb" || m == "sxth" || m == "sxtw" || m == "uxtb" || m == "uxth" || m == "uxtw" {
        return enc_shift_ext(&m, &ops);
    }
    if m == "rev" || m == "rev16" || m == "rev32" || m == "clz" || m == "cls" || m == "rbit" {
        return enc_rev(&m, &ops);
    }
    if m == "adc" || m == "adcs" || m == "sbc" || m == "sbcs" {
        return enc_adc(&m, &ops);
    }
    if m == "ngc" || m == "ngcs" {
        return enc_ngc(&m, &ops);
    }
    if m == "csel" || m == "csinc" || m == "csinv" || m == "csneg" || m == "cset" || m == "csetm"
        || m == "cinc" || m == "cinv" || m == "cneg"
    {
        return enc_csel(&m, &ops);
    }
    if m == "ccmp" || m == "ccmn" {
        return enc_ccmp(&m, &ops);
    }
    if matches!(
        m.as_str(),
        "fmov" | "fadd" | "fsub" | "fmul" | "fdiv" | "fsqrt" | "fneg" | "fabs" | "fmadd"
            | "fmsub" | "fnmadd" | "fnmsub" | "fcmp" | "fcmpe" | "fcsel" | "fcvt" | "scvtf"
            | "ucvtf" | "fcvtzs" | "fcvtzu" | "fcvtas" | "fcvtau" | "fcvtms" | "fcvtmu"
            | "fcvtns" | "fcvtnu" | "fcvtps" | "fcvtpu"
    ) {
        return enc_fp(&m, &ops);
    }
    if matches!(
        m.as_str(),
        "crc32b" | "crc32h" | "crc32w" | "crc32x" | "crc32cb" | "crc32ch" | "crc32cw"
            | "crc32cx"
    ) {
        return enc_crc32(&m, &ops);
    }
    if matches!(
        m.as_str(),
        "ldtr" | "ldtrb" | "ldtrh" | "ldtrsb" | "ldtrsh" | "ldtrsw" | "sttr" | "sttrb"
            | "sttrh"
    ) {
        return enc_ldtr_unpriv(&m, &ops);
    }
    if let Some((kind, unscaled)) = parse_ldst_mnemonic(&m) {
        match kind {
            LdstKind::Ldp | LdstKind::Stp | LdstKind::Ldnp | LdstKind::Stnp => {
                return enc_ldst_pair(&m, kind, &ops);
            }
            LdstKind::Ldxr | LdstKind::Ldaxr | LdstKind::Stxr | LdstKind::Stlxr | LdstKind::Ldar
            | LdstKind::Stlr => {
                return enc_ldst_exclusive(&m, kind, &ops);
            }
            _ => {
                if (m == "ldr" || m == "ldrsw") && ops.len() == 2 && !ops[1].trim().starts_with('[') {
                    return enc_ldr_literal(&m, &ops);
                }
                return enc_ldst_scalar(&m, kind, unscaled, &ops);
            }
        }
    }
    Err(format!("unknown instruction '{}'", m))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn e(line: &str) -> u32 {
        let mut it = line.trim().splitn(2, char::is_whitespace);
        let m = it.next().unwrap();
        let rest = it.next().unwrap_or("");
        let enc = encode(m, rest).unwrap_or_else(|err| panic!("{}: {}", line, err));
        let mut word = enc.word;
        if let Some(f) = enc.fixup {
            // Resolve `.+const` against an instruction at offset 0 so the
            // expected words match GNU as disassembly at any base.
            let is_dot = matches!(&f.target.sym, None) || f.target.sym.as_deref() == Some(".");
            if is_dot {
                let delta = f.target.add as i64;
                match f.kind {
                    FixKind::Jump26 | FixKind::Call26 => {
                        word |= ((delta >> 2) as u32) & 0x03ff_ffff;
                    }
                    FixKind::CondBr19 => {
                        word |= (((delta >> 2) as u32) & 0x7ffff) << 5;
                    }
                    FixKind::TestBr14 => {
                        word |= (((delta >> 2) as u32) & 0x3fff) << 5;
                    }
                    FixKind::AdrPrelLo21 => {
                        let d = delta as u32;
                        word |= ((d & 3) << 29) | (((d >> 2) & 0x7ffff) << 5);
                    }
                    _ => {}
                }
            }
        }
        word
    }

    fn chk(pairs: &[(&str, u32)]) {
        let mut bad = Vec::new();
        for (line, want) in pairs {
            match std::panic::catch_unwind(|| e(line)) {
                Ok(got) if got == *want => {}
                Ok(got) => bad.push(format!("{}: got {:08x} want {:08x}", line, got, want)),
                Err(_) => bad.push(format!("{}: encode error", line)),
            }
        }
        if !bad.is_empty() {
            panic!("encoding mismatches:\n{}", bad.join("\n"));
        }
    }

    #[test]
    fn data_processing_encodings_match_gnu_as() {
        chk(&[
            ("nop", 0xd503201f),
            ("ret", 0xd65f03c0),
            ("ret x19", 0xd65f0260),
            ("br x8", 0xd61f0100),
            ("blr x9", 0xd63f0120),
            ("svc #0", 0xd4000001),
            ("brk #0", 0xd4200000),
            ("movz x0, #0x1234", 0xd2824680),
            ("movz w1, #0xabcd", 0x529579a1),
            ("movz x2, #0x5678, lsl #16", 0xd2aacf02),
            ("movz x3, #0x9abc, lsl #48", 0xd2f35783),
            ("movk x4, #0x1111", 0xf2822224),
            ("movk x5, #0x2222, lsl #32", 0xf2c44445),
            ("movn x6, #0", 0x92800006),
            ("movn w7, #0xffff", 0x129fffe7),
            ("mov x0, x1", 0xaa0103e0),
            ("mov w2, w3", 0x2a0303e2),
            ("mov sp, x4", 0x9100009f),
            ("mov x5, sp", 0x910003e5),
            ("mov x0, #0", 0xd2800000),
            ("mov x1, #0x1234", 0xd2824681),
            ("mov x2, #0xffffffffffff0000", 0x929fffe2),
            ("mov x3, #0xff", 0xd2801fe3),
            ("mov x4, #0xffffffff", 0xb2407fe4),
            ("mov w1, #0xffffff00", 0x12801fe1),
            ("mvn x0, x1", 0xaa2103e0),
            ("mvn w2, w3, lsl #4", 0x2a2313e2),
            ("mov x0, x1, lsl #3", 0xaa010fe0),
            ("mov x0, x1, lsr #3", 0xaa410fe0),
            ("mov x0, x1, asr #3", 0xaa810fe0),
            ("mov x0, x1, ror #3", 0xaac10fe0),
            ("add x0, x1, #1", 0x91000420),
            ("add x0, x1, #0xfff", 0x913ffc20),
            ("add x0, x1, #1, lsl #12", 0x91400420),
            ("adds w2, w3, #5", 0x31001462),
            ("sub x4, x5, #16", 0xd10040a4),
            ("subs x6, x7, #16", 0xf10040e6),
            ("cmp x0, #10", 0xf100281f),
            ("cmp w1, #10", 0x7100283f),
            ("cmn x2, #1", 0xb100045f),
            ("add sp, sp, #16", 0x910043ff),
            ("sub sp, sp, #32", 0xd10083ff),
            ("add x0, sp, #8", 0x910023e0),
            ("sub x0, x29, #16", 0xd10043a0),
            ("add x0, x1, x2", 0x8b020020),
            ("add w0, w1, w2", 0x0b020020),
            ("sub x0, x1, x2", 0xcb020020),
            ("subs x0, x1, x2", 0xeb020020),
            ("adds w0, w1, w2", 0x2b020020),
            ("add x0, x1, x2, lsl #3", 0x8b020c20),
            ("add x0, x1, x2, lsr #4", 0x8b421020),
            ("sub x0, x1, x2, asr #5", 0xcb821420),
            ("add x0, x1, w2, sxtw", 0x8b22c020),
            ("add x0, x1, w2, sxtw #2", 0x8b22c820),
            ("add x0, x1, w2, uxtw #1", 0x8b224420),
            ("add x0, x1, x2, uxtx #3", 0x8b226c20),
            ("sub x0, sp, x2, uxtx #0", 0xcb2263e0),
            ("add sp, sp, x0", 0x8b2063ff),
            ("cmp x0, x1", 0xeb01001f),
            ("cmp w0, w1", 0x6b01001f),
            ("cmp x0, x1, lsl #2", 0xeb01081f),
            ("cmn x0, x1", 0xab01001f),
            ("neg x0, x1", 0xcb0103e0),
            ("negs w0, w1", 0x6b0103e0),
            ("neg x0, x1, lsl #3", 0xcb010fe0),
            ("and x0, x1, #0xff", 0x92401c20),
            ("and x0, x1, #0xfffffffffffffff0", 0x927cec20),
            ("orr x0, x1, #0x100", 0xb2780020),
            ("eor w0, w1, #0x0f0f0f0f", 0x5200cc20),
            ("ands w0, w1, #0xff", 0x72001c20),
            ("and w0, w1, #0xff", 0x12001c20),
            ("tst x0, #0x80000000", 0xf261001f),
            ("and x0, x1, x2", 0x8a020020),
            ("orr x0, x1, x2", 0xaa020020),
            ("eor x0, x1, x2", 0xca020020),
            ("ands x0, x1, x2", 0xea020020),
            ("bic x0, x1, x2", 0x8a220020),
            ("orn x0, x1, x2", 0xaa220020),
            ("eon x0, x1, x2", 0xca220020),
            ("bics w0, w1, w2", 0x6a220020),
            ("and x0, x1, x2, lsl #4", 0x8a021020),
            ("orr x0, x1, x2, lsr #2", 0xaa420820),
            ("eor x0, x1, x2, asr #2", 0xca820820),
            ("ands x0, x1, x2, ror #3", 0xeac20c20),
            ("tst x0, x1", 0xea01001f),
            ("mul x0, x1, x2", 0x9b027c20),
            ("mul w0, w1, w2", 0x1b027c20),
            ("madd x0, x1, x2, x3", 0x9b020c20),
            ("msub x0, x1, x2, x3", 0x9b028c20),
            ("mneg x0, x1, x2", 0x9b02fc20),
            ("smull x0, w1, w2", 0x9b227c20),
            ("umull x0, w1, w2", 0x9ba27c20),
            ("smaddl x0, w1, w2, x3", 0x9b220c20),
            ("umaddl x0, w1, w2, x3", 0x9ba20c20),
            ("smsubl x0, w1, w2, x3", 0x9b228c20),
            ("umsubl x0, w1, w2, x3", 0x9ba28c20),
            ("smulh x0, x1, x2", 0x9b427c20),
            ("umulh x0, x1, x2", 0x9bc27c20),
            ("sdiv x0, x1, x2", 0x9ac20c20),
            ("udiv x0, x1, x2", 0x9ac20820),
            ("sdiv w0, w1, w2", 0x1ac20c20),
            ("udiv w0, w1, w2", 0x1ac20820),
            ("lslv x0, x1, x2", 0x9ac22020),
            ("lsrv x0, x1, x2", 0x9ac22420),
            ("asrv x0, x1, x2", 0x9ac22820),
            ("rorv x0, x1, x2", 0x9ac22c20),
            ("lsl x0, x1, x2", 0x9ac22020),
            ("asr w0, w1, w2", 0x1ac22820),
            ("lsl x0, x1, #3", 0xd37df020),
            ("lsr x0, x1, #3", 0xd343fc20),
            ("asr x0, x1, #3", 0x9343fc20),
            ("ror x0, x1, #3", 0x93c10c20),
            ("lsl w0, w1, #3", 0x531d7020),
            ("lsr w0, w1, #3", 0x53037c20),
            ("asr w0, w1, #3", 0x13037c20),
            ("ror w0, w1, #3", 0x13810c20),
            ("ubfx x0, x1, #4, #8", 0xd3442c20),
            ("sbfx x0, x1, #4, #8", 0x93442c20),
            ("ubfx w0, w1, #4, #8", 0x53042c20),
            ("sbfx w0, w1, #4, #8", 0x13042c20),
            ("ubfiz x0, x1, #4, #8", 0xd37c1c20),
            ("sbfiz x0, x1, #4, #8", 0x937c1c20),
            ("bfi x0, x1, #4, #8", 0xb37c1c20),
            ("bfxil x0, x1, #4, #8", 0xb3442c20),
            ("ubfm x0, x1, #3, #10", 0xd3432820),
            ("sbfm x0, x1, #3, #10", 0x93432820),
            ("bfm x0, x1, #3, #10", 0xb3432820),
            ("extr x0, x1, x2, #7", 0x93c21c20),
            ("sxtb w0, w1", 0x13001c20),
            ("sxtb x0, w1", 0x93401c20),
            ("sxth w0, w1", 0x13003c20),
            ("sxth x0, w1", 0x93403c20),
            ("sxtw x0, w1", 0x93407c20),
            ("uxtb w0, w1", 0x53001c20),
            ("uxth w0, w1", 0x53003c20),
            ("rev x0, x1", 0xdac00c20),
            ("rev w0, w1", 0x5ac00820),
            ("rev16 x0, x1", 0xdac00420),
            ("rev16 w0, w1", 0x5ac00420),
            ("rev32 x0, x1", 0xdac00820),
            ("clz x0, x1", 0xdac01020),
            ("clz w0, w1", 0x5ac01020),
            ("cls x0, x1", 0xdac01420),
            ("rbit x0, x1", 0xdac00020),
            ("adc x0, x1, x2", 0x9a020020),
            ("adcs x0, x1, x2", 0xba020020),
            ("sbc x0, x1, x2", 0xda020020),
            ("sbcs x0, x1, x2", 0xfa020020),
            ("ngc x0, x1", 0xda0103e0),
            ("ngcs x0, x1", 0xfa0103e0),
            ("csel x0, x1, x2, eq", 0x9a820020),
            ("csel w0, w1, w2, ne", 0x1a821020),
            ("csinc x0, x1, x2, lt", 0x9a82b420),
            ("csinv x0, x1, x2, gt", 0xda82c020),
            ("csneg x0, x1, x2, le", 0xda82d420),
            ("cset x0, eq", 0x9a9f17e0),
            ("cset w0, ne", 0x1a9f07e0),
            ("csetm x0, lt", 0xda9fa3e0),
            ("cinc x0, x1, ge", 0x9a81b420),
            ("cinv x0, x1, hi", 0xda819020),
            ("cneg x0, x1, ls", 0xda818420),
            ("ccmp x0, x1, #4, eq", 0xfa410004),
            ("ccmp w0, w1, #0, ne", 0x7a411000),
            ("ccmp x0, #3, #4, eq", 0xfa430804),
            ("ccmn x0, x1, #4, eq", 0xba410004),
            ("ccmn x0, #3, #4, eq", 0xba430804),
        ]);
    }

    #[test]
    fn fp_encodings_match_gnu_as() {
        chk(&[
            ("fmov s0, s1", 0x1e204020),
            ("fmov d0, d1", 0x1e604020),
            ("fmov s0, w1", 0x1e270020),
            ("fmov w0, s1", 0x1e260020),
            ("fmov d0, x1", 0x9e670020),
            ("fmov x0, d1", 0x9e660020),
            ("fadd s0, s1, s2", 0x1e222820),
            ("fadd d0, d1, d2", 0x1e622820),
            ("fsub s0, s1, s2", 0x1e223820),
            ("fsub d0, d1, d2", 0x1e623820),
            ("fmul s0, s1, s2", 0x1e220820),
            ("fmul d0, d1, d2", 0x1e620820),
            ("fdiv s0, s1, s2", 0x1e221820),
            ("fdiv d0, d1, d2", 0x1e621820),
            ("fsqrt s0, s1", 0x1e21c020),
            ("fsqrt d0, d1", 0x1e61c020),
            ("fneg s0, s1", 0x1e214020),
            ("fneg d0, d1", 0x1e614020),
            ("fabs s0, s1", 0x1e20c020),
            ("fabs d0, d1", 0x1e60c020),
            ("fcmp s0, s1", 0x1e212000),
            ("fcmp d0, d1", 0x1e612000),
            ("fcmpe s0, s1", 0x1e212010),
            ("fcmpe d0, d1", 0x1e612010),
            ("fcmp s0, #0.0", 0x1e202008),
            ("fcmp d0, #0.0", 0x1e602008),
            ("fcvt d0, s1", 0x1e22c020),
            ("fcvt s0, d1", 0x1e624020),
            ("fcvtzs w0, s1", 0x1e380020),
            ("fcvtzs w0, d1", 0x1e780020),
            ("fcvtzs x0, s1", 0x9e380020),
            ("fcvtzs x0, d1", 0x9e780020),
            ("fcvtzu x0, d1", 0x9e790020),
            ("scvtf s0, w1", 0x1e220020),
            ("scvtf s0, x1", 0x9e220020),
            ("scvtf d0, w1", 0x1e620020),
            ("scvtf d0, x1", 0x9e620020),
            ("ucvtf d0, x1", 0x9e630020),
            ("fcsel s0, s1, s2, eq", 0x1e220c20),
            ("fcsel d0, d1, d2, ne", 0x1e621c20),
            ("ldr s0, [x1]", 0xbd400020),
            ("ldr s0, [x1, #4]", 0xbd400420),
            ("ldr s0, [x1, #-4]", 0xbc5fc020),
            ("str s0, [x1]", 0xbd000020),
            ("str d0, [x1]", 0xfd000020),
            ("str d0, [x1, #-8]", 0xfc1f8020),
            ("ldur d0, [x1, #-8]", 0xfc5f8020),
            ("ldr d0, [x1, #8]", 0xfd400420),
            ("ldr s0, [x1, x2, lsl #2]", 0xbc627820),
            ("ldr d0, [x1, x2, lsl #3]", 0xfc627820),
            ("ldr q0, [x1]", 0x3dc00020),
            ("str q0, [x1]", 0x3d800020),
            ("ldr q0, [x1, #16]", 0x3dc00420),
            ("stur q0, [x1, #-16]", 0x3c9f0020),
            ("stp q0, q1, [x1, #32]", 0xad010420),
            ("ldp q0, q1, [x1, #32]", 0xad410420),
            ("stp q0, q1, [sp, #-32]!", 0xadbf07e0),
            ("ldp q0, q1, [sp], #32", 0xacc107e0),
            ("stp d0, d1, [x1, #16]", 0x6d010420),
            ("ldp d0, d1, [x1, #16]", 0x6d410420),
            ("stp s0, s1, [x1, #8]", 0x2d010420),
            ("ldp s0, s1, [x1, #8]", 0x2d410420),
            ("ldr s0, [x1], #4", 0xbc404420),
            ("str d0, [x1], #-8", 0xfc1f8420),
        ]);
    }

    #[test]
    fn memory_and_branch_encodings_match_gnu_as() {
        chk(&[
            ("ldr x0, [x1]", 0xf9400020),
            ("ldr w0, [x1]", 0xb9400020),
            ("ldrb w0, [x1]", 0x39400020),
            ("ldrsb w0, [x1]", 0x39c00020),
            ("ldrsb x0, [x1]", 0x39800020),
            ("ldrh w0, [x1]", 0x79400020),
            ("ldrsh w0, [x1]", 0x79c00020),
            ("ldrsh x0, [x1]", 0x79800020),
            ("ldrsw x0, [x1]", 0xb9800020),
            ("str x0, [x1]", 0xf9000020),
            ("str w0, [x1]", 0xb9000020),
            ("strb w0, [x1]", 0x39000020),
            ("strh w0, [x1]", 0x79000020),
            ("ldr x0, [x1, #16]", 0xf9400820),
            ("ldr x0, [x1, #-16]", 0xf85f0020),
            ("str w0, [x1, #-4]", 0xb81fc020),
            ("ldrb w0, [x1, #-200]", 0x38538020),
            ("ldr x0, [x1, #32760]", 0xf97ffc20),
            ("ldur x0, [x1, #-200]", 0xf8538020),
            ("stur w0, [x1, #-200]", 0xb8138020),
            ("ldr x0, [x1, x2]", 0xf8626820),
            ("ldr x0, [x1, x2, lsl #3]", 0xf8627820),
            ("str x0, [x1, x2, lsl #3]", 0xf8227820),
            ("ldr w0, [x1, w2, uxtw #2]", 0xb8625820),
            ("ldr x0, [x1, w2, sxtw #3]", 0xf862d820),
            ("ldr x0, [x1, x2, sxtx #3]", 0xf862f820),
            ("ldr x0, [x1, #16]!", 0xf8410c20),
            ("ldr x0, [x1], #16", 0xf8410420),
            ("str x0, [x1, #-16]!", 0xf81f0c20),
            ("str x0, [x1], #-16", 0xf81f0420),
            ("ldrb w0, [x1, #1]!", 0x38401c20),
            ("ldp x29, x30, [sp, #-16]!", 0xa9ff7bfd),
            ("ldp x29, x30, [sp], #16", 0xa8c17bfd),
            ("stp x29, x30, [sp, #-16]!", 0xa9bf7bfd),
            ("stp x0, x1, [sp, #16]", 0xa90107e0),
            ("stp w0, w1, [x2, #8]", 0x29010440),
            ("ldp w0, w1, [x2], #8", 0x28c10440),
            ("stp x0, x1, [sp]", 0xa90007e0),
            ("ldnp x0, x1, [x2, #16]", 0xa8410440),
            ("stnp x0, x1, [x2, #-16]", 0xa83f0440),
            ("ldxr x0, [x1]", 0xc85f7c20),
            ("ldxr w0, [x1]", 0x885f7c20),
            ("ldxrb w0, [x1]", 0x085f7c20),
            ("ldxrh w0, [x1]", 0x485f7c20),
            ("ldaxr x0, [x1]", 0xc85ffc20),
            ("ldaxr w0, [x1]", 0x885ffc20),
            ("stxr w2, x0, [x1]", 0xc8027c20),
            ("stxr w2, w0, [x1]", 0x88027c20),
            ("stxrb w2, w0, [x1]", 0x08027c20),
            ("stxrh w2, w0, [x1]", 0x48027c20),
            ("stlxr w2, x0, [x1]", 0xc802fc20),
            ("ldar x0, [x1]", 0xc8dffc20),
            ("ldar w0, [x1]", 0x88dffc20),
            ("ldarb w0, [x1]", 0x08dffc20),
            ("ldarh w0, [x1]", 0x48dffc20),
            ("stlr x0, [x1]", 0xc89ffc20),
            ("stlr w0, [x1]", 0x889ffc20),
            ("stlrb w0, [x1]", 0x089ffc20),
            ("stlrh w0, [x1]", 0x489ffc20),
            ("cbz x0, .+8", 0xb4000040),
            ("cbz w1, .+8", 0x34000041),
            ("cbnz x2, .+8", 0xb5000042),
            ("cbnz w3, .+8", 0x35000043),
            ("tbz x0, #40, .+8", 0xb6400040),
            ("tbz w0, #5, .+8", 0x36280040),
            ("tbnz x0, #63, .+8", 0xb7f80040),
            ("tbnz w0, #0, .+8", 0x37000040),
            ("b .+8", 0x14000002),
            ("bl .+8", 0x94000002),
            ("b.eq .+8", 0x54000040),
            ("b.ne .+8", 0x54000041),
            ("b.hs .+8", 0x54000042),
            ("b.lo .+8", 0x54000043),
            ("b.mi .+8", 0x54000044),
            ("b.pl .+8", 0x54000045),
            ("b.vs .+8", 0x54000046),
            ("b.vc .+8", 0x54000047),
            ("b.hi .+8", 0x54000048),
            ("b.ls .+8", 0x54000049),
            ("b.ge .+8", 0x5400004a),
            ("b.lt .+8", 0x5400004b),
            ("b.gt .+8", 0x5400004c),
            ("b.le .+8", 0x5400004d),
            ("b.al .+8", 0x5400004e),
        ]);
    }
}

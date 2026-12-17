use super::*;
use super::assemble::SYMDIFF_SEP;

// ============================ text: expressions ============================



impl Lin {
    pub(super) fn konst(v: i64) -> Self { Lin { k: v, terms: Vec::new() } }
    pub(super) fn term(name: &str, c: i64) -> Self { Lin { k: 0, terms: vec![(name.to_string(), c)] } }
    pub(super) fn is_const(&self) -> bool { self.terms.is_empty() }
    pub(super) fn add_term(&mut self, name: &str, c: i64) {
        if c == 0 { return; }
        for t in self.terms.iter_mut() {
            if t.0 == name { t.1 += c; if t.1 == 0 { /* removed below */ } return; }
        }
        self.terms.push((name.to_string(), c));
    }
    pub(super) fn add(&self, o: &Lin) -> Lin {
        let mut r = Lin { k: self.k + o.k, terms: self.terms.clone() };
        r.terms.retain(|t| t.1 != 0);
        for (n, c) in &o.terms { r.add_term(n, *c); }
        r.terms.retain(|t| t.1 != 0);
        r
    }
    pub(super) fn neg(&self) -> Lin { Lin { k: -self.k, terms: self.terms.iter().map(|(n, c)| (n.clone(), -c)).collect() } }
    pub(super) fn sub(&self, o: &Lin) -> Lin { self.add(&o.neg()) }
    pub(super) fn scale(&self, m: i64) -> Lin {
        if m == 0 { return Lin::konst(0); }
        Lin { k: self.k * m, terms: self.terms.iter().map(|(n, c)| (n.clone(), c * m)).filter(|t| t.1 != 0).collect() }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) enum Tok { Num(i64), Ident(String), Dot, Op(String) }

pub(super) fn escape_value(chars: &[char], i: &mut usize) -> Result<u32, String> {
    // *i points just after backslash
    if *i >= chars.len() { return Err("bad escape at end of string".to_string()); }
    let c = chars[*i]; *i += 1;
    Ok(match c {
        'n' => 10, 't' => 9, 'r' => 13, '0'..='7' => {
            let mut v = c as u32 - '0' as u32;
            for _ in 0..2 {
                if *i < chars.len() && ('0'..='7').contains(&chars[*i]) { v = v * 8 + (chars[*i] as u32 - '0' as u32); *i += 1; } else { break; }
            }
            v
        }
        'x' => {
            let mut v: u32 = 0; let mut any = false;
            while *i < chars.len() && chars[*i].is_ascii_hexdigit() {
                v = v * 16 + chars[*i].to_digit(16).unwrap(); *i += 1; any = true;
            }
            if !any { return Err("bad \\x escape".to_string()); }
            v
        }
        'a' => 7, 'b' => 8, 'f' => 12, 'v' => 11, '\\' => 92, '"' => 34, '\'' => 39,
        other => other as u32,
    })
}

pub(super) fn tokenize_expr(s: &str) -> Result<(Vec<Tok>, RelocHint), String> {
    let chars: Vec<char> = s.chars().collect();
    let mut toks: Vec<Tok> = Vec::new();
    let mut hint = RelocHint::None;
    let mut i = 0usize;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() { i += 1; continue; }
        if c == '\'' {
            i += 1;
            let mut v: i64 = 0; let mut any = false;
            loop {
                if i >= chars.len() { return Err(format!("unterminated character constant in '{}'", s)); }
                if chars[i] == '\'' { i += 1; break; }
                let cv: u32 = if chars[i] == '\\' { i += 1; escape_value(&chars, &mut i)? } else { let x = chars[i] as u32; i += 1; x };
                v = (v << 8) | cv as i64; any = true;
            }
            if !any { return Err(format!("empty character constant in '{}'", s)); }
            toks.push(Tok::Num(v));
            continue;
        }
        if c.is_ascii_digit() {
            let start = i;
            let mut v: i64 = 0;
            let mut is_hex = false;
            if c == '0' && i + 1 < chars.len() && (chars[i + 1] == 'x' || chars[i + 1] == 'X') {
                is_hex = true;
                i += 2;
                let hstart = i;
                while i < chars.len() && chars[i].is_ascii_hexdigit() { v = (v << 4) | chars[i].to_digit(16).unwrap() as i64; i += 1; }
                if i == hstart { return Err(format!("bad hex constant in '{}'", s)); }
            } else if c == '0' && i + 1 < chars.len() && (chars[i + 1] == 'b' || chars[i + 1] == 'B') {
                i += 2;
                let bstart = i;
                while i < chars.len() && (chars[i] == '0' || chars[i] == '1') { v = (v << 1) | (chars[i] as i64 - '0' as i64); i += 1; }
                if i == bstart { return Err(format!("bad binary constant in '{}'", s)); }
            } else {
                let dstart = i;
                while i < chars.len() && chars[i].is_ascii_digit() { i += 1; }
                let digs: String = chars[dstart..i].iter().collect();
                if digs.len() > 1 && digs.starts_with('0') && digs.chars().all(|d| ('0'..='7').contains(&d)) {
                    v = i64::from_str_radix(&digs, 8).map_err(|_| format!("bad constant in '{}'", s))?;
                } else {
                    v = digs.parse::<i64>().map_err(|_| format!("bad constant '{}' in '{}'", digs, s))?;
                }
            }
            let _ = start;
            if !is_hex && i < chars.len() && (chars[i] == 'b' || chars[i] == 'f') {
                let nxt = chars.get(i + 1);
                let boundary = match nxt { None => true, Some(n) => !(n.is_alphanumeric() || *n == '_' || *n == '.' || *n == '$') };
                if boundary {
                    return Err(format!("undefined numeric label near '{}'", s));
                }
            }
            toks.push(Tok::Num(v));
            continue;
        }
        if c == '.' && !(i + 1 < chars.len() && (chars[i + 1].is_alphabetic() || chars[i + 1] == '_' || chars[i + 1] == '$')) {
            toks.push(Tok::Dot);
            i += 1;
            continue;
        }
        if c.is_alphabetic() || c == '_' || c == '.' || c == '$' {
            let start = i;
            while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_' || chars[i] == '.' || chars[i] == '$') { i += 1; }
            let ident: String = chars[start..i].iter().collect();
            if ident == "." { toks.push(Tok::Dot); continue; }
            if i < chars.len() && chars[i] == '@' {
                // relocation modifier attached to identifier
                let mut j = i + 1;
                while j < chars.len() && (chars[j].is_alphanumeric() || chars[j] == '_') { j += 1; }
                if j > i + 1 {
                    let word: String = chars[i + 1..j].iter().collect::<String>().to_uppercase();
                    let h = match word.as_str() {
                        "GOTPCREL" | "GOTPCRELX" | "GOT" | "TLSDESC" => RelocHint::GotPcRel,
                        "GOTTPOFF" => RelocHint::GotTpOff,
                        "TLSGD" => RelocHint::TlsGd,
                        "TLSLD" => RelocHint::TlsLd,
                        "TPOFF" => RelocHint::Tpoff,
                        "DTPOFF" => RelocHint::Dtpoff,
                        "PLT" => RelocHint::Plt,
                        "GOTOFF" => RelocHint::Gotoff,
                        _ => RelocHint::None,
                    };
                    if h != RelocHint::None { hint = h; }
                    i = j;
                }
            }
            toks.push(Tok::Ident(ident));
            continue;
        }
        // operators
        let two: String = chars[i..].iter().take(2).collect();
        if ["<<", ">>", "<=", ">=", "==", "!=", "&&", "||"].contains(&two.as_str()) { toks.push(Tok::Op(two)); i += 2; continue; }
        if "+-*/%|&^~!()<>?:".contains(c) { toks.push(Tok::Op(c.to_string())); i += 1; continue; }
        return Err(format!("bad character '{}' in expression '{}'", c, s));
    }
    Ok((toks, hint))
}

pub(super) struct ExprParser<'a> {
    toks: Vec<Tok>,
    pos: usize,
    consts: &'a HashMap<String, i64>,
    set_syms: &'a HashMap<String, (String, i64)>,
    dot_val: Option<i64>,
    src: String,
}

impl<'a> ExprParser<'a> {
    pub(super) fn peek(&self) -> Option<&Tok> { self.toks.get(self.pos) }
    pub(super) fn next(&mut self) -> Option<Tok> { let t = self.toks.get(self.pos).cloned(); if t.is_some() { self.pos += 1; } t }
    pub(super) fn eat_op(&mut self, op: &str) -> bool {
        if let Some(Tok::Op(o)) = self.peek() { if o == op { self.pos += 1; return true; } }
        false
    }
    pub(super) fn parse(&mut self) -> Result<Lin, String> {
        let v = self.parse_ternary()?;
        if self.pos != self.toks.len() { return Err(format!("trailing tokens in expression '{}'", self.src)); }
        Ok(v)
    }
    pub(super) fn parse_ternary(&mut self) -> Result<Lin, String> {
        let c = self.parse_logor()?;
        if self.eat_op("?") {
            let a = self.parse_ternary()?;
            if !self.eat_op(":") { return Err(format!("expected ':' in expression '{}'", self.src)); }
            let b = self.parse_ternary()?;
            if !c.is_const() || !a.is_const() || !b.is_const() {
                return Err(format!("unsupported symbol expression '{}'", self.src));
            }
            return Ok(if c.k != 0 { a } else { b });
        }
        Ok(c)
    }
    pub(super) fn parse_logor(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_logand()?;
        while self.eat_op("||") { let r = self.parse_logand()?; v = self.const_bin(v, r, "||")?; }
        Ok(v)
    }
    pub(super) fn parse_logand(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_or()?;
        while self.eat_op("&&") { let r = self.parse_or()?; v = self.const_bin(v, r, "&&")?; }
        Ok(v)
    }
    pub(super) fn parse_or(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_xor()?;
        while self.eat_op("|") { let r = self.parse_xor()?; v = self.const_bin(v, r, "|")?; }
        Ok(v)
    }
    pub(super) fn parse_xor(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_and()?;
        while self.eat_op("^") { let r = self.parse_and()?; v = self.const_bin(v, r, "^")?; }
        Ok(v)
    }
    pub(super) fn parse_and(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_eq()?;
        while self.eat_op("&") { let r = self.parse_eq()?; v = self.const_bin(v, r, "&")?; }
        Ok(v)
    }
    pub(super) fn parse_eq(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_rel()?;
        loop {
            if self.eat_op("==") { let r = self.parse_rel()?; v = self.const_bin(v, r, "==")?; }
            else if self.eat_op("!=") { let r = self.parse_rel()?; v = self.const_bin(v, r, "!=")?; }
            else { break; }
        }
        Ok(v)
    }
    pub(super) fn parse_rel(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_shift()?;
        loop {
            if self.eat_op("<=") { let r = self.parse_shift()?; v = self.const_bin(v, r, "<=")?; }
            else if self.eat_op(">=") { let r = self.parse_shift()?; v = self.const_bin(v, r, ">=")?; }
            else if self.eat_op("<") { let r = self.parse_shift()?; v = self.const_bin(v, r, "<")?; }
            else if self.eat_op(">") { let r = self.parse_shift()?; v = self.const_bin(v, r, ">")?; }
            else { break; }
        }
        Ok(v)
    }
    pub(super) fn parse_shift(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_add()?;
        loop {
            if self.eat_op("<<") { let r = self.parse_add()?; v = self.const_bin(v, r, "<<")?; }
            else if self.eat_op(">>") { let r = self.parse_add()?; v = self.const_bin(v, r, ">>")?; }
            else { break; }
        }
        Ok(v)
    }
    pub(super) fn parse_add(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_mul()?;
        loop {
            if self.eat_op("+") { let r = self.parse_mul()?; v = v.add(&r); }
            else if self.eat_op("-") { let r = self.parse_mul()?; v = v.sub(&r); }
            else { break; }
        }
        Ok(v)
    }
    pub(super) fn parse_mul(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_unary()?;
        loop {
            if self.eat_op("*") {
                let r = self.parse_unary()?;
                v = if v.is_const() { r.scale(v.k) } else if r.is_const() { v.scale(r.k) }
                    else { return Err(format!("nonlinear expression '{}'", self.src)); };
            } else if self.eat_op("/") {
                let r = self.parse_unary()?;
                v = self.const_bin(v, r, "/")?;
            } else if self.eat_op("%") {
                let r = self.parse_unary()?;
                v = self.const_bin(v, r, "%")?;
            } else { break; }
        }
        Ok(v)
    }
    pub(super) fn const_bin(&self, a: Lin, b: Lin, op: &str) -> Result<Lin, String> {
        if !a.is_const() || !b.is_const() { return Err(format!("unsupported symbol expression '{}'", self.src)); }
        let (x, y) = (a.k, b.k);
        Ok(Lin::konst(match op {
            "|" => x | y, "^" => x ^ y, "&" => x & y,
            "&&" => (x != 0 && y != 0) as i64, "||" => (x != 0 || y != 0) as i64,
            // GAS comparison operators yield -1 for true, 0 for false (kernel
            // alt_max_short / OLDINSTR .skip padding rely on this).
            "==" => if x == y { -1 } else { 0 }, "!=" => if x != y { -1 } else { 0 },
            "<" => if x < y { -1 } else { 0 }, "<=" => if x <= y { -1 } else { 0 },
            ">" => if x > y { -1 } else { 0 }, ">=" => if x >= y { -1 } else { 0 },
            "<<" => { if !(0..64).contains(&y) { return Err(format!("bad shift in '{}'", self.src)); } x.wrapping_shl(y as u32) }
            ">>" => { if !(0..64).contains(&y) { return Err(format!("bad shift in '{}'", self.src)); } x.wrapping_shr(y as u32) }
            "/" => { if y == 0 { return Err("division by zero in expression".to_string()); } x / y }
            "%" => { if y == 0 { return Err("division by zero in expression".to_string()); } x % y }
            _ => unreachable!(),
        }))
    }
    pub(super) fn parse_unary(&mut self) -> Result<Lin, String> {
        if self.eat_op("-") { return Ok(self.parse_unary()?.neg()); }
        if self.eat_op("+") { return self.parse_unary(); }
        if self.eat_op("~") {
            let v = self.parse_unary()?;
            if !v.is_const() { return Err(format!("unsupported '~' on symbol expression '{}'", self.src)); }
            return Ok(Lin::konst(!v.k));
        }
        if self.eat_op("!") {
            let v = self.parse_unary()?;
            if !v.is_const() { return Err(format!("unsupported '!' on symbol expression '{}'", self.src)); }
            return Ok(Lin::konst(if v.k == 0 { 1 } else { 0 }));
        }
        // Register name in expression position (`.if \base == %rsp`): GAS
        // compares register tokens by identity. Map each register to a
        // distinct magic constant so ==/!= evaluate correctly.
        if matches!(self.peek(), Some(Tok::Op(o)) if o == "%") {
            if let Some(Tok::Ident(nm)) = self.toks.get(self.pos + 1).cloned() {
                let cand = format!("%{}", nm);
                if Reg::from_name(&cand).is_some() {
                    self.pos += 2;
                    let mut h: i64 = 0x5eed;
                    for b in nm.bytes() { h = h.wrapping_mul(33).wrapping_add(b as i64); }
                    return Ok(Lin::konst(h));
                }
            }
        }
        self.parse_primary()
    }
    pub(super) fn parse_primary(&mut self) -> Result<Lin, String> {
        match self.next() {
            Some(Tok::Num(v)) => Ok(Lin::konst(v)),
            Some(Tok::Dot) => Ok(match self.dot_val { Some(v) => Lin::konst(v), None => Lin::term(".", 1) }),
            Some(Tok::Ident(name)) => {
                if let Some(v) = self.consts.get(&name) { return Ok(Lin::konst(*v)); }
                if let Some((target, add)) = self.set_syms.get(&name) {
                    let mut l = Lin::term(target, 1); l.k = *add; return Ok(l);
                }
                Ok(Lin::term(&name, 1))
            }
            Some(Tok::Op(o)) if o == "(" => {
                let v = self.parse_ternary()?;
                if !self.eat_op(")") { return Err(format!("missing ')' in expression '{}'", self.src)); }
                Ok(v)
            }
            other => Err(format!("bad expression '{}' near {:?}", self.src, other)),
        }
    }
}

pub(super) fn eval_expr(s: &str, consts: &HashMap<String, i64>, set_syms: &HashMap<String, (String, i64)>,
             dot_val: Option<i64>) -> Result<(Lin, RelocHint), String> {
    let t = s.trim();
    if t.is_empty() { return Err("empty expression".to_string()); }
    let (toks, hint) = tokenize_expr(t)?;
    let mut p = ExprParser { toks, pos: 0, consts, set_syms, dot_val, src: t.to_string() };
    Ok((p.parse()?, hint))
}

pub(super) fn lin_to_imm(lin: &Lin, hint: RelocHint) -> Result<Operand, String> {
    if lin.terms.is_empty() { return Ok(Operand::Imm(lin.k)); }
    if lin.terms.len() == 1 {
        let (n, c) = &lin.terms[0];
        if *c == 1 {
            if n == "." { return Ok(Operand::ImmSym(".".to_string(), lin.k, RelocHint::PcRel)); }
            return Ok(Operand::ImmSym(n.clone(), lin.k, hint));
        }
        return Err("unsupported expression: negative symbol".to_string());
    }
    if lin.terms.len() == 2 {
        let pos = lin.terms.iter().find(|t| t.1 == 1);
        let neg = lin.terms.iter().find(|t| t.1 == -1);
        if let (Some((a, _)), Some((b, _))) = (pos, neg) {
            if b == "." { return Ok(Operand::ImmSym(a.clone(), lin.k, RelocHint::PcRel)); }
            if a == "." { return Err("unsupported expression: '. - symbol'".to_string()); }
            return Ok(Operand::ImmSym(format!("{}{}{}", a, SYMDIFF_SEP, b), lin.k, hint));
        }
    }
    Err("unsupported expression: multiple symbols".to_string())
}

pub(super) enum ExprData { Const(i64), Abs(String, i64), Pc(String, i64) }

pub(super) fn lin_to_data(lin: &Lin) -> Result<ExprData, String> {
    if lin.terms.is_empty() { return Ok(ExprData::Const(lin.k)); }
    if lin.terms.len() == 1 {
        let (n, c) = &lin.terms[0];
        if *c == 1 { return Ok(ExprData::Abs(n.clone(), lin.k)); }
        return Err("unsupported expression: negative symbol".to_string());
    }
    if lin.terms.len() == 2 {
        let pos = lin.terms.iter().find(|t| t.1 == 1);
        let neg = lin.terms.iter().find(|t| t.1 == -1);
        if let (Some((a, _)), Some((b, _))) = (pos, neg) {
            if b == "." { return Ok(ExprData::Pc(a.clone(), lin.k)); }
            if a == "." { return Err("unsupported expression: '. - symbol'".to_string()); }
            return Ok(ExprData::Abs(format!("{}{}{}", a, SYMDIFF_SEP, b), lin.k));
        }
    }
    Err("unsupported expression: multiple symbols".to_string())
}

// ============================ text: scanners ============================

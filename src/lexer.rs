//! Lexer: source text -> tokens. Owner: lexer agent. See token.rs for shapes.
//! Must handle: identifiers (incl $ and UCN \u escapes in identifiers), decimal/octal/hex/binary
//! integer literals with suffixes, hex/binary floats and decimal floats, char literals with all
//! escapes (simple, octal, \x, \u, \U), string literals with prefixes L/u/U/u8, wide kinds,
//! all punctuators (longest match: <<= >>= ... ->* etc.), comments (// and /* */ with nesting
//! NOT supported per C), line splicing (backslash-newline removed before tokenizing, except it
//! still advances line numbers), trigraphs ignored (treated as ordinary chars).
//! at_beg/has_space flags must be accurate (preprocessor depends on them).
//! Digraphs <% % > <: :> %: %:%: must lex as punctuator strings ("{", "}", "[", "]", "#", "##").

use crate::token::{CharKind, NumLit, SourceMap, Span, TokKind, Token};

pub fn tokenize_asm(src: &str, file: u32, map: &SourceMap, assembly: bool, hash_comment: bool, dollar_ident: bool) -> Result<Vec<Token>, String> {
    Lexer::new(src, file, map, assembly, hash_comment, dollar_ident).run()
}

/// Parse a numeric literal body (already lexed raw text) into NumLit fields.
/// Exposed for preprocessor #if evaluation reuse.
pub fn parse_number_raw(raw: &str) -> Result<crate::token::NumLit, String> {
    let s = raw.trim();
    if s.is_empty() {
        return Err("invalid numeric literal: empty".to_string());
    }
    let b = s.as_bytes();
    let mut i = 0usize;
    let mut is_float = false;
    let mut radix: u32 = 10;
    let mut int_digits: Vec<u8> = Vec::new();
    let mut frac_digits: Vec<u8> = Vec::new();
    let mut exp_digits: Vec<u8> = Vec::new();
    let mut exp_neg = false;
    let mut has_exp = false;

    if b.len() >= 2 && b[0] == b'0' && (b[1] == b'x' || b[1] == b'X') {
        radix = 16;
        i = 2;
        int_digits = scan_digits_raw(b, &mut i, DigitKind::Hex);
        if i < b.len() && b[i] == b'.' {
            is_float = true;
            i += 1;
            frac_digits = scan_digits_raw(b, &mut i, DigitKind::Hex);
        }
        if i < b.len() && (b[i] == b'p' || b[i] == b'P') {
            is_float = true;
            has_exp = true;
            i += 1;
            if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
                exp_neg = b[i] == b'-';
                i += 1;
            }
            exp_digits = scan_digits_raw(b, &mut i, DigitKind::Dec);
            if exp_digits.is_empty() {
                return Err(format!("invalid numeric literal '{}': missing exponent digits", s));
            }
        }
        if int_digits.is_empty() && frac_digits.is_empty() {
            return Err(format!("invalid numeric literal '{}': no digits in hex literal", s));
        }
    } else if b.len() >= 2 && b[0] == b'0' && (b[1] == b'b' || b[1] == b'B') {
        radix = 2;
        i = 2;
        int_digits = scan_digits_raw(b, &mut i, DigitKind::Bin);
        if i < b.len() && b[i].is_ascii_digit() {
            int_digits.extend(scan_digits_raw(b, &mut i, DigitKind::Dec));
        }
        if i < b.len() && b[i] == b'.' {
            is_float = true;
            i += 1;
            frac_digits = scan_digits_raw(b, &mut i, DigitKind::Bin);
            if i < b.len() && b[i].is_ascii_digit() {
                frac_digits.extend(scan_digits_raw(b, &mut i, DigitKind::Dec));
            }
        }
        if i < b.len() && (b[i] == b'p' || b[i] == b'P') {
            is_float = true;
            has_exp = true;
            i += 1;
            if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
                exp_neg = b[i] == b'-';
                i += 1;
            }
            exp_digits = scan_digits_raw(b, &mut i, DigitKind::Dec);
            if exp_digits.is_empty() {
                return Err(format!("invalid numeric literal '{}': missing exponent digits", s));
            }
        }
        if int_digits.is_empty() && frac_digits.is_empty() {
            return Err(format!("invalid numeric literal '{}': no digits in binary literal", s));
        }
    } else if b[0] == b'.' {
        radix = 10;
        is_float = true;
        i = 1;
        frac_digits = scan_digits_raw(b, &mut i, DigitKind::Dec);
        if frac_digits.is_empty() {
            return Err(format!("invalid numeric literal '{}'", s));
        }
        if i < b.len() && (b[i] == b'e' || b[i] == b'E') {
            has_exp = true;
            i += 1;
            if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
                exp_neg = b[i] == b'-';
                i += 1;
            }
            exp_digits = scan_digits_raw(b, &mut i, DigitKind::Dec);
            if exp_digits.is_empty() {
                return Err(format!("invalid numeric literal '{}': missing exponent digits", s));
            }
        }
    } else if b[0].is_ascii_digit() {
        int_digits = scan_digits_raw(b, &mut i, DigitKind::Dec);
        if i < b.len() && b[i] == b'.' {
            is_float = true;
            i += 1;
            frac_digits = scan_digits_raw(b, &mut i, DigitKind::Dec);
        }
        if i < b.len() && (b[i] == b'e' || b[i] == b'E') {
            is_float = true;
            has_exp = true;
            i += 1;
            if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
                exp_neg = b[i] == b'-';
                i += 1;
            }
            exp_digits = scan_digits_raw(b, &mut i, DigitKind::Dec);
            if exp_digits.is_empty() {
                return Err(format!("invalid numeric literal '{}': missing exponent digits", s));
            }
        }
    } else {
        return Err(format!("invalid numeric literal '{}'", s));
    }

    let suffix_raw = &b[i..];
    if suffix_raw.iter().any(|c| !c.is_ascii_alphanumeric()) {
        return Err(format!("invalid suffix in numeric literal '{}'", s));
    }
    let mut imaginary = false;
    let mut suffix: Vec<u8> = Vec::new();
    for &c in suffix_raw {
        let lc = c.to_ascii_lowercase();
        if lc == b'i' || lc == b'j' {
            if imaginary {
                return Err(format!("invalid suffix in numeric literal '{}'", s));
            }
            imaginary = true;
        } else {
            suffix.push(lc);
        }
    }
    let mut unsigned = false;
    let mut long_count: u32 = 0;
    let mut float_suffix = false;
    if is_float {
        match suffix.as_slice() {
            b"" => {}
            b"f" => float_suffix = true,
            b"f16" => float_suffix = true,
            b"l" => long_count = 1,
            _ => return Err(format!("invalid suffix in numeric literal '{}'", s)),
        }
    } else {
        let mut u_count = 0u32;
        let mut l_count = 0u32;
        for &c in &suffix {
            match c {
                b'u' => u_count += 1,
                b'l' => l_count += 1,
                _ => return Err(format!("invalid suffix in numeric literal '{}'", s)),
            }
        }
        if u_count > 1 || l_count > 2 {
            return Err(format!("invalid suffix in numeric literal '{}'", s));
        }
        unsigned = u_count == 1;
        long_count = l_count;
    }

    let exp_val: i64 = {
        let mut v: i64 = 0;
        for &d in &exp_digits {
            v = v.saturating_mul(10).saturating_add((d - b'0') as i64);
        }
        if exp_neg { -v } else { v }
    };

    let (uval, fval) = if is_float {
        if radix == 2 {
            for &d in int_digits.iter().chain(frac_digits.iter()) {
                if d > b'1' {
                    return Err(format!("invalid digit in binary literal '{}'", s));
                }
            }
            let mut v = 0.0f64;
            for &d in &int_digits {
                v = v * 2.0 + (d - b'0') as f64;
            }
            let mut factor = 0.5f64;
            for &d in &frac_digits {
                v += (d - b'0') as f64 * factor;
                factor /= 2.0;
            }
            (0u128, v * 2.0f64.powi(exp_val.clamp(-100000, 100000) as i32))
        } else if radix == 16 {
            let mut v = 0.0f64;
            for &d in &int_digits {
                v = v * 16.0 + digit_value(d) as f64;
            }
            let mut factor = 1.0f64 / 16.0;
            for &d in &frac_digits {
                v += digit_value(d) as f64 * factor;
                factor /= 16.0;
            }
            (0u128, v * 2.0f64.powi(exp_val.clamp(-100000, 100000) as i32))
        } else {
            let int_part = if int_digits.is_empty() {
                "0".to_string()
            } else {
                String::from_utf8_lossy(&int_digits).into_owned()
            };
            let frac_part = if frac_digits.is_empty() {
                "0".to_string()
            } else {
                String::from_utf8_lossy(&frac_digits).into_owned()
            };
            let mut text = format!("{}.{}", int_part, frac_part);
            if has_exp {
                text.push('e');
                if exp_neg {
                    text.push('-');
                }
                text.push_str(&String::from_utf8_lossy(&exp_digits));
            }
            let v: f64 = text
                .parse()
                .map_err(|_| format!("invalid numeric literal '{}'", s))?;
            (0u128, v)
        }
    } else {
        let eff_radix: u32 = if radix == 10 && int_digits.len() > 1 && int_digits[0] == b'0' {
            8
        } else {
            radix
        };
        let mut v: u128 = 0;
        for &d in &int_digits {
            let val = digit_value(d) as u32;
            if val >= eff_radix {
                let what = if eff_radix == 8 {
                    "octal"
                } else if eff_radix == 2 {
                    "binary"
                } else {
                    "decimal"
                };
                return Err(format!("invalid digit in {} literal '{}'", what, s));
            }
            v = v.wrapping_mul(eff_radix as u128).wrapping_add(val as u128);
        }
        (v, 0.0f64)
    };

    Ok(NumLit {
        raw: raw.to_string(),
        is_float,
        uval,
        fval,
        unsigned,
        long_count,
        float_suffix,
        imaginary,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DigitKind {
    Dec,
    Hex,
    Bin,
}

fn digit_kind_contains(kind: DigitKind, c: u8) -> bool {
    match kind {
        DigitKind::Dec => c.is_ascii_digit(),
        DigitKind::Hex => c.is_ascii_hexdigit(),
        DigitKind::Bin => c == b'0' || c == b'1',
    }
}

fn digit_value(c: u8) -> u32 {
    match c {
        b'0'..=b'9' => (c - b'0') as u32,
        b'a'..=b'f' => (c - b'a' + 10) as u32,
        b'A'..=b'F' => (c - b'A' + 10) as u32,
        _ => 0,
    }
}

fn scan_digits_raw(b: &[u8], i: &mut usize, kind: DigitKind) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    let mut prev_digit = false;
    while *i < b.len() {
        let c = b[*i];
        if digit_kind_contains(kind, c) {
            out.push(c);
            *i += 1;
            prev_digit = true;
        } else if c == b'\''
            && prev_digit
            && *i + 1 < b.len()
            && digit_kind_contains(kind, b[*i + 1])
        {
            *i += 1;
            prev_digit = false;
        } else {
            break;
        }
    }
    out
}

/// Decode raw source bytes to text without losing non-UTF-8 bytes (C
/// sources may contain arbitrary bytes in strings/comments). Invalid
/// bytes are mapped to U+E000+byte; the lexer maps them back to the
/// single byte inside string/char literals. Valid UTF-8 (the normal
/// case) is preserved exactly.
pub fn decode_source_bytes(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        match std::str::from_utf8(&bytes[i..]) {
            Ok(valid) => {
                s.push_str(valid);
                break;
            }
            Err(e) => {
                let up = e.valid_up_to();
                if up > 0 {
                    s.push_str(unsafe { std::str::from_utf8_unchecked(&bytes[i..i + up]) });
                    i += up;
                }
                let elen = e.error_len().unwrap_or(1).min(bytes.len() - i).max(1);
                for k in 0..elen {
                    let cp = 0xE000u32 + bytes[i + k] as u32;
                    s.push(char::from_u32(cp).unwrap_or('\u{FFFD}'));
                }
                i += elen;
            }
        }
    }
    s
}

/// If `ch` is a source byte escaped by decode_source_bytes, return it.
pub fn escaped_source_byte(ch: char) -> Option<u8> {
    let cp = ch as u32;
    if (0xE000..=0xE0FF).contains(&cp) { Some((cp - 0xE000) as u8) } else { None }
}

fn push_codepoint_utf8(out: &mut Vec<u8>, cp: u32) {
    let ch = char::from_u32(cp).unwrap_or('\u{FFFD}');
    let mut buf = [0u8; 4];
    out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
}

struct Lexer<'a> {
    b: Vec<u8>,
    lines: Vec<u32>,
    cols: Vec<u32>,
    spliced: Vec<bool>,
    eof_line: u32,
    eof_col: u32,
    pos: usize,
    file: u32,
    map: &'a SourceMap,
    at_bol: bool,
    pending_space: bool,
    pending_splice: bool,
    assembly: bool,
    hash_comment: bool,
    dollar_ident: bool,
    line_directive: bool,
}

impl<'a> Lexer<'a> {
    fn new(src: &str, file: u32, map: &'a SourceMap, assembly: bool, hash_comment: bool, dollar_ident: bool) -> Self {
        let srcb = src.as_bytes();
        let mut b: Vec<u8> = Vec::with_capacity(srcb.len());
        let mut lines: Vec<u32> = Vec::with_capacity(srcb.len());
        let mut cols: Vec<u32> = Vec::with_capacity(srcb.len());
        let mut spliced: Vec<bool> = Vec::with_capacity(srcb.len());
        let mut next_spliced = false;
        let mut line: u32 = 1;
        let mut col: u32 = 1;
        let mut i = 0usize;
        if srcb.len() >= 3 && srcb[0] == 0xEF && srcb[1] == 0xBB && srcb[2] == 0xBF {
            i = 3;
        }
        while i < srcb.len() {
            let c = srcb[i];
            if c == b'\\' {
                let mut j = i + 1;
                while j < srcb.len() && (srcb[j] == b' ' || srcb[j] == b'\t') {
                    j += 1;
                }
                if j < srcb.len() && (srcb[j] == b'\n' || srcb[j] == b'\r') {
                    let first = srcb[j];
                    j += 1;
                    if j < srcb.len()
                        && ((first == b'\r' && srcb[j] == b'\n')
                            || (first == b'\n' && srcb[j] == b'\r'))
                    {
                        j += 1;
                    }
                    line += 1;
                    col = 1;
                    next_spliced = true;
                    i = j;
                    continue;
                }
            }
            if c == b'\n' || c == b'\r' {
                b.push(b'\n');
                spliced.push(next_spliced); next_spliced = false;
                lines.push(line);
                cols.push(col);
                i += 1;
                if i < srcb.len()
                    && ((c == b'\r' && srcb[i] == b'\n') || (c == b'\n' && srcb[i] == b'\r'))
                {
                    i += 1;
                }
                line += 1;
                col = 1;
                continue;
            }
            b.push(c);
            spliced.push(next_spliced); next_spliced = false;
            lines.push(line);
            cols.push(col);
            col += 1;
            i += 1;
        }
        Lexer {
            b,
            lines,
            cols,
            spliced,
            eof_line: line,
            eof_col: col,
            pos: 0,
            file,
            map,
            at_bol: true,
            pending_space: false,
            pending_splice: false,
            assembly,
            hash_comment,
            dollar_ident,
            line_directive: false,
        }
    }

    fn err(&self, span: Span, msg: impl std::fmt::Display) -> String {
        self.map.error(span, &msg.to_string())
    }

    fn span_at(&self, pos: usize) -> Span {
        if pos < self.b.len() {
            Span::new(self.file, self.lines[pos], self.cols[pos])
        } else {
            Span::new(self.file, self.eof_line, self.eof_col)
        }
    }

    fn peek(&self) -> Option<u8> {
        self.b.get(self.pos).copied()
    }

    fn peek_at(&self, n: usize) -> Option<u8> {
        self.b.get(self.pos + n).copied()
    }

    fn starts_with(&self, s: &[u8]) -> bool {
        self.b[self.pos..].starts_with(s)
    }

    fn decode_char(&self, pos: usize) -> (char, usize) {
        if pos >= self.b.len() {
            return ('\0', 0);
        }
        let slice = &self.b[pos..];
        match std::str::from_utf8(slice) {
            Ok(st) => match st.chars().next() {
                Some(ch) => (ch, ch.len_utf8()),
                None => ('\0', 0),
            },
            Err(e) => {
                let valid = e.valid_up_to();
                if valid > 0 {
                    let st = std::str::from_utf8(&slice[..valid]).unwrap_or("");
                    match st.chars().next() {
                        Some(ch) => (ch, ch.len_utf8()),
                        None => (slice[0] as char, 1),
                    }
                } else {
                    (slice[0] as char, 1)
                }
            }
        }
    }

    /// In assembly-mode preprocessing, decide whether a line-leading `#`
    /// introduces a cpp directive (`#define`, `#if`..., or a `# 1 "file"`
    /// line marker) rather than a GAS `#` comment.
    fn asm_hash_starts_directive(&self) -> bool {
        let b = &self.b;
        let mut j = self.pos + 1;
        while j < b.len() && (b[j] == b' ' || b[j] == b'\t') { j += 1; }
        let Some(&first) = b.get(j) else { return false };
        if first.is_ascii_digit() { return true; }
        if !(first.is_ascii_alphabetic() || first == b'_') { return false; }
        let start = j;
        while j < b.len() && (b[j].is_ascii_alphanumeric() || b[j] == b'_') { j += 1; }
        matches!(&b[start..j],
            b"define" | b"undef" | b"include" | b"include_next" | b"import"
            | b"if" | b"ifdef" | b"ifndef" | b"elif" | b"elifdef" | b"elifndef"
            | b"else" | b"endif" | b"error" | b"warning" | b"pragma" | b"line"
            | b"ident" | b"sccs" | b"assert" | b"unassert")
    }

    fn skip_ws_comments(&mut self) -> Result<(), String> {
        loop {
            if matches!(self.spliced.get(self.pos), Some(true)) { self.pending_splice = true; }
            match self.peek() {
                Some(b' ') | Some(b'\t') | Some(b'\r') | Some(0x0B) | Some(0x0C) => {
                    self.pending_space = true;
                    self.pos += 1;
                }
                Some(b'\n') => {
                    self.pos += 1;
                    self.at_bol = true;
                    self.pending_space = false;
                    self.line_directive = false;
                }
                // Assembly mode: `#` starts a comment to end-of-line when
                // not at line start (only on targets where `#` is not an
                // immediate marker) and the line is not a `#directive` line
                // (directive lines keep `#` for #define/# stringification).
                // At line start (after whitespace), `#` is only a directive
                // when followed by an actual directive name or a line-marker
                // number (e.g. `# 1 "file"`); otherwise it is a GAS comment
                // on every target (kernel trans_pgd-asm.S has a leading
                // `# ... didn't` comment, and AArch64 `#` is an immediate
                // only mid-line).
                Some(b'#') if self.assembly && !self.line_directive
                    && ((!self.at_bol && self.hash_comment)
                        || (self.at_bol && !self.asm_hash_starts_directive())) =>
                {
                    self.pending_space = true;
                    while let Some(c) = self.peek() {
                        if c == b'\n' { break; }
                        self.pos += 1;
                    }
                }
                Some(b'/') if self.peek_at(1) == Some(b'/') => {
                    self.pending_space = true;
                    self.pos += 2;
                    while let Some(c) = self.peek() {
                        if c == b'\n' {
                            break;
                        }
                        self.pos += 1;
                    }
                }
                Some(b'/') if self.peek_at(1) == Some(b'*') => {
                    let start = self.span_at(self.pos);
                    self.pending_space = true;
                    self.pos += 2;
                    let mut closed = false;
                    while self.pos < self.b.len() {
                        if self.b[self.pos] == b'*' && self.peek_at(1) == Some(b'/') {
                            self.pos += 2;
                            closed = true;
                            break;
                        }
                        self.pos += 1;
                    }
                    if !closed {
                        return Err(self.err(start, "unterminated comment"));
                    }
                }
                _ => break,
            }
        }
        Ok(())
    }

    fn parse_escape(&mut self) -> Result<(u32, bool), String> {
        debug_assert_eq!(self.peek(), Some(b'\\'));
        self.pos += 1;
        let c = match self.peek() {
            Some(c) => c,
            None => return Err("unterminated escape sequence".to_string()),
        };
        match c {
            b'a' => {
                self.pos += 1;
                Ok((7, false))
            }
            b'b' => {
                self.pos += 1;
                Ok((8, false))
            }
            b'f' => {
                self.pos += 1;
                Ok((12, false))
            }
            b'n' => {
                self.pos += 1;
                Ok((10, false))
            }
            b'r' => {
                self.pos += 1;
                Ok((13, false))
            }
            b't' => {
                self.pos += 1;
                Ok((9, false))
            }
            b'v' => {
                self.pos += 1;
                Ok((11, false))
            }
            b'e' => {
                self.pos += 1;
                Ok((27, false))
            }
            b'\\' => {
                self.pos += 1;
                Ok((92, false))
            }
            b'\'' => {
                self.pos += 1;
                Ok((39, false))
            }
            b'"' => {
                self.pos += 1;
                Ok((34, false))
            }
            b'?' => {
                self.pos += 1;
                Ok((63, false))
            }
            b'0'..=b'7' => {
                let mut v: u32 = 0;
                let mut n = 0;
                while n < 3 {
                    match self.peek() {
                        Some(d @ b'0'..=b'7') => {
                            v = v * 8 + (d - b'0') as u32;
                            self.pos += 1;
                            n += 1;
                        }
                        _ => break,
                    }
                }
                Ok((v, false))
            }
            b'x' => {
                self.pos += 1;
                let mut v: u32 = 0;
                let mut n = 0usize;
                while let Some(d) = self.peek() {
                    if d.is_ascii_hexdigit() {
                        v = v.wrapping_mul(16).wrapping_add(digit_value(d));
                        self.pos += 1;
                        n += 1;
                    } else {
                        break;
                    }
                }
                if n == 0 {
                    return Err("invalid hexadecimal escape sequence".to_string());
                }
                Ok((v, false))
            }
            b'u' | b'U' => {
                let ndigits = if c == b'u' { 4 } else { 8 };
                self.pos += 1;
                let mut v: u32 = 0;
                for _ in 0..ndigits {
                    match self.peek() {
                        Some(d) if d.is_ascii_hexdigit() => {
                            v = v * 16 + digit_value(d);
                            self.pos += 1;
                        }
                        _ => {
                            return Err("invalid universal character in escape sequence".to_string());
                        }
                    }
                }
                if v > 0x10FFFF {
                    return Err("universal character out of range".to_string());
                }
                Ok((v, true))
            }
            _ => {
                let (ch, len) = self.decode_char(self.pos);
                self.pos += len.max(1);
                Ok((ch as u32, false))
            }
        }
    }

    fn scan_string(&mut self, kind: CharKind, prefix_len: usize) -> Result<TokKind, String> {
        let start_span = self.span_at(self.pos);
        self.pos += prefix_len + 1;
        let mut out: Vec<u8> = Vec::new();
        loop {
            let c = match self.peek() {
                Some(c) => c,
                None => return Err(self.err(start_span, "unterminated string literal")),
            };
            if c == b'"' {
                self.pos += 1;
                break;
            }
            if c == b'\n' {
                return Err(self.err(start_span, "unterminated string literal"));
            }
            if c == b'\\' {
                // Unknown escapes (e.g. \@ in GAS macro arguments inside .S
                // files): keep backslash+char so preprocessing text round-
                // trips like gcc -E instead of dropping the backslash.
                let known = matches!(self.peek_at(1), Some(d) if matches!(d, b'a' | b'b' | b'f' | b'n' | b'r' | b't' | b'v' | b'\\' | b'\'' | b'"' | b'?' | b'0'..=b'7' | b'x' | b'u' | b'U'));
                if !known {
                    if let Some(d) = self.peek_at(1) {
                        out.push(b'\\');
                        out.push(d);
                        self.pos += 2;
                        continue;
                    }
                }
                let (v, is_unicode) = self
                    .parse_escape()
                    .map_err(|e| self.err(start_span, e))?;
                if kind == CharKind::Plain {
                    if is_unicode {
                        push_codepoint_utf8(&mut out, v);
                    } else {
                        out.push((v & 0xFF) as u8);
                    }
                } else {
                    push_codepoint_utf8(&mut out, v);
                }
            } else {
                let (ch, len) = self.decode_char(self.pos);
                let len = len.max(1);
                if let Some(b) = escaped_source_byte(ch) {
                    out.push(b);
                } else {
                    out.extend_from_slice(&self.b[self.pos..self.pos + len]);
                }
                self.pos += len;
            }
        }
        Ok(TokKind::StringLit { bytes: out, kind })
    }

    fn scan_char(&mut self, kind: CharKind, prefix_len: usize) -> Result<TokKind, String> {
        let start_span = self.span_at(self.pos);
        self.pos += prefix_len + 1;
        let mut value: u32 = 0;
        let mut units = 0usize;
        loop {
            let c = match self.peek() {
                Some(c) => c,
                None => return Err(self.err(start_span, "unterminated character constant")),
            };
            if c == b'\'' {
                self.pos += 1;
                break;
            }
            if c == b'\n' {
                return Err(self.err(start_span, "unterminated character constant"));
            }
            let unit: u32 = if c == b'\\' {
                let (v, _) = self
                    .parse_escape()
                    .map_err(|e| self.err(start_span, e))?;
                v
            } else {
                let (ch, len) = self.decode_char(self.pos);
                self.pos += len.max(1);
                escaped_source_byte(ch).map(|b| b as u32).unwrap_or(ch as u32)
            };
            if units == 0 {
                value = unit;
            } else {
                value = value.wrapping_mul(256).wrapping_add(unit);
            }
            units += 1;
        }
        if units == 0 {
            return Err(self.err(start_span, "empty character constant"));
        }
        Ok(TokKind::CharLit { value, kind })
    }

    fn scan_ident(&mut self) -> Result<TokKind, String> {
        let start_span = self.span_at(self.pos);
        let mut s = String::new();
        let mut first = true;
        loop {
            let c = match self.peek() {
                Some(c) => c,
                None => break,
            };
            if c == b'\\' && matches!(self.peek_at(1), Some(b'u') | Some(b'U')) {
                let is_u = self.peek_at(1) == Some(b'u');
                let ndigits = if is_u { 4 } else { 8 };
                // Only decode when a valid UCN actually follows; otherwise this is
                // GAS macro syntax (\name, \@) in .S files passing through the C
                // preprocessor — keep the backslash as a literal ident character.
                let valid_ucn = (0..ndigits).all(|k| {
                    matches!(self.peek_at(2 + k), Some(d) if d.is_ascii_hexdigit())
                });
                if valid_ucn {
                    self.pos += 2;
                    let mut v: u32 = 0;
                    for _ in 0..ndigits {
                        let d = self.peek().unwrap();
                        v = v * 16 + digit_value(d);
                        self.pos += 1;
                    }
                    match char::from_u32(v) {
                        Some(ch) => s.push(ch),
                        None => {
                            return Err(self.err(
                                start_span,
                                "universal character out of range in identifier",
                            ));
                        }
                    }
                    first = false;
                    continue;
                }
                // fall through: backslash is a literal ident char here
            }
            if c == b'\\' {
                s.push('\\');
                self.pos += 1;
                first = false;
                continue;
            }
            if c.is_ascii_alphabetic() || c == b'_' || (c == b'$' && (!self.assembly || self.dollar_ident)) || (!first && c.is_ascii_digit()) {
                s.push(c as char);
                self.pos += 1;
                first = false;
                continue;
            }
            if c >= 0x80 {
                let (ch, len) = self.decode_char(self.pos);
                s.push(ch);
                self.pos += len.max(1);
                first = false;
                continue;
            }
            break;
        }
        Ok(TokKind::Ident(s))
    }

    fn eat_digits(&mut self, kind: DigitKind) {
        let mut prev_digit = false;
        loop {
            match self.peek() {
                Some(c) if digit_kind_contains(kind, c) => {
                    self.pos += 1;
                    prev_digit = true;
                }
                Some(b'\'')
                    if prev_digit
                        && matches!(self.peek_at(1), Some(n) if digit_kind_contains(kind, n)) =>
                {
                    self.pos += 1;
                    prev_digit = false;
                }
                _ => break,
            }
        }
    }

    fn scan_number(&mut self) -> Result<TokKind, String> {
        let start = self.pos;
        let start_span = self.span_at(start);
        if self.peek() == Some(b'.') {
            self.pos += 1;
            self.eat_digits(DigitKind::Dec);
        } else if self.peek() == Some(b'0')
            && matches!(self.peek_at(1), Some(b'x') | Some(b'X'))
        {
            self.pos += 2;
            self.eat_digits(DigitKind::Hex);
            if self.peek() == Some(b'.') && self.peek_at(1) != Some(b'.') {
                self.pos += 1;
                self.eat_digits(DigitKind::Hex);
            }
            if matches!(self.peek(), Some(b'p') | Some(b'P')) {
                self.pos += 1;
                if matches!(self.peek(), Some(b'+') | Some(b'-')) {
                    self.pos += 1;
                }
                self.eat_digits(DigitKind::Dec);
            }
        } else if self.peek() == Some(b'0')
            && matches!(self.peek_at(1), Some(b'b') | Some(b'B'))
        {
            self.pos += 2;
            self.eat_digits(DigitKind::Bin);
            while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                self.pos += 1;
            }
            if self.peek() == Some(b'.') && self.peek_at(1) != Some(b'.') {
                self.pos += 1;
                self.eat_digits(DigitKind::Bin);
                while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                    self.pos += 1;
                }
            }
            if matches!(self.peek(), Some(b'p') | Some(b'P')) {
                self.pos += 1;
                if matches!(self.peek(), Some(b'+') | Some(b'-')) {
                    self.pos += 1;
                }
                self.eat_digits(DigitKind::Dec);
            }
        } else {
            self.eat_digits(DigitKind::Dec);
            if self.peek() == Some(b'.') && self.peek_at(1) != Some(b'.') {
                self.pos += 1;
                self.eat_digits(DigitKind::Dec);
            }
            if matches!(self.peek(), Some(b'e') | Some(b'E')) {
                self.pos += 1;
                if matches!(self.peek(), Some(b'+') | Some(b'-')) {
                    self.pos += 1;
                }
                self.eat_digits(DigitKind::Dec);
            }
        }
        // PP-number suffix: consume alphanumerics and '_' (so `10000baseKX4_Full`
        // is one token for ## pasting), plus '.' when followed by alnum/'_'
        // (a '.' before another '.' starts `...`/range syntax, not a number).
        loop {
            match self.peek() {
                Some(c) if c.is_ascii_alphanumeric() || c == b'_' => { self.pos += 1; }
                Some(b'.') if matches!(self.peek_at(1), Some(c) if c.is_ascii_alphanumeric() || c == b'_') => { self.pos += 1; }
                _ => break,
            }
        }
        let raw = String::from_utf8_lossy(&self.b[start..self.pos]).into_owned();
        // PP-numbers are lexed leniently (e.g. `672b` asm labels inside skipped
        // conditional groups in kernel headers): validation is deferred to the
        // parser/preprocessor when the literal is actually used.
        let num = parse_number_raw(&raw).unwrap_or(crate::token::NumLit {
            raw: raw.clone(),
            is_float: false,
            uval: 0,
            fval: 0.0,
            unsigned: false,
            long_count: 0,
            float_suffix: false,
            imaginary: false,
        });
        let _ = start_span;
        Ok(TokKind::Number(num))
    }

    fn literal_prefix(&self) -> Option<(CharKind, usize, bool)> {
        if self.starts_with(b"u8\"") {
            return Some((CharKind::Plain, 2, false));
        }
        if self.starts_with(b"u8'") {
            return Some((CharKind::Plain, 2, true));
        }
        let (kind, plen) = match self.peek()? {
            b'L' => (CharKind::Wide, 1usize),
            b'u' => (CharKind::Utf16, 1usize),
            b'U' => (CharKind::Utf32, 1usize),
            _ => return None,
        };
        match self.peek_at(plen) {
            Some(b'"') => Some((kind, plen, false)),
            Some(b'\'') => Some((kind, plen, true)),
            _ => None,
        }
    }

    fn scan_punct(&mut self) -> Option<TokKind> {
        const PUNCTS: &[(&[u8], &str)] = &[
            (b"%:%:", "##"),
            (b"<<=", "<<="),
            (b">>=", ">>="),
            (b"...", "..."),
            (b"->*", "->*"),
            (b"->", "->"),
            (b"++", "++"),
            (b"--", "--"),
            (b"<<", "<<"),
            (b">>", ">>"),
            (b"<=", "<="),
            (b">=", ">="),
            (b"==", "=="),
            (b"!=", "!="),
            (b"&&", "&&"),
            (b"||", "||"),
            (b"<:", "["),
            (b":>", "]"),
            (b"<%", "{"),
            (b"%>", "}"),
            (b"%:", "#"),
            (b"##", "##"),
            (b"+=", "+="),
            (b"-=", "-="),
            (b"*=", "*="),
            (b"/=", "/="),
            (b"%=", "%="),
            (b"&=", "&="),
            (b"^=", "^="),
            (b"|=", "|="),
            (b"[", "["),
            (b"]", "]"),
            (b"(", "("),
            (b")", ")"),
            (b"{", "{"),
            (b"}", "}"),
            (b".", "."),
            (b"+", "+"),
            (b"-", "-"),
            (b"*", "*"),
            (b"/", "/"),
            (b"%", "%"),
            (b"<", "<"),
            (b">", ">"),
            (b"=", "="),
            (b"&", "&"),
            (b"^", "^"),
            (b"|", "|"),
            (b"!", "!"),
            (b"~", "~"),
            (b"?", "?"),
            (b":", ":"),
            (b";", ";"),
            (b",", ","),
            (b"#", "#"),
        ];
        for &(raw, emitted) in PUNCTS {
            if self.starts_with(raw) {
                self.pos += raw.len();
                return Some(TokKind::Punct(emitted.to_string()));
            }
        }
        None
    }

    fn run(&mut self) -> Result<Vec<Token>, String> {
        let mut tokens: Vec<Token> = Vec::new();
        // Texts of tokens already emitted on the current logical line, for header-name
        // recognition after #include / __has_include(.
        let mut line_hist: Vec<String> = Vec::new();
        loop {
            self.skip_ws_comments()?;
            if self.pos >= self.b.len() {
                let span = Span::new(self.file, self.eof_line, self.eof_col);
                tokens.push(Token::new(TokKind::Eof, span, self.at_bol, self.pending_space));
                break;
            }
            let start_span = self.span_at(self.pos);
            let at_beg = self.at_bol;
            let has_space = self.pending_space;
            let spliced_before = self.pending_splice;
            self.at_bol = false;
            self.pending_space = false;
            self.pending_splice = false;

            // Header-name token: <...> after #include/#include_next or __has_include(.
            let header_ctx = (line_hist.len() == 2
                && line_hist[0] == "#"
                && matches!(line_hist[1].as_str(), "include" | "include_next" | "import"))
                || (line_hist.len() >= 2
                    && matches!(line_hist[line_hist.len() - 2].as_str(), "__has_include" | "__has_include_next")
                    && line_hist[line_hist.len() - 1] == "(");
            if header_ctx && self.peek() == Some(b'<') && !at_beg {
                let mut j = self.pos + 1;
                let mut found = None;
                while j < self.b.len() {
                    match self.b[j] {
                        b'>' => { found = Some(j); break; }
                        b'\n' => break,
                        _ => j += 1,
                    }
                }
                if let Some(end) = found {
                    let inner = String::from_utf8_lossy(&self.b[self.pos + 1..end]).into_owned();
                    self.pos = end + 1;
                    let kind = TokKind::Punct(format!("<{}>", inner));
                    if at_beg { line_hist.clear(); }
                    line_hist.push("<header>".to_string());
                    let mut t = Token::new(kind, start_span, at_beg, has_space);
                    t.spliced_before = spliced_before;
                    tokens.push(t);
                    continue;
                }
            }

            let kind: TokKind = if let Some((kind, plen, is_char)) = self.literal_prefix() {
                if is_char {
                    self.scan_char(kind, plen)?
                } else {
                    self.scan_string(kind, plen)?
                }
            } else {
                match self.peek() {
                    Some(b'"') => self.scan_string(CharKind::Plain, 0)?,
                    Some(b'\'') => self.scan_char(CharKind::Plain, 0)?,
                    Some(c)
                        if c.is_ascii_alphabetic()
                            || c == b'_'
                            || (c == b'$' && (!self.assembly || self.dollar_ident))
                            || c >= 0x80
                            || (c == b'\\'
                                && matches!(self.peek_at(1), Some(b'u') | Some(b'U'))) =>
                    {
                        self.scan_ident()?
                    }
                    Some(c)
                        if c.is_ascii_digit()
                            || (c == b'.'
                                && matches!(self.peek_at(1), Some(d) if d.is_ascii_digit())) =>
                    {
                        self.scan_number()?
                    }
                    _ => match self.scan_punct() {
                        Some(k) => k,
                        None => {
                            // Leniency for stray characters (e.g. GAS `\@` escapes inside
                            // skipped conditional groups in kernel headers): emit as a
                            // single-char punctuator; parser errors if actually used.
                            let (ch, w) = self.decode_char(self.pos);
                            self.pos += w;
                            TokKind::Punct(ch.to_string())
                        }
                    },
                }
            };
            if at_beg && matches!(&kind, TokKind::Punct(s) if s == "#") {
                self.line_directive = true;
            }
            if at_beg {
                line_hist.clear();
            }
            line_hist.push(match &kind {
                TokKind::Ident(s) => s.clone(),
                TokKind::Punct(s) => s.clone(),
                TokKind::Number(_) => "<number>".to_string(),
                TokKind::CharLit { .. } => "<char>".to_string(),
                TokKind::StringLit { .. } => "<string>".to_string(),
                TokKind::Eof => "<eof>".to_string(),
            });
            let mut t = Token::new(kind, start_span, at_beg, has_space);
            t.spliced_before = spliced_before;
            tokens.push(t);
        }
        Ok(tokens)
    }
}

#[cfg(test)]
mod tests;

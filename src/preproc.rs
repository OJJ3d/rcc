//! Preprocessor (token-based, chibicc-style). Owner: preproc agent.
//! Requirements:
//! - Object-like and function-like macros, rescanning, argument prescan (with # and ##
//!   operands unexpanded), stringification (#), token paste (## incl. placemarker cases),
//!   variadic macros __VA_ARGS__ and GNU named variadic (args...), empty arguments.
//! - Directives: #include "x" / <x> / macro-expanded, #include_next (search after current dir),
//!   #define, #undef, #if/#ifdef/#ifndef/#elif/#else/#endif (defined() operator, defined X form,
//!   integer/float const evaluation with usual C operators, char literals, division by zero => 0
//!   with warning), #error, #warning, #pragma (ignore except keep GCC pragmas harmless),
//!   #line / #ident ignored (line supported: affects following token spans), # (null directive).
//! - Predefined macros: passed in opts.predefined plus builtins __FILE__, __LINE__ (expanded to
//!   current span), __BASE_FILE__, __DATE__/__TIME__ (fixed "Jan  1 1970"/"00:00:00" is NOT ok -
//!   use current local date via std time? std has no calendar: compute from SystemTime days
//!   since epoch with a small civil-from-days algorithm), __func__ is NOT a macro (parser/codegen).
//! - Include search: -iquote dirs (for "..." only), -I dirs ("..." then <...>), -isystem dirs,
//!   internal compiler include dir, then system dirs (/usr/local/include, /usr/include, arch dirs).
//!   #include_next continues after the directory of the current file.
//! - Record every opened file in result.includes (for -MD depfiles), in order, no duplicates
//!   beyond first occurrence order preserved.
//! - Conditional skipping must still track nesting and directives are not executed in skipped groups
//!   (except conditional directives themselves). Macros are not expanded inside skipped groups.
//! - Diagnostics via map.error(span,...). Unterminated macro/conditional/comment guards: error.

use crate::token::{CharKind, NumLit, SourceMap, Span, TokKind, Token};
use std::collections::{HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

#[derive(Clone, Debug)]
pub struct PreprocOpts {
    pub include_dirs: Vec<PathBuf>,
    pub quote_dirs: Vec<PathBuf>,
    pub system_dirs: Vec<PathBuf>,
    pub internal_include: Option<PathBuf>,
    pub predefined: Vec<(String, String)>,
    pub undefs: Vec<String>,
    pub nostdinc: bool,
    /// Assembly input (.s/.S): `#` lines that are not valid directives are
    /// comments (GCC extension for assembly preprocessing).
    pub assembly: bool,
    /// Whether `#` starts a GAS line comment in assembly mode. True on x86
    /// and RISC-V; false on AArch64, where `#` introduces immediates.
    pub hash_comment: bool,
    /// Whether `$` is an identifier character in assembly mode (GNU symbol
    /// names such as RISC-V `__global_pointer$`). False for x86 GAS where
    /// `$` introduces immediates.
    pub dollar_ident: bool,
    /// Extra macros defined via -imacros files (already applied by caller ordering if needed).
    pub warnings_as_errors: bool,
    /// Files processed before the main file; their macros are collected, tokens discarded.
    pub imacros: Vec<PathBuf>,
    /// Files whose tokens are prepended, as if included at the top of the main file (-include).
    pub includes_first: Vec<PathBuf>,
}

impl Default for PreprocOpts {
    fn default() -> Self {
        Self {
            include_dirs: Vec::new(),
            quote_dirs: Vec::new(),
            system_dirs: Vec::new(),
            internal_include: None,
            predefined: Vec::new(),
            undefs: Vec::new(),
            nostdinc: false,
            assembly: false,
            hash_comment: true,
            dollar_ident: false,
            warnings_as_errors: false,
            imacros: Vec::new(),
            includes_first: Vec::new(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct PreprocResult {
    pub tokens: Vec<Token>,
    /// Files opened (display names as in SourceMap), main file first.
    pub includes: Vec<String>,
    /// Warnings emitted (formatted), driver prints them.
    pub warnings: Vec<String>,
}

pub fn preprocess_file(path: &str, text: &str, map: &mut SourceMap, opts: &PreprocOpts) -> Result<PreprocResult, String> {
    let mirror = map.clone();
    let mut pp = Preproc::new(opts.clone(), mirror, path.to_string());
    let dir = Path::new(path).parent().map(|p| p.to_path_buf()).unwrap_or_default();
    pp.run(path.to_string(), text, true, dir, map)
}

pub fn preprocess_stdin(text: &str, map: &mut SourceMap, opts: &PreprocOpts) -> Result<PreprocResult, String> {
    let mirror = map.clone();
    let mut pp = Preproc::new(opts.clone(), mirror, "<stdin>".to_string());
    pp.run("<stdin>".to_string(), text, false, PathBuf::new(), map)
}

/// Render tokens back to source text for -E. Emits linemarkers `# line "file" flags`
/// on file/line changes (flags: 1 entering, 2 returning) unless suppress_markers (-P).
pub fn tokens_to_source(tokens: &[Token], map: &SourceMap, suppress_markers: bool, assembly: bool) -> String {
    let mut out = String::new();
    let mut prev_file: Option<u32> = None;
    let mut prev_line: u32 = 0;
    let mut stack: Vec<u32> = Vec::new();
    let mut at_line_start = true;
    let mut prev_spell: Option<String> = None;
    let mut paren_depth: usize = 0;
    for tok in tokens {
        if matches!(tok.kind, TokKind::Eof) { continue; }
        let cur_spell = spell_mode(tok, assembly);
        let file = tok.span.file;
        let line = tok.span.line.max(1);
        let file_changed = prev_file.map(|f| f != file).unwrap_or(true);
        if file_changed {
            if !at_line_start { out.push('\n'); }
            if !suppress_markers {
                let flags = if prev_file.is_none() {
                    ""
                } else if stack.contains(&file) {
                    " 2"
                } else {
                    " 1"
                };
                out.push_str(&format!("# {} \"{}\"{}",
                    line, escape_for_marker(map.name(file)), flags));
                out.push('\n');
                if let Some(prev) = prev_file {
                    if stack.contains(&file) {
                        while let Some(top) = stack.pop() {
                            if top == file { break; }
                        }
                    } else {
                        stack.push(prev);
                    }
                }
            }
            prev_file = Some(file);
            prev_line = line;
            out.push_str(&cur_spell);
            at_line_start = false;
            prev_spell = Some(cur_spell);
            update_paren_depth(&mut paren_depth, tok);
            continue;
        }
        // Join spliced logical lines, and lines continued after a comma
        // inside an open parenthesized macro argument list (asm macro
        // invocations continued in source; synthesized macro-expansion tokens
        // lose splice info but keep the trailing comma). A line ending in a
        // comma outside parentheses is a real statement boundary (kernel
        // `.ifnc \fixup,` must stay on its own line).
        let joined = tok.spliced_before
            || (paren_depth > 0 && prev_spell.as_deref().map(|p| p.ends_with(',')).unwrap_or(false));
        if line != prev_line && !joined {
            if suppress_markers {
                out.push('\n');
            } else {
                let gap = line as i64 - prev_line as i64;
                if (1..=8).contains(&gap) {
                    for _ in 0..gap { out.push('\n'); }
                } else {
                    if !at_line_start { out.push('\n'); }
                    out.push_str(&format!("# {} \"{}\"",
                        line, escape_for_marker(map.name(file))));
                    out.push('\n');
                }
            }
            out.push_str(&cur_spell);
            at_line_start = false;
            prev_spell = Some(cur_spell);
            prev_line = line;
        } else {
            let needs_sep = match (&prev_spell, cur_spell.chars().next()) {
                (Some(p), Some(c0)) => {
                    let plast = p.chars().last().unwrap_or(' ');
                    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
                    // Standalone `$` (asm immediate marker) glues to the
                    // following operand: `$repeat_nmi`, not `$ repeat_nmi`.
                    (plast == '$' && p.len() > 1 && word(c0))
                        || (word(plast) && plast != '$' && word(c0))
                        || (c0 == '\\' && (word(plast) || plast == '.'))
                        || (plast == '.' && c0.is_ascii_digit())
                        || (plast == '+' && c0 == '+')
                        || (plast == '-' && (c0 == '-' || c0 == '>'))
                        || (plast == '<' && c0 == '<')
                        || (plast == '>' && c0 == '=')
                        || (plast == '=' && c0 == '=')
                        || (plast == '/' && c0 == '/')
                }
                _ => false,
            };
            if (tok.has_space || needs_sep) && !at_line_start { out.push(' '); }
            out.push_str(&cur_spell);
            at_line_start = false;
            prev_spell = Some(cur_spell);
            prev_line = line;
        }
        update_paren_depth(&mut paren_depth, tok);
    }
    if !out.is_empty() && !out.ends_with('\n') { out.push('\n'); }
    out
}

fn update_paren_depth(depth: &mut usize, tok: &Token) {
    match &tok.kind {
        TokKind::Punct(p) if p == "(" => *depth += 1,
        TokKind::Punct(p) if p == ")" => *depth = depth.saturating_sub(1),
        _ => {}
    }
}

/// Dump predefined + user macros as #define lines for -dM -E.
pub fn dump_macros(opts: &PreprocOpts) -> String {
    let mut pp = Preproc::new(opts.clone(), SourceMap::new(), "<stdin>".to_string());
    let mut caller = SourceMap::new();
    let _ = pp.process_imacros(Path::new(""), &mut caller);
    for p in opts.includes_first.clone() {
        if let Ok((path, disp, chain)) = pp.resolve_aux(&p, Path::new("")) {
            let mut sink: Vec<Token> = Vec::new();
            let _ = pp.process_file_path(&path, &disp, chain, &mut caller, &mut sink);
        }
    }
    let mut names: Vec<String> = pp.macros.keys().cloned().collect();
    names.sort();
    let mut out = String::new();
    for name in names {
        let def = &pp.macros[&name];
        out.push_str("#define ");
        out.push_str(&name);
        if let Some(params) = &def.params {
            let mut parts: Vec<String> = params.clone();
            if let Some(v) = &def.variadic {
                if v == "__VA_ARGS__" {
                    parts.push("...".to_string());
                } else {
                    parts.push(format!("{}...", v));
                }
            }
            out.push('(');
            out.push_str(&parts.join(","));
            out.push(')');
        }
        let body = spell_token_slice(&def.body);
        if !body.is_empty() {
            out.push(' ');
            out.push_str(&body);
        }
        out.push('\n');
    }
    out
}

// ---------------------------------------------------------------------------
// Small helpers

fn escape_for_marker(name: &str) -> String {
    let mut s = String::with_capacity(name.len());
    for c in name.chars() {
        if c == '\\' || c == '"' { s.push('\\'); }
        s.push(c);
    }
    s
}

fn escape_byte(b: u8, out: &mut String) {
    match b {
        b'"' => out.push_str("\\\""),
        b'\\' => out.push_str("\\\\"),
        b'\n' => out.push_str("\\n"),
        b'\r' => out.push_str("\\r"),
        b'\t' => out.push_str("\\t"),
        b'\x07' => out.push_str("\\a"),
        b'\x08' => out.push_str("\\b"),
        b'\x0c' => out.push_str("\\f"),
        b'\x0b' => out.push_str("\\v"),
        0x20..=0x7e => out.push(b as char),
        _ => out.push_str(&format!("\\x{:02x}", b)),
    }
}

fn escape_char_value(v: u32) -> String {
    match v {
        39 => "\\'".to_string(),
        92 => "\\\\".to_string(),
        10 => "\\n".to_string(),
        13 => "\\r".to_string(),
        9 => "\\t".to_string(),
        7 => "\\a".to_string(),
        8 => "\\b".to_string(),
        12 => "\\f".to_string(),
        11 => "\\v".to_string(),
        0x20..=0x7e => (v as u8 as char).to_string(),
        _ if v <= 0xff => format!("\\x{:02x}", v),
        _ if v <= 0xffff => format!("\\u{:04x}", v),
        _ => format!("\\U{:08x}", v),
    }
}

fn kind_prefix(kind: CharKind) -> &'static str {
    match kind {
        CharKind::Plain => "",
        CharKind::Wide => "L",
        CharKind::Utf16 => "u",
        CharKind::Utf32 => "U",
    }
}

fn spell_string_lit(bytes: &[u8], kind: CharKind, preserve_asm_escapes: bool) -> String {
    let mut s = String::from(kind_prefix(kind));
    s.push('"');
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        // GAS macro param refs inside quoted macro arguments
        // (\reg, \nr, \@) must survive verbatim like gcc -E prints
        // them: single backslash before a word char or '@'.
        if preserve_asm_escapes && b == b'\\' && i + 1 < bytes.len() {
            let n = bytes[i + 1];
            if n.is_ascii_alphabetic() || n == b'_' || n == b'@' {
                s.push('\\');
                s.push(n as char);
                i += 2;
                continue;
            }
        }
        escape_byte(b, &mut s);
        i += 1;
    }
    s.push('"');
    s
}

fn spell(tok: &Token) -> String {
    spell_mode(tok, true)
}

fn spell_mode(tok: &Token, preserve_asm_escapes: bool) -> String {
    match &tok.kind {
        TokKind::Ident(s) => s.clone(),
        TokKind::Number(n) => n.raw.clone(),
        TokKind::CharLit { value, kind } => {
            format!("{}'{}'", kind_prefix(*kind), escape_char_value(*value))
        }
        TokKind::StringLit { bytes, kind } => spell_string_lit(bytes, *kind, preserve_asm_escapes),
        TokKind::Punct(s) => s.clone(),
        TokKind::Eof => "<eof>".to_string(),
    }
}

/// Canonical C source spelling for a token as it appears inside a stringified
/// string literal. Unlike `spell`, literal tokens use ordinary C escaping so
/// decoding the surrounding string literal restores their spelling.
fn spell_for_stringify(tok: &Token) -> String {
    match &tok.kind {
        TokKind::StringLit { bytes, kind } => spell_string_lit(bytes, *kind, false),
        TokKind::CharLit { value, kind } => {
            format!("{}'{}'", kind_prefix(*kind), escape_char_value(*value))
        }
        _ => spell(tok),
    }
}

/// C stringification (#x): build the literal's source spelling (escaping
/// backslashes and quotes only for string/char literal tokens), then decode
/// it exactly like a C string literal. This makes `#x` on `\\sreg` produce a
/// string containing one backslash, as GCC does.
fn stringify_itoks(itoks: &[ITok]) -> Vec<u8> {
    let toks: Vec<&Token> = itoks.iter().filter(|t| !t.marker).map(|t| &t.tok).collect();
    let mut content = String::new();
    for (i, tok) in toks.iter().enumerate() {
        if i > 0 && (tok.has_space || tok.at_beg) {
            content.push(' ');
        }
        let sp = spell_for_stringify(tok);
        if matches!(tok.kind, TokKind::StringLit { .. } | TokKind::CharLit { .. }) {
            for ch in sp.chars() {
                if ch == '\\' || ch == '"' {
                    content.push('\\');
                }
                content.push(ch);
            }
        } else {
            content.push_str(&sp);
        }
    }
    let src = format!("\"{}\"", content);
    let lexed = tokenize_lenient(&src, 0, &SourceMap::new());
    if let Some(tok) = lexed.first() {
        if let TokKind::StringLit { bytes, .. } = &tok.kind {
            return bytes.clone();
        }
    }
    content.into_bytes()
}

fn spell_token_slice(toks: &[Token]) -> String {
    let mut s = String::new();
    for (i, t) in toks.iter().enumerate() {
        if matches!(t.kind, TokKind::Eof) { continue; }
        if i > 0 && (t.has_space || t.at_beg) { s.push(' '); }
        s.push_str(&spell(t));
    }
    s
}

fn is_punct_tok(t: &Token, s: &str) -> bool {
    matches!(&t.kind, TokKind::Punct(x) if x == s)
}

fn is_hash_tok(t: &Token) -> bool {
    matches!(&t.kind, TokKind::Punct(x) if x == "#" || x == "%:")
}

fn is_hh_tok(t: &Token) -> bool {
    matches!(&t.kind, TokKind::Punct(x) if x == "##" || x == "%:%:")
}

fn ident_of(t: &Token) -> Option<&str> {
    match &t.kind {
        TokKind::Ident(s) => Some(s.as_str()),
        _ => None,
    }
}

fn make_num_token(raw: &str, uval: u128, span: Span) -> Token {
    Token::new(
        TokKind::Number(NumLit {
            raw: raw.to_string(),
            is_float: false,
            uval,
            fval: uval as f64,
            unsigned: false,
            long_count: 0,
            float_suffix: false,
            imaginary: false,
        }),
        span, false, false,
    )
}

fn civil_from_days(z0: i64) -> (i64, u32, u32) {
    let z = z0 + 719468;
    let era = if z >= 0 { z } else { z - 146096 } / 146097;
    let doe = (z - era * 146097) as i64;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let mut y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let m = if mp < 10 { mp + 3 } else { mp - 9 } as u32;
    if m <= 2 { y += 1; }
    (y, m, d)
}

fn date_time_strings() -> (String, String) {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0);
    let days = secs.div_euclid(86400);
    let tod = secs.rem_euclid(86400);
    let (y, m, d) = civil_from_days(days);
    const MON: [&str; 12] = ["Jan", "Feb", "Mar", "Apr", "May", "Jun",
        "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];
    let mon = MON.get((m.max(1) - 1) as usize).copied().unwrap_or("Jan");
    let date = format!("{} {:2} {}", mon, d, y);
    let time = format!("{:02}:{:02}:{:02}", tod / 3600, (tod / 60) % 60, tod % 60);
    (date, time)
}

fn manual_parse_number(raw_in: &str) -> NumLit {
    let mut s = raw_in.trim().to_string();
    let mut imaginary = false;
    if s.ends_with('i') || s.ends_with('j') || s.ends_with('I') || s.ends_with('J') {
        let body = &s[..s.len() - 1];
        if body.chars().last().map(|c| c.is_ascii_digit() || c == '.').unwrap_or(false) {
            imaginary = true;
            s.truncate(s.len() - 1);
        }
    }
    let lower = s.to_ascii_lowercase();
    let is_hex = lower.starts_with("0x");
    let is_float = if is_hex {
        lower.contains('p') || lower.contains('.')
    } else {
        lower.contains('.') || lower.contains('e')
    };
    let mut unsigned = false;
    let mut long_count: u32 = 0;
    let mut float_suffix = false;
    if is_float {
        if s.ends_with('f') || s.ends_with('F') {
            float_suffix = true;
            s.pop();
        } else if s.ends_with('l') || s.ends_with('L') {
            long_count = 1;
            s.pop();
        }
    } else {
        loop {
            match s.chars().last() {
                Some('u') | Some('U') => { unsigned = true; s.pop(); }
                Some('l') | Some('L') => { long_count += 1; s.pop(); }
                _ => break,
            }
        }
    }
    if is_float {
        let fval = if is_hex {
            // hex float: 0x<mant>[.<frac>]p<exp>
            let body = &s[2..];
            let (mant, exp) = match body.find(['p', 'P']) {
                Some(idx) => (&body[..idx], body[idx + 1..].parse::<i32>().unwrap_or(0)),
                None => (body, 0),
            };
            let mut val: f64 = 0.0;
            let mut frac_digits = 0i32;
            let mut seen_dot = false;
            for c in mant.chars() {
                if c == '.' { seen_dot = true; continue; }
                if let Some(d) = c.to_digit(16) {
                    val = val * 16.0 + d as f64;
                    if seen_dot { frac_digits += 1; }
                }
            }
            val * (2f64).powi(exp - 4 * frac_digits)
        } else {
            s.parse::<f64>().unwrap_or(0.0)
        };
        NumLit { raw: raw_in.to_string(), is_float: true, uval: 0, fval,
            unsigned, long_count, float_suffix, imaginary }
    } else {
        let (digits, radix): (String, u32) = if is_hex {
            (s[2..].to_string(), 16)
        } else if let Some(rest) = s.strip_prefix("0b").or_else(|| s.strip_prefix("0B")) {
            (rest.to_string(), 2)
        } else if s.len() > 1 && s.starts_with('0') && s[1..].chars().all(|c| ('0'..='7').contains(&c)) {
            (s.clone(), 8)
        } else {
            (s.clone(), 10)
        };
        let clean: String = digits.chars().filter(|c| *c != '_').collect();
        let mut uval: u128 = 0;
        for c in clean.chars() {
            if let Some(d) = c.to_digit(radix) {
                uval = uval.wrapping_mul(radix as u128).wrapping_add(d as u128);
            }
        }
        NumLit { raw: raw_in.to_string(), is_float: false, uval, fval: uval as f64,
            unsigned, long_count, float_suffix, imaginary }
    }
}

fn tokenize_strict_asm(src: &str, file: u32, map: &SourceMap, assembly: bool, hash_comment: bool, dollar_ident: bool) -> Result<Vec<Token>, String> {
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        crate::lexer::tokenize_asm(src, file, map, assembly, hash_comment, dollar_ident)
    }));
    match res {
        Ok(Ok(v)) => Ok(v),
        Ok(Err(e)) => Err(e),
        Err(_) => Ok(mini_tokenize(src, file)),
    }
}

fn tokenize_lenient(src: &str, file: u32, map: &SourceMap) -> Vec<Token> {
    match tokenize_strict_asm(src, file, map, false, false, false) {
        Ok(v) => v.into_iter().filter(|t| !matches!(t.kind, TokKind::Eof)).collect(),
        Err(_) => mini_tokenize(src, file),
    }
}

/// Minimal fallback tokenizer, used only if the lexer panics (unimplemented
/// stub) or errors on a paste / macro-value snippet. Handles the common
/// token shapes with line/at_beg/has_space tracking.
fn mini_tokenize(src: &str, file: u32) -> Vec<Token> {
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut i = 0usize;
    let mut line: u32 = 1;
    let mut col: u32 = 1;
    let mut line_has = false;
    let mut pending_space = false;
    let mut toks: Vec<Token> = Vec::new();
    while i < n {
        let c = chars[i];
        // line splice: backslash-newline (logical continuation)
        if c == '\\' && i + 1 < n && (chars[i + 1] == '\n' || chars[i + 1] == '\r') {
            i += 1;
            if i < n && chars[i] == '\r' { i += 1; }
            if i < n && chars[i] == '\n' { i += 1; }
            line += 1;
            col = 1;
            continue;
        }
        if c == '\n' {
            i += 1; line += 1; col = 1; line_has = false; pending_space = false;
            continue;
        }
        if c == ' ' || c == '\t' || c == '\r' || c == '\x0b' || c == '\x0c' {
            pending_space = true; i += 1; col += 1;
            continue;
        }
        if c == '/' && i + 1 < n && chars[i + 1] == '/' {
            pending_space = true;
            while i < n && chars[i] != '\n' { i += 1; col += 1; }
            continue;
        }
        if c == '/' && i + 1 < n && chars[i + 1] == '*' {
            i += 2; col += 2;
            while i < n && !(chars[i] == '*' && i + 1 < n && chars[i + 1] == '/') {
                if chars[i] == '\n' { line += 1; col = 1; line_has = false; }
                else { col += 1; }
                i += 1;
            }
            if i < n { i += 2; col += 2; }
            pending_space = true;
            continue;
        }
        let span = Span::new(file, line, col);
        let at_beg = !line_has;
        let has_space = pending_space;
        // string / char literal prefixes
        let mut prefix_kind: Option<CharKind> = None;
        let mut pfx_len = 0usize;
        if (c == 'L' || c == 'u' || c == 'U') && i + 1 < n && (chars[i + 1] == '"' || chars[i + 1] == '\'') {
            prefix_kind = Some(if c == 'L' { CharKind::Wide } else if c == 'u' { CharKind::Utf16 } else { CharKind::Utf32 });
            pfx_len = 1;
        } else if c == 'u' && i + 2 < n && chars[i + 1] == '8' && chars[i + 2] == '"' {
            prefix_kind = Some(CharKind::Plain);
            pfx_len = 2;
        }
        let quote_at = i + pfx_len;
        if quote_at < n && (chars[quote_at] == '"' || chars[quote_at] == '\'') {
            let quote = chars[quote_at];
            let kind = prefix_kind.unwrap_or(CharKind::Plain);
            i = quote_at + 1;
            col += (pfx_len + 1) as u32;
            let mut bytes: Vec<u8> = Vec::new();
            let mut chval: u32 = 0;
            let mut first_unit = true;
            while i < n && chars[i] != quote {
                let ch = chars[i];
                if ch == '\n' { line += 1; col = 1; i += 1; continue; }
                let unit: u32;
                if ch == '\\' && i + 1 < n {
                    i += 1; col += 1;
                    let e = chars[i];
                    i += 1; col += 1;
                    match e {
                        'n' => unit = 10,
                        't' => unit = 9,
                        'r' => unit = 13,
                        '\\' => unit = 92,
                        '"' => unit = 34,
                        '\'' => unit = 39,
                        'a' => unit = 7,
                        'b' => unit = 8,
                        'f' => unit = 12,
                        'v' => unit = 11,
                        'e' => unit = 27,
                        '?' => unit = 63,
                        'x' => {
                            let mut v: u32 = 0;
                            while i < n && chars[i].is_ascii_hexdigit() {
                                v = v.wrapping_mul(16).wrapping_add(chars[i].to_digit(16).unwrap());
                                i += 1; col += 1;
                            }
                            unit = v;
                        }
                        'u' | 'U' => {
                            let cnt = if e == 'u' { 4 } else { 8 };
                            let mut v: u32 = 0;
                            for _ in 0..cnt {
                                if i < n && chars[i].is_ascii_hexdigit() {
                                    v = v * 16 + chars[i].to_digit(16).unwrap();
                                    i += 1; col += 1;
                                }
                            }
                            unit = v;
                        }
                        '0'..='7' => {
                            let mut v = e.to_digit(8).unwrap();
                            let mut cnt = 1;
                            while cnt < 3 && i < n && ('0'..='7').contains(&chars[i]) {
                                v = v * 8 + chars[i].to_digit(8).unwrap();
                                i += 1; col += 1; cnt += 1;
                            }
                            unit = v;
                        }
                        '\n' => { line += 1; col = 1; unit = 0; }
                        other => unit = other as u32,
                    }
                } else {
                    unit = ch as u32;
                    i += 1; col += 1;
                }
                if quote == '"' {
                    if unit <= 0xff && (ch != '\\' || unit != 0) {
                        bytes.push(unit as u8);
                    } else {
                        let mut buf = [0u8; 4];
                        let s = char::from_u32(unit).unwrap_or('\u{fffd}').encode_utf8(&mut buf);
                        bytes.extend_from_slice(s.as_bytes());
                    }
                } else {
                    if first_unit { chval = unit; first_unit = false; }
                    else { chval = (chval << 8) | (unit & 0xff); }
                }
            }
            if i < n { i += 1; col += 1; } // closing quote
            let kind_tok = if quote == '"' {
                TokKind::StringLit { bytes, kind }
            } else {
                TokKind::CharLit { value: chval, kind }
            };
            toks.push(Token::new(kind_tok, span, at_beg, has_space));
            line_has = true;
            pending_space = false;
            continue;
        }
        // identifier
        if c.is_alphabetic() || c == '_' || c == '$' || (c as u32) >= 128 {
            let start = i;
            while i < n {
                let ch = chars[i];
                if ch.is_alphanumeric() || ch == '_' || ch == '$' || (ch as u32) >= 128 {
                    i += 1; col += 1;
                } else if ch == '\\' && i + 1 < n && (chars[i + 1] == 'u' || chars[i + 1] == 'U') {
                    let cnt = if chars[i + 1] == 'u' { 4 } else { 8 };
                    i += 2; col += 2;
                    for _ in 0..cnt {
                        if i < n && chars[i].is_ascii_hexdigit() { i += 1; col += 1; }
                    }
                } else { break; }
            }
            let s: String = chars[start..i].iter().collect();
            toks.push(Token::new(TokKind::Ident(s), span, at_beg, has_space));
            line_has = true; pending_space = false;
            continue;
        }
        // number
        if c.is_ascii_digit() || (c == '.' && i + 1 < n && chars[i + 1].is_ascii_digit()) {
            let start = i;
            while i < n {
                let ch = chars[i];
                if ch.is_alphanumeric() || ch == '_' || ch == '.' {
                    i += 1; col += 1;
                    if (ch == 'e' || ch == 'E' || ch == 'p' || ch == 'P')
                        && i < n && (chars[i] == '+' || chars[i] == '-')
                    {
                        i += 1; col += 1;
                    }
                } else { break; }
            }
            let raw: String = chars[start..i].iter().collect();
            let num = manual_parse_number(&raw);
            toks.push(Token::new(TokKind::Number(num), span, at_beg, has_space));
            line_has = true; pending_space = false;
            continue;
        }
        // punctuators, longest match
        let rest3: String = chars[i..(i + 3).min(n)].iter().collect();
        let rest4: String = chars[i..(i + 4).min(n)].iter().collect();
        let rest2: String = chars[i..(i + 2).min(n)].iter().collect();
        let (txt, len): (String, usize) = if rest4 == "%:%:" {
            ("##".to_string(), 4)
        } else if ["<<=", ">>=", "...", "->*"].contains(&rest3.as_str()) {
            (rest3.clone(), 3)
        } else if rest2 == "<:" { ("[".to_string(), 2) }
        else if rest2 == ":>" { ("]".to_string(), 2) }
        else if rest2 == "<%" { ("{".to_string(), 2) }
        else if rest2 == "%>" { ("}".to_string(), 2) }
        else if rest2 == "%:" { ("#".to_string(), 2) }
        else if ["->", "++", "--", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||",
                 "*=", "/=", "%=", "+=", "-=", "&=", "^=", "|=", "##", ".*"].contains(&rest2.as_str()) {
            (rest2.clone(), 2)
        } else {
            (c.to_string(), 1)
        };
        i += len;
        col += len as u32;
        toks.push(Token::new(TokKind::Punct(txt), span, at_beg, has_space));
        line_has = true;
        pending_space = false;
    }
    toks
}

// ---------------------------------------------------------------------------
// Internal types

const BUILTINS: [&str; 6] = ["__FILE__", "__LINE__", "__BASE_FILE__", "__DATE__", "__TIME__", "__COUNTER__"];
const MAX_INCLUDE_DEPTH: usize = 200;

#[derive(Clone, Debug)]
struct MacroDef {
    id: u32,
    params: Option<Vec<String>>, // None = object-like
    variadic: Option<String>,    // Some("__VA_ARGS__") or Some(named)
    body: Vec<Token>,
}

#[derive(Clone, Debug)]
struct ITok {
    tok: Token,
    hides: Vec<u32>,
    marker: bool,     // placemarker (empty ## operand)
    var_marker: bool, // placemarker from an empty variadic argument
}

impl ITok {
    fn new(tok: Token) -> Self {
        Self { tok, hides: Vec::new(), marker: false, var_marker: false }
    }
    fn placemarker(span: Span, var: bool) -> Self {
        Self {
            tok: Token::new(TokKind::Punct(String::new()), span, false, false),
            hides: Vec::new(),
            marker: true,
            var_marker: var,
        }
    }
}

fn hides_intersect(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().filter(|x| b.contains(x)).cloned().collect()
}

fn hides_with(mut h: Vec<u32>, id: u32) -> Vec<u32> {
    if !h.contains(&id) { h.push(id); }
    h
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ChainPos {
    InS(usize),
    CurrentDir,
    Direct,
    Main,
    Stdin,
}

#[derive(Clone, Debug)]
struct FoundFile {
    path: PathBuf,
    display: String,
    chain: ChainPos,
}

#[derive(Clone, Debug)]
struct CondFrame {
    parent_active: bool,
    active: bool,
    taken: bool,
    seen_else: bool,
    span: Span,
}

struct FrameState {
    dir: PathBuf,
    display: String,
    fs_path: Option<PathBuf>,
    chain: ChainPos,
    line_offset: i64,
    file_override: Option<u32>,
    conds: Vec<CondFrame>,
}

impl FrameState {
    fn active(&self) -> bool {
        self.conds.last().map(|c| c.active).unwrap_or(true)
    }
    fn adjust(&self, span: Span) -> Span {
        Span::new(
            self.file_override.unwrap_or(span.file),
            (span.line as i64 + self.line_offset).max(1) as u32,
            span.col,
        )
    }
}

struct IfCtx {
    dir: PathBuf,
    chain: ChainPos,
}

fn file_key(path: &Path, display: &str) -> String {
    std::fs::canonicalize(path)
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_else(|_| display.to_string())
}

fn join_display(dir: &Path, name: &str) -> String {
    if dir.as_os_str().is_empty() {
        name.to_string()
    } else {
        dir.join(name).to_string_lossy().into_owned()
    }
}

fn header_from_token_slice(toks: &[Token]) -> Option<(bool, String)> {
    let first = toks.first()?;
    match &first.kind {
        TokKind::StringLit { bytes, kind } if *kind == CharKind::Plain => {
            Some((true, String::from_utf8_lossy(bytes).into_owned()))
        }
        TokKind::Punct(s) if s.starts_with('<') && s.ends_with('>') && s.len() >= 2 => {
            Some((false, s[1..s.len() - 1].to_string()))
        }
        TokKind::Punct(s) if s == "<" => {
            let mut name = String::new();
            for t in &toks[1..] {
                if is_punct_tok(t, ">") { return Some((false, name)); }
                name.push_str(&spell(t));
            }
            None
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Preprocessor state

struct Preproc {
    opts: PreprocOpts,
    macros: HashMap<String, MacroDef>,
    macro_stacks: HashMap<String, Vec<Option<MacroDef>>>,
    ids: HashMap<String, u32>,
    builtin_disabled: HashSet<String>,
    mirror: SourceMap,
    includes: Vec<String>,
    warnings: Vec<String>,
    pragma_once: HashSet<String>,
    base_file: String,
    date_str: String,
    time_str: String,
    depth: usize,
    counter: std::cell::Cell<u32>,
}

impl Preproc {
    fn new(opts: PreprocOpts, mirror: SourceMap, base_file: String) -> Self {
        let (date_str, time_str) = date_time_strings();
        let mut pp = Preproc {
            opts,
            macros: HashMap::new(),
            macro_stacks: HashMap::new(),
            ids: HashMap::new(),
            builtin_disabled: HashSet::new(),
            mirror,
            includes: Vec::new(),
            warnings: Vec::new(),
            pragma_once: HashSet::new(),
            base_file,
            date_str,
            time_str,
            depth: 0,
            counter: std::cell::Cell::new(0),
        };
        for b in BUILTINS { pp.intern(b); }
        pp.apply_predefined();
        pp
    }

    fn intern(&mut self, name: &str) -> u32 {
        if let Some(&id) = self.ids.get(name) { return id; }
        let id = self.ids.len() as u32;
        self.ids.insert(name.to_string(), id);
        id
    }

    fn id_of(&self, name: &str) -> Option<u32> {
        self.ids.get(name).copied()
    }

    fn add_file_sync(&mut self, name: &str, caller: &mut SourceMap) -> u32 {
        let id = caller.add(name);
        let idx = id as usize;
        if idx < self.mirror.names.len() {
            if self.mirror.names[idx] != name {
                self.mirror.names[idx] = name.to_string();
            }
        } else {
            while self.mirror.names.len() < idx {
                self.mirror.names.push("<unknown>".to_string());
            }
            self.mirror.names.push(name.to_string());
        }
        id
    }

    fn record_include(&mut self, name: &str) {
        if !self.includes.iter().any(|s| s == name) {
            self.includes.push(name.to_string());
        }
    }

    fn is_defined(&self, name: &str) -> bool {
        if self.macros.contains_key(name) { return true; }
        if matches!(name, "__has_attribute" | "__has_include" | "__has_include_next" | "__has_builtin" | "__has_feature" | "__has_extension") {
            return !self.builtin_disabled.contains(name);
        }
        BUILTINS.contains(&name) && !self.builtin_disabled.contains(name)
    }

    fn warn_or_error(&mut self, span: Span, msg: &str) -> Result<(), String> {
        if self.opts.warnings_as_errors {
            Err(self.mirror.error(span, msg))
        } else {
            self.warnings.push(self.mirror.warn(span, msg));
            Ok(())
        }
    }

    fn insert_macro(
        &mut self,
        name: &str,
        params: Option<Vec<String>>,
        variadic: Option<String>,
        body: Vec<Token>,
        span: Span,
        report: bool,
    ) -> Result<(), String> {
        if name == "defined" || name == "__VA_ARGS__" {
            if report {
                self.warnings.push(self.mirror.warn(span,
                    &format!("`{}` cannot be used as a macro name", name)));
            }
            return Ok(());
        }
        let id = self.intern(name);
        let def = MacroDef { id, params: params.clone(), variadic: variadic.clone(), body: body.clone() };
        if let Some(old) = self.macros.get(name) {
            let same = old.params == def.params
                && old.variadic == def.variadic
                && spell_token_slice(&old.body) == spell_token_slice(&def.body);
            if same { return Ok(()); }
            if report {
                self.warn_or_error(span, &format!("\"{}\" redefined", name))?;
            }
        }
        self.builtin_disabled.remove(name);
        self.macros.insert(name.to_string(), def);
        Ok(())
    }

    fn apply_predefined(&mut self) {
        let list = self.opts.predefined.clone();
        for (raw_name, value) in &list {
            let name_trim = raw_name.trim();
            let mut obj_name = name_trim.to_string();
            let mut params: Option<Vec<String>> = None;
            let mut variadic: Option<String> = None;
            if let Some(open) = name_trim.find('(') {
                let prefix = &name_trim[..open];
                if !prefix.is_empty()
                    && prefix.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '$')
                {
                    if let Some(close) = name_trim.rfind(')') {
                        if close > open {
                            obj_name = prefix.to_string();
                            let inside = &name_trim[open + 1..close];
                            let mut ps: Vec<String> = Vec::new();
                            if !inside.trim().is_empty() {
                                for part in inside.split(',') {
                                    let p = part.trim();
                                    if p == "..." {
                                        variadic = Some("__VA_ARGS__".to_string());
                                    } else if let Some(named) = p.strip_suffix("...") {
                                        let named = named.trim().to_string();
                                        variadic = Some(named.clone());
                                        // named variadic is not a positional param
                                        let _ = named;
                                    } else if !p.is_empty() {
                                        ps.push(p.to_string());
                                    }
                                }
                            }
                            params = Some(ps);
                        }
                    }
                }
            }
            if BUILTINS.contains(&obj_name.as_str()) {
                continue; // dynamic builtins are handled specially
            }
            let body = tokenize_lenient(value, 0, &self.mirror.clone());
            let _ = self.insert_macro(&obj_name, params, variadic, body, Span::dummy(), false);
        }
    }

    fn apply_undefs(&mut self) {
        for name in self.opts.undefs.clone() {
            self.macros.remove(&name);
            if BUILTINS.contains(&name.as_str()) {
                self.builtin_disabled.insert(name);
            }
        }
    }

    // -- macro expansion ----------------------------------------------------

    fn builtin_token(&self, name: &str, tok: &Token) -> Token {
        let span = tok.span;
        match name {
            "__FILE__" => Token::new(
                TokKind::StringLit {
                    bytes: self.mirror.name(span.file).as_bytes().to_vec(),
                    kind: CharKind::Plain,
                }, span, false, tok.has_space),
            "__LINE__" => {
                let mut t = make_num_token(&span.line.max(1).to_string(), span.line.max(1) as u128, span);
                t.has_space = tok.has_space;
                t
            }
            "__COUNTER__" => {
                let v = self.counter.get();
                self.counter.set(v + 1);
                let mut t = make_num_token(&v.to_string(), v as u128, span);
                t.has_space = tok.has_space;
                t
            }
            "__BASE_FILE__" => Token::new(
                TokKind::StringLit { bytes: self.base_file.as_bytes().to_vec(), kind: CharKind::Plain },
                span, false, tok.has_space),
            "__DATE__" => Token::new(
                TokKind::StringLit { bytes: self.date_str.as_bytes().to_vec(), kind: CharKind::Plain },
                span, false, tok.has_space),
            _ => Token::new(
                TokKind::StringLit { bytes: self.time_str.as_bytes().to_vec(), kind: CharKind::Plain },
                span, false, tok.has_space),
        }
    }

    fn expand_itoks(
        &self,
        input: Vec<ITok>,
        in_if: bool,
        if_ctx: Option<&IfCtx>,
    ) -> Result<Vec<ITok>, String> {
        let mut dq: VecDeque<ITok> = input.into_iter().filter(|t| !t.marker).collect();
        let mut out: Vec<ITok> = Vec::new();
        while let Some(tok) = dq.pop_front() {
            if tok.marker { continue; }
            let Some(name) = ident_of(&tok.tok).map(|s| s.to_string()) else {
                out.push(tok);
                continue;
            };
            let span = tok.tok.span;
            if in_if && name == "defined" {
                let operand = self.parse_defined_operand(&mut dq, span)?;
                let v = if self.is_defined(&operand) { "1" } else { "0" };
                let mut t = ITok::new(make_num_token(v, if v == "1" { 1 } else { 0 }, span));
                t.hides = tok.hides.clone();
                out.push(t);
                continue;
            }
            if in_if && (name == "__has_include" || name == "__has_include_next") {
                let is_next = name == "__has_include_next";
                let inner = collect_paren_tokens(&mut dq);
                let mut found = false;
                if let Some(ctx) = if_ctx {
                    if let Some(h) = header_from_itoks(&inner)
                        .or_else(|| {
                            match self.expand_itoks(inner.clone(), false, None) {
                                Ok(exp) => header_from_itoks(&exp),
                                Err(_) => None,
                            }
                        })
                    {
                        found = self.find_include(h.0, &h.1, &ctx.dir, ctx.chain, is_next).is_some();
                    }
                }
                let mut t = ITok::new(make_num_token(if found { "1" } else { "0" },
                    if found { 1 } else { 0 }, span));
                t.hides = tok.hides.clone();
                out.push(t);
                continue;
            }
            if in_if && name == "__has_attribute" {
                let inner = collect_paren_tokens(&mut dq);
                // Argument: [ns ::] attrname [(...)] -- last ident before '('.
                let mut attr: Option<String> = None;
                for t in &inner {
                    if is_punct_tok(&t.tok, "(") { break; }
                    if let Some(id) = ident_of(&t.tok) { attr = Some(id.to_string()); }
                }
                let attr = attr.unwrap_or_default();
                let norm = attr.trim_matches('_');
                const KNOWN_ATTRS: &[&str] = &[
                    "cleanup", "unused", "used", "deprecated", "weak", "alias",
                    "section", "noreturn", "always_inline", "noinline", "pure",
                    "const", "malloc", "visibility", "packed", "aligned",
                    "transparent_union", "format", "access", "error", "warning",
                    "fallthrough", "likely", "unlikely", "warn_unused_result",
                    "nonnull", "returns_nonnull", "sentinel", "constructor",
                    "destructor", "ifunc", "target", "optimize", "cold", "hot",
                    "flatten", "externally_visible", "alloc_size", "alloc_align",
                    "artificial", "may_alias", "returns_twice", "warning",
                    "no_sanitize_address", "no_sanitize_thread", "no_sanitize_memory",
                    "objc_root_class", "pascal", "ms_abi", "sysv_abi", "cdecl",
                    "stdcall", "fastcall", "thiscall", "vector_size", "ext_vector_type",
                    "mode", "interrupt", "naked", "used", "unused",
                ];
                let v = if KNOWN_ATTRS.contains(&norm) { "1" } else { "0" };
                let mut t = ITok::new(make_num_token(v, if v == "1" { 1 } else { 0 }, span));
                t.hides = tok.hides.clone();
                out.push(t);
                continue;
            }
            if in_if && name == "__has_builtin" {
                let inner = collect_paren_tokens(&mut dq);
                let bname = inner.iter().find_map(|t| ident_of(&t.tok).map(|s| s.to_string())).unwrap_or_default();
                let key = bname.strip_prefix("__builtin_").unwrap_or(&bname);
                const KNOWN_BUILTINS: &[&str] = &[
                    "expect", "object_size", "constant_p", "choose_expr", "types_compatible_p",
                    "launder", "bswap16", "bswap32", "bswap64", "ctz", "clz", "popcount", "parity",
                    "ffs", "ctzl", "clzl", "popcountl", "parityl", "ffsl", "ctzll", "clzll",
                    "popcountll", "parityll", "ffsll", "frame_address", "return_address", "alloca",
                    "va_start", "va_end", "va_copy", "va_arg", "stdarg_start", "unreachable",
                    "trap", "abs", "labs", "llabs", "fabs", "fabsf", "fabsl", "memcpy", "memmove",
                    "memset", "strlen", "strnlen", "strcpy", "strcat", "strncpy", "strncat",
                    "classify_type", "inf", "inff", "infl", "nan", "nanf", "nanl", "huge_val",
                    "huge_valf", "huge_vall", "isfinite", "isinf", "isnan", "signbit", "prefetch",
                    "fpclassify", "isinf_sign", "printf", "fprintf", "sprintf", "snprintf",
                    "malloc", "free", "calloc", "realloc", "memcmp", "strcmp", "strncmp",
                    "strchr", "strrchr", "strspn", "strcspn", "strstr", "strpbrk",
                    "sqrt", "sqrtf", "sqrts", "pow", "exp", "log", "sin", "cos",
                    "isgreater", "isgreaterequal", "isless", "islessequal", "islessgreater",
                    "isunordered", "offsetof", "atomic_load", "atomic_store", "atomic_exchange",
                    "atomic_compare_exchange_strong", "atomic_fetch_add", "atomic_fetch_sub",
                    "atomic_fetch_and", "atomic_fetch_or", "atomic_fetch_xor", "atomic_fetch_nand",
                    "atomic_thread_fence", "atomic_signal_fence",
                ];
                let v = if KNOWN_BUILTINS.contains(&key) { "1" } else { "0" };
                let mut t = ITok::new(make_num_token(v, if v == "1" { 1 } else { 0 }, span));
                t.hides = tok.hides.clone();
                out.push(t);
                continue;
            }
            if in_if && name.starts_with("__has_") {
                if dq.front().map(|t| is_punct_tok(&t.tok, "(")).unwrap_or(false) {
                    let _ = collect_paren_tokens(&mut dq);
                }
                let mut t = ITok::new(make_num_token("0", 0, span));
                t.hides = tok.hides.clone();
                out.push(t);
                continue;
            }
            if name == "_Pragma" {
                if dq.front().map(|t| is_punct_tok(&t.tok, "(")).unwrap_or(false) {
                    let _ = collect_paren_tokens(&mut dq);
                    continue;
                }
                out.push(tok);
                continue;
            }
            if let Some(def) = self.macros.get(&name) {
                let def = def.clone();
                if tok.hides.contains(&def.id) {
                    out.push(tok);
                    continue;
                }
                match &def.params {
                    None => {
                        let mut subst = self.subst_object(&def, &tok);
                        subst = self.paste_process(subst);
                        for t in subst.into_iter().rev() { dq.push_front(t); }
                        continue;
                    }
                    Some(_) => {
                        if dq.front().map(|t| is_punct_tok(&t.tok, "(")).unwrap_or(false) {
                            self.strip_arg_directives(&mut dq)?;
                            let open = dq.front().unwrap().clone();
                            dq.pop_front();
                            let (raw_args, close) = collect_macro_args(&mut dq, &tok)?;
                            let subst = self.subst_function(&def, &tok, &open, &close, raw_args, in_if, if_ctx)?;
                            for t in subst.into_iter().rev() { dq.push_front(t); }
                            continue;
                        }
                        out.push(tok);
                        continue;
                    }
                }
            }
            if BUILTINS.contains(&name.as_str()) && !self.builtin_disabled.contains(&name) {
                if let Some(bid) = self.id_of(&name) {
                    if tok.hides.contains(&bid) {
                        out.push(tok);
                        continue;
                    }
                }
                let mut bt = ITok::new(self.builtin_token(&name, &tok.tok));
                bt.tok.spliced_before = tok.tok.spliced_before;
                out.push(bt);
                continue;
            }
            out.push(tok);
        }
        Ok(out)
    }

    /// Process conditional directives appearing inside a macro invocation's
    /// argument list (e.g. kernel struct_group members wrapped in #ifdef).
    /// Filters the deque from the invocation '(' through its matching ')':
    /// directive lines are consumed here, tokens in inactive branches dropped.
    fn strip_arg_directives(&self, dq: &mut VecDeque<ITok>) -> Result<(), String> {
        struct FC { parent_active: bool, active: bool, taken: bool, seen_else: bool }
        let toks: Vec<ITok> = dq.drain(..).collect();
        let mut out: Vec<ITok> = Vec::new();
        let mut conds: Vec<FC> = Vec::new();
        let mut depth = 0i32;
        let mut done = false;
        let mut i = 0usize;
        while i < toks.len() {
            if done {
                out.push(toks[i].clone());
                i += 1;
                continue;
            }
            let t = &toks[i];
            if t.tok.at_beg && is_punct_tok(&t.tok, "#") {
                let span = t.tok.span;
                i += 1;
                let mut dir: Vec<ITok> = Vec::new();
                while i < toks.len() && !toks[i].tok.at_beg {
                    dir.push(toks[i].clone());
                    i += 1;
                }
                let dname = dir.first().and_then(|x| ident_of(&x.tok)).map(|s| s.to_string());
                let cur_active = conds.last().map(|c| c.active).unwrap_or(true);
                match dname.as_deref() {
                    Some("ifdef") | Some("ifndef") => {
                        let nm = dir.get(1).and_then(|x| ident_of(&x.tok));
                        let mut v = nm.map(|n| self.is_defined(n)).unwrap_or(false);
                        if dname.as_deref() == Some("ifndef") { v = !v; }
                        let act = cur_active && v;
                        conds.push(FC { parent_active: cur_active, active: act, taken: act, seen_else: false });
                    }
                    Some("if") => {
                        let v = cur_active && self.eval_arg_if(&dir[1.min(dir.len())..]) != 0;
                        conds.push(FC { parent_active: cur_active, active: v, taken: v, seen_else: false });
                    }
                    Some("elif") | Some("elifdef") | Some("elifndef") => {
                        let top = conds.last_mut().ok_or_else(|| self.mirror.error(span, "#elif without matching #if"))?;
                        if top.seen_else {
                            return Err(self.mirror.error(span, "#elif after #else"));
                        }
                        let mut na = false;
                        if top.parent_active && !top.taken {
                            na = match dname.as_deref() {
                                Some("elif") => self.eval_arg_if(&dir[1.min(dir.len())..]) != 0,
                                Some("elifdef") => dir.get(1).and_then(|x| ident_of(&x.tok)).map(|n| self.is_defined(n)).unwrap_or(false),
                                _ => !dir.get(1).and_then(|x| ident_of(&x.tok)).map(|n| self.is_defined(n)).unwrap_or(false),
                            };
                        }
                        top.active = na;
                        if na { top.taken = true; }
                    }
                    Some("else") => {
                        let top = conds.last_mut().ok_or_else(|| self.mirror.error(span, "#else without matching #if"))?;
                        if top.seen_else {
                            return Err(self.mirror.error(span, "#else after #else"));
                        }
                        top.seen_else = true;
                        top.active = top.parent_active && !top.taken;
                        if top.active { top.taken = true; }
                    }
                    Some("endif") => {
                        if conds.pop().is_none() {
                            return Err(self.mirror.error(span, "#endif without matching #if"));
                        }
                    }
                    Some("error") if cur_active => {
                        let text = dir[1.min(dir.len())..].iter().map(|x| x.tok.describe()).collect::<Vec<_>>().join(" ");
                        return Err(self.mirror.error(span, &format!("#error {}", text)));
                    }
                    Some("warning") if cur_active => {
                        let text = dir[1.min(dir.len())..].iter().map(|x| x.tok.describe()).collect::<Vec<_>>().join(" ");
                        eprintln!("{}", self.mirror.warn(span, &text));
                    }
                    _ => {}
                }
                continue;
            }
            if conds.last().map(|c| c.active).unwrap_or(true) {
                if is_punct_tok(&t.tok, "(") {
                    depth += 1;
                } else if is_punct_tok(&t.tok, ")") {
                    depth -= 1;
                    out.push(t.clone());
                    i += 1;
                    if depth == 0 { done = true; }
                    continue;
                }
                out.push(t.clone());
            }
            i += 1;
        }
        *dq = out.into_iter().collect();
        Ok(())
    }

    /// Minimal #if evaluator for directives inside macro arguments:
    /// defined() substitution + numeric object-like macros + C operators.
    fn eval_arg_if(&self, toks: &[ITok]) -> i128 {
        #[derive(Clone, Debug)]
        enum DT { Num(i128), Op(String) }
        let mut v: Vec<DT> = Vec::new();
        let mut i = 0usize;
        while i < toks.len() {
            let t = &toks[i].tok;
            match &t.kind {
                TokKind::Ident(name) if name == "defined" => {
                    i += 1;
                    let mut nm: Option<String> = None;
                    if i < toks.len() && is_punct_tok(&toks[i].tok, "(") {
                        i += 1;
                        if i < toks.len() { nm = ident_of(&toks[i].tok).map(|s| s.to_string()); i += 1; }
                        if i < toks.len() && is_punct_tok(&toks[i].tok, ")") { i += 1; }
                    } else if i < toks.len() {
                        nm = ident_of(&toks[i].tok).map(|s| s.to_string());
                        i += 1;
                    }
                    let val = nm.as_deref().map(|n| self.is_defined(n)).unwrap_or(false);
                    v.push(DT::Num(if val { 1 } else { 0 }));
                }
                TokKind::Ident(name) => {
                    let mut val: i128 = 0;
                    if let Some(def) = self.macros.get(name) {
                        if def.params.is_none() && def.body.len() == 1 {
                            if let TokKind::Number(n) = &def.body[0].kind {
                                val = if n.is_float { n.fval as i128 } else { n.uval as i128 };
                            }
                        }
                    }
                    v.push(DT::Num(val));
                    i += 1;
                }
                TokKind::Number(n) => {
                    v.push(DT::Num(if n.is_float { n.fval as i128 } else { n.uval as i128 }));
                    i += 1;
                }
                TokKind::CharLit { value, .. } => {
                    v.push(DT::Num(*value as i128));
                    i += 1;
                }
                TokKind::Punct(p) => {
                    v.push(DT::Op(p.clone()));
                    i += 1;
                }
                _ => { i += 1; }
            }
        }
        fn peek(v: &[DT], pos: usize) -> Option<&str> {
            match v.get(pos) { Some(DT::Op(s)) => Some(s.as_str()), _ => None }
        }
        fn parse_expr(v: &[DT], pos: &mut usize) -> i128 {
            let c = parse_or(v, pos);
            if peek(v, *pos) == Some("?") {
                *pos += 1;
                let a = parse_expr(v, pos);
                if peek(v, *pos) == Some(":") { *pos += 1; }
                let b = parse_expr(v, pos);
                return if c != 0 { a } else { b };
            }
            c
        }
        fn parse_or(v: &[DT], pos: &mut usize) -> i128 {
            let mut l = parse_and(v, pos);
            while peek(v, *pos) == Some("||") { *pos += 1; let r = parse_and(v, pos); l = if l != 0 || r != 0 { 1 } else { 0 }; }
            l
        }
        fn parse_and(v: &[DT], pos: &mut usize) -> i128 {
            let mut l = parse_bitor(v, pos);
            while peek(v, *pos) == Some("&&") { *pos += 1; let r = parse_bitor(v, pos); l = if l != 0 && r != 0 { 1 } else { 0 }; }
            l
        }
        fn parse_bitor(v: &[DT], pos: &mut usize) -> i128 {
            let mut l = parse_bitand(v, pos);
            while peek(v, *pos) == Some("|") { *pos += 1; let r = parse_bitand(v, pos); l |= r; }
            l
        }
        fn parse_bitand(v: &[DT], pos: &mut usize) -> i128 {
            let mut l = parse_cmp(v, pos);
            while peek(v, *pos) == Some("&") { *pos += 1; let r = parse_cmp(v, pos); l &= r; }
            l
        }
        fn parse_cmp(v: &[DT], pos: &mut usize) -> i128 {
            let mut l = parse_shift(v, pos);
            loop {
                let op = match peek(v, *pos) { Some(s) => s.to_string(), None => break };
                if !["==", "!=", "<=", ">=", "<", ">"].contains(&op.as_str()) { break; }
                *pos += 1;
                let r = parse_shift(v, pos);
                l = match op.as_str() {
                    "==" => (l == r) as i128, "!=" => (l != r) as i128,
                    "<=" => (l <= r) as i128, ">=" => (l >= r) as i128,
                    "<" => (l < r) as i128, _ => (l > r) as i128,
                };
            }
            l
        }
        fn parse_shift(v: &[DT], pos: &mut usize) -> i128 {
            let mut l = parse_add(v, pos);
            loop {
                match peek(v, *pos) {
                    Some("<<") => { *pos += 1; let r = parse_add(v, pos); l <<= r; }
                    Some(">>") => { *pos += 1; let r = parse_add(v, pos); l >>= r; }
                    _ => break,
                }
            }
            l
        }
        fn parse_add(v: &[DT], pos: &mut usize) -> i128 {
            let mut l = parse_mul(v, pos);
            loop {
                match peek(v, *pos) {
                    Some("+") => { *pos += 1; l += parse_mul(v, pos); }
                    Some("-") => { *pos += 1; l -= parse_mul(v, pos); }
                    _ => break,
                }
            }
            l
        }
        fn parse_mul(v: &[DT], pos: &mut usize) -> i128 {
            let mut l = parse_unary(v, pos);
            loop {
                match peek(v, *pos) {
                    Some("*") => { *pos += 1; l *= parse_unary(v, pos); }
                    Some("/") => { *pos += 1; let r = parse_unary(v, pos); l = if r == 0 { 0 } else { l / r }; }
                    Some("%") => { *pos += 1; let r = parse_unary(v, pos); l = if r == 0 { 0 } else { l % r }; }
                    _ => break,
                }
            }
            l
        }
        fn parse_unary(v: &[DT], pos: &mut usize) -> i128 {
            match peek(v, *pos) {
                Some("!") => { *pos += 1; if parse_unary(v, pos) == 0 { 1 } else { 0 } }
                Some("~") => { *pos += 1; !parse_unary(v, pos) }
                Some("-") => { *pos += 1; -parse_unary(v, pos) }
                Some("+") => { *pos += 1; parse_unary(v, pos) }
                _ => parse_primary(v, pos),
            }
        }
        fn parse_primary(v: &[DT], pos: &mut usize) -> i128 {
            match v.get(*pos) {
                Some(DT::Num(n)) => { let x = *n; *pos += 1; x }
                Some(DT::Op(s)) if s == "(" => {
                    *pos += 1;
                    let x = parse_expr(v, pos);
                    if peek(v, *pos) == Some(")") { *pos += 1; }
                    x
                }
                _ => { *pos += 1; 0 }
            }
        }
        let mut pos = 0usize;
        parse_expr(&v, &mut pos)
    }

    fn parse_defined_operand(&self, dq: &mut VecDeque<ITok>, span: Span) -> Result<String, String> {
        let first = dq.pop_front()
            .ok_or_else(|| self.mirror.error(span, "missing macro name after defined"))?;
        if is_punct_tok(&first.tok, "(") {
            let inner = dq.pop_front()
                .ok_or_else(|| self.mirror.error(span, "missing macro name after defined"))?;
            let name = ident_of(&inner.tok)
                .ok_or_else(|| self.mirror.error(span, "missing macro name after defined"))?
                .to_string();
            match dq.pop_front() {
                Some(t) if is_punct_tok(&t.tok, ")") => {}
                _ => return Err(self.mirror.error(span, "missing closing paren after defined macro name")),
            }
            Ok(name)
        } else {
            ident_of(&first.tok)
                .map(|s| s.to_string())
                .ok_or_else(|| self.mirror.error(span, "missing macro name after defined"))
        }
    }

    fn subst_object(&self, def: &MacroDef, inv: &ITok) -> Vec<ITok> {
        let inv_span = inv.tok.span;
        let hides = hides_with(inv.hides.clone(), def.id);
        let mut v: Vec<ITok> = def.body.iter().map(|bt| {
            let mut t = ITok {
                tok: Token::new(bt.kind.clone(), inv_span, false, bt.has_space),
                hides: hides.clone(),
                marker: false,
                var_marker: false,
            };
            t.tok.has_space = bt.has_space;
            t
        }).collect();
        if let Some(first) = v.first_mut() {
            first.tok.at_beg = inv.tok.at_beg;
            first.tok.has_space = inv.tok.has_space;
            first.tok.spliced_before = inv.tok.spliced_before;
        }
        v
    }

    fn subst_function(
        &self,
        def: &MacroDef,
        inv: &ITok,
        open: &ITok,
        close: &ITok,
        raw_args: Vec<Vec<ITok>>,
        in_if: bool,
        if_ctx: Option<&IfCtx>,
    ) -> Result<Vec<ITok>, String> {
        let params: Vec<String> = def.params.clone().unwrap_or_default();
        let inv_span = inv.tok.span;
        let inv_name = ident_of(&inv.tok).unwrap_or("").to_string();

        // Map raw arguments onto parameters / variadic slots.
        let empty_call = raw_args.len() == 1 && raw_args[0].is_empty();
        let mut pos_raw: HashMap<String, Vec<ITok>> = HashMap::new();
        let mut var_raw: Vec<Vec<ITok>> = Vec::new();
        if def.variadic.is_none() {
            if raw_args.len() > params.len()
                && !(empty_call && params.is_empty())
            {
                return Err(self.mirror.error(inv_span,
                    &format!("too many arguments to macro \"{}\"", inv_name)));
            }
            for (idx, pname) in params.iter().enumerate() {
                pos_raw.insert(pname.clone(),
                    raw_args.get(idx).cloned().unwrap_or_default());
            }
        } else if raw_args.len() <= params.len() {
            for (idx, pname) in params.iter().enumerate() {
                pos_raw.insert(pname.clone(),
                    raw_args.get(idx).cloned().unwrap_or_default());
            }
        } else {
            for (idx, pname) in params.iter().enumerate() {
                pos_raw.insert(pname.clone(), raw_args[idx].clone());
            }
            var_raw = raw_args[params.len()..].to_vec();
        }

        // Prescan (fully macro-expand) arguments that will be substituted
        // in ordinary (non-#/##) positions.
        let mut pos_exp: HashMap<String, Vec<ITok>> = HashMap::new();
        for pname in &params {
            let raw = pos_raw.get(pname).cloned().unwrap_or_default();
            pos_exp.insert(pname.clone(), self.expand_itoks(raw, in_if, if_ctx)?);
        }
        let mut var_exp: Vec<Vec<ITok>> = Vec::new();
        for a in &var_raw {
            var_exp.push(self.expand_itoks(a.clone(), in_if, if_ctx)?);
        }

        let base_hides = hides_with(hides_intersect(&inv.hides, &close.hides), def.id);
        let _ = open;
        let mut subst: Vec<ITok> = Vec::new();
        let body = &def.body;
        let mut i = 0usize;
        while i < body.len() {
            let bt = &body[i];
            // Stringification: # param
            if is_hash_tok(bt) && i + 1 < body.len() {
                if let Some(pname) = ident_of(&body[i + 1]) {
                    let pname = pname.to_string();
                    let is_var = def.variadic.as_deref() == Some(pname.as_str());
                    let is_param = params.contains(&pname);
                    if is_var || is_param {
                        let bytes = if is_var {
                            let mut out = Vec::new();
                            for (idx, a) in var_raw.iter().enumerate() {
                                if idx > 0 { out.extend_from_slice(b", "); }
                                out.extend_from_slice(&stringify_itoks(a));
                            }
                            out
                        } else {
                            stringify_itoks(&pos_raw.get(&pname).cloned().unwrap_or_default())
                        };
                        let tok = Token::new(
                            TokKind::StringLit { bytes, kind: CharKind::Plain },
                            inv_span, false, bt.has_space);
                        subst.push(ITok { tok, hides: base_hides.clone(), marker: false, var_marker: false });
                        i += 2;
                        continue;
                    }
                }
            }
            // Parameter / variadic substitution
            if let Some(pname) = ident_of(bt) {
                let pname = pname.to_string();
                let is_var = def.variadic.as_deref() == Some(pname.as_str());
                let is_param = params.contains(&pname);
                if is_var || is_param {
                    let prev_hh = i > 0 && is_hh_tok(&body[i - 1]);
                    let next_hh = i + 1 < body.len() && is_hh_tok(&body[i + 1]);
                    let use_raw = prev_hh || next_hh;
                    let mut toks_vec: Vec<ITok> = if is_var {
                        if use_raw { join_variadic(&var_raw, inv_span) } else { join_variadic(&var_exp, inv_span) }
                    } else if use_raw {
                        pos_raw.get(&pname).cloned().unwrap_or_default()
                    } else {
                        pos_exp.get(&pname).cloned().unwrap_or_default()
                    };
                    if toks_vec.is_empty() {
                        if use_raw {
                            subst.push(ITok::placemarker(inv_span, is_var));
                        }
                    } else {
                        for (ti, t) in toks_vec.iter_mut().enumerate() {
                            if !t.marker {
                                t.tok.span = inv_span;
                                t.tok.at_beg = false;
                                // Whitespace before a substituted parameter is
                                // governed by its position in the macro
                                // replacement list (GCC stringize semantics:
                                // `#define R(x) ".quad " #x` / `.quad sym`).
                                if ti == 0 && !use_raw {
                                    t.tok.has_space = bt.has_space;
                                }
                            }
                        }
                        subst.extend(toks_vec);
                    }
                    i += 1;
                    continue;
                }
            }
            // Ordinary body token (including ##).
            subst.push(ITok {
                tok: Token::new(bt.kind.clone(), inv_span, false, bt.has_space),
                hides: base_hides.clone(),
                marker: false,
                var_marker: false,
            });
            i += 1;
        }
        let mut pasted = self.paste_process(subst);
        if let Some(first) = pasted.first_mut() {
            first.tok.at_beg = inv.tok.at_beg;
            first.tok.has_space = inv.tok.has_space;
            first.tok.spliced_before = inv.tok.spliced_before;
        }
        Ok(pasted)
    }

    fn paste_process(&self, input: Vec<ITok>) -> Vec<ITok> {
        let mut dq: VecDeque<ITok> = input.into_iter().collect();
        let mut out: Vec<ITok> = Vec::new();
        while let Some(t) = dq.pop_front() {
            if is_hh_tok(&t.tok) && !t.marker {
                let lhs = out.pop().unwrap_or_else(|| ITok::placemarker(t.tok.span, false));
                let rhs = dq.pop_front().unwrap_or_else(|| ITok::placemarker(t.tok.span, false));
                if is_punct_tok(&lhs.tok, ",") && rhs.marker && rhs.var_marker {
                    continue; // GNU , ## __VA_ARGS__ with empty variadic: drop comma
                }
                out.extend(self.paste_two(lhs, rhs));
            } else {
                out.push(t);
            }
        }
        out.into_iter().filter(|t| !t.marker).collect()
    }

    fn paste_two(&self, lhs: ITok, rhs: ITok) -> Vec<ITok> {
        if lhs.marker && rhs.marker { return vec![lhs]; }
        if lhs.marker { return vec![rhs]; }
        if rhs.marker { return vec![lhs]; }
        let concat = format!("{}{}", spell(&lhs.tok), spell(&rhs.tok));
        let toks = tokenize_lenient(&concat, lhs.tok.span.file, &self.mirror);
        let hides = hides_intersect(&lhs.hides, &rhs.hides);
        if toks.len() == 1 {
            let tk = &toks[0];
            vec![ITok {
                tok: Token::new(tk.kind.clone(), lhs.tok.span, lhs.tok.at_beg, lhs.tok.has_space),
                hides, marker: false, var_marker: false,
            }]
        } else if toks.is_empty() {
            vec![lhs, rhs]
        } else {
            toks.iter().map(|tk| ITok {
                tok: Token::new(tk.kind.clone(), lhs.tok.span, false, tk.has_space),
                hides: hides.clone(), marker: false, var_marker: false,
            }).collect()
        }
    }

    // -- #if evaluation ------------------------------------------------------

    fn eval_if_itoks(
        &mut self,
        itoks: Vec<ITok>,
        span: Span,
        frame: &FrameState,
    ) -> Result<bool, String> {
        let ctx = IfCtx { dir: frame.dir.clone(), chain: frame.chain };
        let expanded = self.expand_itoks(itoks, true, Some(&ctx))?;
        let toks: Vec<Token> = expanded.into_iter().filter(|t| !t.marker).map(|t| t.tok).collect();
        if toks.is_empty() {
            return Err(self.mirror.error(span, "missing expression"));
        }
        let mut parser = IfParser { toks, pos: 0, warns: Vec::new(), err: None };
        let v = parser.parse_expr(true);
        if parser.pos < parser.toks.len() && parser.err.is_none() {
            let sp = parser.toks[parser.pos].span;
            parser.err = Some((sp, "extra tokens after expression".to_string()));
        }
        if let Some((sp, msg)) = parser.err {
            return Err(self.mirror.error(sp, &msg));
        }
        if !parser.warns.is_empty() {
            if self.opts.warnings_as_errors {
                let (sp, msg) = parser.warns[0].clone();
                return Err(self.mirror.error(sp, &msg));
            }
            for (sp, msg) in &parser.warns {
                let w = self.mirror.warn(*sp, msg);
                self.warnings.push(w);
            }
        }
        Ok(v.truthy())
    }

    // -- include search ------------------------------------------------------

    fn unified_dirs(&self) -> Vec<PathBuf> {
        let mut v = self.opts.quote_dirs.clone();
        v.extend(self.opts.include_dirs.iter().cloned());
        // Our internal headers (stddef/stdatomic substitutes) come before
        // the system/gcc-internal dirs, like GCC's own internal dir.
        if let Some(i) = &self.opts.internal_include {
            v.push(i.clone());
        }
        if !self.opts.nostdinc {
            v.extend(self.opts.system_dirs.iter().cloned());
        }
        v
    }

    fn find_include(
        &self,
        quote: bool,
        name: &str,
        cur_dir: &Path,
        cur_chain: ChainPos,
        is_next: bool,
    ) -> Option<FoundFile> {
        let p = Path::new(name);
        if p.is_absolute() {
            if p.is_file() {
                return Some(FoundFile {
                    path: p.to_path_buf(),
                    display: name.to_string(),
                    chain: ChainPos::Direct,
                });
            }
            return None;
        }
        let unified = self.unified_dirs();
        let qlen = self.opts.quote_dirs.len();
        if is_next {
            let start = match cur_chain {
                ChainPos::InS(idx) => idx + 1,
                _ => 0,
            };
            for idx in start..unified.len() {
                let cand = unified[idx].join(name);
                if cand.is_file() {
                    return Some(FoundFile {
                        display: join_display(&unified[idx], name),
                        path: cand,
                        chain: ChainPos::InS(idx),
                    });
                }
            }
            return None;
        }
        if quote {
            let cand = cur_dir.join(name);
            if cand.is_file() {
                return Some(FoundFile {
                    display: join_display(cur_dir, name),
                    path: cand,
                    chain: ChainPos::CurrentDir,
                });
            }
            for (idx, dir) in unified.iter().enumerate() {
                let cand = dir.join(name);
                if cand.is_file() {
                    return Some(FoundFile {
                        display: join_display(dir, name),
                        path: cand,
                        chain: ChainPos::InS(idx),
                    });
                }
            }
            None
        } else {
            for idx in qlen..unified.len() {
                let cand = unified[idx].join(name);
                if cand.is_file() {
                    return Some(FoundFile {
                        display: join_display(&unified[idx], name),
                        path: cand,
                        chain: ChainPos::InS(idx),
                    });
                }
            }
            None
        }
    }

    fn resolve_aux(
        &self,
        p: &Path,
        main_dir: &Path,
    ) -> Result<(PathBuf, String, ChainPos), String> {
        if p.is_absolute() {
            if p.is_file() {
                return Ok((p.to_path_buf(), p.to_string_lossy().into_owned(), ChainPos::Direct));
            }
            return Err(format!("{}: fatal error: No such file or directory", p.display()));
        }
        if p.is_file() {
            return Ok((p.to_path_buf(), p.to_string_lossy().into_owned(), ChainPos::Direct));
        }
        if !main_dir.as_os_str().is_empty() {
            let cand = main_dir.join(p);
            if cand.is_file() {
                return Ok((cand.clone(), join_display(main_dir, &p.to_string_lossy()),
                    ChainPos::CurrentDir));
            }
        }
        let unified = self.unified_dirs();
        let name = p.to_string_lossy().into_owned();
        for (idx, dir) in unified.iter().enumerate() {
            let cand = dir.join(p);
            if cand.is_file() {
                return Ok((cand, join_display(dir, &name), ChainPos::InS(idx)));
            }
        }
        Err(format!("{}: fatal error: No such file or directory", p.display()))
    }

    // -- file processing -----------------------------------------------------

    fn run(
        &mut self,
        main_display: String,
        text: &str,
        is_file: bool,
        main_dir: PathBuf,
        caller: &mut SourceMap,
    ) -> Result<PreprocResult, String> {
        self.record_include(&main_display);
        self.process_imacros(&main_dir.clone(), caller)?;

        let mut out: Vec<Token> = Vec::new();
        // -include files: tokens prepended, as if included at top of main file.
        for p in self.opts.includes_first.clone() {
            let (path, disp, chain) = self.resolve_aux(&p, &main_dir)?;
            self.process_file_path(&path, &disp, chain, caller, &mut out)?;
        }

        let file_id = self.add_file_sync(&main_display, caller);
        self.process_text(text, &main_display, file_id,
            if is_file { Some(PathBuf::from(&main_display)) } else { None },
            &main_dir,
            if is_file { ChainPos::Main } else { ChainPos::Stdin },
            caller, &mut out)?;

        // Append EOF token like a lexer would (parser tolerant either way).
        out.push(Token::new(TokKind::Eof, Span::dummy(), false, false));
        Ok(PreprocResult {
            tokens: out,
            includes: self.includes.clone(),
            warnings: std::mem::take(&mut self.warnings),
        })
    }

    fn process_imacros(
        &mut self,
        main_dir: &Path,
        caller: &mut SourceMap,
    ) -> Result<(), String> {
        let mut sink: Vec<Token> = Vec::new();
        for p in self.opts.imacros.clone() {
            let (path, disp, chain) = self.resolve_aux(&p, main_dir)?;
            self.process_file_path(&path, &disp, chain, caller, &mut sink)?;
        }
        self.apply_undefs();
        Ok(())
    }

    fn process_file_path(
        &mut self,
        fs_path: &Path,
        display: &str,
        chain: ChainPos,
        caller: &mut SourceMap,
        out: &mut Vec<Token>,
    ) -> Result<(), String> {
        if self.depth >= MAX_INCLUDE_DEPTH {
            return Err(format!("{}: error: #include nested too deeply", display));
        }
        let key = file_key(fs_path, display);
        if self.pragma_once.contains(&key) {
            return Ok(());
        }
        let bytes = std::fs::read(fs_path).map_err(|e| {
            if e.kind() == std::io::ErrorKind::NotFound {
                format!("{}: fatal error: No such file or directory", display)
            } else {
                format!("{}: fatal error: {}", display, e)
            }
        })?;
        let text = crate::lexer::decode_source_bytes(&bytes);
        self.record_include(display);
        let file_id = self.add_file_sync(display, caller);
        let dir = fs_path.parent().map(|p| p.to_path_buf()).unwrap_or_default();
        self.depth += 1;
        let r = self.process_text(&text, display, file_id, Some(fs_path.to_path_buf()),
            &dir, chain, caller, out);
        self.depth -= 1;
        r
    }

    fn process_text(
        &mut self,
        text: &str,
        display: &str,
        file_id: u32,
        fs_path: Option<PathBuf>,
        dir: &Path,
        chain: ChainPos,
        caller: &mut SourceMap,
        out: &mut Vec<Token>,
    ) -> Result<(), String> {
        let toks = tokenize_strict_asm(text, file_id, &self.mirror.clone(), self.opts.assembly, self.opts.hash_comment, self.opts.dollar_ident)?;
        let toks: Vec<Token> = toks.into_iter()
            .filter(|t| !matches!(t.kind, TokKind::Eof))
            .collect();
        let frame = FrameState {
            dir: dir.to_path_buf(),
            display: display.to_string(),
            fs_path,
            chain,
            line_offset: 0,
            file_override: None,
            conds: Vec::new(),
        };
        self.process_tokens(toks, frame, caller, out)
    }

    /// True if the segment ends inside a function-like macro invocation
    /// (its argument list is not yet closed).
    fn seg_has_incomplete_macro_call(&self, seg: &[Token]) -> bool {
        let mut i = 0usize;
        while i < seg.len() {
            if let Some(name) = ident_of(&seg[i]) {
                let is_fn_macro = self.macros.get(name).map(|d| d.params.is_some()).unwrap_or(false);
                if is_fn_macro && i + 1 < seg.len() && is_punct_tok(&seg[i + 1], "(") {
                    let mut depth = 1i32;
                    let mut j = i + 2;
                    while j < seg.len() && depth > 0 {
                        if is_punct_tok(&seg[j], "(") { depth += 1; }
                        else if is_punct_tok(&seg[j], ")") { depth -= 1; }
                        j += 1;
                    }
                    if depth > 0 {
                        return true;
                    }
                    i = j;
                    continue;
                }
            }
            i += 1;
        }
        false
    }

    fn process_tokens(
        &mut self,
        toks: Vec<Token>,
        mut frame: FrameState,
        caller: &mut SourceMap,
        out: &mut Vec<Token>,
    ) -> Result<(), String> {
        // Accumulate non-directive tokens into a segment for expansion.
        // Directive lines normally flush the segment, EXCEPT directives found
        // while parenthesis depth is open (inside a macro invocation's
        // argument list or a parenthesized expression, e.g. kernel
        // struct_group members guarded by #ifdef, or conditionals in the
        // middle of an expression): those are processed through the file
        // frame inline (updating conditional state, dropping inactive-branch
        // tokens) without flushing the segment.
        let mut seg: Vec<Token> = Vec::new();
        let mut seg_depth: i32 = 0;
        let mut pos = 0usize;
        while pos < toks.len() {
            let t = &toks[pos];
            if t.at_beg && is_hash_tok(t) {
                if seg_depth > 0 {
                    let hash_raw_span = t.span;
                    let hash_eff_span = frame.adjust(t.span);
                    let mut end = pos + 1;
                    while end < toks.len() && !toks[end].at_beg {
                        end += 1;
                    }
                    let directive: Vec<Token> = toks[pos + 1..end].to_vec();
                    // Macro-changing directives must take effect at their
                    // point in the token stream: if the pending segment has
                    // no incomplete macro invocation, flush (expand) it
                    // before applying the directive, else a later #undef
                    // would retroactively undefine macros used earlier in
                    // the segment (va-arg-22.c: foo(21 <define> D(n)... <undef>)).
                    let macro_changing = directive.first().and_then(ident_of)
                        .map(|w| w == "define" || w == "undef").unwrap_or(false);
                    if macro_changing && !seg.is_empty() && !self.seg_has_incomplete_macro_call(&seg) {
                        let seg_toks: Vec<Token> = std::mem::take(&mut seg);
                        if frame.active() {
                            let itoks: Vec<ITok> = seg_toks.iter().map(|tk| {
                                let mut nt = tk.clone();
                                nt.span = frame.adjust(tk.span);
                                ITok::new(nt)
                            }).collect();
                            let expanded = self.expand_itoks(itoks, false, None)?;
                            for it in expanded {
                                if !it.marker {
                                    out.push(it.tok);
                                }
                            }
                        }
                        seg_depth = 0;
                    }
                    pos = end;
                    let mut tmp_out: Vec<Token> = Vec::new();
                    self.handle_directive(directive, hash_raw_span, hash_eff_span, &mut frame, caller, &mut tmp_out)?;
                    seg.extend(tmp_out);
                    continue;
                }
                if !seg.is_empty() {
                    let seg_toks: Vec<Token> = std::mem::take(&mut seg);
                    if frame.active() {
                        let itoks: Vec<ITok> = seg_toks.iter().map(|tk| {
                            let mut nt = tk.clone();
                            nt.span = frame.adjust(tk.span);
                            ITok::new(nt)
                        }).collect();
                        let expanded = self.expand_itoks(itoks, false, None)?;
                        for it in expanded {
                            if !it.marker {
                                out.push(it.tok);
                            }
                        }
                    }
                }
                let hash_raw_span = t.span;
                let hash_eff_span = frame.adjust(t.span);
                let mut end = pos + 1;
                while end < toks.len() && !toks[end].at_beg {
                    end += 1;
                }
                let directive: Vec<Token> = toks[pos + 1..end].to_vec();
                pos = end;
                self.handle_directive(directive, hash_raw_span, hash_eff_span, &mut frame, caller, out)?;
                continue;
            }
            if frame.active() {
                if is_punct_tok(t, "(") {
                    seg_depth += 1;
                } else if is_punct_tok(t, ")") && seg_depth > 0 {
                    seg_depth -= 1;
                }
                seg.push(t.clone());
            }
            pos += 1;
        }
        if !seg.is_empty() {
            let itoks: Vec<ITok> = seg.iter().map(|tk| {
                let mut nt = tk.clone();
                nt.span = frame.adjust(tk.span);
                ITok::new(nt)
            }).collect();
            let expanded = self.expand_itoks(itoks, false, None)?;
            for it in expanded {
                if !it.marker {
                    out.push(it.tok);
                }
            }
        }
        if let Some(cond) = frame.conds.first() {
            return Err(self.mirror.error(cond.span, "unterminated #if"));
        }
        Ok(())
    }

    fn handle_directive(
        &mut self,
        directive: Vec<Token>,
        hash_raw_span: Span,
        hash_eff_span: Span,
        frame: &mut FrameState,
        caller: &mut SourceMap,
        out: &mut Vec<Token>,
    ) -> Result<(), String> {
        if directive.is_empty() {
            return Ok(()); // null directive
        }
        let first = &directive[0];
        // Numeric directive: # line "file" flags  (like #line)
        if matches!(first.kind, TokKind::Number(_)) {
            if frame.active() {
                self.apply_line_directive(&directive, hash_raw_span, frame, caller);
            }
            return Ok(());
        }
        let Some(dname) = ident_of(first).map(|s| s.to_string()) else {
            if frame.active() {
                return Err(self.mirror.error(hash_eff_span, "invalid preprocessing directive"));
            }
            return Ok(());
        };
        let rest: Vec<Token> = directive[1..].to_vec();
        match dname.as_str() {
            "if" | "ifdef" | "ifndef" => {
                let parent_active = frame.active();
                let cond_val = if parent_active {
                    match dname.as_str() {
                        "if" => {
                            let itoks = tokens_to_itoks(&rest, frame);
                            self.eval_if_itoks(itoks, hash_eff_span, frame)?
                        }
                        "ifdef" => self.cond_defined_name(&rest, hash_eff_span)?,
                        _ => !self.cond_defined_name(&rest, hash_eff_span)?,
                    }
                } else {
                    false
                };
                frame.conds.push(CondFrame {
                    parent_active,
                    active: parent_active && cond_val,
                    taken: parent_active && cond_val,
                    seen_else: false,
                    span: hash_eff_span,
                });
                Ok(())
            }
            "elif" | "elifdef" | "elifndef" => {
                let (parent_active, taken, seen_else) = match frame.conds.last() {
                    Some(c) => (c.parent_active, c.taken, c.seen_else),
                    None => return Err(self.mirror.error(hash_eff_span,
                        &format!("#{} without matching #if", dname))),
                };
                if seen_else {
                    return Err(self.mirror.error(hash_eff_span,
                        &format!("#{} after #else", dname)));
                }
                let mut new_active = false;
                if parent_active && !taken {
                    new_active = match dname.as_str() {
                        "elif" => {
                            let itoks = tokens_to_itoks(&rest, frame);
                            self.eval_if_itoks(itoks, hash_eff_span, frame)?
                        }
                        "elifdef" => self.cond_defined_name(&rest, hash_eff_span)?,
                        _ => !self.cond_defined_name(&rest, hash_eff_span)?,
                    };
                }
                if let Some(top) = frame.conds.last_mut() {
                    top.active = new_active;
                    if new_active { top.taken = true; }
                }
                Ok(())
            }
            "else" => {
                let top = frame.conds.last_mut()
                    .ok_or_else(|| self.mirror.error(hash_eff_span, "#else without matching #if"))?;
                if top.seen_else {
                    return Err(self.mirror.error(hash_eff_span, "#else after #else"));
                }
                top.seen_else = true;
                top.active = top.parent_active && !top.taken;
                if top.active { top.taken = true; }
                Ok(())
            }
            "endif" => {
                if frame.conds.pop().is_none() {
                    return Err(self.mirror.error(hash_eff_span, "#endif without matching #if"));
                }
                Ok(())
            }
            "ident" | "sccs" | "assert" | "unassert" => Ok(()),
            _ => {
                if !frame.active() {
                    return Ok(());
                }
                match dname.as_str() {
                    "define" => self.do_define(&rest, hash_eff_span),
                    "undef" => {
                        let name = rest.first().and_then(ident_of)
                            .ok_or_else(|| self.mirror.error(hash_eff_span, "missing macro name after #undef"))?
                            .to_string();
                        self.macros.remove(&name);
                        if BUILTINS.contains(&name.as_str()) {
                            self.builtin_disabled.insert(name);
                        }
                        Ok(())
                    }
                    "include" => self.do_include(&rest, false, hash_eff_span, frame, caller, out),
                    "include_next" => self.do_include(&rest, true, hash_eff_span, frame, caller, out),
                    "error" => {
                        let text = spell_token_slice(&rest);
                        let msg = if text.is_empty() { "#error".to_string() } else { format!("#error {}", text) };
                        Err(self.mirror.error(hash_eff_span, &msg))
                    }
                    "warning" => {
                        let text = spell_token_slice(&rest);
                        let msg = format!("#warning{}", if text.is_empty() { "".to_string() } else { format!(" {}", text) });
                        if self.opts.warnings_as_errors {
                            Err(self.mirror.error(hash_eff_span, &msg))
                        } else {
                            self.warnings.push(self.mirror.warn(hash_eff_span, &msg));
                            Ok(())
                        }
                    }
                    "pragma" => {
                        if let Some(w) = rest.first().and_then(ident_of) {
                            if w == "once" {
                                if let Some(p) = &frame.fs_path {
                                    let key = file_key(p, &frame.display);
                                    self.pragma_once.insert(key);
                                }
                            } else if w == "push_macro" || w == "pop_macro" {
                                let mname = rest.iter().find_map(|t| match &t.kind {
                                    crate::token::TokKind::StringLit { bytes, .. } => Some(String::from_utf8_lossy(bytes).into_owned()),
                                    _ => None,
                                });
                                if let Some(mname) = mname {
                                    if w == "push_macro" {
                                        let cur = self.macros.get(&mname).cloned();
                                        self.macro_stacks.entry(mname).or_default().push(cur);
                                    } else if let Some(stack) = self.macro_stacks.get_mut(&mname) {
                                        match stack.pop() {
                                            Some(Some(def)) => { self.macros.insert(mname, def); }
                                            Some(None) => { self.macros.remove(&mname); }
                                            None => {}
                                        }
                                    }
                                }
                            }
                        }
                        Ok(())
                    }
                    "line" => {
                        let itoks = tokens_to_itoks(&rest, frame);
                        let expanded = self.expand_itoks(itoks, false, None)?;
                        let etoks: Vec<Token> = expanded.into_iter().filter(|t| !t.marker)
                            .map(|t| t.tok).collect();
                        self.apply_line_tokens(&etoks, hash_raw_span, frame, caller);
                        Ok(())
                    }
                    _ => {
                        if self.opts.assembly {
                            // `# Setup stack`-style comments inside assembly
                            // macro bodies: not directives in assembly mode.
                            Ok(())
                        } else {
                            Err(self.mirror.error(hash_eff_span,
                                &format!("invalid preprocessing directive #{}", dname)))
                        }
                    }
                }
            }
        }
    }

    fn cond_defined_name(&mut self, rest: &[Token], span: Span) -> Result<bool, String> {
        let name = rest.first().and_then(ident_of)
            .ok_or_else(|| self.mirror.error(span, "missing macro name"))?;
        Ok(self.is_defined(name))
    }

    fn apply_line_directive(
        &mut self,
        directive: &[Token],
        hash_raw_span: Span,
        frame: &mut FrameState,
        caller: &mut SourceMap,
    ) {
        self.apply_line_tokens(directive, hash_raw_span, frame, caller);
    }

    fn apply_line_tokens(
        &mut self,
        toks: &[Token],
        hash_raw_span: Span,
        frame: &mut FrameState,
        caller: &mut SourceMap,
    ) {
        let Some(first) = toks.first() else { return };
        let line_no: u64 = match &first.kind {
            TokKind::Number(n) => n.uval as u64,
            _ => return,
        };
        frame.line_offset = line_no as i64 - (hash_raw_span.line as i64 + 1);
        if let Some(second) = toks.get(1) {
            if let TokKind::StringLit { bytes, .. } = &second.kind {
                let name = String::from_utf8_lossy(bytes).into_owned();
                let id = self.add_file_sync(&name, caller);
                frame.file_override = Some(id);
            }
        }
    }

    fn do_define(&mut self, rest: &[Token], span: Span) -> Result<(), String> {
        let name_tok = rest.first()
            .ok_or_else(|| self.mirror.error(span, "missing macro name after #define"))?;
        let name = ident_of(name_tok)
            .ok_or_else(|| self.mirror.error(span, "macro name must be an identifier"))?
            .to_string();
        // Function-like only if '(' immediately follows the name (no space).
        if rest.len() >= 2 && is_punct_tok(&rest[1], "(") && !rest[1].has_space && !rest[1].at_beg {
            let mut params: Vec<String> = Vec::new();
            let mut variadic: Option<String> = None;
            let mut idx = 2usize;
            if idx < rest.len() && is_punct_tok(&rest[idx], ")") {
                idx += 1;
            } else {
                loop {
                    let t = rest.get(idx)
                        .ok_or_else(|| self.mirror.error(span, "unterminated macro parameter list"))?;
                    if is_punct_tok(t, "...") {
                        variadic = Some("__VA_ARGS__".to_string());
                        idx += 1;
                    } else if let Some(pname) = ident_of(t) {
                        let pname = pname.to_string();
                        if idx + 1 < rest.len() && is_punct_tok(&rest[idx + 1], "...") {
                            variadic = Some(pname);
                            idx += 2;
                        } else {
                            params.push(pname);
                            idx += 1;
                        }
                    } else {
                        return Err(self.mirror.error(span, "expected macro parameter name"));
                    }
                    match rest.get(idx) {
                        Some(t) if is_punct_tok(t, ")") => { idx += 1; break; }
                        Some(t) if is_punct_tok(t, ",") => { idx += 1; continue; }
                        _ => return Err(self.mirror.error(span, "expected ',' or ')' in macro parameter list")),
                    }
                }
            }
            let body: Vec<Token> = rest[idx..].to_vec();
            self.insert_macro(&name, Some(params), variadic, body, span, true)
        } else {
            let body: Vec<Token> = rest[1..].to_vec();
            self.insert_macro(&name, None, None, body, span, true)
        }
    }

    fn do_include(
        &mut self,
        rest: &[Token],
        is_next: bool,
        span: Span,
        frame: &mut FrameState,
        caller: &mut SourceMap,
        out: &mut Vec<Token>,
    ) -> Result<(), String> {
        let itoks = tokens_to_itoks(rest, frame);
        let direct: Vec<Token> = itoks.iter().map(|t| t.tok.clone()).collect();
        let header = match header_from_token_slice(&direct) {
            Some(h) => Some(h),
            None => {
                let expanded = self.expand_itoks(itoks, false, None)?;
                let etoks: Vec<Token> = expanded.into_iter().filter(|t| !t.marker)
                    .map(|t| t.tok).collect();
                header_from_token_slice(&etoks)
            }
        };
        let (quote, name) = header
            .ok_or_else(|| self.mirror.error(span, "missing header name after #include"))?;
        let dir = frame.dir.clone();
        let chain = frame.chain;
        let found = self.find_include(quote, &name, &dir, chain, is_next)
            .ok_or_else(|| self.mirror.error(span, &format!("{}: No such file or directory", name)))?;
        self.process_file_path(&found.path, &found.display, found.chain, caller, out)
    }
}

fn tokens_to_itoks(toks: &[Token], frame: &FrameState) -> Vec<ITok> {
    toks.iter().map(|tk| {
        let mut nt = tk.clone();
        nt.span = frame.adjust(tk.span);
        ITok::new(nt)
    }).collect()
}

fn header_from_itoks(itoks: &[ITok]) -> Option<(bool, String)> {
    let toks: Vec<Token> = itoks.iter().filter(|t| !t.marker).map(|t| t.tok.clone()).collect();
    header_from_token_slice(&toks)
}

fn join_variadic(args: &[Vec<ITok>], span: Span) -> Vec<ITok> {
    let mut out: Vec<ITok> = Vec::new();
    for (idx, a) in args.iter().enumerate() {
        if idx > 0 {
            out.push(ITok::new(Token::new(TokKind::Punct(",".to_string()), span, false, false)));
        }
        out.extend(a.iter().cloned());
    }
    out
}

fn collect_paren_tokens(dq: &mut VecDeque<ITok>) -> Vec<ITok> {
    // Assumes front is '('; consumes through matching ')' (excluding both).
    let mut inner: Vec<ITok> = Vec::new();
    if dq.front().map(|t| is_punct_tok(&t.tok, "(")).unwrap_or(false) {
        dq.pop_front();
    } else {
        return inner;
    }
    let mut depth = 0i32;
    while let Some(t) = dq.pop_front() {
        if is_punct_tok(&t.tok, "(") {
            depth += 1;
            inner.push(t);
        } else if is_punct_tok(&t.tok, ")") {
            if depth == 0 { break; }
            depth -= 1;
            inner.push(t);
        } else {
            inner.push(t);
        }
    }
    inner
}

fn collect_macro_args(
    dq: &mut VecDeque<ITok>,
    inv: &ITok,
) -> Result<(Vec<Vec<ITok>>, ITok), String> {
    let mut args: Vec<Vec<ITok>> = Vec::new();
    let mut cur: Vec<ITok> = Vec::new();
    let mut depth = 0i32;
    loop {
        let t = match dq.pop_front() {
            Some(t) => t,
            None => {
                let name = ident_of(&inv.tok).unwrap_or("").to_string();
                return Err(format!(
                    "unterminated argument list invoking macro \"{}\"", name));
            }
        };
        if is_punct_tok(&t.tok, "(") {
            depth += 1;
            cur.push(t);
        } else if is_punct_tok(&t.tok, ")") {
            if depth == 0 {
                args.push(cur);
                return Ok((args, t));
            }
            depth -= 1;
            cur.push(t);
        } else if is_punct_tok(&t.tok, ",") && depth == 0 {
            args.push(std::mem::take(&mut cur));
        } else {
            cur.push(t);
        }
    }
}

// ---------------------------------------------------------------------------
// #if expression parser

#[derive(Clone, Copy, Debug)]
enum Val {
    I(i128, bool), // value, unsigned
    F(f64),
}

impl Val {
    fn truthy(&self) -> bool {
        match self {
            Val::I(v, _) => *v != 0,
            Val::F(v) => *v != 0.0,
        }
    }
    fn to_f64(&self) -> f64 {
        match self {
            Val::I(v, u) => {
                if *u { (*v as u128) as f64 } else { *v as f64 }
            }
            Val::F(v) => *v,
        }
    }
}

struct IfParser {
    toks: Vec<Token>,
    pos: usize,
    warns: Vec<(Span, String)>,
    err: Option<(Span, String)>,
}

impl IfParser {
    fn peek_punct(&self, s: &str) -> bool {
        self.toks.get(self.pos).map(|t| is_punct_tok(t, s)).unwrap_or(false)
    }
    fn eat_punct(&mut self, s: &str) -> bool {
        if self.peek_punct(s) { self.pos += 1; true } else { false }
    }
    fn cur_span(&self) -> Span {
        self.toks.get(self.pos).map(|t| t.span).unwrap_or_else(Span::dummy)
    }
    fn set_err(&mut self, span: Span, msg: &str) {
        if self.err.is_none() {
            self.err = Some((span, msg.to_string()));
        }
    }

    fn parse_expr(&mut self, live: bool) -> Val {
        self.parse_cond(live)
    }

    fn parse_cond(&mut self, live: bool) -> Val {
        let v = self.parse_or(live);
        if self.eat_punct("?") {
            let then_live = live && v.truthy();
            let tv = self.parse_expr(then_live);
            if !self.eat_punct(":") {
                let sp = self.cur_span();
                self.set_err(sp, "expected ':' in conditional expression");
                return Val::I(0, false);
            }
            let else_live = live && !v.truthy();
            let ev = self.parse_expr(else_live);
            if !live { return Val::I(0, false); }
            return if v.truthy() { tv } else { ev };
        }
        v
    }

    fn parse_or(&mut self, live: bool) -> Val {
        let mut lhs = self.parse_and(live);
        while self.eat_punct("||") {
            let rhs_live = live && !lhs.truthy();
            let rhs = self.parse_and(rhs_live);
            lhs = Val::I((lhs.truthy() || rhs.truthy()) as i128, false);
            if !live { lhs = Val::I(0, false); }
        }
        lhs
    }

    fn parse_and(&mut self, live: bool) -> Val {
        let mut lhs = self.parse_bitor(live);
        while self.eat_punct("&&") {
            let rhs_live = live && lhs.truthy();
            let rhs = self.parse_bitor(rhs_live);
            lhs = Val::I((lhs.truthy() && rhs.truthy()) as i128, false);
            if !live { lhs = Val::I(0, false); }
        }
        lhs
    }

    fn binary_level(&mut self, live: bool, ops: &[&str], next: fn(&mut Self, bool) -> Val) -> Val {
        let mut lhs = next(self, live);
        loop {
            let op = ops.iter().find(|op| self.peek_punct(op)).cloned();
            let Some(op) = op else { break };
            let sp = self.cur_span();
            self.pos += 1;
            let rhs = next(self, live);
            lhs = self.binop(op, sp, lhs, rhs, live);
            if self.err.is_some() { break; }
        }
        lhs
    }

    fn parse_bitor(&mut self, live: bool) -> Val {
        self.binary_level(live, &["|"], Self::parse_bitxor)
    }
    fn parse_bitxor(&mut self, live: bool) -> Val {
        self.binary_level(live, &["^"], Self::parse_bitand)
    }
    fn parse_bitand(&mut self, live: bool) -> Val {
        self.binary_level(live, &["&"], Self::parse_equality)
    }
    fn parse_equality(&mut self, live: bool) -> Val {
        self.binary_level(live, &["==", "!="], Self::parse_relational)
    }
    fn parse_relational(&mut self, live: bool) -> Val {
        self.binary_level(live, &["<=", ">=", "<", ">"], Self::parse_shift)
    }
    fn parse_shift(&mut self, live: bool) -> Val {
        self.binary_level(live, &["<<", ">>"], Self::parse_additive)
    }
    fn parse_additive(&mut self, live: bool) -> Val {
        self.binary_level(live, &["+", "-"], Self::parse_multiplicative)
    }
    fn parse_multiplicative(&mut self, live: bool) -> Val {
        self.binary_level(live, &["*", "/", "%"], Self::parse_unary)
    }

    fn parse_unary(&mut self, live: bool) -> Val {
        if self.eat_punct("+") {
            return self.parse_unary(live);
        }
        if self.eat_punct("-") {
            let v = self.parse_unary(live);
            return match v {
                Val::I(x, u) => {
                    if u { Val::I((x as u128).wrapping_neg() as i128, true) }
                    else { Val::I(x.wrapping_neg(), false) }
                }
                Val::F(x) => Val::F(-x),
            };
        }
        if self.eat_punct("!") {
            let v = self.parse_unary(live);
            return Val::I((!v.truthy()) as i128, false);
        }
        if self.eat_punct("~") {
            let v = self.parse_unary(live);
            return match v {
                Val::I(x, u) => {
                    if u { Val::I((!(x as u128)) as i128, true) }
                    else { Val::I(!x, false) }
                }
                Val::F(x) => Val::I(!(x as i128), false),
            };
        }
        self.parse_primary(live)
    }

    fn parse_primary(&mut self, live: bool) -> Val {
        let Some(tok) = self.toks.get(self.pos).cloned() else {
            let sp = self.toks.last().map(|t| t.span).unwrap_or_else(Span::dummy);
            self.set_err(sp, "expected expression");
            return Val::I(0, false);
        };
        self.pos += 1;
        match &tok.kind {
            TokKind::Number(n) => {
                if n.is_float {
                    Val::F(n.fval)
                } else {
                    Val::I(n.uval as i128, n.unsigned)
                }
            }
            TokKind::CharLit { value, .. } => Val::I(*value as i128, false),
            TokKind::Ident(s) => {
                if s == "true" { Val::I(1, false) } else { Val::I(0, false) }
            }
            TokKind::StringLit { .. } => {
                self.set_err(tok.span, "token is not valid in preprocessor expressions");
                Val::I(0, false)
            }
            TokKind::Punct(s) if s == "(" => {
                let v = self.parse_expr(live);
                if !self.eat_punct(")") {
                    let sp = self.cur_span();
                    self.set_err(sp, "expected ')' after expression");
                }
                v
            }
            _ => {
                self.set_err(tok.span, "expected expression");
                Val::I(0, false)
            }
        }
    }

    fn binop(&mut self, op: &str, sp: Span, l: Val, r: Val, live: bool) -> Val {
        // Float path.
        if matches!(l, Val::F(_)) || matches!(r, Val::F(_)) {
            let a = l.to_f64();
            let b = r.to_f64();
            match op {
                "+" => return Val::F(a + b),
                "-" => return Val::F(a - b),
                "*" => return Val::F(a * b),
                "/" => {
                    if b == 0.0 {
                        if live { self.warns.push((sp, "division by zero in #if".to_string())); }
                        return Val::I(0, false);
                    }
                    return Val::F(a / b);
                }
                "%" => {
                    if b == 0.0 {
                        if live { self.warns.push((sp, "division by zero in #if".to_string())); }
                        return Val::I(0, false);
                    }
                    return Val::F(a % b);
                }
                "==" => return Val::I((a == b) as i128, false),
                "!=" => return Val::I((a != b) as i128, false),
                "<" => return Val::I((a < b) as i128, false),
                "<=" => return Val::I((a <= b) as i128, false),
                ">" => return Val::I((a > b) as i128, false),
                ">=" => return Val::I((a >= b) as i128, false),
                "<<" | ">>" | "&" | "|" | "^" => {
                    // Fall through to integer ops on truncated values.
                    return self.binop_int(op, sp, Val::I(a as i128, false), Val::I(b as i128, false), live);
                }
                _ => return Val::I(0, false),
            }
        }
        self.binop_int(op, sp, l, r, live)
    }

    fn binop_int(&mut self, op: &str, sp: Span, l: Val, r: Val, live: bool) -> Val {
        let (x, xu) = match l { Val::I(v, u) => (v, u), Val::F(v) => (v as i128, false) };
        let (y, yu) = match r { Val::I(v, u) => (v, u), Val::F(v) => (v as i128, false) };
        let unsigned_any = xu || yu;
        match op {
            "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                let ord = if unsigned_any {
                    (x as u128).cmp(&(y as u128))
                } else {
                    x.cmp(&y)
                };
                use std::cmp::Ordering::*;
                let res = match op {
                    "==" => ord == Equal,
                    "!=" => ord != Equal,
                    "<" => ord == Less,
                    "<=" => ord == Less || ord == Equal,
                    ">" => ord == Greater,
                    _ => ord == Greater || ord == Equal,
                };
                Val::I(res as i128, false)
            }
            "<<" | ">>" => {
                if !(0..128).contains(&y) {
                    if live { self.warns.push((sp, "shift amount out of range in #if".to_string())); }
                    return Val::I(0, xu);
                }
                let sh = y as u32;
                if op == "<<" {
                    if xu {
                        Val::I(((x as u128).wrapping_shl(sh)) as i128, true)
                    } else {
                        Val::I(x.wrapping_shl(sh), false)
                    }
                } else if xu {
                    Val::I(((x as u128).wrapping_shr(sh)) as i128, true)
                } else {
                    Val::I(x.wrapping_shr(sh), false)
                }
            }
            "/" | "%" => {
                if y == 0 {
                    if live { self.warns.push((sp, "division by zero in #if".to_string())); }
                    return Val::I(0, unsigned_any);
                }
                if unsigned_any {
                    let (a, b) = (x as u128, y as u128);
                    let v = if op == "/" { a / b } else { a % b };
                    Val::I(v as i128, true)
                } else if op == "/" {
                    Val::I(x.wrapping_div(y), false)
                } else {
                    Val::I(x.wrapping_rem(y), false)
                }
            }
            "+" | "-" | "*" | "&" | "|" | "^" => {
                if unsigned_any {
                    let (a, b) = (x as u128, y as u128);
                    let v = match op {
                        "+" => a.wrapping_add(b),
                        "-" => a.wrapping_sub(b),
                        "*" => a.wrapping_mul(b),
                        "&" => a & b,
                        "|" => a | b,
                        _ => a ^ b,
                    };
                    Val::I(v as i128, true)
                } else {
                    let v = match op {
                        "+" => x.wrapping_add(y),
                        "-" => x.wrapping_sub(y),
                        "*" => x.wrapping_mul(y),
                        "&" => x & y,
                        "|" => x | y,
                        _ => x ^ y,
                    };
                    Val::I(v, false)
                }
            }
            _ => Val::I(0, false),
        }
    }
}

#[cfg(test)]
mod tests;

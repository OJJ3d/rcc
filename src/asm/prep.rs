use super::*;
use super::expr::{escape_value, eval_expr};

pub(super) fn strip_block_comments(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out: Vec<char> = Vec::with_capacity(chars.len());
    let mut i = 0usize;
    #[derive(PartialEq)] enum St { Normal, Dq, Sq, Block }
    let mut st = St::Normal;
    while i < chars.len() {
        let c = chars[i];
        match st {
            St::Block => {
                if c == '*' && i + 1 < chars.len() && chars[i + 1] == '/' { st = St::Normal; i += 2; out.push(' '); }
                else { if c == '\n' { out.push('\n'); } i += 1; }
            }
            St::Normal => {
                if c == '/' && i + 1 < chars.len() && chars[i + 1] == '*' { st = St::Block; i += 2; }
                else if c == '"' { st = St::Dq; out.push(c); i += 1; }
                else if c == '\'' { st = St::Sq; out.push(c); i += 1; }
                else { out.push(c); i += 1; }
            }
            St::Dq | St::Sq => {
                out.push(c);
                if c == '\\' && i + 1 < chars.len() { out.push(chars[i + 1]); i += 2; continue; }
                if (st == St::Dq && c == '"') || (st == St::Sq && c == '\'') { st = St::Normal; }
                i += 1;
            }
        }
    }
    out.into_iter().collect()
}

pub(super) fn strip_line_comment(line: &str) -> String {
    let chars: Vec<char> = line.chars().collect();
    let mut i = 0usize;
    #[derive(PartialEq)] enum St { Normal, Dq, Sq }
    let mut st = St::Normal;
    while i < chars.len() {
        let c = chars[i];
        match st {
            St::Normal => {
                if c == '#' { return chars[..i].iter().collect(); }
                if c == '/' && i + 1 < chars.len() && chars[i + 1] == '/' { return chars[..i].iter().collect(); }
                if c == '"' { st = St::Dq; }
                else if c == '\'' { st = St::Sq; }
            }
            St::Dq | St::Sq => {
                if c == '\\' { i += 1; }
                else if (st == St::Dq && c == '"') || (st == St::Sq && c == '\'') { st = St::Normal; }
            }
        }
        i += 1;
    }
    line.to_string()
}

pub(super) fn split_top(s: &str, sep: char) -> Vec<String> {
    let chars: Vec<char> = s.chars().collect();
    let mut parts: Vec<String> = Vec::new();
    let mut cur: Vec<char> = Vec::new();
    let mut depth = 0i32;
    let mut i = 0usize;
    #[derive(PartialEq)] enum St { Normal, Dq, Sq }
    let mut st = St::Normal;
    while i < chars.len() {
        let c = chars[i];
        match st {
            St::Normal => {
                if c == '"' { st = St::Dq; cur.push(c); }
                else if c == '\'' { st = St::Sq; cur.push(c); }
                else if c == '(' || c == '[' { depth += 1; cur.push(c); }
                else if c == ')' || c == ']' { depth -= 1; cur.push(c); }
                else if c == sep && depth == 0 { parts.push(cur.iter().collect::<String>().trim().to_string()); cur = Vec::new(); }
                else { cur.push(c); }
            }
            St::Dq | St::Sq => {
                cur.push(c);
                if c == '\\' && i + 1 < chars.len() { cur.push(chars[i + 1]); i += 1; }
                else if (st == St::Dq && c == '"') || (st == St::Sq && c == '\'') { st = St::Normal; }
            }
        }
        i += 1;
    }
    parts.push(cur.iter().collect::<String>().trim().to_string());
    parts
}

pub(super) fn parse_c_strings(s: &str) -> Result<Vec<Vec<u8>>, String> {
    let chars: Vec<char> = s.chars().collect();
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut i = 0usize;
    while i < chars.len() {
        while i < chars.len() && (chars[i].is_whitespace() || chars[i] == ',') { i += 1; }
        if i >= chars.len() { break; }
        if chars[i] != '"' { return Err(format!("expected string literal in '{}'", s)); }
        i += 1;
        let mut buf: Vec<u8> = Vec::new();
        loop {
            if i >= chars.len() { return Err("unterminated string literal".to_string()); }
            let c = chars[i];
            if c == '"' { i += 1; break; }
            if c == '\\' {
                i += 1;
                let v = escape_value(&chars, &mut i)?;
                if v < 0x80 { buf.push(v as u8); }
                else if let Some(ch) = char::from_u32(v) { let mut tmp = [0u8; 4]; buf.extend_from_slice(ch.encode_utf8(&mut tmp).as_bytes()); }
                else { buf.push(v as u8); }
            } else {
                let mut tmp = [0u8; 4];
                buf.extend_from_slice(c.encode_utf8(&mut tmp).as_bytes());
                i += 1;
            }
        }
        out.push(buf);
    }
    if out.is_empty() { return Err(format!("expected string literal in '{}'", s)); }
    Ok(out)
}

pub(super) fn find_matching_paren(s: &str, open: usize) -> Option<usize> {
    let chars: Vec<char> = s.chars().collect();
    let mut depth = 0i32;
    let mut i = open;
    #[derive(PartialEq)] enum St { Normal, Dq, Sq }
    let mut st = St::Normal;
    while i < chars.len() {
        let c = chars[i];
        match st {
            St::Normal => {
                if c == '"' { st = St::Dq; }
                else if c == '\'' { st = St::Sq; }
                else if c == '(' { depth += 1; }
                else if c == ')' { depth -= 1; if depth == 0 { return Some(i); } }
            }
            St::Dq | St::Sq => {
                if c == '\\' { i += 1; }
                else if (st == St::Dq && c == '"') || (st == St::Sq && c == '\'') { st = St::Normal; }
            }
        }
        i += 1;
    }
    None
}
// ============================ text: macro/rept expansion ============================

pub(super) fn first_word(s: &str) -> &str {
    let t = s.trim_start();
    let end = t.find(|c: char| c.is_whitespace()).unwrap_or(t.len());
    &t[..end]
}

pub(super) fn split_leading_labels(s: &str) -> (Vec<String>, String) {
    let mut labels: Vec<String> = Vec::new();
    let chars: Vec<char> = s.chars().collect();
    let mut pos = 0usize;
    loop {
        let mut i = pos;
        while i < chars.len() && chars[i].is_whitespace() { i += 1; }
        let start = i;
        if i >= chars.len() || !(chars[i].is_alphabetic() || chars[i] == '_' || chars[i] == '.' || chars[i] == '$' || chars[i].is_ascii_digit()) { break; }
        while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_' || chars[i] == '.' || chars[i] == '$') { i += 1; }
        // GAS allows whitespace before the colon (`0 :` numeric labels in
        // idtentry.h-generated code).
        let mut j = i;
        while j < chars.len() && (chars[j] == ' ' || chars[j] == '\t') { j += 1; }
        if j < chars.len() && chars[j] == ':' && i > start {
            let name: String = chars[start..i].iter().collect();
            labels.push(name);
            i = j + 1;
            if i < chars.len() && chars[i] == ':' { i += 1; }
            pos = i;
        } else { break; }
    }
    if labels.is_empty() { return (labels, s.to_string()); }
    (labels, chars[pos..].iter().collect::<String>().trim_start().to_string())
}

pub(super) struct MacroDef { params: Vec<String>, defaults: Vec<Option<String>>, body: Vec<String> }

pub(super) struct Expander {
    pub(super) macros: HashMap<String, MacroDef>,
    pub(super) consts: HashMap<String, i64>,
    pub(super) counter: u64,
}

pub(super) fn split_macro_arg_tokens(s: &str) -> Vec<String> {
    // GAS separates macro arguments by commas OR whitespace (kernel style
    // mixes both: `rdx=\rdx, rcx=\rcx save_ret=0 unwind_hint=1`). Splitting
    // only on commas binds `save_ret=0 unwind_hint=1` as one value.
    let chars: Vec<char> = s.chars().collect();
    let mut toks: Vec<String> = Vec::new();
    let mut cur: Vec<char> = Vec::new();
    let mut depth = 0i32;
    let mut st = 0u8; // 0 normal, 1 double-quote, 2 single-quote
    let mut i = 0usize;
    while i < chars.len() {
        let c = chars[i];
        match st {
            1 => {
                cur.push(c);
                if c == '\\' && i + 1 < chars.len() { cur.push(chars[i + 1]); i += 1; }
                else if c == '"' { st = 0; }
            }
            2 => {
                cur.push(c);
                if c == '\\' && i + 1 < chars.len() { cur.push(chars[i + 1]); i += 1; }
                else if c == '\'' { st = 0; }
            }
            _ => {
                if c == '"' { st = 1; cur.push(c); }
                else if c == '\'' { st = 2; cur.push(c); }
                else if c == '(' || c == '[' { depth += 1; cur.push(c); }
                else if c == ')' || c == ']' { depth -= 1; cur.push(c); }
                else if depth == 0 && (c == ',' || c.is_whitespace()) {
                    if !cur.is_empty() { toks.push(cur.iter().collect()); cur.clear(); }
                } else { cur.push(c); }
            }
        }
        i += 1;
    }
    if !cur.is_empty() { toks.push(cur.iter().collect()); }
    toks
}

pub(super) fn parse_macro_args(s: &str, params: &[String], defaults: &[Option<String>]) -> Vec<String> {
    let nparams = params.len();
    let s = s.trim();
    let dflt = |i: usize| defaults.get(i).cloned().flatten().unwrap_or_default();
    if nparams == 0 { return Vec::new(); }
    if nparams == 1 {
        if s.is_empty() { return vec![dflt(0)]; }
        if let Some(eq) = s.find('=') {
            if s[..eq].trim() == params[0] { return vec![s[eq + 1..].trim().to_string()]; }
        }
        return vec![s.to_string()];
    }
    if s.is_empty() { return (0..nparams).map(dflt).collect(); }
    let parts = split_macro_arg_tokens(s);
    let mut args: Vec<String> = vec![String::new(); nparams];
    let mut assigned = vec![false; nparams];
    let mut next_pos = 0usize;
    for part in parts {
        // Named argument: name=value where name is a parameter name.
        let named = part.find('=').and_then(|eq| {
            let nm = part[..eq].trim();
            params.iter().position(|p| p == nm).map(|idx| (idx, part[eq + 1..].trim().to_string()))
        });
        match named {
            Some((idx, val)) => { args[idx] = val; assigned[idx] = true; }
            None => {
                while next_pos < nparams && assigned[next_pos] { next_pos += 1; }
                if next_pos < nparams {
                    args[next_pos] = part;
                    assigned[next_pos] = true;
                    next_pos += 1;
                }
            }
        }
    }
    for i in 0..nparams {
        if !assigned[i] { args[i] = dflt(i); }
    }
    args
}

pub(super) fn unquote_macro_arg(txt: &str) -> String {
    // GAS strips the quotes from a macro argument that is exactly one
    // double-quoted string literal before re-parsing (kernel .S
    // `ALTERNATIVE "jmp memcpy_orig", ...` relies on this; `""` becomes empty).
    let t = txt.trim();
    if t.len() >= 2 && t.starts_with('"') && t.ends_with('"') {
        if let Ok(parts) = parse_c_strings(t) {
            if parts.len() == 1 {
                return String::from_utf8_lossy(&parts[0]).into_owned();
            }
        }
    }
    txt.to_string()
}

pub(super) fn subst_macro_line(line: &str, defname: &str, params: &[String], args: &[String], serial: u64) -> String {
    let chars: Vec<char> = line.chars().collect();
    let mut out: Vec<char> = Vec::new();
    let mut i = 0usize;
    while i < chars.len() {
        // GAS: `%%` in a macro body expands to a single `%`.
        if chars[i] == '%' && i + 1 < chars.len() && chars[i + 1] == '%' {
            out.push('%');
            i += 2;
            continue;
        }
        if chars[i] == '\\' && i + 1 < chars.len() {
            let n = chars[i + 1];
            if n == '@' { out.extend(serial.to_string().chars()); i += 2; continue; }
            // GAS escape `\()` is an empty param-name terminator (produces
            // nothing), e.g. `\op\()_safe_regs`.
            if n == '(' && i + 2 < chars.len() && chars[i + 2] == ')' { i += 3; continue; }
            if n.is_alphanumeric() || n == '_' {
                let start = i + 1;
                let mut j = start;
                while j < chars.len() && (chars[j].is_alphanumeric() || chars[j] == '_') { j += 1; }
                let word: String = chars[start..j].iter().collect();
                let mut replaced: Option<String> = None;
                if let Some(p) = params.iter().position(|pn| pn == &word) {
                    replaced = Some(unquote_macro_arg(&args.get(p).cloned().unwrap_or_default()));
                } else if word.chars().all(|c| c.is_ascii_digit()) {
                    let idx: usize = word.parse().unwrap_or(0);
                    replaced = Some(if idx == 0 { defname.to_string() } else { unquote_macro_arg(&args.get(idx - 1).cloned().unwrap_or_default()) });
                }
                match replaced {
                    Some(txt) => { out.extend(txt.chars()); i = j; continue; }
                    None => { out.push('\\'); out.extend(word.chars()); i = j; continue; }
                }
            }
            out.push(n); i += 2; continue;
        }
        out.push(chars[i]); i += 1;
    }
    out.into_iter().collect()
}

impl Expander {
    pub(super) fn note_const(&mut self, stmt: &str) {
        let t = stmt.trim();
        // .set/.equ/.equiv name, expr   or   name = expr
        let mut name_expr: Option<(String, String)> = None;
        let w = first_word(t).to_lowercase();
        if [".set", ".equ", ".equiv"].contains(&w.as_str()) {
            let rest = t[w.len()..].trim();
            if let Some(comma) = rest.find(',') {
                name_expr = Some((rest[..comma].trim().to_string(), rest[comma + 1..].trim().to_string()));
            }
        } else if let Some(eq) = t.find('=') {
            let nm = t[..eq].trim();
            if !nm.is_empty() && nm.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.' || c == '$') {
                name_expr = Some((nm.to_string(), t[eq + 1..].trim().to_string()));
            }
        }
        if let Some((name, expr)) = name_expr {
            let empty: HashMap<String, (String, i64)> = HashMap::new();
            if let Ok((lin, _)) = eval_expr(&expr, &self.consts.clone(), &empty, None) {
                if lin.is_const() { self.consts.insert(name, lin.k); }
            }
        }
    }

    pub(super) fn expand(&mut self, stmts: &[String], depth: u32) -> Result<Vec<String>, String> {
        if depth > 40 { return Err("macro/rept expansion too deep".to_string()); }
        let mut out: Vec<String> = Vec::new();
        let mut i = 0usize;
        while i < stmts.len() {
            let stmt = stmts[i].clone();
            let t = stmt.trim().to_string();
            if t.is_empty() { i += 1; continue; }
            let w = first_word(&t).to_lowercase();
            if w == ".macro" {
                let rest = t[w.len()..].trim().to_string();
                let name = first_word(&rest).to_string();
                if name.is_empty() { return Err(".macro without a name".to_string()); }
                let pstr = rest[name.len()..].trim();
                let mut params: Vec<String> = Vec::new();
                let mut defaults: Vec<Option<String>> = Vec::new();
                // Split on commas/whitespace at paren depth 0 only: a default
                // like `ftr2=(((1 << 0) << 16) | (( 3*32+21)))` contains
                // spaces that must not split the parameter.
                let mut ptoks: Vec<String> = Vec::new();
                {
                    let mut cur = String::new();
                    let mut depth = 0i32;
                    for ch in pstr.chars() {
                        match ch {
                            '(' | '[' => { depth += 1; cur.push(ch); }
                            ')' | ']' => { depth -= 1; cur.push(ch); }
                            ',' | ' ' | '\t' if depth == 0 => {
                                if !cur.is_empty() { ptoks.push(std::mem::take(&mut cur)); }
                            }
                            _ => cur.push(ch),
                        }
                    }
                    if !cur.is_empty() { ptoks.push(cur); }
                }
                for tok in &ptoks {
                    let tok: &str = tok;
                    // GAS forms: `name`, `name=default`, `name:req`.
                    if let Some(eq) = tok.find('=') {
                        params.push(tok[..eq].to_string());
                        defaults.push(Some(tok[eq + 1..].to_string()));
                    } else if let Some(c) = tok.find(':') {
                        params.push(tok[..c].to_string());
                        let suf = &tok[c + 1..];
                        defaults.push(if suf == "req" { None } else { Some(suf.to_string()) });
                    } else {
                        params.push(tok.to_string());
                        defaults.push(None);
                    }
                }
                let mut body: Vec<String> = Vec::new();
                i += 1;
                let mut closed = false;
                while i < stmts.len() {
                    let bw = first_word(&stmts[i]).to_lowercase();
                    if bw == ".endm" { closed = true; i += 1; break; }
                    body.push(stmts[i].clone());
                    i += 1;
                }
                if !closed { return Err(format!(".macro {} without .endm", name)); }
                self.macros.insert(name, MacroDef { params, defaults, body });
                continue;
            }
            if w == ".rept" {
                let expr = t[w.len()..].trim().to_string();
                let empty: HashMap<String, (String, i64)> = HashMap::new();
                let (lin, _) = eval_expr(&expr, &self.consts.clone(), &empty, None)
                    .map_err(|e| format!(".rept count: {}", e))?;
                if !lin.is_const() { return Err(format!(".rept count is not constant: '{}'", expr)); }
                let count = lin.k;
                if count < 0 || count > 200_000 { return Err(format!(".rept count out of range: {}", count)); }
                let mut block: Vec<String> = Vec::new();
                let mut nest = 1i32;
                i += 1;
                let mut closed = false;
                while i < stmts.len() {
                    let bw = first_word(&stmts[i]).to_lowercase();
                    if bw == ".rept" { nest += 1; }
                    else if bw == ".endr" {
                        nest -= 1;
                        if nest == 0 { closed = true; i += 1; break; }
                    }
                    block.push(stmts[i].clone());
                    i += 1;
                }
                if !closed { return Err(".rept without .endr".to_string()); }
                for _ in 0..count {
                    if out.len() > 2_000_000 { return Err("assembly expansion too large".to_string()); }
                    let ex = self.expand(&block, depth + 1)?;
                    out.extend(ex);
                }
                continue;
            }
            if w == ".irp" || w == ".irpc" {
                let rest = t[w.len()..].trim().to_string();
                let parts = split_top(&rest, ',');
                if parts.is_empty() || parts[0].trim().is_empty() {
                    return Err(format!("{} without a parameter name", w));
                }
                let sym = parts[0].trim().to_string();
                let values: Vec<String> = if w == ".irpc" {
                    let raw = parts[1..].join(",");
                    let raw = raw.trim();
                    let content = if raw.starts_with('"') && raw.ends_with('"') && raw.len() >= 2 {
                        raw[1..raw.len() - 1].to_string()
                    } else {
                        raw.to_string()
                    };
                    content.chars().map(|c| c.to_string()).collect()
                } else {
                    parts[1..].iter().map(|x| x.trim().to_string()).collect()
                };
                let mut block: Vec<String> = Vec::new();
                let mut nest = 1i32;
                i += 1;
                let mut closed = false;
                while i < stmts.len() {
                    let bw = first_word(&stmts[i]).to_lowercase();
                    if bw == ".rept" || bw == ".irp" || bw == ".irpc" { nest += 1; }
                    else if bw == ".endr" {
                        nest -= 1;
                        if nest == 0 { closed = true; i += 1; break; }
                    }
                    block.push(stmts[i].clone());
                    i += 1;
                }
                if !closed { return Err(format!("{} without .endr", w)); }
                for val in &values {
                    if out.len() > 2_000_000 { return Err("assembly expansion too large".to_string()); }
                    let serial = self.counter; self.counter += 1;
                    let subst: Vec<String> = block.iter()
                        .map(|l| subst_macro_line(l, "", &[sym.clone()], std::slice::from_ref(val), serial))
                        .collect();
                    let ex = self.expand(&subst, depth + 1)?;
                    out.extend(ex);
                }
                continue;
            }
            if w == ".ifc" || w == ".ifnc" {
                let rest = t[w.len()..].trim().to_string();
                let parts = split_top(&rest, ',');
                let unq = |s: &str| -> String {
                    let s = s.trim();
                    if s.len() >= 2 && s.starts_with('"') && s.ends_with('"') {
                        s[1..s.len() - 1].to_string()
                    } else if s.len() >= 2 && s.starts_with('\'') && s.ends_with('\'') {
                        s[1..s.len() - 1].to_string()
                    } else {
                        s.to_string()
                    }
                };
                let a = parts.get(0).map(|x| unq(x)).unwrap_or_default();
                let b = parts.get(1).map(|x| unq(x)).unwrap_or_default();
                let cond = (a == b) ^ (w == ".ifnc");
                let mut then_block: Vec<String> = Vec::new();
                let mut else_block: Vec<String> = Vec::new();
                let mut in_else = false;
                let mut nest = 1i32;
                i += 1;
                let mut closed = false;
                while i < stmts.len() {
                    let bw = first_word(&stmts[i]).to_lowercase();
                    if bw == ".if" || bw == ".ifdef" || bw == ".ifndef" || bw == ".ifc" || bw == ".ifnc" {
                        nest += 1;
                    } else if bw == ".endif" {
                        nest -= 1;
                        if nest == 0 { closed = true; i += 1; break; }
                    } else if bw == ".else" && nest == 1 {
                        in_else = true;
                        i += 1;
                        continue;
                    }
                    if in_else { else_block.push(stmts[i].clone()); } else { then_block.push(stmts[i].clone()); }
                    i += 1;
                }
                if !closed { return Err(format!("{} without .endif", w)); }
                let chosen = if cond { &then_block } else { &else_block };
                let ex = self.expand(chosen, depth + 1)?;
                out.extend(ex);
                continue;
            }
            if w == ".purgem" {
                let rest = t[w.len()..].trim();
                let nm = first_word(rest).to_string();
                self.macros.remove(&nm);
                i += 1;
                continue;
            }
            if w == ".endr" || w == ".endm" { return Err(format!("unexpected {}", w)); }
            // macro invocation?
            let (labels, rest) = split_leading_labels(&t);
            let fw = first_word(&rest).to_string();
            // GAS allows `MACRO(args)` with no space before '('.
            let fw_core = fw.split('(').next().unwrap_or(&fw).trim_end_matches(',').to_string();
            if self.macros.contains_key(&fw_core) {
                let def = self.macros.get(&fw_core).unwrap();
                let params = def.params.clone();
                let defaults = def.defaults.clone();
                let body = def.body.clone();
                let mut argstr = rest[fw_core.len()..].trim_start().trim_start_matches(',').trim_start().to_string();
                if argstr.starts_with('(') {
                    let nchars = argstr.chars().count();
                    if let Some(close) = find_matching_paren(&argstr, 0) {
                        if close == nchars - 1 {
                            argstr = argstr.chars().skip(1).take(nchars - 2).collect();
                        }
                    }
                }
                let args = parse_macro_args(&argstr, &params, &defaults);
                let serial = self.counter; self.counter += 1;
                for lb in &labels { out.push(format!("{}:", lb)); }
                let subst: Vec<String> = body.iter().map(|l| subst_macro_line(l, &fw_core, &params, &args, serial)).collect();
                let ex = self.expand(&subst, depth + 1)?;
                out.extend(ex);
                i += 1;
                continue;
            }
            self.note_const(&t);
            out.push(t);
            i += 1;
        }
        Ok(out)
    }
}

pub(super) fn rewrite_numeric_labels(stmts: &[String], raw_scope: Option<u32>) -> Vec<String> {
    // collect definitions (stmt, char pos, digits, unique)
    let mut defs: Vec<(usize, usize, String, String)> = Vec::new();
    let mut serial: u64 = 0;
    for (si, stmt) in stmts.iter().enumerate() {
        let chars: Vec<char> = stmt.chars().collect();
        let mut pos = 0usize;
        loop {
            let mut i = pos;
            while i < chars.len() && chars[i].is_whitespace() { i += 1; }
            let start = i;
            if i >= chars.len() || !(chars[i].is_alphanumeric() || chars[i] == '_' || chars[i] == '.' || chars[i] == '$') { break; }
            while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_' || chars[i] == '.' || chars[i] == '$') { i += 1; }
            let mut j = i;
            while j < chars.len() && (chars[j] == ' ' || chars[j] == '\t') { j += 1; }
            if j < chars.len() && chars[j] == ':' && i > start {
                let tok: String = chars[start..i].iter().collect();
                if tok.chars().all(|c| c.is_ascii_digit()) && !tok.is_empty() {
                    let uniq = match raw_scope {
                        Some(scope) => format!(".L{} .__rcc{}_{}", tok, scope, serial).replace(' ', ""),
                        None => format!(".L__rccnum{}", serial),
                    };
                    serial += 1;
                    defs.push((si, start, tok, uniq));
                }
                i = j + 1;
                if i < chars.len() && chars[i] == ':' { i += 1; }
                pos = i;
            } else { break; }
        }
    }
    let mut result: Vec<String> = Vec::with_capacity(stmts.len());
    for (si, stmt) in stmts.iter().enumerate() {
        let chars: Vec<char> = stmt.chars().collect();
        let mut out: Vec<char> = Vec::new();
        let mut i = 0usize;
        #[derive(PartialEq)] enum St { Normal, Dq, Sq }
        let mut st = St::Normal;
        while i < chars.len() {
            let c = chars[i];
            match st {
                St::Dq | St::Sq => {
                    out.push(c);
                    if c == '\\' && i + 1 < chars.len() { out.push(chars[i + 1]); i += 2; continue; }
                    if (st == St::Dq && c == '"') || (st == St::Sq && c == '\'') { st = St::Normal; }
                    i += 1;
                    continue;
                }
                St::Normal => {
                    if c == '"' { st = St::Dq; out.push(c); i += 1; continue; }
                    if c == '\'' { st = St::Sq; out.push(c); i += 1; continue; }
                    // definition?
                    if let Some((_, _, num, uniq)) = defs.iter().find(|d| d.0 == si && d.1 == i).cloned() {
                        out.extend(uniq.chars());
                        out.push(':');
                        if let Some(scope) = raw_scope {
                            // Also register a per-function alias so references from
                            // other inline-asm statements in this function resolve.
                            let fu = format!(".L{}.__rccF{}", num, scope / 100000);
                            out.extend(fu.chars());
                            out.push(':');
                        }
                        while i < chars.len() && chars[i].is_ascii_digit() { i += 1; }
                        while i < chars.len() && (chars[i] == ' ' || chars[i] == '\t') { i += 1; }
                        if i < chars.len() && chars[i] == ':' { i += 1; }
                        continue;
                    }
                    // reference?
                    if c.is_ascii_digit() {
                        let prev_ok = if i == 0 { true } else {
                            let p = chars[i - 1];
                            !(p.is_alphanumeric() || p == '_' || p == '.' || p == '%')
                        };
                        if prev_ok {
                            let start = i;
                            let mut j = i;
                            while j < chars.len() && chars[j].is_ascii_digit() { j += 1; }
                            if j < chars.len() && (chars[j] == 'b' || chars[j] == 'f') {
                                let after_ok = match chars.get(j + 1) {
                                    None => true,
                                    Some(n) => !(n.is_alphanumeric() || *n == '_' || *n == '.' || *n == '$'),
                                };
                                if after_ok {
                                    let num: String = chars[start..j].iter().collect();
                                    let is_back = chars[j] == 'b';
                                    let found = if is_back {
                                        defs.iter().filter(|d| d.2 == num && (d.0 < si || (d.0 == si && d.1 < i)))
                                            .max_by_key(|d| (d.0, d.1))
                                    } else {
                                        defs.iter().filter(|d| d.2 == num && (d.0 > si || (d.0 == si && d.1 > i)))
                                            .min_by_key(|d| (d.0, d.1))
                                    };
                                    if let Some(d) = found {
                                        out.extend(d.3.chars());
                                        i = j + 1;
                                        continue;
                                    }
                                    if let Some(scope) = raw_scope {
                                        // No definition in this statement: cross-statement
                                        // reference (e.g. LOCK_PREFIX's 672b used by a
                                        // later alternative statement). Use the
                                        // per-function alias name.
                                        let fu = format!(".L{}.__rccF{}", num, scope / 100000);
                                        out.extend(fu.chars());
                                        i = j + 1;
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                    out.push(c);
                    i += 1;
                }
            }
        }
        result.push(out.into_iter().collect());
    }
    result
}

pub(super) fn rename_dot_l(stmts: &[String], scope: u32) -> Vec<String> {
    let suffix = format!(".__rcc{}", scope);
    let mut result: Vec<String> = Vec::with_capacity(stmts.len());
    for stmt in stmts {
        let chars: Vec<char> = stmt.chars().collect();
        let mut out: Vec<char> = Vec::new();
        let mut i = 0usize;
        #[derive(PartialEq)] enum St { Normal, Dq, Sq }
        let mut st = St::Normal;
        while i < chars.len() {
            let c = chars[i];
            match st {
                St::Dq | St::Sq => {
                    out.push(c);
                    if c == '\\' && i + 1 < chars.len() { out.push(chars[i + 1]); i += 2; continue; }
                    if (st == St::Dq && c == '"') || (st == St::Sq && c == '\'') { st = St::Normal; }
                    i += 1;
                }
                St::Normal => {
                    if c == '"' { st = St::Dq; out.push(c); i += 1; continue; }
                    if c == '\'' { st = St::Sq; out.push(c); i += 1; continue; }
                    let prev_ok = if i == 0 { true } else { let p = chars[i - 1]; !(p.is_alphanumeric() || p == '_' || p == '.') };
                    if prev_ok && c == '.' && i + 1 < chars.len() && chars[i + 1] == 'L' {
                        let start = i;
                        let mut j = i + 2;
                        while j < chars.len() && (chars[j].is_alphanumeric() || chars[j] == '_' || chars[j] == '.' || chars[j] == '$') { j += 1; }
                        if j > i + 2 {
                            let tok: String = chars[start..j].iter().collect();
                            out.extend(tok.chars());
                            if !tok.contains(".__rcc") { out.extend(suffix.chars()); }
                            i = j;
                            continue;
                        }
                    }
                    out.push(c);
                    i += 1;
                }
            }
        }
        result.push(out.into_iter().collect());
    }
    result
}

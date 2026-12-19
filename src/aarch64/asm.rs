//! Integrated GNU-syntax AArch64 assembler.
//!
//! Parses assembly text (C compiler output, `.s`/`.S` inputs, inline asm
//! fragments) and emits an ELF64 relocatable object. Instruction encodings
//! come from `encode.rs`; local branch targets resolve inline while data and
//! symbol-address fixups become ELF relocations.

use std::collections::HashMap;

use super::encode::{self, FixKind, Reg, SymRef};
use crate::elf::{
    self, ObjReloc, ObjSection, ObjSymbol, ObjectFile, Shndx, SHT_NOBITS, SHT_PROGBITS,
    SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, STB_GLOBAL, STB_LOCAL, STB_WEAK, STT_FUNC, STT_NOTYPE,
    STT_OBJECT, STT_SECTION,
};

const SHF_MERGE: u64 = 0x10;
const SHF_STRINGS: u64 = 0x20;
const SHF_TLS: u64 = 0x400;
const STT_TLS: u8 = 6;

#[derive(Clone, Debug)]
enum PKind {
    Insn(FixKind),
    DataAbs(u8), // width bytes
    DataPrel(u8),
}

#[derive(Clone, Debug)]
struct Pending {
    sec: usize,
    offset: u64,
    kind: PKind,
    sym: Option<String>,
    addend: i64,
    size_log2: u8,
}

#[derive(Clone, Debug)]
struct Deferred {
    sec: usize,
    offset: u64,
    size: u8,
    expr: String,
}

#[derive(Clone, Debug)]
struct LitEntry {
    label: String,
    expr: String,
    size: u8,
}

#[derive(Clone, Debug, Default)]
struct SymInfo {
    bind: u8,
    ty: u8,
    other: u8,
    explicit_bind: bool,
    size: Option<u64>,
    size_expr: Option<(String, usize, u64)>, // expr, section, dot offset
    common: Option<(u64, u64)>,              // size, align
    alias: Option<(String, i64)>,
    abs: Option<i64>,
}

struct Sec {
    name: String,
    base_name: String,
    sub_num: u32,
    ty: u32,
    flags: u64,
    align: u64,
    data: Vec<u8>,
    nobits: bool,
}

#[derive(Clone, Debug)]
struct MacroDef {
    params: Vec<(String, Option<String>, bool)>, // name, default, vararg
    body: Vec<String>,
}

#[derive(Clone, Debug)]
enum Capture {
    Macro(String, Vec<(String, Option<String>, bool)>),
    Irp(String, Vec<String>),
    Rept(i64),
}

impl Sec {
    fn offset(&self) -> u64 {
        self.data.len() as u64
    }
    fn executable(&self) -> bool {
        self.flags & SHF_EXECINSTR != 0
    }
}

struct Asm {
    secs: Vec<Sec>,
    sec_map: HashMap<String, usize>,
    cur: usize,
    prev: Option<usize>,
    sec_stack: Vec<usize>,

    labels: HashMap<String, (usize, u64)>,
    label_order: Vec<String>,

    syms: HashMap<String, SymInfo>,
    sym_order: Vec<String>,

    consts: HashMap<String, i64>,
    reg_aliases: HashMap<String, String>,

    pending: Vec<Pending>,
    deferred: Vec<Deferred>,
    pending_lits: Vec<LitEntry>,
    num_counts: HashMap<u32, u32>,
    pool_counter: u32,
    display: String,
    equs: Vec<(String, String, usize, u64)>,
    unresolved_refs: Vec<String>,

    cond_stack: Vec<(bool, bool)>,
    macros: HashMap<String, MacroDef>,
    capture: Option<Capture>,
    capture_body: Vec<String>,
    capture_depth: u32,
    altmacro: bool,
    macro_counter: u32,
    expand_depth: u32,
}

fn is_ident_name(s: &str) -> bool {
    !s.is_empty()
        && s.chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '$' | '@'))
        && !s.chars().next().unwrap().is_ascii_digit()
}

fn flags_from_string(s: &str) -> u64 {
    let mut f = 0u64;
    for c in s.chars() {
        match c {
            'a' => f |= SHF_ALLOC,
            'w' => f |= SHF_WRITE,
            'x' => f |= SHF_EXECINSTR,
            'M' => f |= SHF_MERGE,
            'S' => f |= SHF_STRINGS,
            'T' => f |= SHF_TLS,
            _ => {}
        }
    }
    f
}

fn default_sec_props(name: &str) -> (u32, u64, bool) {
    let base = name;
    if base == ".bss" || base.starts_with(".bss.") || base == ".tbss" || base.starts_with(".tbss.") || base == ".common" {
        let tls = if base.contains("tbss") { SHF_TLS } else { 0 };
        (SHT_NOBITS, SHF_ALLOC | SHF_WRITE | tls, true)
    } else if base.starts_with(".tdata") {
        (SHT_PROGBITS, SHF_ALLOC | SHF_WRITE | SHF_TLS, false)
    } else if base.starts_with(".text") || base.starts_with(".init.text") || base.starts_with(".exit.text") || base.starts_with(".head.text") {
        (SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, false)
    } else if base.starts_with(".rodata") {
        (SHT_PROGBITS, SHF_ALLOC, false)
    } else if base.starts_with(".data") || base.starts_with(".init_array") || base.starts_with(".fini_array") {
        (SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, false)
    } else if base.starts_with(".note") {
        (SHT_PROGBITS, 0, false)
    } else {
        // Unknown bare section name: allocate readable progbits.
        (SHT_PROGBITS, SHF_ALLOC, false)
    }
}

impl Asm {
    fn new(display: &str) -> Self {
        let mut a = Asm {
            secs: Vec::new(),
            sec_map: HashMap::new(),
            cur: 0,
            prev: None,
            sec_stack: Vec::new(),
            labels: HashMap::new(),
            label_order: Vec::new(),
            syms: HashMap::new(),
            sym_order: Vec::new(),
            consts: HashMap::new(),
            reg_aliases: HashMap::new(),
            pending: Vec::new(),
            deferred: Vec::new(),
            pending_lits: Vec::new(),
            num_counts: HashMap::new(),
            pool_counter: 0,
            display: display.to_string(),
            equs: Vec::new(),
            unresolved_refs: Vec::new(),
            cond_stack: Vec::new(),
            macros: HashMap::new(),
            capture: None,
            capture_body: Vec::new(),
            capture_depth: 0,
            altmacro: false,
            macro_counter: 0,
            expand_depth: 0,
        };
        let t = a.get_sec(".text");
        a.cur = t;
        a
    }

    fn err(&self, msg: impl Into<String>) -> String {
        format!("rcc: assembler error ({}): {}", self.display, msg.into())
    }

    fn active(&self) -> bool {
        self.cond_stack.iter().all(|(p, c)| *p && *c)
    }

    fn eval_cond_num(&self, expr: &str, sec: usize, dot: u64) -> Result<i64, String> {
        let s = expr.trim();
        if let Some(inner) = s.strip_prefix("defined(").and_then(|x| x.strip_suffix(')')) {
            let name = inner.trim();
            let def = self.consts.contains_key(name)
                || self.labels.contains_key(name)
                || self.syms.contains_key(name)
                || self.macros.contains_key(name);
            return Ok(if def { 1 } else { 0 });
        }
        match self.eval_expr_abs(s, sec, dot)? {
            Some(v) => Ok(v),
            None => Err(self.err(format!("cannot evaluate condition expression '{}'", expr))),
        }
    }

    fn eval_cond(&self, expr: &str, sec: usize, dot: u64) -> Result<bool, String> {
        let mut s = expr.trim();
        if s.is_empty() {
            return Ok(false);
        }
        loop {
            if !(s.starts_with('(') && s.ends_with(')')) {
                break;
            }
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
                s = s[1..s.len() - 1].trim();
            } else {
                break;
            }
        }
        if s.is_empty() {
            return Ok(false);
        }
        if let Some((l, r)) = split_top_cond_op(s, "||") {
            return Ok(self.eval_cond(l, sec, dot)? || self.eval_cond(r, sec, dot)?);
        }
        if let Some((l, r)) = split_top_cond_op(s, "&&") {
            return Ok(self.eval_cond(l, sec, dot)? && self.eval_cond(r, sec, dot)?);
        }
        if s.starts_with('!') && !s.starts_with("!=") {
            return Ok(!self.eval_cond(&s[1..], sec, dot)?);
        }
        for op in ["==", "!=", "<=", ">=", "<", ">"] {
            if let Some((l, r)) = split_top_cond_op(s, op) {
                let lv = self.eval_cond_num(l, sec, dot)?;
                let rv = self.eval_cond_num(r, sec, dot)?;
                return Ok(match op {
                    "==" => lv == rv,
                    "!=" => lv != rv,
                    "<=" => lv <= rv,
                    ">=" => lv >= rv,
                    "<" => lv < rv,
                    _ => lv > rv,
                });
            }
        }
        Ok(self.eval_cond_num(s, sec, dot)? != 0)
    }

    fn handle_conditional(&mut self, first: &str, rest: &str) -> Result<bool, String> {
        let fl = first.to_ascii_lowercase();
        match fl.as_str() {
            ".if" => {
                let parent = self.active();
                let cond = if parent {
                    let sec = self.cur;
                    let dot = self.secs[sec].offset();
                    self.eval_cond(rest, sec, dot)?
                } else {
                    false
                };
                self.cond_stack.push((parent, cond));
                Ok(true)
            }
            ".ifdef" | ".ifndef" => {
                let parent = self.active();
                let name = rest.trim();
                let def = self.consts.contains_key(name)
                    || self.labels.contains_key(name)
                    || self.syms.contains_key(name)
                    || self.macros.contains_key(name);
                let cond = if parent {
                    if fl == ".ifndef" {
                        !def
                    } else {
                        def
                    }
                } else {
                    false
                };
                self.cond_stack.push((parent, cond));
                Ok(true)
            }
            ".ifb" | ".ifnb" => {
                let parent = self.active();
                let blank = rest.trim().is_empty();
                let cond = if parent {
                    if fl == ".ifnb" {
                        !blank
                    } else {
                        blank
                    }
                } else {
                    false
                };
                self.cond_stack.push((parent, cond));
                Ok(true)
            }
            ".ifc" | ".ifnc" => {
                let parent = self.active();
                let cond = if parent {
                    let (a, b) = match rest.find(',') {
                        Some(i) => (rest[..i].trim(), rest[i + 1..].trim()),
                        None => (rest.trim(), ""),
                    };
                    let eq = a == b;
                    if fl == ".ifc" {
                        eq
                    } else {
                        !eq
                    }
                } else {
                    false
                };
                self.cond_stack.push((parent, cond));
                Ok(true)
            }
            ".else" => {
                let Some(top) = self.cond_stack.last_mut() else {
                    return Err(self.err(".else without .if"));
                };
                if top.0 {
                    top.1 = !top.1;
                }
                Ok(true)
            }
            ".elseif" => {
                let (parent, cur) = match self.cond_stack.last() {
                    Some((p, c)) => (*p, *c),
                    None => return Err(self.err(".elseif without .if")),
                };
                let cond = if parent && !cur {
                    let sec = self.cur;
                    let dot = self.secs[sec].offset();
                    self.eval_cond(rest, sec, dot)?
                } else {
                    false
                };
                if let Some(top) = self.cond_stack.last_mut() {
                    top.1 = top.1 || cond;
                }
                Ok(true)
            }
            ".endif" => {
                if self.cond_stack.pop().is_none() {
                    return Err(self.err(".endif without .if"));
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn expand_body(
        &mut self,
        body: &[String],
        subs: &[(String, String)],
        unique: u32,
    ) -> Result<(), String> {
        self.expand_depth += 1;
        if self.expand_depth > 64 {
            self.expand_depth -= 1;
            return Err(self.err("macro expansion nested too deeply"));
        }
        let mut res = Ok(());
        for line in body {
            let sub = macro_subst(line, subs, unique);
            let (fw, _) = split_first_word(&sub);
            if fw.eq_ignore_ascii_case(".exitm") {
                break;
            }
            if sub.trim().is_empty() {
                continue;
            }
            let mut ib = false;
            if let Err(e) = self.process_line(&sub, &mut ib) {
                res = Err(e);
                break;
            }
        }
        self.expand_depth -= 1;
        res
    }

    fn invoke_macro(&mut self, md: &MacroDef, rest: &str) -> Result<(), String> {
        let rest_trim = rest.trim();
        let mut args: Vec<String> = if rest_trim.is_empty() {
            Vec::new()
        } else {
            let mut a = split_args(rest_trim);
            if a.len() == 1 && md.params.len() > 1 && !rest_trim.contains(',') && !rest_trim.contains('"') {
                a = rest_trim.split_whitespace().map(|x| x.to_string()).collect();
            }
            a
        };
        if self.altmacro {
            let sec = self.cur;
            let dot = self.secs[sec].offset();
            for a in args.iter_mut() {
                let t = a.trim();
                if let Some(expr) = t.strip_prefix('%') {
                    let e = expr.trim();
                    let val = match self.eval_expr_abs(e, sec, dot) {
                        Ok(Some(v)) => Some(v),
                        _ => eval_const_with(e, &self.consts),
                    };
                    if let Some(v) = val {
                        *a = v.to_string();
                    }
                }
            }
        }
        // Named arguments ("name=value") may appear in any order.
        let mut named: HashMap<String, String> = HashMap::new();
        let mut positional: Vec<String> = Vec::new();
        for a in args.drain(..) {
            let t = a.trim();
            if let Some(eq) = find_top_level_eq(t) {
                let lhs = t[..eq].trim();
                if md.params.iter().any(|(pn, _, _)| pn == lhs) {
                    named.insert(lhs.to_string(), t[eq + 1..].trim().to_string());
                    continue;
                }
            }
            positional.push(a);
        }
        let mut vals: Vec<(String, String)> = Vec::new();
        let mut ai = 0usize;
        let strip_quotes = |s: &str| -> String {
            let t = s.trim();
            if t.len() >= 2 && t.starts_with('"') && t.ends_with('"') {
                t[1..t.len() - 1].to_string()
            } else {
                t.to_string()
            }
        };
        for (pname, default, vararg) in &md.params {
            let v = if let Some(nv) = named.get(pname) {
                strip_quotes(nv)
            } else if *vararg {
                let v = if ai < positional.len() {
                    let joined: Vec<String> =
                        positional[ai..].iter().map(|x| strip_quotes(x)).collect();
                    joined.join(", ")
                } else {
                    String::new()
                };
                ai = positional.len();
                v
            } else if ai < positional.len() {
                let v = strip_quotes(&positional[ai]);
                ai += 1;
                v
            } else {
                default.clone().unwrap_or_default()
            };
            vals.push((pname.clone(), v));
        }
        self.macro_counter += 1;
        let uniq = self.macro_counter;
        self.expand_body(&md.body, &vals, uniq)
    }

    fn get_sec(&mut self, name: &str) -> usize {
        if let Some(&i) = self.sec_map.get(name) {
            return i;
        }
        let (ty, flags, nobits) = default_sec_props(name);
        let align = if flags & SHF_EXECINSTR != 0 { 4 } else { 1 };
        let idx = self.secs.len();
        self.secs.push(Sec {
            name: name.to_string(),
            base_name: name.to_string(),
            sub_num: 0,
            ty,
            flags,
            align,
            data: Vec::new(),
            nobits,
        });
        self.sec_map.insert(name.to_string(), idx);
        idx
    }

    fn get_sub_sec(&mut self, base: &str, sub: u32) -> usize {
        let key = if sub == 0 {
            base.to_string()
        } else {
            format!("{}\u{1}{}", base, sub)
        };
        if let Some(&i) = self.sec_map.get(&key) {
            return i;
        }
        let base_idx = self.get_sec(base);
        let (ty, flags, align, nobits) = {
            let s = &self.secs[base_idx];
            (s.ty, s.flags, s.align, s.nobits)
        };
        let idx = self.secs.len();
        self.secs.push(Sec {
            name: base.to_string(),
            base_name: base.to_string(),
            sub_num: sub,
            ty,
            flags,
            align,
            data: Vec::new(),
            nobits,
        });
        self.sec_map.insert(key, idx);
        idx
    }

    fn get_or_create_sec(&mut self, name: &str, flags: Option<u64>, ty: Option<u32>) -> usize {
        if let Some(&i) = self.sec_map.get(name) {
            let s = &mut self.secs[i];
            if let Some(f) = flags {
                // explicit flags add to / override defaults: keep write/alloc consistent
                s.flags = f;
            }
            if let Some(t) = ty {
                s.ty = t;
                s.nobits = t == SHT_NOBITS;
            }
            return i;
        }
        let (dty, dflags, _nobits) = default_sec_props(name);
        let f = flags.unwrap_or(dflags);
        let t = ty.unwrap_or(dty);
        let align = if f & SHF_EXECINSTR != 0 { 4 } else { 1 };
        let idx = self.secs.len();
        self.secs.push(Sec {
            name: name.to_string(),
            base_name: name.to_string(),
            sub_num: 0,
            ty: t,
            flags: f,
            align,
            data: Vec::new(),
            nobits: t == SHT_NOBITS,
        });
        self.sec_map.insert(name.to_string(), idx);
        idx
    }

    fn switch_sec(&mut self, idx: usize) -> Result<(), String> {
        if self.cur != idx {
            self.flush_lits()?;
            self.prev = Some(self.cur);
            self.cur = idx;
        }
        Ok(())
    }

    fn sym_entry(&mut self, name: &str) -> &mut SymInfo {
        if !self.syms.contains_key(name) {
            self.sym_order.push(name.to_string());
            self.syms.insert(name.to_string(), SymInfo::default());
        }
        self.syms.get_mut(name).unwrap()
    }

    fn define_label(&mut self, name: &str, sec: Option<usize>, off: u64) -> Result<(), String> {
        if self.labels.contains_key(name) {
            return Err(self.err(format!("symbol '{}' is already defined", name)));
        }
        let sec = sec.unwrap_or(self.cur);
        self.labels.insert(name.to_string(), (sec, off));
        self.label_order.push(name.to_string());
        // reset any previous anywhere; ensure sym entry exists
        if !self.syms.contains_key(name) {
            self.sym_order.push(name.to_string());
            self.syms.insert(name.to_string(), SymInfo::default());
        }
        Ok(())
    }

    fn align_to(&mut self, align: u64, fill: Option<u8>) {
        if align <= 1 {
            return;
        }
        let s = &mut self.secs[self.cur];
        if align > s.align {
            s.align = align;
        }
        let off = s.data.len();
        let rem = off % (align as usize);
        if rem != 0 {
            let pad = align as usize - rem;
            let is_exec = s.executable();
            if is_exec && fill.is_none() && pad % 4 == 0 && off % 4 == 0 {
                for _ in 0..pad / 4 {
                    s.data.extend_from_slice(&0xd503201fu32.to_le_bytes());
                }
            } else {
                let f = fill.unwrap_or(0);
                s.data.resize(off + pad, f);
            }
        }
    }

    // -- symbol name resolution for numeric local labels -------------------

    fn rewrite_numeric_refs(&self, expr: &str) -> String {
        // Replace tokens like 1b / 1f with .Lnum_<n>_<idx>.
        let bytes = expr.as_bytes();
        let mut out = String::new();
        let mut i = 0;
        while i < bytes.len() {
            let c = bytes[i];
            if c.is_ascii_digit() {
                // grab the whole alnum token
                let start = i;
                let mut j = i;
                while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                    j += 1;
                }
                let tok = &expr[start..j];
                let prev_is_ident = start > 0 && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_');
                if !prev_is_ident && tok.len() >= 2 && (tok.ends_with('b') || tok.ends_with('f')) {
                    let digits = &tok[..tok.len() - 1];
                    if digits.chars().all(|x| x.is_ascii_digit()) && !digits.is_empty() && !tok.starts_with("0x") {
                        if let Ok(n) = digits.parse::<u32>() {
                            let cnt = *self.num_counts.get(&n).unwrap_or(&0);
                            let idx = if tok.ends_with('b') {
                                if cnt == 0 {
                                    // leave as-is so it reports as undefined
                                    out.push_str(tok);
                                    i = j;
                                    continue;
                                }
                                cnt - 1
                            } else {
                                cnt
                            };
                            out.push_str(&format!(".Lnum_{}_{}", n, idx));
                            i = j;
                            continue;
                        }
                    }
                }
                out.push_str(tok);
                i = j;
                continue;
            }
            out.push(c as char);
            i += 1;
        }
        out
    }

    fn map_target(&self, t: &SymRef) -> SymRef {
        match &t.sym {
            Some(n) => {
                let r = self.rewrite_numeric_refs(n);
                SymRef { sym: Some(r), add: t.add }
            }
            None => t.clone(),
        }
    }

    // -- data emission -----------------------------------------------------

    fn emit_bytes_value(&mut self, size: u8, expr: &str) -> Result<(), String> {
        let expr = self.rewrite_numeric_refs(expr.trim());
        // Try immediate constant evaluation.
        if let Some(v) = encode::eval_const(&expr) {
            let s = &mut self.secs[self.cur];
            for i in 0..size {
                s.data.push(((v as u64) >> (8 * i as u32)) as u8);
            }
            return Ok(());
        }
        let off = self.secs[self.cur].offset();
        let sec = self.cur;
        self.secs[sec].data.extend(std::iter::repeat(0u8).take(size as usize));
        self.deferred.push(Deferred {
            sec,
            offset: off,
            size,
            expr,
        });
        Ok(())
    }

    fn emit_string(&mut self, s: &str, nul: bool) -> Result<(), String> {
        let sb = s.trim();
        if !sb.starts_with('"') || !sb.ends_with('"') || sb.len() < 2 {
            return Err(self.err(format!("bad string literal {}", sb)));
        }
        let body = &sb[1..sb.len() - 1];
        let mut bytes = Vec::new();
        let chars: Vec<char> = body.chars().collect();
        let mut i = 0;
        while i < chars.len() {
            let c = chars[i];
            if c != '\\' {
                let mut buf = [0u8; 4];
                bytes.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
                i += 1;
                continue;
            }
            i += 1;
            if i >= chars.len() {
                break;
            }
            let e = chars[i];
            i += 1;
            let b = match e {
                'n' => b'\n',
                't' => b'\t',
                'r' => b'\r',
                '0'..='7' => {
                    let mut v = e.to_digit(8).unwrap();
                    let mut cnt = 1;
                    while cnt < 3 && i < chars.len() {
                        if let Some(d) = chars[i].to_digit(8) {
                            v = v * 8 + d;
                            i += 1;
                            cnt += 1;
                        } else {
                            break;
                        }
                    }
                    v as u8
                }
                'x' => {
                    let mut v = 0u32;
                    let mut cnt = 0;
                    while cnt < 2 && i < chars.len() {
                        if let Some(d) = chars[i].to_digit(16) {
                            v = v * 16 + d;
                            i += 1;
                            cnt += 1;
                        } else {
                            break;
                        }
                    }
                    v as u8
                }
                'a' => 7,
                'b' => 8,
                'f' => 12,
                'v' => 11,
                '\\' => b'\\',
                '"' => b'"',
                '\'' => b'\'',
                other => other as u8,
            };
            bytes.push(b);
        }
        if nul {
            bytes.push(0);
        }
        self.secs[self.cur].data.extend_from_slice(&bytes);
        Ok(())
    }

    fn emit_zero(&mut self, len: usize, fill: u8) {
        let s = &mut self.secs[self.cur];
        s.data.resize(s.data.len() + len, fill);
    }

    // -- literal pools -----------------------------------------------------

    fn flush_lits(&mut self) -> Result<(), String> {
        if self.pending_lits.is_empty() {
            return Ok(());
        }
        let lits: Vec<LitEntry> = std::mem::take(&mut self.pending_lits);
        for lit in lits {
            let size = lit.size;
            let align = (size as u64).max(8);
            self.align_to(align, None);
            let off = self.secs[self.cur].offset();
            let sec = self.cur;
            self.define_label(&lit.label, Some(sec), off)?;
            self.emit_bytes_value(size, &lit.expr)?;
        }
        Ok(())
    }

    // -- directives --------------------------------------------------------

    fn parse_section_directive(&mut self, args: &str, push: bool) -> Result<(), String> {
        let parts = split_args(args);
        if parts.is_empty() {
            return Err(self.err(".section requires a name"));
        }
        let name = parts[0].trim().trim_matches('"').to_string();
        let mut flags: Option<u64> = None;
        let mut ty: Option<u32> = None;
        if parts.len() >= 2 {
            let f = parts[1].trim().trim_matches('"');
            flags = Some(flags_from_string(f));
        }
        for p in parts.iter().skip(2) {
            let t = p.trim().trim_start_matches('@').trim_start_matches('%').to_ascii_lowercase();
            if t == "nobits" {
                ty = Some(SHT_NOBITS);
            } else if t == "progbits" {
                ty = Some(SHT_PROGBITS);
            } else if t == "note" {
                ty = Some(7); // SHT_NOTE
            } else if t == "init_array" || t == "fini_array" {
                flags = Some(flags.unwrap_or(0) | SHF_ALLOC | SHF_WRITE);
                ty = Some(14); // SHT_INIT_ARRAY
            }
        }
        if push {
            self.sec_stack.push(self.cur);
        }
        let idx = self.get_or_create_sec(&name, flags, ty);
        self.switch_sec(idx)?;
        Ok(())
    }

    fn directive(&mut self, line: &str) -> Result<(), String> {
        let line = line.trim();
        let (name, rest) = match line.find(|c: char| c.is_whitespace()) {
            Some(p) => (&line[..p], line[p..].trim()),
            None => (line, ""),
        };
        let name_l = name.to_ascii_lowercase();
        match name_l.as_str() {
            ".text" | ".data" | ".rodata" | ".bss" => {
                let idx = self.get_or_create_sec(&name_l, None, None);
                // Executable default for .text: ensure align 4
                if name_l == ".text" && self.secs[idx].align < 4 {
                    self.secs[idx].align = 4;
                }
                self.switch_sec(idx)
            }
            ".section" => self.parse_section_directive(rest, false),
            ".pushsection" => self.parse_section_directive(rest, true),
            ".popsection" => {
                let prev = self.sec_stack.pop().ok_or_else(|| self.err(".popsection without .pushsection"))?;
                self.switch_sec(prev)
            }
            ".previous" => {
                if let Some(p) = self.prev {
                    self.switch_sec(p)
                } else {
                    Ok(())
                }
            }
            ".global" | ".globl" => {
                for s in split_args(rest) {
                    let s = s.trim();
                    if s.is_empty() {
                        continue;
                    }
                    let e = self.sym_entry(s);
                    if e.bind != STB_WEAK {
                        e.bind = STB_GLOBAL;
                    }
                    e.explicit_bind = true;
                }
                Ok(())
            }
            ".weak" => {
                for s in split_args(rest) {
                    let s = s.trim();
                    if s.is_empty() {
                        continue;
                    }
                    let e = self.sym_entry(s);
                    e.bind = STB_WEAK;
                    e.explicit_bind = true;
                }
                Ok(())
            }
            ".local" => {
                for s in split_args(rest) {
                    let s = s.trim();
                    if s.is_empty() {
                        continue;
                    }
                    let e = self.sym_entry(s);
                    e.bind = STB_LOCAL;
                    e.explicit_bind = true;
                }
                Ok(())
            }
            ".hidden" => {
                for s in split_args(rest) {
                    let s = s.trim();
                    if !s.is_empty() {
                        self.sym_entry(s).other = 2;
                    }
                }
                Ok(())
            }
            ".protected" => {
                for s in split_args(rest) {
                    let s = s.trim();
                    if !s.is_empty() {
                        self.sym_entry(s).other = 3;
                    }
                }
                Ok(())
            }
            ".internal" => {
                for s in split_args(rest) {
                    let s = s.trim();
                    if !s.is_empty() {
                        self.sym_entry(s).other = 1;
                    }
                }
                Ok(())
            }
            ".type" => {
                let parts = split_args(rest);
                if parts.len() >= 2 {
                    let sym = parts[0].trim();
                    let t = parts[1].trim().trim_start_matches('%').trim_start_matches('@').trim_matches('"').to_ascii_lowercase();
                    let ty = match t.as_str() {
                        "function" => STT_FUNC,
                        "object" => STT_OBJECT,
                        "tls_object" => STT_TLS,
                        "common" => 5,
                        "notype" => STT_NOTYPE,
                        _ => STT_NOTYPE,
                    };
                    let e = self.sym_entry(sym);
                    if ty != STT_NOTYPE || t == "notype" {
                        e.ty = ty;
                    }
                }
                Ok(())
            }
            ".size" => {
                let parts = split_args(rest);
                if parts.len() >= 2 {
                    let sym = parts[0].trim().to_string();
                    let expr = parts[1..].join(",");
                    let sec = self.cur;
                    let dot = self.secs[sec].offset();
                    let e = self.sym_entry(&sym);
                    e.size_expr = Some((expr, sec, dot));
                }
                Ok(())
            }
            ".p2align" => {
                let parts = split_args(rest);
                let n = encode::eval_const(parts.first().map(|s| s.as_str()).unwrap_or("0"))
                    .ok_or_else(|| self.err(".p2align expects a constant"))?;
                if n < 0 || n > 20 {
                    return Err(self.err(".p2align out of range"));
                }
                let fill = parts.get(1).and_then(|s| encode::eval_const(s)).map(|v| v as u8);
                self.align_to(1u64 << (n as u32), fill);
                Ok(())
            }
            ".align" => {
                let parts = split_args(rest);
                let n = encode::eval_const(parts.first().map(|s| s.as_str()).unwrap_or("0"))
                    .ok_or_else(|| self.err(".align expects a constant"))?;
                if n < 0 || n > 20 {
                    return Err(self.err(".align out of range"));
                }
                let fill = parts.get(1).and_then(|s| encode::eval_const(s)).map(|v| v as u8);
                self.align_to(1u64 << (n as u32), fill);
                Ok(())
            }
            ".balign" => {
                let parts = split_args(rest);
                let n = encode::eval_const(parts.first().map(|s| s.as_str()).unwrap_or("1"))
                    .ok_or_else(|| self.err(".balign expects a constant"))?;
                if n <= 0 || n > (1 << 20) {
                    return Err(self.err(".balign out of range"));
                }
                let fill = parts.get(1).and_then(|s| encode::eval_const(s)).map(|v| v as u8);
                self.align_to(n as u64, fill);
                Ok(())
            }
            ".byte" => {
                for p in split_args(rest) {
                    if p.trim().is_empty() {
                        continue;
                    }
                    self.emit_bytes_value(1, &p)?;
                }
                Ok(())
            }
            ".2byte" | ".short" | ".hword" | ".half" => {
                for p in split_args(rest) {
                    self.emit_bytes_value(2, &p)?;
                }
                Ok(())
            }
            ".word" | ".long" | ".int" | ".4byte" => {
                for p in split_args(rest) {
                    self.emit_bytes_value(4, &p)?;
                }
                Ok(())
            }
            ".quad" | ".xword" | ".8byte" => {
                for p in split_args(rest) {
                    self.emit_bytes_value(8, &p)?;
                }
                Ok(())
            }
            ".ascii" => {
                for p in split_args(rest) {
                    self.emit_string(&p, false)?;
                }
                Ok(())
            }
            ".asciz" | ".string" => {
                for p in split_args(rest) {
                    self.emit_string(&p, true)?;
                }
                Ok(())
            }
            ".zero" | ".space" | ".skip" => {
                let parts = split_args(rest);
                let n = encode::eval_const(parts.first().map(|s| s.as_str()).unwrap_or("0"))
                    .ok_or_else(|| self.err(format!("{} expects a constant", name)))?;
                if n < 0 {
                    return Err(self.err(".zero with negative size"));
                }
                let fill = parts.get(1).and_then(|s| encode::eval_const(s)).map(|v| v as u8).unwrap_or(0);
                self.emit_zero(n as usize, fill);
                Ok(())
            }
            ".float" | ".single" => {
                for p in split_args(rest) {
                    let v: f32 = parse_float_literal(&p)? as f32;
                    self.secs[self.cur].data.extend_from_slice(&v.to_bits().to_le_bytes());
                }
                Ok(())
            }
            ".double" => {
                for p in split_args(rest) {
                    let v: f64 = parse_float_literal(&p)?;
                    self.secs[self.cur].data.extend_from_slice(&v.to_bits().to_le_bytes());
                }
                Ok(())
            }
            ".comm" => {
                let parts = split_args(rest);
                if parts.len() < 2 {
                    return Err(self.err(".comm expects name, size[, align]"));
                }
                let sym = parts[0].trim().to_string();
                let size = eval_const_with(&parts[1], &self.consts).ok_or_else(|| self.err(".comm size not constant"))? as u64;
                let align = if parts.len() >= 3 {
                    eval_const_with(&parts[2], &self.consts).ok_or_else(|| self.err(".comm align not constant"))? as u64
                } else {
                    1
                };
                let e = self.sym_entry(&sym);
                e.common = Some((size, if align == 0 { 1 } else { align }));
                if !e.explicit_bind {
                    e.bind = STB_GLOBAL;
                    e.explicit_bind = true;
                }
                if e.ty == STT_NOTYPE {
                    e.ty = STT_OBJECT;
                }
                Ok(())
            }
            ".lcomm" => {
                let parts = split_args(rest);
                if parts.len() < 2 {
                    return Err(self.err(".lcomm expects name, size[, align]"));
                }
                let sym = parts[0].trim().to_string();
                let size = eval_const_with(&parts[1], &self.consts).ok_or_else(|| self.err(".lcomm size not constant"))? as u64;
                let align = if parts.len() >= 3 {
                    eval_const_with(&parts[2], &self.consts).ok_or_else(|| self.err(".lcomm align not constant"))? as u64
                } else {
                    1
                };
                let align = if align == 0 { 1 } else { align };
                let bss = self.get_or_create_sec(".bss", None, None);
                {
                    let s = &mut self.secs[bss];
                    if align > s.align {
                        s.align = align;
                    }
                    let off = s.data.len() as u64;
                    let rem = off % align;
                    if rem != 0 {
                        let pad = (align - rem) as usize;
                        s.data.resize(s.data.len() + pad, 0);
                    }
                }
                let off = self.secs[bss].offset();
                self.define_label(&sym, Some(bss), off)?;
                let new_len = self.secs[bss].data.len() + size as usize;
                self.secs[bss].data.resize(new_len, 0);
                let e = self.sym_entry(&sym);
                e.bind = STB_LOCAL;
                e.explicit_bind = true;
                e.size = Some(size);
                e.ty = STT_OBJECT;
                Ok(())
            }
            ".set" | ".equ" | ".equiv" => {
                let parts = split_args(rest);
                if parts.len() < 2 {
                    return Err(self.err(format!("{} expects name, expr", name)));
                }
                let sym = parts[0].trim().to_string();
                let expr = parts[1..].join(",");
                self.do_set(&sym, &expr)
            }
            ".subsection" => {
                let n = eval_const_with(rest, &self.consts)
                    .ok_or_else(|| self.err(".subsection expects a constant"))?;
                let base = self.secs[self.cur].base_name.clone();
                let idx = self.get_sub_sec(&base, n.max(0) as u32);
                self.switch_sec(idx)
            }
            ".org" => {
                let expr = rest.trim().to_string();
                let cur_off = self.secs[self.cur].offset();
                let target = self
                    .eval_expr_abs_parse(&expr, self.cur, cur_off)?
                    .ok_or_else(|| self.err(format!(".org expression '{}' is not resolvable", expr)))?;
                if target < 0 {
                    return Err(self.err(".org negative target"));
                }
                let target = target as u64;
                if target < cur_off {
                    return Err(self.err(format!(
                        ".org moves location counter backwards ({} -> {})",
                        cur_off, target
                    )));
                }
                let pad = (target - cur_off) as usize;
                let new_len = self.secs[self.cur].data.len() + pad;
                self.secs[self.cur].data.resize(new_len, 0);
                Ok(())
            }
            ".error" => {
                if self.active() {
                    Err(self.err(format!(".error: {}", rest.trim())))
                } else {
                    Ok(())
                }
            }
            ".warning" | ".print" => Ok(()),
            ".ltorg" | ".pool" => self.flush_lits(),
            ".req" => {
                // name .req reg written as `name .req x5`; handled in statement path.
                let parts = split_args(rest);
                if parts.len() >= 2 {
                    let alias = parts[0].trim().to_string();
                    let target = parts[1].trim().to_string();
                    self.reg_aliases.insert(alias, target);
                }
                Ok(())
            }
            ".unreq" => {
                for p in split_args(rest) {
                    self.reg_aliases.remove(p.trim());
                }
                Ok(())
            }
            ".file" | ".ident" | ".loc" | ".arch" | ".arch_extension" | ".cpu" | ".fpu"
            | ".option" | ".eabi_attribute" | ".syntax" | ".code" | ".tlsdescseq"
            | ".variant_pcs" | ".note" | ".noaltmacro" => {
                if name.eq_ignore_ascii_case(".noaltmacro") {
                    self.altmacro = false;
                }
                Ok(())
            }
            ".altmacro" => {
                self.altmacro = true;
                Ok(())
            }
            ".inst" => {
                for p in split_args(rest) {
                    let v = eval_const_with(&p, &self.consts)
                        .ok_or_else(|| self.err(".inst expects a constant"))?;
                    self.secs[self.cur]
                        .data
                        .extend_from_slice(&(v as u32).to_le_bytes());
                }
                Ok(())
            }
            ".incbin" => {
                let parts = split_args(rest);
                if parts.is_empty() {
                    return Err(self.err(".incbin requires a file name"));
                }
                let mut fname = parts[0].trim().to_string();
                if fname.starts_with('"') && fname.ends_with('"') && fname.len() >= 2 {
                    fname = fname[1..fname.len() - 1].to_string();
                }
                if fname.is_empty() {
                    return Err(self.err(".incbin requires a file name"));
                }
                let mut data = match std::fs::read(&fname) {
                    Ok(d) => d,
                    Err(_) => {
                        let alt = std::path::Path::new(&self.display)
                            .parent()
                            .map(|dir| dir.join(&fname));
                        match alt.as_ref().and_then(|p| std::fs::read(p).ok()) {
                            Some(d) => d,
                            None => {
                                return Err(self.err(format!(".incbin cannot read '{}'", fname)))
                            }
                        }
                    }
                };
                if parts.len() > 1 && !parts[1].trim().is_empty() {
                    let skip = eval_const_with(&parts[1], &self.consts)
                        .ok_or_else(|| self.err(".incbin skip not constant"))?;
                    if skip < 0 {
                        return Err(self.err(".incbin negative skip"));
                    }
                    let skip = (skip as usize).min(data.len());
                    data.drain(..skip);
                }
                if parts.len() > 2 && !parts[2].trim().is_empty() {
                    let cnt = eval_const_with(&parts[2], &self.consts)
                        .ok_or_else(|| self.err(".incbin count not constant"))?;
                    if cnt < 0 {
                        return Err(self.err(".incbin negative count"));
                    }
                    let cnt = (cnt as usize).min(data.len());
                    data.truncate(cnt);
                }
                self.secs[self.cur].data.extend_from_slice(&data);
                Ok(())
            }
            ".fill" => {
                let parts = split_args(rest);
                let repeat = eval_const_with(parts.first().map(|s| s.as_str()).unwrap_or("0"), &self.consts)
                    .ok_or_else(|| self.err(".fill repeat not constant"))?;
                let size = if parts.len() >= 2 {
                    eval_const_with(&parts[1], &self.consts).unwrap_or(1)
                } else {
                    1
                };
                let value = if parts.len() >= 3 {
                    eval_const_with(&parts[2], &self.consts).unwrap_or(0)
                } else {
                    0
                };
                if repeat < 0 || size < 0 || size > 16 {
                    return Err(self.err(".fill bad arguments"));
                }
                for _ in 0..repeat {
                    for b in 0..size {
                        let byte = ((value as u64) >> (8 * b as u32)) as u8;
                        self.secs[self.cur].data.push(byte);
                    }
                }
                Ok(())
            }
            _ if name_l.starts_with(".cfi_") => Ok(()),
            _ => Err(self.err(format!("unsupported directive '{}'", name))),
        }
    }

    fn do_set(&mut self, sym: &str, expr: &str) -> Result<(), String> {
        let expr = self.rewrite_numeric_refs(expr.trim());
        if expr == "." {
            let off = self.secs[self.cur].offset();
            if !self.labels.contains_key(sym) {
                self.define_label(sym, None, off)?;
            }
            return Ok(());
        }
        if let Some(v) = eval_const_with(&expr, &self.consts) {
            self.consts.insert(sym.to_string(), v);
            let e = self.sym_entry(sym);
            e.abs = Some(v);
            return Ok(());
        }
        // symbol + addend alias
        if let Ok(sr) = encode::parse_sym_ref(&expr) {
            if let Some(t) = sr.sym {
                let ok_ident = !t.is_empty()
                    && t.chars()
                        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '$' | '@'));
                if ok_ident {
                    let e = self.sym_entry(sym);
                    e.alias = Some((t, sr.add));
                    return Ok(());
                }
            }
        }
        // `.set sym, expr` with forward labels: defer as an equation
        let sec = self.cur;
        let dot = self.secs[sec].offset();
        self.equs.push((sym.to_string(), expr, sec, dot));
        Ok(())
    }

    // -- instructions ------------------------------------------------------

    fn expand_reg_aliases(&self, operands: &str) -> String {
        if self.reg_aliases.is_empty() {
            return operands.to_string();
        }
        let chars: Vec<char> = operands.chars().collect();
        let mut out = String::new();
        let mut i = 0usize;
        let mut in_str: Option<char> = None;
        while i < chars.len() {
            let c = chars[i];
            if let Some(q) = in_str {
                out.push(c);
                if c == '\\' && i + 1 < chars.len() {
                    out.push(chars[i + 1]);
                    i += 2;
                    continue;
                }
                if c == q {
                    in_str = None;
                }
                i += 1;
                continue;
            }
            if c == '"' || c == '\'' {
                in_str = Some(c);
                out.push(c);
                i += 1;
                continue;
            }
            if c.is_ascii_alphabetic() || c == '_' || c == '.' {
                let mut j = i;
                let mut tok = String::new();
                while j < chars.len()
                    && (chars[j].is_ascii_alphanumeric()
                        || matches!(chars[j], '_' | '.' | '$' | '@'))
                {
                    tok.push(chars[j]);
                    j += 1;
                }
                if let Some(r) = self.reg_aliases.get(&tok) {
                    out.push_str(r);
                } else {
                    out.push_str(&tok);
                }
                i = j;
                continue;
            }
            out.push(c);
            i += 1;
        }
        out
    }

    fn fold_hash_label_exprs(&self, s: &str) -> String {
        let bytes = s.as_bytes();
        let mut out = String::new();
        let mut i = 0usize;
        while i < bytes.len() {
            if bytes[i] == b'#' {
                let mut j = i + 1;
                while j < bytes.len() && (bytes[j] as char).is_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && bytes[j] == b':' {
                    // relocation modifier like #:lo12:sym
                    out.push('#');
                    i += 1;
                    continue;
                }
                if j < bytes.len() && bytes[j] == b'(' {
                    let mut depth = 0i32;
                    let mut k = j;
                    let mut close = None;
                    while k < bytes.len() {
                        match bytes[k] {
                            b'(' => depth += 1,
                            b')' => {
                                depth -= 1;
                                if depth == 0 {
                                    close = Some(k);
                                    break;
                                }
                            }
                            _ => {}
                        }
                        k += 1;
                    }
                    if let Some(k) = close {
                        let inner = &s[j + 1..k];
                        let sec = self.cur;
                        let dot = self.secs[sec].offset();
                        if let Ok(Some(v)) = self.eval_expr_abs(inner, sec, dot) {
                            out.push_str(&format!("#{}", v));
                            i = k + 1;
                            continue;
                        }
                    }
                } else if j < bytes.len() {
                    let mut k = j;
                    let mut depth = 0i32;
                    while k < bytes.len() {
                        let ch = bytes[k];
                        match ch {
                            b'(' | b'[' | b'{' => depth += 1,
                            b')' | b']' | b'}' => {
                                if depth == 0 {
                                    break;
                                }
                                depth -= 1;
                            }
                            b',' | b';' if depth == 0 => break,
                            _ => {}
                        }
                        k += 1;
                    }
                    let inner = s[j..k].trim();
                    if !inner.is_empty() && !inner.contains('"') {
                        let sec = self.cur;
                        let dot = self.secs[sec].offset();
                        if let Ok(Some(v)) = self.eval_expr_abs(inner, sec, dot) {
                            out.push_str(&format!("#{}", v));
                            i = k;
                            continue;
                        }
                    }
                }
            }
            out.push(bytes[i] as char);
            i += 1;
        }
        out
    }

    fn fold_paren_const_exprs(&self, s: &str) -> String {
        let bytes = s.as_bytes();
        let mut out = String::new();
        let mut i = 0usize;
        let mut in_str = false;
        while i < bytes.len() {
            let c = bytes[i];
            if in_str {
                out.push(c as char);
                if c == b'"' && (i == 0 || bytes[i - 1] != b'\\') {
                    in_str = false;
                }
                i += 1;
                continue;
            }
            if c == b'"' {
                in_str = true;
                out.push('"');
                i += 1;
                continue;
            }
            if c == b'(' {
                let mut depth = 0i32;
                let mut k = i;
                let mut close = None;
                while k < bytes.len() {
                    match bytes[k] {
                        b'(' => depth += 1,
                        b')' => {
                            depth -= 1;
                            if depth == 0 {
                                close = Some(k);
                                break;
                            }
                        }
                        _ => {}
                    }
                    k += 1;
                }
                if let Some(k) = close {
                    let inner = &s[i + 1..k];
                    let has_label_or_dot = {
                        let b = inner.as_bytes();
                        let mut j = 0usize;
                        let mut found = false;
                        while j < b.len() {
                            if b[j].is_ascii_alphabetic()
                                || matches!(b[j], b'_' | b'.' | b'$' | b'@')
                            {
                                let st = j;
                                let mut q = j;
                                while q < b.len()
                                    && (b[q].is_ascii_alphanumeric()
                                        || matches!(b[q], b'_' | b'.' | b'$' | b'@'))
                                {
                                    q += 1;
                                }
                                let tok = &inner[st..q];
                                if tok == "." || self.labels.contains_key(tok) {
                                    found = true;
                                    break;
                                }
                                j = q;
                            } else {
                                j += 1;
                            }
                        }
                        found
                    };
                    if has_label_or_dot {
                        let sec = self.cur;
                        let dot = self.secs[sec].offset();
                        if let Ok(Some(v)) = self.eval_expr_abs(inner, sec, dot) {
                            out.push_str(&v.to_string());
                            i = k + 1;
                            continue;
                        }
                    }
                }
            }
            out.push(c as char);
            i += 1;
        }
        out
    }

    fn instruction(&mut self, line: &str) -> Result<(), String> {
        let line = line.trim();
        let (mnem, rest) = match line.find(|c: char| c.is_whitespace()) {
            Some(p) => (&line[..p], line[p..].trim()),
            None => (line, ""),
        };
        let m_l = mnem.to_ascii_lowercase();
        let rest = self.rewrite_numeric_refs(rest);
        let rest = self.fold_hash_label_exprs(&rest);
        let rest = self.fold_paren_const_exprs(&rest);
        let rest = rest.as_str();

        // ldr x0, =expr literal-load
        if (m_l == "ldr" || m_l == "ldrsw" || m_l == "ldrsw") && rest.contains('=') {
            let parts = split_args(rest);
            if parts.len() == 2 && parts[1].trim().starts_with('=') {
                let rt = encode::parse_reg(&parts[0]).ok_or_else(|| self.err(format!("bad ldr literal destination '{}'", parts[0])))?;
                let expr = parts[1].trim()[1..].trim().to_string();
                let size = match rt {
                    Reg::X(_) => 8u8,
                    Reg::W(_) => 4u8,
                    Reg::S(_) => 4u8,
                    Reg::D(_) => 8u8,
                    _ => 8u8,
                };
                let idx = self.pool_counter;
                self.pool_counter += 1;
                let label = format!(".Llit_{}", idx);
                self.pending_lits.push(LitEntry { label: label.clone(), expr, size });
                let newline = format!("{}, {}", parts[0].trim(), label);
                return self.encode_one(&m_l, &newline);
            }
        }
        let rest2 = self.expand_reg_aliases(rest);
        self.encode_one(&m_l, &rest2)
    }

    fn encode_one(&mut self, m: &str, operands: &str) -> Result<(), String> {
        let mut enc = encode::encode(m, operands).map_err(|e| self.err(format!("{} {}", m, e)))?;
        if let Some(f) = &mut enc.fixup {
            let mapped = self.map_target(&f.target);
            f.target = mapped;
        }
        let off = self.secs[self.cur].offset();
        let sec = self.cur;
        self.secs[sec].data.extend_from_slice(&enc.word.to_le_bytes());
        if let Some(f) = enc.fixup {
            self.pending.push(Pending {
                sec,
                offset: off,
                kind: PKind::Insn(f.kind),
                sym: f.target.sym,
                addend: f.target.add,
                size_log2: f.size_log2,
            });
        }
        Ok(())
    }

    // -- top-level line handling ------------------------------------------

    fn process_statement(&mut self, stmt: &str) -> Result<(), String> {
        let mut cur = stmt.trim().to_string();
        loop {
            if cur.is_empty() {
                return Ok(());
            }
            // Conditional directives should be recognized even when inactive.
            {
                let (fw, rest) = split_first_word(&cur);
                if self.handle_conditional(fw, rest)? {
                    return Ok(());
                }
                let fwl = fw.to_ascii_lowercase();
                if matches!(
                    fwl.as_str(),
                    ".macro" | ".irp" | ".rept" | ".rep" | ".purgem" | ".endm" | ".exitm"
                ) {
                    if !self.active() {
                        return Ok(());
                    }
                    match fwl.as_str() {
                        ".macro" => {
                            let (name0, param0) = split_first_word(rest);
                            let (name, paramtxt): (String, String) = if let Some(ci) = name0.find(',') {
                                let n = name0[..ci].trim().to_string();
                                let tail = name0[ci + 1..].trim();
                                let pt = if tail.is_empty() {
                                    param0.to_string()
                                } else if param0.is_empty() {
                                    tail.to_string()
                                } else {
                                    format!("{}, {}", tail, param0)
                                };
                                (n, pt)
                            } else {
                                (name0.trim_end_matches(',').to_string(), param0.to_string())
                            };
                            if name.is_empty() {
                                return Err(self.err(".macro requires a name"));
                            }
                            let mut ptoks = split_args(&paramtxt);
                            if ptoks.len() == 1 && paramtxt.contains(char::is_whitespace) {
                                ptoks = paramtxt.split_whitespace().map(|x| x.to_string()).collect();
                            }
                            let mut params = Vec::new();
                            for tok in ptoks {
                                let mut p = tok.trim().to_string();
                                let mut vararg = false;
                                let mut default = None;
                                if let Some(ci) = p.find(':') {
                                    let kind = p[ci + 1..].trim().to_ascii_lowercase();
                                    if kind == "vararg" {
                                        vararg = true;
                                    }
                                    p = p[..ci].trim().to_string();
                                }
                                if let Some(eq) = p.find('=') {
                                    default = Some(p[eq + 1..].trim().to_string());
                                    p = p[..eq].trim().to_string();
                                }
                                if p.is_empty() {
                                    continue;
                                }
                                params.push((p, default, vararg));
                            }
                            self.capture = Some(Capture::Macro(name, params));
                            self.capture_body.clear();
                            self.capture_depth = 0;
                        }
                        ".irp" => {
                            let args = split_args(rest);
                            if args.len() < 2 {
                                return Err(self.err(".irp expects symbol, values"));
                            }
                            let p = args[0].trim().to_string();
                            let vals: Vec<String> = args[1..].iter().map(|x| x.trim().to_string()).collect();
                            self.capture = Some(Capture::Irp(p, vals));
                            self.capture_body.clear();
                            self.capture_depth = 0;
                        }
                        ".rept" | ".rep" => {
                            let expr = self.rewrite_numeric_refs(rest.trim());
                            let sec = self.cur;
                            let dot = self.secs[sec].offset();
                            let n = match self.eval_expr_abs(&expr, sec, dot)? {
                                Some(v) => v,
                                None => eval_const_with(&expr, &self.consts)
                                    .ok_or_else(|| self.err(".rept expects a constant"))?,
                            };
                            self.capture = Some(Capture::Rept(n));
                            self.capture_body.clear();
                            self.capture_depth = 0;
                        }
                        ".purgem" => {
                            for n in split_args(rest) {
                                self.macros.remove(n.trim());
                            }
                        }
                        _ => {}
                    }
                    return Ok(());
                }
                if !self.active() {
                    return Ok(());
                }
            }
            // label definition? find ':' outside quotes/brackets
            if let Some(colon) = find_label_colon(&cur) {
                let lab = cur[..colon].trim();
                if !lab.is_empty() && lab.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '$' | '@')) {
                    // numeric local label?
                    if lab.chars().all(|c| c.is_ascii_digit()) {
                        let n: u32 = lab.parse().map_err(|_| self.err(format!("bad local label '{}'", lab)))?;
                        let cnt = *self.num_counts.get(&n).unwrap_or(&0);
                        let name = format!(".Lnum_{}_{}", n, cnt);
                        let off = self.secs[self.cur].offset();
                        self.define_label(&name, None, off)?;
                        self.num_counts.insert(n, cnt + 1);
                    } else {
                        let off = self.secs[self.cur].offset();
                        self.define_label(lab, None, off)?;
                    }
                    cur = cur[colon + 1..].trim().to_string();
                    continue;
                }
            }
            break;
        }
        if cur.is_empty() {
            return Ok(());
        }
        // `name .req reg` register alias
        {
            let parts: Vec<&str> = cur.split_whitespace().collect();
            if parts.len() >= 3 && parts[1].eq_ignore_ascii_case(".req") {
                self.reg_aliases.insert(parts[0].to_string(), parts[2].to_string());
                return Ok(());
            }
        }
        // Macro invocation (takes precedence over symbol assignment syntax).
        {
            let (fw, rest) = split_first_word(&cur);
            if let Some(md) = self.macros.get(fw).cloned() {
                return self.invoke_macro(&md, rest);
            }
        }
        // `name = expr` alias/constant
        if let Some(eq) = find_top_level_eq(&cur) {
            let lhs = cur[..eq].trim();
            if is_ident_name(lhs) || lhs.chars().all(|c| c.is_ascii_digit() || c == '_') {
                let rhs = cur[eq + 1..].trim().to_string();
                return self.do_set(lhs, &rhs);
            }
        }
        if cur.starts_with('.') {
            return self.directive(&cur);
        }
        self.instruction(&cur)
    }

    fn process_line(&mut self, line: &str, in_block: &mut bool) -> Result<(), String> {
        // strip block comments and // comments outside strings
        let mut cleaned = String::new();
        let chars: Vec<char> = line.chars().collect();
        let mut i = 0;
        let mut in_str = false;
        while i < chars.len() {
            let c = chars[i];
            if *in_block {
                if c == '*' && i + 1 < chars.len() && chars[i + 1] == '/' {
                    *in_block = false;
                    i += 2;
                } else {
                    i += 1;
                }
                continue;
            }
            if in_str {
                cleaned.push(c);
                if c == '\\' && i + 1 < chars.len() {
                    cleaned.push(chars[i + 1]);
                    i += 2;
                    continue;
                }
                if c == '"' {
                    in_str = false;
                }
                i += 1;
                continue;
            }
            if c == '"' {
                in_str = true;
                cleaned.push(c);
                i += 1;
                continue;
            }
            if c == '/' && i + 1 < chars.len() && chars[i + 1] == '/' {
                break;
            }
            if c == '/' && i + 1 < chars.len() && chars[i + 1] == '*' {
                *in_block = true;
                i += 2;
                continue;
            }
            cleaned.push(c);
            i += 1;
        }
        let t = cleaned.trim();
        let t_owned = t.replace(".inst(", ".inst (");
        let t = t_owned.as_str();
        if t.is_empty() {
            return Ok(());
        }
        if t.starts_with('#') {
            // cpp line markers / comments
            return Ok(());
        }
        if self.capture.is_some() {
            let (fw, _) = split_first_word(t);
            let is_macro = matches!(self.capture, Some(Capture::Macro(..)));
            if is_macro {
                if fw.eq_ignore_ascii_case(".macro") {
                    self.capture_depth += 1;
                    if !t.is_empty() {
                        self.capture_body.push(t.to_string());
                    }
                    return Ok(());
                }
                if fw.eq_ignore_ascii_case(".endm") {
                    if self.capture_depth > 0 {
                        self.capture_depth -= 1;
                        if !t.is_empty() {
                            self.capture_body.push(t.to_string());
                        }
                        return Ok(());
                    }
                    let cap = self.capture.take().unwrap();
                    let body = std::mem::take(&mut self.capture_body);
                    if let Capture::Macro(name, params) = cap {
                        self.macros.insert(name, MacroDef { params, body });
                    }
                    self.capture_depth = 0;
                    return Ok(());
                }
                // `.irp`/`.rept` inside a macro body are raw text for now.
                if !t.is_empty() {
                    self.capture_body.push(t.to_string());
                }
                return Ok(());
            }
            // Capture::Irp / Capture::Rept
            if fw.eq_ignore_ascii_case(".irp") || fw.eq_ignore_ascii_case(".rept") || fw.eq_ignore_ascii_case(".rep") {
                self.capture_depth += 1;
                if !t.is_empty() {
                    self.capture_body.push(t.to_string());
                }
                return Ok(());
            }
            if fw.eq_ignore_ascii_case(".endr") {
                if self.capture_depth > 0 {
                    self.capture_depth -= 1;
                    if !t.is_empty() {
                        self.capture_body.push(t.to_string());
                    }
                    return Ok(());
                }
                let cap = self.capture.take().unwrap();
                let body = std::mem::take(&mut self.capture_body);
                match cap {
                    Capture::Macro(..) => unreachable!(),
                    Capture::Irp(p, vals) => {
                        for v in vals {
                            self.macro_counter += 1;
                            let uniq = self.macro_counter;
                            self.expand_body(&body, &[(p.clone(), v)], uniq)?;
                        }
                    }
                    Capture::Rept(n) => {
                        for _ in 0..n.max(0) {
                            self.macro_counter += 1;
                            let uniq = self.macro_counter;
                            self.expand_body(&body, &[], uniq)?;
                        }
                    }
                }
                return Ok(());
            }
            if !t.is_empty() {
                self.capture_body.push(t.to_string());
            }
            return Ok(());
        }
        // split on ';' outside strings
        let mut stmts = Vec::new();
        let mut cur = String::new();
        let mut in_s = false;
        let mut prev_bs = false;
        for c in t.chars() {
            if in_s {
                cur.push(c);
                if c == '"' && !prev_bs {
                    in_s = false;
                }
                prev_bs = c == '\\' && !prev_bs;
                continue;
            }
            if c == '"' {
                in_s = true;
                cur.push(c);
                prev_bs = false;
                continue;
            }
            if c == ';' {
                stmts.push(std::mem::take(&mut cur));
            } else {
                cur.push(c);
            }
        }
        if !cur.trim().is_empty() {
            stmts.push(cur);
        }
        for s in stmts {
            self.process_statement(&s)?;
        }
        Ok(())
    }

    fn eval_expr_abs_parse(&self, expr: &str, sec: usize, dot: u64) -> Result<Option<i64>, String> {
        self.eval_expr_abs(expr, sec, dot)
    }

    /// Merge subsection fragments (`.subsection N`) into their base output
    /// sections, remapping labels, pending fixups and deferred expressions to
    /// final section indices and offsets.
    fn merge_subsections(&mut self) -> Result<(), String> {
        let mut groups: Vec<(String, Vec<(u32, usize)>)> = Vec::new();
        for (i, s) in self.secs.iter().enumerate() {
            if let Some(g) = groups.iter_mut().find(|(n, _)| n == &s.base_name) {
                g.1.push((s.sub_num, i));
            } else {
                groups.push((s.base_name.clone(), vec![(s.sub_num, i)]));
            }
        }
        let need = groups.iter().any(|(_, v)| v.len() > 1 || v[0].0 != 0);
        if !need {
            return Ok(());
        }
        let mut out_idx = vec![0usize; self.secs.len()];
        let mut base_off = vec![0u64; self.secs.len()];
        let mut out_secs: Vec<Sec> = Vec::new();
        for (gi, (base, mut subs)) in groups.into_iter().enumerate() {
            subs.sort_by_key(|(n, _)| *n);
            let first_idx = subs[0].1;
            let ty = self.secs[first_idx].ty;
            let flags = self.secs[first_idx].flags;
            let nobits = self.secs[first_idx].nobits;
            let mut align = 1u64;
            let mut data: Vec<u8> = Vec::new();
            for (sn, si) in subs {
                align = align.max(self.secs[si].align);
                out_idx[si] = gi;
                base_off[si] = data.len() as u64;
                if !self.secs[si].data.is_empty() {
                    data.extend_from_slice(&self.secs[si].data);
                }
                let _ = sn;
            }
            out_secs.push(Sec {
                name: base.clone(),
                base_name: base,
                sub_num: 0,
                ty,
                flags,
                align,
                data,
                nobits,
            });
        }
        // Remap labels.
        let old_labels = std::mem::take(&mut self.labels);
        for (name, (isec, off)) in old_labels {
            let oi = out_idx[isec];
            self.labels.insert(name, (oi, off + base_off[isec]));
        }
        // Remap pending fixups.
        for p in self.pending.iter_mut() {
            let isec = p.sec;
            p.sec = out_idx[isec];
            p.offset += base_off[isec];
        }
        // Remap deferred data expressions.
        for d in self.deferred.iter_mut() {
            let isec = d.sec;
            d.sec = out_idx[isec];
            d.offset += base_off[isec];
        }
        // Remap deferred .equ / .size expressions.
        for eq in self.equs.iter_mut() {
            let isec = eq.2;
            eq.2 = out_idx[isec];
            eq.3 += base_off[isec];
        }
        for e in self.syms.values_mut() {
            if let Some((expr, isec, dot)) = e.size_expr.take() {
                let oi = out_idx[isec];
                e.size_expr = Some((expr, oi, dot + base_off[isec]));
            }
        }
        // Rebuild section map for base names.
        self.sec_map.clear();
        for (i, s) in out_secs.iter().enumerate() {
            self.sec_map.insert(s.name.clone(), i);
        }
        self.secs = out_secs;
        self.cur = 0;
        self.prev = None;
        self.sec_stack.clear();
        Ok(())
    }

    // -- finalize ----------------------------------------------------------

    fn assemble(mut self) -> Result<ObjectFile, String> {
        let timing = std::env::var_os("RCC_A64_TIMING").is_some();
        let mut tp = std::time::Instant::now();
        let mut lap = |name: &str, tp: &mut std::time::Instant| {
            if timing {
                eprintln!("[a64 timing]   {}: {:?}", name, tp.elapsed());
            }
            *tp = std::time::Instant::now();
        };
        // flush all literal pools
        self.flush_lits()?;
        self.merge_subsections()?;
        lap("flush+merge", &mut tp);

        // Evaluate `.set`/`.equ` equations that referenced forward labels.
        let equs = std::mem::take(&mut self.equs);
        for (sym, expr, sec, dot) in equs {
            if let Some(v) = self.eval_expr_abs(&expr, sec, dot)? {
                self.consts.insert(sym.clone(), v);
                let e = self.sym_entry(&sym);
                e.abs = Some(v);
            } else {
                return Err(self.err(format!(".set {} expression is not resolvable", sym)));
            }
        }
        lap("equs", &mut tp);

        // Evaluate deferred data expressions: either write constant bytes or
        // queue a data relocation.
        let deferred = std::mem::take(&mut self.deferred);
        let mut data_relocs: Vec<Pending> = Vec::new();
        for d in deferred {
            let val = self.eval_data_expr(&d.expr, d.sec, d.offset, d.size)?;
            match val {
                DataVal::Const(v) => {
                    let data = &mut self.secs[d.sec].data;
                    let off = d.offset as usize;
                    for i in 0..d.size as usize {
                        if off + i < data.len() {
                            data[off + i] = ((v as u64) >> (8 * i as u32)) as u8;
                        }
                    }
                }
                DataVal::Reloc { sym, addend, pcrel, width } => {
                    data_relocs.push(Pending {
                        sec: d.sec,
                        offset: d.offset,
                        kind: if pcrel { PKind::DataPrel(width) } else { PKind::DataAbs(width) },
                        sym: Some(sym),
                        addend,
                        size_log2: 0,
                    });
                }
            }
        }
        self.pending.extend(data_relocs);
        lap("deferred", &mut tp);
        self.unresolved_refs = self.collect_refs();

        // Evaluate .size expressions.
        let sym_keys: Vec<String> = self.sym_order.clone();
        for name in &sym_keys {
            if let Some((expr, sec, dot)) = self.syms.get(name).and_then(|e| e.size_expr.clone()) {
                if let Some(v) = self.eval_expr_abs(&expr, sec, dot)? {
                    if v >= 0 {
                        if let Some(e) = self.syms.get_mut(name) {
                            e.size = Some(v as u64);
                        }
                    }
                }
            }
        }
        lap("sizes", &mut tp);

        // We need symbol indices, which depend on labels/syms; build symbol table first.
        let symtab = self.build_symtab();
        lap("symtab", &mut tp);

        // Resolve pending instruction fixups: patch locals, emit relocs for the rest.
        let pendings = std::mem::take(&mut self.pending);
        let mut relocs: Vec<ObjReloc> = Vec::new();
        for p in pendings {
            self.resolve_pending(&p, &symtab, &mut relocs)?;
        }
        lap("resolve_pending", &mut tp);

        // Build output sections.
        let mut sections: Vec<ObjSection> = Vec::new();
        for s in &self.secs {
            if s.nobits {
                sections.push(ObjSection::nobits(&s.name, s.flags, s.align.max(1), s.data.len()));
            } else {
                sections.push(ObjSection::progbits(&s.name, s.flags, s.align.max(1), s.data.clone()));
            }
        }
        lap("sections", &mut tp);
        Ok(ObjectFile {
            sections,
            symbols: symtab.symbols,
            relocs,
        })
    }

    fn build_symtab(&self) -> SymTab {
        let mut symbols: Vec<ObjSymbol> = Vec::new();
        symbols.push(ObjSymbol::new("", STB_LOCAL, STT_NOTYPE, Shndx::Undef, 0, 0));
        let mut sec_sym: Vec<usize> = Vec::new();
        for i in 0..self.secs.len() {
            sec_sym.push(symbols.len());
            symbols.push(ObjSymbol::new("", STB_LOCAL, STT_SECTION, Shndx::Index(i), 0, 0));
        }

        // Decide which names become symbols: labels (non .L), declared syms,
        // undefined referenced symbols, constants declared/abs.
        let mut names: Vec<String> = Vec::new();
        let mut seen: HashMap<String, ()> = HashMap::new();
        let mut add_name = |n: &str, names: &mut Vec<String>, seen: &mut HashMap<String, ()>| {
            if n.is_empty() || seen.contains_key(n) {
                return;
            }
            seen.insert(n.to_string(), ());
            names.push(n.to_string());
        };
        for n in &self.label_order {
            if !n.starts_with('.') {
                add_name(n, &mut names, &mut seen);
            }
        }
        for n in &self.sym_order {
            if n.starts_with('.') && !self.syms.get(n).map(|e| e.explicit_bind).unwrap_or(false) {
                continue;
            }
            add_name(n, &mut names, &mut seen);
        }
        // undefined symbols referenced by pending fixups
        for p in &self.pending {
            if let Some(s) = &p.sym {
                if !s.starts_with('.') && !s.starts_with("@sec:") {
                    add_name(s, &mut names, &mut seen);
                }
            }
        }
        for n in self.consts.keys() {
            if self.syms.get(n).map(|e| e.explicit_bind).unwrap_or(false) {
                add_name(n, &mut names, &mut seen);
            }
        }

        // Build entries first (locals then globals).
        struct Ent {
            name: String,
            bind: u8,
            ty: u8,
            other: u8,
            shndx: Shndx,
            value: u64,
            size: u64,
        }
        let mut ents: Vec<Ent> = Vec::new();
        let mut by_name: HashMap<String, usize> = HashMap::new();
        for name in &names {
            let info = self.syms.get(name).cloned().unwrap_or_default();
            let is_label = self.labels.contains_key(name);
            let is_const = self.consts.contains_key(name) || info.abs.is_some();
            let mut bind = if info.explicit_bind {
                info.bind
            } else if is_label || is_const {
                STB_LOCAL
            } else {
                STB_GLOBAL
            };
            let _ = &mut bind;
            let ty = info.ty;
            let other = info.other;
            let mut size = info.size.unwrap_or(0);
            let mut shndx = Shndx::Undef;
            let mut value = 0u64;
            if let Some(&(sec, off)) = self.labels.get(name) {
                shndx = Shndx::Index(sec);
                value = off;
            } else if let Some(&v) = self.consts.get(name) {
                // constant symbol: local unless explicitly global/weak
                shndx = Shndx::Abs;
                value = v as u64;
            } else if let Some(v) = info.abs {
                shndx = Shndx::Abs;
                value = v as u64;
            } else if let Some((sz, al)) = info.common {
                shndx = Shndx::Common;
                value = al;
                size = sz;
            } else if let Some((target, add)) = &info.alias {
                // resolved after initial table built
                let _ = (target, add);
            } else {
                // declared but undefined: if never referenced and only metadata, skip?
                if !info.explicit_bind && info.other == 0 {
                    // don't emit metadata-only unknown names
                }
            }
            if info.size.is_some() {
                size = info.size.unwrap();
            }
            let idx = ents.len();
            by_name.insert(name.clone(), idx);
            ents.push(Ent { name: name.clone(), bind, ty, other, shndx, value, size });
        }
        // resolve aliases (chains)
        for _ in 0..4 {
            for i in 0..ents.len() {
                let name = ents[i].name.clone();
                if let Some((target, add)) = self.syms.get(&name).and_then(|e| e.alias.clone()) {
                    if let Some(&ti) = by_name.get(&target) {
                        let (sh, v) = (ents[ti].shndx, ents[ti].value);
                        if !matches!(sh, Shndx::Undef) {
                            ents[i].shndx = sh;
                            ents[i].value = v.wrapping_add(add as u64);
                        }
                    } else if let Some(&v) = self.consts.get(&target) {
                        ents[i].shndx = Shndx::Abs;
                        ents[i].value = (v.wrapping_add(add)) as u64;
                    }
                }
            }
        }
        // order locals first, then globals
        let mut order: Vec<usize> = (0..ents.len()).collect();
        order.sort_by_key(|&i| {
            let is_global = ents[i].bind != STB_LOCAL;
            (if is_global { 1 } else { 0 }, i)
        });
        let mut final_idx: HashMap<String, usize> = HashMap::new();
        for i in order {
            let e = &ents[i];
            final_idx.insert(e.name.clone(), symbols.len());
            let mut symbol = ObjSymbol::new(&e.name, e.bind, e.ty, e.shndx, e.value, e.size);
            symbol.other = e.other;
            symbols.push(symbol);
        }
        SymTab { symbols, final_idx, sec_sym }
    }

    fn lookup_symbol(&self, name: &str) -> Option<(Option<usize>, u64, u8)> {
        // returns (section, offset/value, bind)
        if let Some(&(sec, off)) = self.labels.get(name) {
            let bind = self.syms.get(name).map(|s| s.bind).unwrap_or(STB_LOCAL);
            let explicit = self.syms.get(name).map(|s| s.explicit_bind).unwrap_or(false);
            let b = if explicit { bind } else { STB_LOCAL };
            return Some((Some(sec), off, b));
        }
        if let Some(&v) = self.consts.get(name) {
            let bind = self.syms.get(name).map(|s| s.bind).unwrap_or(STB_LOCAL);
            return Some((None, v as u64, bind));
        }
        if let Some(e) = self.syms.get(name) {
            if let Some((t, add)) = &e.alias {
                if let Some((sec, v, b)) = self.lookup_symbol(t) {
                    return Some((sec, v.wrapping_add(*add as u64), b));
                }
            }
            if let Some(v) = e.abs {
                return Some((None, v as u64, e.bind));
            }
        }
        None
    }

    fn is_local_symbol(&self, name: &str) -> bool {
        match self.lookup_symbol(name) {
            Some((sec, _, bind)) => sec.is_some() && bind == STB_LOCAL,
            None => true, // defined or undefined local label
        }
    }

    fn resolve_pending(&mut self, p: &Pending, st: &SymTab, relocs: &mut Vec<ObjReloc>) -> Result<(), String> {
        let fix = match &p.kind {
            PKind::Insn(k) => *k,
            _ => {
                // Data relocation
                let (width, pcrel) = match &p.kind {
                    PKind::DataAbs(w) => (*w, false),
                    PKind::DataPrel(w) => (*w, true),
                    _ => unreachable!(),
                };
                let ty = match (width, pcrel) {
                    (8, false) => 257,
                    (4, false) => 258,
                    (2, false) => 259,
                    (8, true) => 260,
                    (4, true) => 261,
                    (2, true) => 262,
                    _ => return Err(self.err(format!("unsupported data relocation width {}", width))),
                };
                let sym = p.sym.as_ref().ok_or_else(|| self.err("data relocation without symbol"))?;
                let (idx, add) = self.reloc_target(sym, p.addend, st)?;
                relocs.push(ObjReloc { section: p.sec, offset: p.offset, ty, sym: idx, addend: add });
                return Ok(());
            }
        };
        // Instruction fixups.
        let Some(symname) = &p.sym else {
            // absolute target: resolve where possible
            match fix {
                FixKind::AddAbsLo12 => {
                    let v = p.addend as u64 & 0xfff;
                    self.patch_word(p.sec, p.offset, |w| (w & !(0xfff << 10)) | ((v as u32) << 10));
                    return Ok(());
                }
                FixKind::LdstAbsLo12 => {
                    let v = (p.addend as u64 >> p.size_log2) & 0xfff;
                    self.patch_word(p.sec, p.offset, |w| (w & !(0xfff << 10)) | ((v as u32) << 10));
                    return Ok(());
                }
                FixKind::MovwUabs { shift, .. } | FixKind::MovwSabs { shift } => {
                    let chunk = ((p.addend as u64) >> shift) & 0xffff;
                    self.patch_word(p.sec, p.offset, |w| {
                        (w & !(0xffff << 5)) | ((chunk as u32) << 5)
                    });
                    return Ok(());
                }
                FixKind::MovwPrel { shift, .. } => {
                    let delta = p.addend.wrapping_sub(p.offset as i64);
                    let chunk = ((delta as u64) >> shift) & 0xffff;
                    self.patch_word(p.sec, p.offset, |w| {
                        (w & !(0xffff << 5)) | ((chunk as u32) << 5)
                    });
                    return Ok(());
                }
                _ => return Err(self.err(format!("instruction fixup {:?} requires a symbol", fix))),
            }
        };
        let local = if symname == "." {
            Some((Some(p.sec), p.offset, STB_LOCAL))
        } else {
            self.lookup_symbol(symname)
        };
        // Absolute constants (`.set`/`.equ` values, section-relative folded
        // expressions) can be patched directly without a symbol-table entry.
        if let Some((None, tval, _)) = local {
            let val = (tval as i64).wrapping_add(p.addend);
            match fix {
                FixKind::MovwUabs { shift, .. } | FixKind::MovwSabs { shift } => {
                    let chunk = ((val as u64) >> shift) & 0xffff;
                    self.patch_word(p.sec, p.offset, |w| {
                        (w & !(0xffff << 5)) | ((chunk as u32) << 5)
                    });
                    return Ok(());
                }
                FixKind::MovwPrel { shift, .. } => {
                    let delta = val.wrapping_sub(p.offset as i64);
                    let chunk = ((delta as u64) >> shift) & 0xffff;
                    self.patch_word(p.sec, p.offset, |w| {
                        (w & !(0xffff << 5)) | ((chunk as u32) << 5)
                    });
                    return Ok(());
                }
                FixKind::AddAbsLo12 => {
                    let v = (val as u64) & 0xfff;
                    self.patch_word(p.sec, p.offset, |w| {
                        (w & !(0xfff << 10)) | ((v as u32) << 10)
                    });
                    return Ok(());
                }
                FixKind::LdstAbsLo12 => {
                    let v = ((val as u64) >> p.size_log2) & 0xfff;
                    self.patch_word(p.sec, p.offset, |w| {
                        (w & !(0xfff << 10)) | ((v as u32) << 10)
                    });
                    return Ok(());
                }
                _ => {}
            }
        }
        let is_local = match &local {
            Some((Some(_sec), _, bind)) => *bind == STB_LOCAL,
            Some((None, _, _)) => true, // absolute constant
            None => true,               // undefined internal label? treated as local/error below
        };
        let defined = local.is_some();
        // Local same-section inline resolution for PC-relative instructions.
        let resolvable_inline = match fix {
            FixKind::Jump26 | FixKind::Call26 | FixKind::CondBr19 | FixKind::TestBr14
            | FixKind::AdrPrelLo21 | FixKind::LdrLiteral19 => is_local && defined,
            _ => false,
        };
        if resolvable_inline {
            let (tsec, tval, _) = local.unwrap();
            if fix == FixKind::AdrPrelLo21 || fix == FixKind::LdrLiteral19 || fix == FixKind::Jump26 || fix == FixKind::Call26 {
                // Allow same-section or absolute; cross-section for these can
                // still be resolved at assembly time for non-PIE? No: section
                // bases unknown, so only same section (or absolute) inline.
                if let Some(ts) = tsec {
                    if ts != p.sec {
                        // emit reloc instead
                        self.emit_insn_reloc(p, fix, symname, st, relocs)?;
                        return Ok(());
                    }
                }
            } else if let Some(ts) = tsec {
                if ts != p.sec {
                    self.emit_insn_reloc(p, fix, symname, st, relocs)?;
                    return Ok(());
                }
            }
            let target = tval as i64 + p.addend;
            let paddr = p.offset as i64;
            let delta = target - paddr;
            match fix {
                FixKind::Jump26 | FixKind::Call26 => {
                    if delta % 4 != 0 || delta < -(1 << 27) || delta > (1 << 27) - 4 {
                        return Err(self.err(format!("branch to '{}' out of range", symname)));
                    }
                    let imm = ((delta >> 2) as u32) & 0x03ff_ffff;
                    self.patch_word(p.sec, p.offset, |w| (w & !0x03ff_ffff) | imm);
                }
                FixKind::CondBr19 => {
                    if delta % 4 != 0 || delta < -(1 << 20) || delta > (1 << 20) - 4 {
                        return Err(self.err(format!("conditional branch to '{}' out of range", symname)));
                    }
                    let imm = ((delta >> 2) as u32) & 0x7ffff;
                    self.patch_word(p.sec, p.offset, |w| (w & !(0x7ffff << 5)) | (imm << 5));
                }
                FixKind::TestBr14 => {
                    if delta % 4 != 0 || delta < -(1 << 15) || delta > (1 << 15) - 4 {
                        return Err(self.err(format!("test branch to '{}' out of range", symname)));
                    }
                    let imm = ((delta >> 2) as u32) & 0x3fff;
                    self.patch_word(p.sec, p.offset, |w| (w & !(0x3fff << 5)) | (imm << 5));
                }
                FixKind::AdrPrelLo21 => {
                    if delta < -(1 << 20) || delta > (1 << 20) - 1 {
                        return Err(self.err(format!("adr to '{}' out of range", symname)));
                    }
                    let d = delta as u32;
                    self.patch_word(p.sec, p.offset, |w| {
                        (w & !((3 << 29) | (0x7ffff << 5)))
                            | ((d & 3) << 29)
                            | (((d >> 2) & 0x7ffff) << 5)
                    });
                }
                FixKind::LdrLiteral19 => {
                    if delta % 4 != 0 || delta < -(1 << 20) || delta > (1 << 20) - 4 {
                        return Err(self.err(format!("literal load to '{}' out of range", symname)));
                    }
                    let imm = ((delta >> 2) as u32) & 0x7ffff;
                    self.patch_word(p.sec, p.offset, |w| (w & !(0x7ffff << 5)) | (imm << 5));
                }
                _ => return Err(self.err(format!("unexpected inline fixup {:?}", fix))),
            }
            return Ok(());
        }
        self.emit_insn_reloc(p, fix, symname, st, relocs)
    }

    fn patch_word(&mut self, sec: usize, off: u64, f: impl FnOnce(u32) -> u32) {
        let data = &mut self.secs[sec].data;
        let o = off as usize;
        if o + 4 <= data.len() {
            let w = u32::from_le_bytes([data[o], data[o + 1], data[o + 2], data[o + 3]]);
            let nw = f(w);
            data[o..o + 4].copy_from_slice(&nw.to_le_bytes());
        }
    }

    fn emit_insn_reloc(&mut self, p: &Pending, fix: FixKind, symname: &str, st: &SymTab, relocs: &mut Vec<ObjReloc>) -> Result<(), String> {
        let ty: u32 = match fix {
            FixKind::Jump26 => 282,
            FixKind::Call26 => 283,
            FixKind::CondBr19 => 280,
            FixKind::TestBr14 => 279,
            FixKind::AdrPrelLo21 => 274,
            FixKind::AdrPrelPgHi21 => 275,
            FixKind::LdrLiteral19 => 273,
            FixKind::AddAbsLo12 => 277,
            FixKind::LdstAbsLo12 => match p.size_log2 {
                0 => 278,
                1 => 284,
                2 => 285,
                3 => 286,
                4 => 299,
                _ => return Err(self.err("bad LDST size")),
            },
            FixKind::MovwUabs { shift, nc } => match (shift, nc) {
                (0, false) => 263,
                (0, true) => 264,
                (16, false) => 265,
                (16, true) => 266,
                (32, false) => 267,
                (32, true) => 268,
                (48, _) => 269,
                _ => return Err(self.err("bad movw abs relocation shift")),
            },
            FixKind::MovwPrel { shift, nc } => match (shift, nc) {
                (0, false) => 287,
                (0, true) => 288,
                (16, false) => 289,
                (16, true) => 290,
                (32, false) => 291,
                (32, true) => 292,
                _ => return Err(self.err("bad movw prel relocation shift")),
            },
            FixKind::MovwSabs { shift } => match shift {
                0 => 270,
                16 => 271,
                32 => 272,
                _ => return Err(self.err("bad movw sabs relocation shift")),
            },
            FixKind::GotPage => 311,
            FixKind::GotLo12 => 312,
            FixKind::TprelHi12 | FixKind::TprelLo12 => {
                return Err(self.err("TLS IE/LE relocation not implemented yet"))
            }
        };
        let (idx, add) = self.reloc_target(symname, p.addend, st)?;
        relocs.push(ObjReloc { section: p.sec, offset: p.offset, ty, sym: idx, addend: add });
        Ok(())
    }

    fn reloc_target(&self, symname: &str, addend: i64, st: &SymTab) -> Result<(usize, i64), String> {
        if let Some(secname) = symname.strip_prefix("@sec:") {
            if let Some(&si) = self.sec_map.get(secname) {
                return Ok((st.sec_sym[si], addend));
            }
            return Err(self.err(format!("unknown section '{}'", secname)));
        }
        // Local symbols defined in a section are referenced via the section symbol.
        if let Some((Some(sec), off, bind)) = self.lookup_symbol(symname) {
            if bind == STB_LOCAL {
                if sec < st.sec_sym.len() {
                    return Ok((st.sec_sym[sec], off as i64 + addend));
                }
            }
        }
        if let Some(&idx) = st.final_idx.get(symname) {
            return Ok((idx, addend));
        }
        // Unknown/undefined symbol: should have been added in build_symtab.
        Err(self.err(format!("undefined symbol '{}' in relocation", symname)))
    }

    fn resolve_label_consts(&self, expr: &str, dot: u64) -> String {
        let bytes = expr.as_bytes();
        let mut out = String::new();
        let mut i = 0usize;
        let mut in_sq = false;
        while i < bytes.len() {
            let c = bytes[i];
            if in_sq {
                out.push(c as char);
                if c == b'\'' {
                    in_sq = false;
                }
                i += 1;
                continue;
            }
            if c == b'\'' {
                in_sq = true;
                out.push('\'');
                i += 1;
                continue;
            }
            if c.is_ascii_alphabetic() || matches!(c, b'_' | b'.' | b'$' | b'@') {
                let start = i;
                let mut j = i;
                while j < bytes.len()
                    && (bytes[j].is_ascii_alphanumeric()
                        || matches!(bytes[j], b'_' | b'.' | b'$' | b'@'))
                {
                    j += 1;
                }
                let tok = &expr[start..j];
                if tok == "." {
                    out.push_str(&dot.to_string());
                    i = j;
                    continue;
                }
                {
                    if let Some(&(_s, off)) = self.labels.get(tok) {
                        out.push_str(&off.to_string());
                        i = j;
                        continue;
                    }
                    if let Some(v) = self.consts.get(tok) {
                        out.push_str(&v.to_string());
                        i = j;
                        continue;
                    }
                    if let Some(e) = self.syms.get(tok) {
                        if let Some(a) = e.abs {
                            out.push_str(&a.to_string());
                            i = j;
                            continue;
                        }
                        if let Some((t, add)) = &e.alias {
                            if let Some(c) = self.consts.get(t) {
                                out.push_str(&(c + *add).to_string());
                                i = j;
                                continue;
                            }
                            if let Some(&(_s, off)) = self.labels.get(t) {
                                out.push_str(&(off as i64 + *add).to_string());
                                i = j;
                                continue;
                            }
                        }
                    }
                    if self.sec_map.contains_key(tok) {
                        out.push('0');
                        i = j;
                        continue;
                    }
                }
                out.push_str(tok);
                i = j;
                continue;
            }
            out.push(c as char);
            i += 1;
        }
        out
    }

    /// Evaluate an expression to a pure absolute integer (used by .size and .set).
    /// All symbols must be defined; values are resolved to section-relative or
    /// absolute numbers (no relocation produced).
    fn eval_expr_abs(&self, expr: &str, sec: usize, dot: u64) -> Result<Option<i64>, String> {
        let expr = self.rewrite_numeric_refs(expr);
        let expr = self.resolve_label_consts(&expr, dot);
        let mut p = SymParser { s: expr.as_bytes(), i: 0 };
        let v = match p.parse(&self.consts) {
            Ok(v) => v,
            Err(_) => return Ok(None),
        };
        let mut acc = v.k;
        for (name, coeff) in v.terms {
            if coeff == 0 {
                continue;
            }
            if name == "." {
                acc = acc.wrapping_add(coeff.wrapping_mul(dot as i64));
                continue;
            }
            if let Some(&c) = self.consts.get(&name) {
                acc = acc.wrapping_add(coeff.wrapping_mul(c));
                continue;
            }
            if let Some(&(_s, off)) = self.labels.get(&name) {
                acc = acc.wrapping_add(coeff.wrapping_mul(off as i64));
                continue;
            }
            if let Some(e) = self.syms.get(&name) {
                if let Some(a) = e.abs {
                    acc = acc.wrapping_add(coeff.wrapping_mul(a));
                    continue;
                }
                if let Some((t, add)) = &e.alias {
                    if let Some(&c) = self.consts.get(t) {
                        acc = acc.wrapping_add(coeff.wrapping_mul(c.wrapping_add(*add)));
                        continue;
                    }
                    if let Some(&(_s, off)) = self.labels.get(t) {
                        acc = acc.wrapping_add(coeff.wrapping_mul(off as i64 + *add));
                        continue;
                    }
                }
            }
            if self.sec_map.contains_key(&name) {
                continue;
            }
            return Ok(None);
        }
        Ok(Some(acc))
    }

    fn eval_data_expr(&self, expr: &str, sec: usize, dot: u64, size: u8) -> Result<DataVal, String> {
        // Fold expressions that are differences of labels in the same section
        // (e.g. `.word (end - start) >> 2`); these are absolute constants.
        {
            let rw = self.rewrite_numeric_refs(expr);
            let bytes = rw.as_bytes();
            let mut lbls: Vec<(String, usize)> = Vec::new();
            let mut has_dot = false;
            let mut i = 0usize;
            while i < bytes.len() {
                let c = bytes[i];
                if c.is_ascii_alphabetic() || matches!(c, b'_' | b'.' | b'$' | b'@') {
                    let st = i;
                    let mut j = i;
                    while j < bytes.len()
                        && (bytes[j].is_ascii_alphanumeric()
                            || matches!(bytes[j], b'_' | b'.' | b'$' | b'@'))
                    {
                        j += 1;
                    }
                    let tok = &rw[st..j];
                    if tok == "." {
                        has_dot = true;
                    } else if let Some(&(s, _off)) = self.labels.get(tok) {
                        if !lbls.iter().any(|(n, _)| n == tok) {
                            lbls.push((tok.to_string(), s));
                        }
                    }
                    i = j;
                } else {
                    i += 1;
                }
            }
            let can_fold = match lbls.len() {
                0 => false,
                1 => has_dot && lbls[0].1 == sec,
                _ => {
                    let first = lbls[0].1;
                    lbls.iter().all(|(_, s)| *s == first) && (!has_dot || first == sec)
                }
            };
            if can_fold {
                if let Ok(Some(v)) = self.eval_expr_abs(&rw, sec, dot) {
                    return Ok(DataVal::Const(v));
                }
            }
        }
        // Parse into affine terms.
        let mut p = SymParser { s: expr.as_bytes(), i: 0 };
        let v = p.parse(&self.consts).map_err(|e| self.err(format!("bad expression '{}': {}", expr, e)))?;
        // Resolve symbol terms.
        // Kind of resolved term:
        //  - LocalOff(sec, off, coeff)
        //  - SymbolTerm(name, coeff) for global/weak defined or undefined
        //  - const folded into k
        let mut k: i64 = v.k;
        let mut locals: Vec<(usize, i64, i64)> = Vec::new(); // (sec, off, coeff)
        let mut symterms: Vec<(String, i64, Option<(usize, u64)>, u8)> = Vec::new(); // name, coeff, def sec/off, bind
        for (name, coeff) in v.terms {
            if coeff == 0 {
                continue;
            }
            if name == "." {
                locals.push((sec, dot as i64, coeff));
                continue;
            }
            if let Some(&c) = self.consts.get(&name) {
                k = k.wrapping_add(coeff.wrapping_mul(c));
                continue;
            }
            if let Some(&(s, off)) = self.labels.get(&name) {
                let info = self.syms.get(&name);
                let explicit = info.map(|x| x.explicit_bind).unwrap_or(false);
                let bind = if explicit { info.map(|x| x.bind).unwrap_or(STB_GLOBAL) } else { STB_LOCAL };
                if bind == STB_LOCAL && s == sec {
                    // Local labels in the field's own section fold into the
                    // base-cancelling affine terms.
                    locals.push((s, off as i64, coeff));
                } else {
                    symterms.push((name, coeff, Some((s, off)), bind));
                }
                continue;
            }
            if let Some(e) = self.syms.get(&name) {
                if let Some(v) = e.abs {
                    k = k.wrapping_add(coeff.wrapping_mul(v));
                    continue;
                }
                if let Some((target, add)) = &e.alias {
                    if let Some(&c) = self.consts.get(target) {
                        k = k.wrapping_add(coeff.wrapping_mul(c.wrapping_add(*add)));
                        continue;
                    }
                    if let Some(&(s, off)) = self.labels.get(target) {
                        let info = self.syms.get(target);
                        let explicit = info.map(|x| x.explicit_bind).unwrap_or(false);
                        let bind = if explicit { info.map(|x| x.bind).unwrap_or(STB_GLOBAL) } else { STB_LOCAL };
                        if bind == STB_LOCAL {
                            locals.push((s, off as i64 + *add, coeff));
                            continue;
                        }
                        symterms.push((name.clone(), coeff, Some((s, off)), bind));
                        continue;
                    }
                }
            }
            // undefined / external
            symterms.push((name, coeff, None, STB_GLOBAL));
        }
        // Combine duplicate symbol terms.
        let mut combined: Vec<(String, i64, Option<(usize, u64)>, u8)> = Vec::new();
        for (n, c, d, b) in symterms {
            if let Some(e) = combined.iter_mut().find(|x| x.0 == n) {
                e.1 += c;
            } else {
                combined.push((n, c, d, b));
            }
        }
        combined.retain(|x| x.1 != 0);

        // Differences of defined local labels (possibly in a section other
        // than the data field's section) evaluate to constants when each
        // section's base coefficient cancels.
        if combined.len() > 1
            && combined
                .iter()
                .all(|(_, _, def, bind)| def.is_some() && *bind == STB_LOCAL)
        {
            let mut sec_tot: HashMap<usize, (i64, i64)> = HashMap::new();
            for &(s, off, c) in &locals {
                let e = sec_tot.entry(s).or_insert((0, 0));
                e.0 += c;
                e.1 = e.1.wrapping_add(c.wrapping_mul(off));
            }
            for (_, c, def, _) in &combined {
                let (s, off) = def.unwrap();
                let e = sec_tot.entry(s).or_insert((0, 0));
                e.0 += *c;
                e.1 = e.1.wrapping_add(c.wrapping_mul(off as i64));
            }
            if sec_tot.values().all(|(t, _)| *t == 0) {
                let mut val = k;
                for (_, (_, so)) in &sec_tot {
                    val = val.wrapping_add(*so);
                }
                return Ok(DataVal::Const(val));
            }
        }

        // Per-section coefficient totals: value = k + sum over sections of
        // (total_coeff * section_base) + sum(coeff * offset).
        let mut sec_tot: HashMap<usize, (i64, i64)> = HashMap::new();
        for &(s, off, c) in &locals {
            let e = sec_tot.entry(s).or_insert((0, 0));
            e.0 += c;
            e.1 = e.1.wrapping_add(c.wrapping_mul(off));
        }
        let mut folded = k;
        for (_, (t, so)) in sec_tot.iter() {
            if *t == 0 {
                folded = folded.wrapping_add(*so);
            }
        }
        let nonzero: Vec<(usize, i64, i64)> =
            sec_tot.iter().filter(|(_, (t, _))| *t != 0).map(|(&s, &(t, so))| (s, t, so)).collect();

        // Case A: pure locals only.
        if combined.is_empty() {
            if nonzero.is_empty() {
                return Ok(DataVal::Const(folded));
            }
            if nonzero.len() == 1 {
                let (s, t, so) = nonzero[0];
                let name = format!("@sec:{}", self.secs[s].name);
                if t == 1 {
                    return Ok(DataVal::Reloc {
                        sym: name,
                        addend: folded.wrapping_add(so),
                        pcrel: false,
                        width: size,
                    });
                }
                if t == -1 && s == sec {
                    let addend = folded.wrapping_add(so).wrapping_add(dot as i64);
                    return Ok(DataVal::Reloc { sym: name, addend, pcrel: true, width: size });
                }
            }
            return Err(self.err(format!("cannot resolve data expression '{}'", expr)));
        }

        // Case B: exactly one symbolic term with coefficient +1.
        if combined.len() == 1 && combined[0].1 == 1 {
            let (ref name, _, def, _bind) = combined[0];
            let sym_sec = def.map(|(s, _)| s);
            if nonzero.is_empty() {
                return Ok(DataVal::Reloc {
                    sym: name.clone(),
                    addend: folded,
                    pcrel: false,
                    width: size,
                });
            }
            if nonzero.len() == 1 {
                let (s, t, so) = nonzero[0];
                let _ = sym_sec;
                if s == sec && t == -1 {
                    // value = S + k - base_sec + so; PREL against S with
                    // P = base_sec + dot gives S + A - P with A = k + so + dot.
                    let addend = folded.wrapping_add(so).wrapping_add(dot as i64);
                    return Ok(DataVal::Reloc { sym: name.clone(), addend, pcrel: true, width: size });
                }
            }
            return Err(self.err(format!("cannot resolve data expression '{}'", expr)));
        }
        Err(self.err(format!("cannot resolve data expression '{}'", expr)))
    }
}

enum DataVal {
    Const(i64),
    Reloc { sym: String, addend: i64, pcrel: bool, width: u8 },
}

struct SymTab {
    symbols: Vec<ObjSymbol>,
    final_idx: HashMap<String, usize>,
    sec_sym: Vec<usize>,
}

// We need pending snapshot for build_symtab; add field via a wrapper in assemble.
impl Asm {
    fn collect_refs(&self) -> Vec<String> {
        let mut out = Vec::new();
        for p in &self.pending {
            if let Some(s) = &p.sym {
                if !s.starts_with('.') && !s.starts_with("@sec:") {
                    out.push(s.clone());
                }
            }
        }
        out
    }
}

fn split_first_word(s: &str) -> (&str, &str) {
    let s = s.trim();
    match s.find(|c: char| c.is_whitespace()) {
        Some(p) => (&s[..p], s[p..].trim()),
        None => (s, ""),
    }
}

fn split_top_cond_op<'a>(s: &'a str, op: &str) -> Option<(&'a str, &'a str)> {
    let b = s.as_bytes();
    let mut depth = 0i32;
    let mut in_str = false;
    let mut i = 0usize;
    while i + op.len() <= b.len() {
        let c = b[i] as char;
        if in_str {
            if c == '"' && (i == 0 || b[i - 1] != b'\\') {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if c == '"' {
            in_str = true;
            i += 1;
            continue;
        }
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            _ => {}
        }
        if depth == 0 && &s[i..i + op.len()] == op {
            if op == "<" {
                if b.get(i + 1) == Some(&b'<')
                    || b.get(i + 1) == Some(&b'=')
                    || (i > 0 && b[i - 1] == b'<')
                {
                    i += 1;
                    continue;
                }
            }
            if op == ">" {
                if b.get(i + 1) == Some(&b'>')
                    || b.get(i + 1) == Some(&b'=')
                    || (i > 0 && b[i - 1] == b'>')
                {
                    i += 1;
                    continue;
                }
            }
            return Some((s[..i].trim(), s[i + op.len()..].trim()));
        }
        i += 1;
    }
    None
}

fn macro_subst(line: &str, subs: &[(String, String)], unique: u32) -> String {
    let chars: Vec<char> = line.chars().collect();
    let mut out = String::new();
    let mut i = 0usize;
    while i < chars.len() {
        let c = chars[i];
        if c != '\\' {
            out.push(c);
            i += 1;
            continue;
        }
        let mut k = i + 1;
        let mut doubled = false;
        if k >= chars.len() {
            out.push('\\');
            break;
        }
        if chars[k] == '\\' && k + 1 < chars.len() {
            let n2 = chars[k + 1];
            if n2.is_ascii_alphabetic() || n2 == '_' || n2 == '@' || n2 == '(' {
                doubled = true;
                k += 1;
            }
        }
        let n = chars[k];
        if n == '(' && k + 1 < chars.len() && chars[k + 1] == ')' {
            i = k + 2;
            continue;
        }
        if n == '@' {
            out.push_str(&unique.to_string());
            i = k + 1;
            continue;
        }
        if n.is_ascii_alphabetic() || n == '_' {
            let mut j = k;
            let mut name = String::new();
            while j < chars.len() && (chars[j].is_ascii_alphanumeric() || chars[j] == '_') {
                name.push(chars[j]);
                j += 1;
            }
            let mut matched: Option<(&str, &str)> = None;
            for (p, v) in subs {
                if !p.is_empty() && name.starts_with(p.as_str()) {
                    if matched.is_none() || p.len() > matched.unwrap().0.len() {
                        matched = Some((p.as_str(), v.as_str()));
                    }
                }
            }
            if let Some((p, v)) = matched {
                out.push_str(v);
                out.push_str(&name[p.len()..]);
                i = j;
                continue;
            }
            if doubled {
                out.push('\\');
            }
            out.push('\\');
            out.push_str(&name);
            i = j;
            continue;
        }
        out.push('\\');
        out.push(n);
        i = k + 1;
    }
    out
}

fn parse_float_literal(s: &str) -> Result<f64, String> {
    let t = s.trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        // hex integer bits (e.g. .double 0x...) uncommon; treat as int
        let v = u64::from_str_radix(hex, 16).map_err(|_| format!("bad float literal '{}'", s))?;
        return Ok(f64::from_bits(v));
    }
    let mut neg = false;
    let mut body = t;
    if let Some(r) = body.strip_prefix('-') {
        neg = true;
        body = r;
    }
    let low = body.to_ascii_lowercase();
    let low = low.strip_suffix('f').unwrap_or(&low);
    let v: f64 = low.parse().map_err(|_| format!("bad float literal '{}'", s))?;
    Ok(if neg { -v } else { v })
}

fn split_args(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    let mut in_str = false;
    let mut prev_bs = false;
    for c in s.chars() {
        if in_str {
            cur.push(c);
            if c == '"' && !prev_bs {
                in_str = false;
            }
            prev_bs = c == '\\' && !prev_bs;
            continue;
        }
        match c {
            '"' => {
                in_str = true;
                cur.push(c);
            }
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

fn find_label_colon(s: &str) -> Option<usize> {
    let mut depth = 0i32;
    let mut in_str = false;
    for (i, c) in s.char_indices() {
        if in_str {
            if c == '"' {
                in_str = false;
            }
            continue;
        }
        match c {
            '"' => in_str = true,
            '[' | '{' | '(' => depth += 1,
            ']' | '}' | ')' => depth -= 1,
            ':' if depth == 0 => {
                // relocation modifiers like :lo12: appear inside operands after
                // the first whitespace; labels are the first token.
                if i > 0 && s[..i].chars().all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '_' | '.' | '$' | '@')) {
                    return Some(i);
                }
                return None;
            }
            ' ' | '\t' => return None,
            _ => {}
        }
    }
    None
}

fn find_top_level_eq(s: &str) -> Option<usize> {
    let mut in_str = false;
    let mut depth = 0i32;
    for (i, c) in s.char_indices() {
        if in_str {
            if c == '"' {
                in_str = false;
            }
            continue;
        }
        match c {
            '"' => in_str = true,
            '[' | '(' => depth += 1,
            ']' | ')' => depth -= 1,
            '=' if depth == 0 => {
                if i > 0 && s.as_bytes()[i - 1] == b'!' {
                    continue;
                }
                return Some(i);
            }
            _ => {}
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Expression evaluation with constants (affine over symbols)
// ---------------------------------------------------------------------------

fn eval_const_with(s: &str, consts: &HashMap<String, i64>) -> Option<i64> {
    if let Some(v) = encode::eval_const(s) {
        return Some(v);
    }
    let mut p = SymParser { s: s.as_bytes(), i: 0 };
    let v = p.parse(consts).ok()?;
    if v.terms.is_empty() {
        Some(v.k)
    } else {
        None
    }
}

#[derive(Default, Clone, Debug)]
struct Aff {
    k: i64,
    terms: Vec<(String, i64)>,
}

impl Aff {
    fn add(&self, o: &Aff, sign: i64) -> Aff {
        let mut terms = self.terms.clone();
        for (n, c) in &o.terms {
            if let Some(e) = terms.iter_mut().find(|x| &x.0 == n) {
                e.1 += c * sign;
            } else {
                terms.push((n.clone(), c * sign));
            }
        }
        Aff { k: self.k.wrapping_add(o.k.wrapping_mul(sign)), terms }
    }
    fn scale(&self, m: i64) -> Aff {
        Aff { k: self.k.wrapping_mul(m), terms: self.terms.iter().map(|(n, c)| (n.clone(), c * m)).collect() }
    }
    fn is_const(&self) -> bool {
        self.terms.iter().all(|(_, c)| *c == 0)
    }
}

struct SymParser<'a> {
    s: &'a [u8],
    i: usize,
}

impl<'a> SymParser<'a> {
    fn ws(&mut self) {
        while self.i < self.s.len() && (self.s[self.i] as char).is_whitespace() {
            self.i += 1;
        }
    }
    fn peek(&mut self) -> Option<u8> {
        self.ws();
        self.s.get(self.i).copied()
    }
    fn parse(&mut self, consts: &HashMap<String, i64>) -> Result<Aff, String> {
        let v = self.bitor(consts)?;
        self.ws();
        if self.i != self.s.len() {
            return Err(format!("trailing text at {}", self.i));
        }
        Ok(v)
    }
    fn bitor(&mut self, c: &HashMap<String, i64>) -> Result<Aff, String> {
        let mut v = self.bitxor(c)?;
        loop {
            self.ws();
            if self.peek() == Some(b'|') && self.s.get(self.i + 1) != Some(&b'|') {
                self.i += 1;
                let r = self.bitxor(c)?;
                if !v.is_const() || !r.is_const() {
                    return Err("bitwise op on symbol".to_string());
                }
                v = Aff { k: v.k | r.k, terms: vec![] };
            } else {
                break;
            }
        }
        Ok(v)
    }
    fn bitxor(&mut self, c: &HashMap<String, i64>) -> Result<Aff, String> {
        let mut v = self.bitand(c)?;
        loop {
            self.ws();
            if self.peek() == Some(b'^') {
                self.i += 1;
                let r = self.bitand(c)?;
                if !v.is_const() || !r.is_const() {
                    return Err("bitwise op on symbol".to_string());
                }
                v = Aff { k: v.k ^ r.k, terms: vec![] };
            } else {
                break;
            }
        }
        Ok(v)
    }
    fn bitand(&mut self, c: &HashMap<String, i64>) -> Result<Aff, String> {
        let mut v = self.shift(c)?;
        loop {
            self.ws();
            if self.peek() == Some(b'&') && self.s.get(self.i + 1) != Some(&b'&') {
                self.i += 1;
                let r = self.shift(c)?;
                if !v.is_const() || !r.is_const() {
                    return Err("bitwise op on symbol".to_string());
                }
                v = Aff { k: v.k & r.k, terms: vec![] };
            } else {
                break;
            }
        }
        Ok(v)
    }
    fn shift(&mut self, c: &HashMap<String, i64>) -> Result<Aff, String> {
        let mut v = self.add(c)?;
        loop {
            self.ws();
            if self.s.get(self.i) == Some(&b'<') && self.s.get(self.i + 1) == Some(&b'<') {
                self.i += 2;
                let r = self.add(c)?;
                if !v.is_const() || !r.is_const() {
                    return Err("shift of symbol".to_string());
                }
                v = Aff { k: ((v.k as u64) << (r.k as u32 & 63)) as i64, terms: vec![] };
            } else if self.s.get(self.i) == Some(&b'>') && self.s.get(self.i + 1) == Some(&b'>') {
                self.i += 2;
                let r = self.add(c)?;
                if !v.is_const() || !r.is_const() {
                    return Err("shift of symbol".to_string());
                }
                v = Aff { k: ((v.k as u64) >> (r.k as u32 & 63)) as i64, terms: vec![] };
            } else {
                break;
            }
        }
        Ok(v)
    }
    fn add(&mut self, c: &HashMap<String, i64>) -> Result<Aff, String> {
        let mut v = self.mul(c)?;
        loop {
            self.ws();
            match self.peek() {
                Some(b'+') => {
                    self.i += 1;
                    let r = self.mul(c)?;
                    v = v.add(&r, 1);
                }
                Some(b'-') => {
                    self.i += 1;
                    let r = self.mul(c)?;
                    v = v.add(&r, -1);
                }
                _ => break,
            }
        }
        Ok(v)
    }
    fn mul(&mut self, c: &HashMap<String, i64>) -> Result<Aff, String> {
        let mut v = self.unary(c)?;
        loop {
            self.ws();
            match self.peek() {
                Some(b'*') => {
                    self.i += 1;
                    let r = self.unary(c)?;
                    if v.is_const() {
                        v = r.scale(v.k);
                    } else if r.is_const() {
                        v = v.scale(r.k);
                    } else {
                        return Err("symbol product".to_string());
                    }
                }
                Some(b'/') => {
                    self.i += 1;
                    let r = self.unary(c)?;
                    if !v.is_const() || !r.is_const() || r.k == 0 {
                        return Err("bad division".to_string());
                    }
                    v = Aff { k: v.k / r.k, terms: vec![] };
                }
                Some(b'%') => {
                    self.i += 1;
                    let r = self.unary(c)?;
                    if !v.is_const() || !r.is_const() || r.k == 0 {
                        return Err("bad modulo".to_string());
                    }
                    v = Aff { k: v.k % r.k, terms: vec![] };
                }
                _ => break,
            }
        }
        Ok(v)
    }
    fn unary(&mut self, c: &HashMap<String, i64>) -> Result<Aff, String> {
        match self.peek() {
            Some(b'-') => {
                self.i += 1;
                let v = self.unary(c)?;
                Ok(v.scale(-1))
            }
            Some(b'+') => {
                self.i += 1;
                self.unary(c)
            }
            Some(b'~') => {
                self.i += 1;
                let v = self.unary(c)?;
                if !v.is_const() {
                    return Err("~ on symbol".to_string());
                }
                Ok(Aff { k: !v.k, terms: vec![] })
            }
            Some(b'!') => {
                self.i += 1;
                let v = self.unary(c)?;
                if !v.is_const() {
                    return Err("! on symbol".to_string());
                }
                Ok(Aff { k: if v.k == 0 { 1 } else { 0 }, terms: vec![] })
            }
            Some(b'(') => {
                self.i += 1;
                let v = self.bitor(c)?;
                self.ws();
                if self.peek() != Some(b')') {
                    return Err("missing )".to_string());
                }
                self.i += 1;
                Ok(v)
            }
            _ => self.primary(c),
        }
    }
    fn primary(&mut self, c: &HashMap<String, i64>) -> Result<Aff, String> {
        self.ws();
        if self.i >= self.s.len() {
            return Err("unexpected end".to_string());
        }
        let b = self.s[self.i];
        if b.is_ascii_digit() {
            let start = self.i;
            while self.i < self.s.len() {
                let ch = self.s[self.i];
                if ch.is_ascii_alphanumeric() || ch == b'_' {
                    self.i += 1;
                } else {
                    break;
                }
            }
            let tok = std::str::from_utf8(&self.s[start..self.i]).unwrap();
            let low = tok.to_ascii_lowercase();
            let (radix, digits) = if let Some(h) = low.strip_prefix("0x") {
                (16, h)
            } else if let Some(h) = low.strip_prefix("0b") {
                (2, h)
            } else if low.len() > 1 && low.starts_with('0') && low.chars().all(|x| x.is_ascii_digit()) {
                (8, low.as_str())
            } else {
                (10, low.as_str())
            };
            let v = u64::from_str_radix(digits, radix).map_err(|_| format!("bad number '{}'", tok))? as i64;
            return Ok(Aff { k: v, terms: vec![] });
        }
        if b == b'\'' {
            self.i += 1;
            if self.i >= self.s.len() {
                return Err("bad char literal".to_string());
            }
            let mut ch = self.s[self.i];
            self.i += 1;
            if ch == b'\\' && self.i < self.s.len() {
                ch = match self.s[self.i] {
                    b'n' => b'\n',
                    b't' => b'\t',
                    b'r' => b'\r',
                    b'0' => 0,
                    b'\\' => b'\\',
                    o => o,
                };
                self.i += 1;
            }
            if self.s.get(self.i) == Some(&b'\'') {
                self.i += 1;
            }
            return Ok(Aff { k: ch as i64, terms: vec![] });
        }
        // symbol / identifier
        let start = self.i;
        while self.i < self.s.len() {
            let ch = self.s[self.i];
            if ch.is_ascii_alphanumeric() || matches!(ch, b'_' | b'.' | b'$' | b'@') {
                self.i += 1;
            } else {
                break;
            }
        }
        if start == self.i {
            return Err(format!("unexpected char '{}'", b as char));
        }
        let name = std::str::from_utf8(&self.s[start..self.i]).unwrap().to_string();
        if let Some(&v) = c.get(&name) {
            return Ok(Aff { k: v, terms: vec![] });
        }
        Ok(Aff { k: 0, terms: vec![(name, 1)] })
    }
}

// Placeholder field extension: we store unresolved refs snapshot here because
// build_symtab needs the pending list after it has been moved out.
impl Asm {}

// ---------------------------------------------------------------------------
// Public entry
// ---------------------------------------------------------------------------

pub fn assemble_text_to_object(text: &str, display: &str) -> Result<ObjectFile, String> {
    let _t_lines = std::time::Instant::now();
    let mut a = Asm::new(display);
    let mut in_block = false;
    let lines: Vec<&str> = text.lines().collect();
    let mut pending = String::new();
    let mut pending_ln = 0usize;
    let mut idx = 0usize;
    while idx < lines.len() {
        let line = lines[idx];
        if pending.is_empty() {
            pending = line.to_string();
            pending_ln = idx + 1;
        } else {
            pending.push(' ');
            pending.push_str(line.trim());
        }
        // Work around lost backslash-newline before a macro argument list:
        // join a bare macro name with a following expression line.
        if idx + 1 < lines.len() {
            let pt = pending.trim();
            if !pt.is_empty() && !pt.contains(char::is_whitespace) && !pt.starts_with('.') {
                if let Some(md) = a.macros.get(pt) {
                    if !md.params.is_empty() {
                        let nxt = lines[idx + 1].trim_start();
                        let first = nxt.chars().next();
                        let joinable = matches!(first, Some('(') | Some('#') | Some('~') | Some('%') | Some('-') | Some('['))
                            || first.map(|c| c.is_ascii_digit()).unwrap_or(false);
                        if joinable {
                            pending.push(' ');
                            pending.push_str(lines[idx + 1].trim());
                            idx += 1;
                        }
                    }
                }
            }
        }
        let eff = pending.split("//").next().unwrap_or("").trim_end();
        let tstart = pending.trim_start();
        let skip_cont = tstart.starts_with('#')
            || tstart.starts_with("//")
            || tstart.starts_with("/*")
            || tstart.starts_with('*');
        let cont = !in_block
            && !skip_cont
            && !eff.is_empty()
            && {
                let last = eff.chars().last().unwrap();
                matches!(last, '|' | '&' | '^' | '+' | '-' | '*' | '/' | ',' | '\\' | '(')
                    || eff.ends_with("<<")
                    || eff.ends_with(">>")
            };
        if cont {
            idx += 1;
            continue;
        }
        a.process_line(&pending, &mut in_block)
            .map_err(|e| format!("{}: line {}: {}", display, pending_ln, e))?;
        pending.clear();
        idx += 1;
    }
    if !pending.trim().is_empty() {
        a.process_line(&pending, &mut in_block)
            .map_err(|e| format!("{}: line {}: {}", display, pending_ln, e))?;
    }
    // snapshot pending refs for symbol discovery
    let refs = a.collect_refs();
    a.unresolved_refs = refs;
    let _t_fin = std::time::Instant::now();
    let res = a.assemble();
    if std::env::var_os("RCC_A64_TIMING").is_some() {
        eprintln!(
            "[a64 timing] lines={} process_lines={:?} finalize={:?}",
            lines.len(),
            _t_lines.elapsed(),
            _t_fin.elapsed()
        );
    }
    res
}

pub fn assemble_text(text: &str, display: &str) -> Result<Vec<u8>, String> {
    let _t = std::time::Instant::now();
    let obj = assemble_text_to_object(text, display)?;
    let t2 = std::time::Instant::now();
    let bytes = crate::elf::write_object(&obj, 183, true);
    if std::env::var_os("RCC_A64_TIMING").is_some() {
        eprintln!(
            "[a64 timing] assemble_text total={:?} write_object={:?}",
            _t.elapsed(),
            t2.elapsed()
        );
    }
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elf::parse_elf;

    fn assemble(text: &str) -> crate::elf::ElfFile {
        let bytes = assemble_text(text, "<test>").expect("assemble");
        parse_elf(&bytes).expect("parse_elf")
    }

    fn sym<'a>(f: &'a crate::elf::ElfFile, name: &str) -> &'a crate::elf::ElfSymbol {
        f.symbols
            .iter()
            .find(|s| s.name == name)
            .unwrap_or_else(|| panic!("symbol {} not found", name))
    }

    #[test]
    fn emits_sections_symbols_and_standard_relocations() {
        let f = assemble(
            r#"
            .text
            .globl foo
            .type foo, %function
            foo:
                stp x29, x30, [sp, #-16]!
                bl ext
                adrp x0, data
                add x0, x0, :lo12:data
                bl foo
                ldp x29, x30, [sp], #16
                ret
            .size foo, .-foo
            .data
            .globl data
            .type data, %object
            data:
                .quad extfunc + 8
                .word 0x12345678
            .size data, .-data
            .bss
            .balign 8
            buf:
                .zero 16
            "#,
        );
        assert_eq!(f.machine, 183);
        assert_eq!(f.ty, 1); // ET_REL
        let foo = sym(&f, "foo");
        assert_eq!(foo.bind(), STB_GLOBAL);
        assert_eq!(foo.ty(), STT_FUNC);
        assert_eq!(foo.size, 28);
        let ext = sym(&f, "ext");
        assert_eq!(ext.bind(), STB_GLOBAL);
        assert_eq!(ext.shndx, 0);
        assert_eq!(sym(&f, "data").size, 12);
        let bss = f.sections.iter().find(|s| s.name == ".bss").unwrap();
        assert_eq!(bss.ty, SHT_NOBITS);
        assert_eq!(bss.flags & (SHF_ALLOC | SHF_WRITE), SHF_ALLOC | SHF_WRITE);
        assert_eq!(bss.data.len(), 16);
        // Relocation types: CALL26, ADR_PREL_PG_HI21, ADD_ABS_LO12_NC, ABS64.
        let mut types: Vec<u32> = f.relocs.iter().map(|r| r.ty).collect();
        types.sort_unstable();
        assert_eq!(types, vec![257, 275, 277, 283, 283]);
    }

    #[test]
    fn resolves_local_branches_numeric_labels_and_literal_pool() {
        let f = assemble(
            r#"
            .text
            .globl f
            f:
            1:
                cbz x0, 2f
                b 1b
                ldr x1, =0x1122334455667788
            2:
                ret
            "#,
        );
        let text = f.sections.iter().find(|s| s.name == ".text").unwrap();
        // cbz x0, +12 => imm19 = 3 ; b -4 => imm26 = 0x3ffffff
        let w0 = u32::from_le_bytes(text.data[0..4].try_into().unwrap());
        let w1 = u32::from_le_bytes(text.data[4..8].try_into().unwrap());
        let w2 = u32::from_le_bytes(text.data[8..12].try_into().unwrap());
        assert_eq!(w0, 0xb4000060);
        assert_eq!(w1, 0x17ff_ffff);
        assert_eq!(w2, 0x5800_0041); // ldr x1, lit(+8)
        assert!(f.relocs.is_empty());
        // literal 0x1122334455667788 sits after ret (aligned 8)
        let lit_off = 16;
        assert_eq!(
            u64::from_le_bytes(text.data[lit_off..lit_off + 8].try_into().unwrap()),
            0x1122334455667788
        );
    }

    #[test]
    fn data_expressions_and_aliases() {
        let f = assemble(
            r#"
            .text
            .globl real
            .type real, %function
            real:
                ret
            .globl alias
            .type alias, %function
            .set alias, real
            .data
            .globl ptrs
            ptrs:
                .quad alias
                .word 0x11223344
            .data
            loc:
                .word loc2 - loc
            loc2:
                .word 7
            .section .tbss,"awT",%nobits
            .type tlsvar, %tls_object
            .globl tlsvar
            .balign 4
            tlsvar:
                .zero 4
            "#,
        );
        let alias = sym(&f, "alias");
        let real = sym(&f, "real");
        assert_eq!(alias.value, real.value);
        assert_eq!(alias.ty(), STT_FUNC);
        // `.word loc2 - loc` = 4, resolved at assembly time, stored inline.
        let data = f.sections.iter().find(|s| s.name == ".data").unwrap();
        assert_eq!(u32::from_le_bytes(data.data[12..16].try_into().unwrap()), 4);
        // .quad alias is an ABS64 relocation against the GLOBAL alias symbol.
        let r = f.relocs.iter().find(|r| r.ty == 257).expect("ABS64 reloc");
        assert_eq!(f.symbols[r.sym].name, "alias");
        assert_eq!(r.addend, 0);
        let tls = sym(&f, "tlsvar");
        assert_eq!(tls.ty(), STT_TLS);
        let tbss = f.sections.iter().find(|s| s.name == ".tbss").unwrap();
        assert!(tbss.flags & SHF_TLS != 0);
        assert_eq!(tbss.ty, SHT_NOBITS);
    }

    #[test]
    fn cross_section_dot_difference_emits_prel32() {
        let f = assemble(
            r#"
            .section .init.text,"ax"
            .type foo, %function
            .space 8
            foo:
                ret
            .size foo, .-foo
            .section .initcallearly.init,"a"
            .long foo - .
            .previous
            "#,
        );
        let r = f.relocs.iter().find(|r| r.ty == 261).expect("PREL32 reloc");
        let foo = sym(&f, "foo");
        assert_eq!(foo.value, 8);
        assert_eq!(f.symbols[r.sym].shndx, foo.shndx);
        assert_eq!(r.addend, 8);
        let s = f.sections.iter().find(|s| s.name == ".initcallearly.init").unwrap();
        assert_eq!(s.data, vec![0, 0, 0, 0]);
    }

    #[test]
    fn rejects_bad_input() {
        assert!(assemble_text("mov x0, #1\n", "<test>").is_ok());
        assert!(assemble_text(".unknown_directive 1\n", "<test>").is_err());
        assert!(assemble_text("blargh x0, x1\n", "<test>").is_err());
    }
}

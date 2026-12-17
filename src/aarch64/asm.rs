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
    ty: u32,
    flags: u64,
    align: u64,
    data: Vec<u8>,
    nobits: bool,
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
        };
        let t = a.get_sec(".text");
        a.cur = t;
        a
    }

    fn err(&self, msg: impl Into<String>) -> String {
        format!("rcc: assembler error ({}): {}", self.display, msg.into())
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
            ty,
            flags,
            align,
            data: Vec::new(),
            nobits,
        });
        self.sec_map.insert(name.to_string(), idx);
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
            ".file" | ".ident" | ".loc" | ".arch" | ".cpu" | ".fpu" | ".option" | ".eabi_attribute"
            | ".syntax" | ".code" | ".subsection" | ".tlsdescseq" | ".inst" | ".variant_pcs" | ".note" => Ok(()),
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
                let e = self.sym_entry(sym);
                e.alias = Some((t, sr.add));
                return Ok(());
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
        let parts = split_args(operands);
        let mut out = Vec::new();
        for p in parts {
            let t = p.trim();
            if let Some(r) = self.reg_aliases.get(t) {
                out.push(r.clone());
            } else {
                // alias followed by shift/index, e.g. `alias, lsl #3`
                out.push(p);
            }
        }
        out.join(", ")
    }

    fn instruction(&mut self, line: &str) -> Result<(), String> {
        let line = line.trim();
        let (mnem, rest) = match line.find(|c: char| c.is_whitespace()) {
            Some(p) => (&line[..p], line[p..].trim()),
            None => (line, ""),
        };
        let m_l = mnem.to_ascii_lowercase();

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
        if t.is_empty() {
            return Ok(());
        }
        if t.starts_with('#') {
            // cpp line markers / comments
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

    // -- finalize ----------------------------------------------------------

    fn assemble(mut self) -> Result<ObjectFile, String> {
        // flush all literal pools
        self.flush_lits()?;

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

        // We need symbol indices, which depend on labels/syms; build symbol table first.
        let symtab = self.build_symtab();

        // Resolve pending instruction fixups: patch locals, emit relocs for the rest.
        let pendings = std::mem::take(&mut self.pending);
        let mut relocs: Vec<ObjReloc> = Vec::new();
        for p in pendings {
            self.resolve_pending(&p, &symtab, &mut relocs)?;
        }

        // Build output sections.
        let mut sections: Vec<ObjSection> = Vec::new();
        for s in &self.secs {
            if s.nobits {
                sections.push(ObjSection::nobits(&s.name, s.flags, s.align.max(1), s.data.len()));
            } else {
                sections.push(ObjSection::progbits(&s.name, s.flags, s.align.max(1), s.data.clone()));
            }
        }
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
            symbols.push(ObjSymbol::new(&e.name, e.bind, e.ty, e.shndx, e.value, e.size));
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
                _ => return Err(self.err(format!("instruction fixup {:?} requires a symbol", fix))),
            }
        };
        let local = self.lookup_symbol(symname);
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

    /// Evaluate an expression to a pure absolute integer (used by .size and .set).
    /// All symbols must be defined; values are resolved to section-relative or
    /// absolute numbers (no relocation produced).
    fn eval_expr_abs(&self, expr: &str, sec: usize, dot: u64) -> Result<Option<i64>, String> {
        let expr = self.rewrite_numeric_refs(expr);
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
            return Ok(None);
        }
        Ok(Some(acc))
    }

    fn eval_data_expr(&self, expr: &str, sec: usize, dot: u64, size: u8) -> Result<DataVal, String> {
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
                if bind == STB_LOCAL {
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
                if sym_sec == Some(s) && t == -1 && s == sec {
                    // S + k - base_s + so, expressed as S - (base_s + dot) + A
                    let addend = folded.wrapping_add(so).wrapping_add(dot as i64);
                    return Ok(DataVal::Reloc { sym: name.clone(), addend, pcrel: true, width: size });
                }
                if def.is_none() && s == sec && t == -1 {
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
                v = Aff { k: v.k >> (r.k as u32 & 63), terms: vec![] };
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
            Some(b'(') => {
                self.i += 1;
                let v = self.add(c)?;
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
    let mut a = Asm::new(display);
    let mut in_block = false;
    for (ln, line) in text.lines().enumerate() {
        a.process_line(line, &mut in_block)
            .map_err(|e| format!("{}: line {}: {}", display, ln + 1, e))?;
    }
    // snapshot pending refs for symbol discovery
    let refs = a.collect_refs();
    a.unresolved_refs = refs;
    a.assemble()
}

pub fn assemble_text(text: &str, display: &str) -> Result<Vec<u8>, String> {
    let obj = assemble_text_to_object(text, display)?;
    Ok(crate::elf::write_object(&obj, 183, true))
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
    fn rejects_bad_input() {
        assert!(assemble_text("mov x0, #1\n", "<test>").is_ok());
        assert!(assemble_text(".unknown_directive 1\n", "<test>").is_err());
        assert!(assemble_text("blargh x0, x1\n", "<test>").is_err());
    }
}

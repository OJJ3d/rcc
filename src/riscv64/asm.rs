//! Integrated RISC-V assembler producing ELF64 relocatable objects.
//!
//! Accepts GNU-as style RISC-V assembly (the text emitted by this backend,
//! plus hand-written `.s`/preprocessed `.S` input) and encodes it directly
//! without invoking external tools.

use std::collections::{HashMap, HashSet};

use crate::elf::{
    write_object, ObjReloc, ObjSection, ObjSymbol, ObjectFile, Shndx, SHT_NOBITS, SHT_PROGBITS,
    SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, STB_GLOBAL, STB_LOCAL, STB_WEAK, STT_FUNC, STT_NOTYPE,
    STT_OBJECT, STT_SECTION,
};

const SHT_NOTE: u32 = 7;
const SHF_TLS: u64 = 0x400;

use super::isa::*;

// RISC-V ELF relocation numbers.
pub const R_RISCV_32: u32 = 1;
pub const R_RISCV_64: u32 = 2;
pub const R_RISCV_BRANCH: u32 = 16;
pub const R_RISCV_JAL: u32 = 17;
pub const R_RISCV_CALL: u32 = 18;
pub const R_RISCV_CALL_PLT: u32 = 19;
pub const R_RISCV_GOT_HI20: u32 = 20;
pub const R_RISCV_PCREL_HI20: u32 = 23;
pub const R_RISCV_PCREL_LO12_I: u32 = 24;
pub const R_RISCV_PCREL_LO12_S: u32 = 25;
pub const R_RISCV_HI20: u32 = 26;
pub const R_RISCV_LO12_I: u32 = 27;
pub const R_RISCV_LO12_S: u32 = 28;
pub const R_RISCV_TPREL_HI20: u32 = 29;
pub const R_RISCV_TPREL_LO12_I: u32 = 30;
pub const R_RISCV_TPREL_LO12_S: u32 = 31;

const STT_TLS: u8 = 6;
const SHF_MERGE: u64 = 0x10;
const SHF_STRINGS: u64 = 0x20;
const SHT_INIT_ARRAY: u32 = 14;
const SHT_FINI_ARRAY: u32 = 15;
const SHT_PREINIT_ARRAY: u32 = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RelocMod {
    Hi,
    Lo,
    PcrelHi,
    PcrelLo,
    GotPcrelHi,
    TprelHi,
    TprelLo,
    TprelAdd,
    GpRel,
    Plt,
}

#[derive(Clone, Debug)]
pub(super) enum Expr {
    Const(i64),
    Sym(String),
    Dot,
    Unary(char, Box<Expr>),
    Bin(char, Box<Expr>, Box<Expr>),
    Reloc(RelocMod, Box<Expr>),
}

#[derive(Clone, Debug)]
pub(super) enum Target {
    Const(i64),
    Sym {
        name: String,
        addend: i64,
        loc: Option<(usize, u64)>,
    },
    Loc {
        sec: usize,
        off: u64,
        addend: i64,
    },
}

impl Target {
    fn add_const(&self, k: i64) -> Result<Target, String> {
        match self {
            Target::Const(v) => Ok(Target::Const(v.wrapping_add(k))),
            Target::Sym { name, addend, loc } => Ok(Target::Sym {
                name: name.clone(),
                addend: addend.wrapping_add(k),
                loc: *loc,
            }),
            Target::Loc { sec, off, addend } => Ok(Target::Loc {
                sec: *sec,
                off: *off,
                addend: addend.wrapping_add(k),
            }),
        }
    }
    fn loc_value(&self) -> Option<(Option<usize>, i64)> {
        match self {
            Target::Const(v) => Some((None, *v)),
            Target::Sym {
                addend,
                loc: Some((sec, off)),
                ..
            } => Some((Some(*sec), *off as i64 + *addend)),
            Target::Loc { sec, off, addend } => Some((Some(*sec), *off as i64 + *addend)),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Symbol {
    pub name: String,
    pub loc: Option<(usize, u64)>,
    pub abs: Option<i64>,
    pub common: Option<(u64, u64)>, // (size, align)
    pub set_expr: Option<(Expr, usize, u64)>,
    pub bind: Option<u8>,
    pub vis: u8,
    pub ty: u8,
    pub size_expr: Option<(Expr, usize, u64)>,
    pub size: u64,
    pub defined: bool,
    pub referenced: bool,
    pub extern_decl: bool,
}

impl Symbol {
    fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            loc: None,
            abs: None,
            common: None,
            set_expr: None,
            bind: None,
            vis: 0,
            ty: STT_NOTYPE,
            size_expr: None,
            size: 0,
            defined: false,
            referenced: false,
            extern_decl: false,
        }
    }
    fn bind_of(&self) -> u8 {
        if let Some(b) = self.bind {
            b
        } else if self.defined {
            STB_LOCAL
        } else {
            STB_GLOBAL
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Section {
    pub name: String,
    pub ty: u32,
    pub flags: u64,
    pub align: u64,
    pub entsize: u64,
    pub data: Vec<u8>,
    pub nobits_size: u64,
    /// GNU as `.subsection N` streams are emitted into the base section at
    /// finalization (subsection 0 first, then 1, 2, ... in numeric order).
    pub subsection_of: Option<usize>,
    pub subsection_num: u64,
}

impl Section {
    pub fn pos(&self) -> u64 {
        if self.ty == SHT_NOBITS {
            self.nobits_size
        } else {
            self.data.len() as u64
        }
    }
    pub fn is_exec(&self) -> bool {
        self.flags & SHF_EXECINSTR != 0
    }
    pub fn emit_bytes(&mut self, bytes: &[u8]) -> Result<(), String> {
        if self.ty == SHT_NOBITS {
            if bytes.iter().any(|b| *b != 0) {
                return Err(format!(
                    "non-zero data emitted into NOBITS section '{}'",
                    self.name
                ));
            }
            self.nobits_size += bytes.len() as u64;
        } else {
            self.data.extend_from_slice(bytes);
        }
        Ok(())
    }
    pub fn emit_zero(&mut self, n: u64) {
        if self.ty == SHT_NOBITS {
            self.nobits_size += n;
        } else {
            self.data.resize(self.data.len() + n as usize, 0);
        }
    }
}

#[derive(Clone, Debug)]
pub(super) enum FixKind {
    Data32,
    Data64,
    DataAdd(u8),
    DataSub(u8),
    DataSmall(u8),
    Hi20,
    Lo12I,
    Lo12S,
    PcrelHi20,
    GotHi20,
    TprelHi20,
    TprelLo12I,
    TprelLo12S,
    PcrelLo12I,
    PcrelLo12S,
    Branch,
    Jal,
    CBranch,
    CJ,
    CallPlt,
    Li { rd: u8, slots: usize },
}

#[derive(Clone, Debug)]
pub(super) struct Fixup {
    pub sec: usize,
    pub off: u64,
    pub kind: FixKind,
    pub expr: Expr,
    pub pc_sec: usize,
    pub pc_off: u64,
    pub line: usize,
}

pub(super) struct Assembler {
    pub display: String,
    pub cur_line: usize,
    pub sections: Vec<Section>,
    pub cur: usize,
    pub prev: Option<usize>,
    pub push_stack: Vec<usize>,
    pub symbols: HashMap<String, Symbol>,
    pub sym_order: Vec<String>,
    pub numlabels: HashMap<u32, u32>,
    pub fixups: Vec<Fixup>,
    pub la_counter: u32,
    pub option_stack: Vec<()>,
    pub rvc: bool,
    pub eflags: u32,
}

impl Assembler {
    fn new(display: &str) -> Self {
        Self {
            display: display.to_string(),
            cur_line: 0,
            sections: Vec::new(),
            cur: 0,
            prev: None,
            push_stack: Vec::new(),
            symbols: HashMap::new(),
            sym_order: Vec::new(),
            numlabels: HashMap::new(),
            fixups: Vec::new(),
            la_counter: 0,
            option_stack: Vec::new(),
            rvc: true,
            eflags: 4,
        }
    }

    pub(super) fn err(&self, msg: impl AsRef<str>) -> String {
        format!("{}:{}: Error: {}", self.display, self.cur_line, msg.as_ref())
    }

    pub(super) fn cur_section(&self) -> &Section {
        &self.sections[self.cur]
    }
    pub(super) fn cur_pos(&self) -> u64 {
        self.sections[self.cur].pos()
    }

    fn ensure_initial_section(&mut self) {
        // Start in .text like GNU as; create lazily on first emission.
        if self.sections.is_empty() {
            self.get_or_create_section(".text", Some(SHT_PROGBITS), Some(SHF_ALLOC | SHF_EXECINSTR), None);
        }
    }

    pub(super) fn get_or_create_section(
        &mut self,
        name: &str,
        ty: Option<u32>,
        flags: Option<u64>,
        entsize: Option<u64>,
    ) -> usize {
        if let Some(idx) = self.sections.iter().position(|s| s.name == name) {
            let s = &mut self.sections[idx];
            if let Some(t) = ty {
                s.ty = t;
            }
            if let Some(f) = flags {
                s.flags = f;
            }
            if let Some(e) = entsize {
                s.entsize = e;
            }
            return idx;
        }
        let (dty, dflags, dalign) = default_section_attrs(name);
        let idx = self.sections.len();
        self.sections.push(Section {
            name: name.to_string(),
            ty: ty.unwrap_or(dty),
            flags: flags.unwrap_or(dflags),
            align: dalign,
            entsize: entsize.unwrap_or(0),
            data: Vec::new(),
            nobits_size: 0,
            subsection_of: None,
            subsection_num: 0,
        });
        idx
    }

    fn switch_section(&mut self, name: &str) {
        let idx = self.get_or_create_section(name, None, None, None);
        if self.cur != idx {
            self.prev = Some(self.cur);
            self.cur = idx;
        }
    }

    pub(super) fn sym_mut(&mut self, name: &str) -> &mut Symbol {
        if !self.symbols.contains_key(name) {
            self.sym_order.push(name.to_string());
            self.symbols.insert(name.to_string(), Symbol::new(name));
        }
        self.symbols.get_mut(name).unwrap()
    }

    pub(super) fn define_label(&mut self, name: &str) -> Result<(), String> {
        let sec = self.cur;
        let off = self.cur_pos();
        if let Some(existing) = self.symbols.get(name) {
            if existing.defined && existing.set_expr.is_none() {
                return Err(self.err(format!("symbol '{}' is already defined", name)));
            }
        }
        let sym = self.sym_mut(name);
        sym.loc = Some((sec, off));
        sym.abs = None;
        sym.defined = true;
        sym.set_expr = None;
        Ok(())
    }

    pub(super) fn add_fixup(&mut self, kind: FixKind, expr: Expr, off: u64, pc_sec: usize, pc_off: u64) {
        self.fixups.push(Fixup {
            sec: self.cur,
            off,
            kind,
            expr,
            pc_sec,
            pc_off,
            line: self.cur_line,
        });
    }

    pub(super) fn emit_word(&mut self, w: u32) -> Result<(), String> {
        self.sections[self.cur].emit_bytes(&w.to_le_bytes())
    }

    pub(super) fn emit_half(&mut self, h: u16) -> Result<(), String> {
        self.sections[self.cur].emit_bytes(&h.to_le_bytes())
    }

    pub(super) fn eval_now(&self, e: &Expr) -> Result<Target, String> {
        let sec = self.cur;
        let off = self.cur_pos();
        eval_expr(e, &self.symbols, sec, off)
    }
}

fn default_section_attrs(name: &str) -> (u32, u64, u64) {
    if name == ".text" || name.starts_with(".text.") || name.ends_with(".text") || name.contains(".text") {
        (SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 4)
    } else if name.starts_with(".bss") || name == ".tbss" {
        (SHT_NOBITS, SHF_ALLOC | SHF_WRITE, 8)
    } else if name.starts_with(".rodata") || name.contains(".rodata") || name.starts_with(".srodata") {
        (SHT_PROGBITS, SHF_ALLOC, 8)
    } else if name == ".tdata" {
        (SHT_PROGBITS, SHF_ALLOC | SHF_WRITE | SHF_TLS, 8)
    } else if name.starts_with(".data") || name == ".sdata" || name.contains(".data") {
        (SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, 8)
    } else if name.starts_with(".init_array") || name.starts_with(".fini_array") || name.starts_with(".preinit_array") {
        (SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, 8)
    } else if name == ".note.GNU-stack" {
        (SHT_PROGBITS, 0, 1)
    } else {
        (SHT_PROGBITS, 0, 1)
    }
}

pub fn assemble_text(text: &str, display: &str) -> Result<Vec<u8>, String> {
    assemble_text_with_eflags(text, display, 4)
}

pub fn assemble_text_with_eflags(text: &str, display: &str, eflags: u32) -> Result<Vec<u8>, String> {
    let mut a = Assembler::new(display);
    a.eflags = eflags;
    a.ensure_initial_section();
    a.assemble_source(text)?;
    a.finish()
}

impl Assembler {
    fn assemble_source(&mut self, text: &str) -> Result<(), String> {
        let mut in_block_comment = false;
        // Handle simple `.macro` definitions and `.rept` blocks with a line queue.
        let raw: Vec<(usize, String)> = text
            .lines()
            .enumerate()
            .map(|(i, l)| (i + 1, l.to_string()))
            .collect();
        // GNU as allows an expression to continue across newlines after a
        // binary operator (preprocessed kernel headers produce e.g.
        // ".short 0x0200 |\n0x0002 |\n0x0004"). Join such physical lines.
        let mut lines: Vec<(usize, String)> = Vec::with_capacity(raw.len());
        let mut i = 0usize;
        while i < raw.len() {
            let (ln, mut s) = raw[i].clone();
            loop {
                let t = s.trim_end();
                let ends_op = t.chars().last().map_or(false, |c| {
                    matches!(
                        c,
                        '|' | '&' | '^' | '+' | '-' | '*' | '/' | '%' | '<' | '>' | ','
                            | '('
                    )
                });
                let next_cont = if i + 1 < raw.len() {
                    let n = raw[i + 1].1.trim_start();
                    n.chars()
                        .next()
                        .map_or(false, |c| matches!(c, '|' | '&' | '^' | '+' | '-' | '*' | '/' | '%' | '<' | '>' | ','))
                } else {
                    false
                };
                if (ends_op || next_cont) && i + 1 < raw.len() {
                    i += 1;
                    s.push(' ');
                    s.push_str(&raw[i].1);
                } else {
                    break;
                }
            }
            lines.push((ln, s));
            i += 1;
        }
        self.process_lines(&mut lines, 0, &mut in_block_comment)
    }

    fn process_lines(
        &mut self,
        lines: &mut Vec<(usize, String)>,
        depth: usize,
        in_block_comment: &mut bool,
    ) -> Result<(), String> {
        if depth > 16 {
            return Err("macro/expansion nesting too deep".to_string());
        }
        let snapshot = lines.clone();
        lines.clear();
        let mut macros: HashMap<String, (Vec<(String, Option<String>)>, Vec<String>)> = HashMap::new();
        let mut i = 0;
        while i < snapshot.len() {
            let (lineno, raw) = &snapshot[i];
            self.cur_line = *lineno;
            let cleaned = strip_comments(raw, in_block_comment);
            let mut line = cleaned.trim().to_string();
            i += 1;
            if line.is_empty() {
                continue;
            }
            // `.macro name[, arg[=default]]...` until `.endm`
            if let Some(rest) = strip_directive(&line, ".macro") {
                let (name, params) = parse_macro_header(rest)?;
                let mut body = Vec::new();
                let mut nest = 0usize;
                while i < snapshot.len() {
                    let (_, bl) = &snapshot[i];
                    let mut dummy = false;
                    let bc = strip_comments(bl, &mut dummy).trim().to_string();
                    i += 1;
                    if bc.starts_with(".macro") {
                        nest += 1;
                    }
                    if bc == ".endm" || bc.starts_with(".endm ") || bc.starts_with(".endm\t") {
                        if nest == 0 {
                            break;
                        }
                        nest -= 1;
                    }
                    body.push(bc);
                }
                macros.insert(name, (params, body));
                continue;
            }
            // `.rept N` ... `.endr`
            if let Some(rest) = strip_directive(&line, ".rept") {
                let count = self.eval_directive_const(rest.trim())?;
                if count < 0 || count > 100000 {
                    return Err(self.err("invalid .rept count"));
                }
                let mut body = Vec::new();
                let mut nest = 0usize;
                let start_line = *lineno;
                while i < snapshot.len() {
                    let (_, bl) = &snapshot[i];
                    let mut dummy = false;
                    let bc = strip_comments(bl, &mut dummy).trim().to_string();
                    i += 1;
                    if bc.starts_with(".rept") {
                        nest += 1;
                    }
                    if bc == ".endr" {
                        if nest == 0 {
                            break;
                        }
                        nest -= 1;
                    }
                    body.push(bc);
                }
                for _ in 0..count {
                    let block: Vec<(usize, String)> =
                        body.iter().map(|b| (start_line, b.clone())).collect();
                    let mut sub = self.expand_macro_block(&block, &macros, 0)?;
                    self.process_lines(&mut sub, depth + 1, in_block_comment)?;
                }
                continue;
            }
            // `.irp sym, values...` / `.irpc sym, chars` until `.endr`
            if let Some(rest) = strip_directive(&line, ".irp") {
                let rest = rest.trim();
                let comma = rest
                    .find(|c: char| c == ',' || c.is_whitespace())
                    .unwrap_or(rest.len());
                let sym = rest[..comma].trim().trim_start_matches('\\').to_string();
                let vals = rest[comma..].trim_start_matches(|c: char| c == ',' || c.is_whitespace());
                let vals: Vec<String> = split_args(vals)?
                    .into_iter()
                    .map(|s| s.trim().to_string())
                    .filter(|s| !s.is_empty())
                    .collect();
                let mut body = Vec::new();
                let mut nest = 0usize;
                let start_line = *lineno;
                while i < snapshot.len() {
                    let (_, bl) = &snapshot[i];
                    let mut dummy = false;
                    let bc = strip_comments(bl, &mut dummy).trim().to_string();
                    i += 1;
                    if bc.starts_with(".irp") || bc.starts_with(".rept") {
                        nest += 1;
                    }
                    if bc == ".endr" {
                        if nest == 0 {
                            break;
                        }
                        nest -= 1;
                    }
                    body.push(bc);
                }
                for val in &vals {
                    let block: Vec<(usize, String)> = body
                        .iter()
                        .map(|b| {
                            (
                                start_line,
                                b.replace(&format!("\\{}", sym), val),
                            )
                        })
                        .collect();
                    let mut sub = self.expand_macro_block(&block, &macros, 0)?;
                    self.process_lines(&mut sub, depth + 1, in_block_comment)?;
                }
                continue;
            }
            if let Some(rest) = strip_directive(&line, ".irpc") {
                let rest = rest.trim();
                let comma = rest
                    .find(|c: char| c == ',' || c.is_whitespace())
                    .unwrap_or(rest.len());
                let sym = rest[..comma].trim().trim_start_matches('\\').to_string();
                let sval = unquote_trim(
                    rest[comma..].trim_start_matches(|c: char| c == ',' || c.is_whitespace()),
                );
                let mut body = Vec::new();
                let mut nest = 0usize;
                let start_line = *lineno;
                while i < snapshot.len() {
                    let (_, bl) = &snapshot[i];
                    let mut dummy = false;
                    let bc = strip_comments(bl, &mut dummy).trim().to_string();
                    i += 1;
                    if bc.starts_with(".irp") || bc.starts_with(".rept") {
                        nest += 1;
                    }
                    if bc == ".endr" {
                        if nest == 0 {
                            break;
                        }
                        nest -= 1;
                    }
                    body.push(bc);
                }
                for ch in sval.chars() {
                    let val = ch.to_string();
                    let block: Vec<(usize, String)> = body
                        .iter()
                        .map(|b| {
                            (
                                start_line,
                                b.replace(&format!("\\{}", sym), &val),
                            )
                        })
                        .collect();
                    let mut sub = self.expand_macro_block(&block, &macros, 0)?;
                    self.process_lines(&mut sub, depth + 1, in_block_comment)?;
                }
                continue;
            }
            if let Some(rest) = strip_directive(&line, ".if") {
                let cond = self.eval_cond(rest.trim())?;
                let mut then_lines: Vec<(usize, String)> = Vec::new();
                let mut else_lines: Vec<(usize, String)> = Vec::new();
                let mut in_else = false;
                let mut nest = 0usize;
                while i < snapshot.len() {
                    let (bln, bl) = &snapshot[i];
                    let mut dummy = false;
                    let bc = strip_comments(bl, &mut dummy).trim().to_string();
                    i += 1;
                    if bc.starts_with(".if") {
                        nest += 1;
                        (if in_else { &mut else_lines } else { &mut then_lines }).push((*bln, bc));
                        continue;
                    }
                    if bc == ".endif" || bc.starts_with(".endif ") {
                        if nest == 0 {
                            break;
                        }
                        nest -= 1;
                        (if in_else { &mut else_lines } else { &mut then_lines }).push((*bln, bc));
                        continue;
                    }
                    if nest == 0 && (bc == ".else" || bc.starts_with(".else ") || bc.starts_with(".elseif")) {
                        if in_else {
                            return Err(self.err("duplicate .else"));
                        }
                        if bc.starts_with(".elseif") {
                            return Err(self.err(".elseif is not supported"));
                        }
                        in_else = true;
                        continue;
                    }
                    (if in_else { &mut else_lines } else { &mut then_lines }).push((*bln, bc));
                }
                let chosen = if cond { then_lines } else { else_lines };
                let mut sub = self.expand_macro_block(&chosen, &macros, 0)?;
                self.process_lines(&mut sub, depth + 1, in_block_comment)?;
                continue;
            }
            if line != ".endif" && line != ".else" && !line.starts_with(".else ") {
                // ignore stray conditional terminators only if they appear due to unsupported forms
            }
            if line == ".endm" || line.starts_with(".altmacro") {
                continue;
            }
            // expand macros: if first token names a macro, substitute and process recursively.
            let first = line
                .split(|c: char| c.is_whitespace() || c == ',')
                .next()
                .unwrap_or("");
            if macros.contains_key(first) {
                let block = vec![(*lineno, line.clone())];
                let mut sub = self.expand_macro_block(&block, &macros, 0)?;
                self.process_lines(&mut sub, depth + 1, in_block_comment)?;
                continue;
            }
            self.process_statement(&line)?;
        }
        Ok(())
    }

    fn expand_macro_block(
        &self,
        lines: &[(usize, String)],
        macros: &HashMap<String, (Vec<(String, Option<String>)>, Vec<String>)>,
        depth: usize,
    ) -> Result<Vec<(usize, String)>, String> {
        let mut out = Vec::new();
        for (ln, l) in lines {
            if l.trim().is_empty() {
                continue;
            }
            let expanded = self.expand_macros_in_line(l, macros, depth)?;
            for e in expanded {
                if !e.trim().is_empty() {
                    out.push((*ln, e));
                }
            }
        }
        Ok(out)
    }

    fn expand_macros_in_line(
        &self,
        line: &str,
        macros: &HashMap<String, (Vec<(String, Option<String>)>, Vec<String>)>,
        depth: usize,
    ) -> Result<Vec<String>, String> {
        if depth > 16 {
            return Err(self.err("macro recursion too deep"));
        }
        let trimmed = line.trim();
        let (head, rest) = match trimmed.find(|c: char| c.is_whitespace()) {
            Some(p) => (&trimmed[..p], trimmed[p..].trim()),
            None => (trimmed, ""),
        };
        // Labels before macro: keep prefix.
        if let Some(colon) = head.find(':') {
            let label = &trimmed[..colon + 1];
            let after = trimmed[colon + 1..].trim();
            let mut sub = self.expand_macros_in_line(after, macros, depth)?;
            for s in &mut sub {
                *s = format!("{} {}", label, s);
            }
            return Ok(sub);
        }
        let Some((params, body)) = macros.get(head) else {
            return Ok(vec![line.to_string()]);
        };
        let mut args = split_macro_args(rest)?;
        if args.len() == 1 && args[0].is_empty() {
            args.clear();
        }
        // GNU as strips one pair of surrounding quotes from a quoted macro
        // argument (kernel macros pass instruction text as "..." strings).
        let args: Vec<String> = args
            .into_iter()
            .map(|a| unquote_macro_arg(a.trim()))
            .collect();
        let mut map: HashMap<String, String> = HashMap::new();
        for (idx, (pname, default)) in params.iter().enumerate() {
            let arg = args.get(idx).map(|s| s.trim().to_string());
            let val = match arg {
                Some(a) if !a.is_empty() => Some(a),
                _ => default.clone(),
            }
            .ok_or_else(|| self.err(format!("macro '{}' missing argument '{}'", head, pname)))?;
            map.insert(pname.clone(), val.trim().to_string());
        }
        let mut out = Vec::new();
        for b in body {
            if b.trim().is_empty() {
                continue;
            }
            let mut s = b.clone();
            // longest-name-first replacement of \name
            let mut names: Vec<&String> = map.keys().collect();
            names.sort_by_key(|n| std::cmp::Reverse(n.len()));
            for n in names {
                s = s.replace(&format!("\\{}", n), &map[n]);
            }
            s = s.replace("\\()", "");
            let expanded = self.expand_macros_in_line(&s, macros, depth + 1)?;
            out.extend(expanded);
        }
        Ok(out)
    }

    fn eval_directive_const(&self, s: &str) -> Result<i64, String> {
        let mut nl = self.numlabels.clone();
        let e = parse_expr_str(s, &mut nl)?;
        match eval_expr(&e, &self.symbols, self.cur, self.cur_pos())? {
            Target::Const(v) => Ok(v),
            _ => Err(self.err(format!("expected constant expression, got '{}'", s))),
        }
    }

    /// Evaluate a `.org` location: an absolute constant or a label in the
    /// current section (e.g. `.org 2b + 12` in kernel __bug_table).
    fn eval_directive_org(&self, s: &str) -> Result<i64, String> {
        let mut nl = self.numlabels.clone();
        let e = parse_expr_str(s, &mut nl)?;
        match eval_expr(&e, &self.symbols, self.cur, self.cur_pos())? {
            Target::Const(v) => Ok(v),
            Target::Sym { loc: Some((sec, off)), addend, .. } if sec == self.cur => {
                Ok(off as i64 + addend)
            }
            Target::Loc { sec, off, addend } if sec == self.cur => {
                Ok(off as i64 + addend)
            }
            _ => Err(self.err(format!("expected constant expression, got '{}'", s))),
        }
    }

    /// Evaluate an assembler `.if` condition (supports ||, &&, !, comparisons
    /// and arithmetic expressions).
    fn eval_cond(&self, s: &str) -> Result<bool, String> {
        let s = s.trim();
        let s = if s.starts_with('(') && s.ends_with(')') && matching_outer_parens(s) {
            &s[1..s.len() - 1]
        } else {
            s
        };
        if let Some(idx) = find_top_op(s, "||") {
            return Ok(self.eval_cond(&s[..idx])? || self.eval_cond(&s[idx + 2..])?);
        }
        if let Some(idx) = find_top_op(s, "&&") {
            return Ok(self.eval_cond(&s[..idx])? && self.eval_cond(&s[idx + 2..])?);
        }
        if let Some(rest) = s.strip_prefix('!') {
            if !rest.starts_with('=') {
                return Ok(!self.eval_cond(rest)?);
            }
        }
        for op in ["==", "!=", "<=", ">=", "<", ">"] {
            if let Some(idx) = find_top_op(s, op) {
                let l = self.eval_directive_const(s[..idx].trim())?;
                let r = self.eval_directive_const(s[idx + op.len()..].trim())?;
                return Ok(match op {
                    "==" => l == r,
                    "!=" => l != r,
                    "<=" => l <= r,
                    ">=" => l >= r,
                    "<" => l < r,
                    _ => l > r,
                });
            }
        }
        Ok(self.eval_directive_const(s)? != 0)
    }

    fn process_statement(&mut self, line: &str) -> Result<(), String> {
        for part in split_semicolons(line) {
            let p = part.trim();
            if !p.is_empty() {
                self.process_statement_one(p)?;
            }
        }
        Ok(())
    }

    fn process_statement_one(&mut self, line: &str) -> Result<(), String> {
        let mut s = line.trim();
        // leading labels
        loop {
            // find a ':' that terminates a label (not inside quotes/parens)
            let mut in_str = false;
            let mut colon = None;
            for (idx, ch) in s.char_indices() {
                if ch == '"' {
                    in_str = !in_str;
                }
                if !in_str && ch == ':' {
                    colon = Some(idx);
                    break;
                }
            }
            let Some(ci) = colon else { break };
            let label = s[..ci].trim();
            // GNU as allows whitespace before the colon (`886 :`), but the
            // part before it must still be a single label token.
            if label.is_empty() {
                return Err(self.err("empty label"));
            }
            if label.split_whitespace().count() != 1 {
                break;
            }
            if label.bytes().all(|b| b.is_ascii_digit()) && !label.is_empty() {
                let num: u32 = label
                    .parse()
                    .map_err(|_| self.err("bad numeric label"))?;
                let cnt = self.numlabels.entry(num).or_insert(0);
                *cnt += 1;
                let name = format!(".Lnum_{}_{}", num, *cnt);
                self.define_label(&name)?;
            } else {
                self.define_label(label)?;
            }
            s = s[ci + 1..].trim_start();
            if s.is_empty() {
                return Ok(());
            }
        }
        if s.is_empty() {
            return Ok(());
        }
        // Assignment `name = expr`
        if !s.starts_with('.') {
            if let Some(eq) = find_top_level_byte(s, b'=') {
                // avoid == (not in asm exprs)
                let lhs = s[..eq].trim();
                if is_symbol_name(lhs) {
                    let rhs = s[eq + 1..].trim();
                    let mut nl = self.numlabels.clone();
                    let expr = parse_expr_str(rhs, &mut nl)?;
                    let (sec, off) = (self.cur, self.cur_pos());
                    let sym = self.sym_mut(lhs);
                    sym.set_expr = Some((expr, sec, off));
                    sym.defined = true;
                    return Ok(());
                }
            }
        }
        if s.starts_with('.') {
            self.handle_directive(s)?;
            return Ok(());
        }
        self.assemble_insn_line(s)
    }

    fn handle_directive(&mut self, line: &str) -> Result<(), String> {
        let name_end = line
            .find(|c: char| c.is_whitespace() || c == ',')
            .unwrap_or(line.len());
        let name = line[..name_end].to_ascii_lowercase();
        let rest = line[name_end..].trim();
        match name.as_str() {
            ".text" => {
                self.switch_section(".text");
                self.sections[self.cur].ty = SHT_PROGBITS;
                self.sections[self.cur].flags = SHF_ALLOC | SHF_EXECINSTR;
            }
            ".data" => {
                self.switch_section(".data");
                self.sections[self.cur].ty = SHT_PROGBITS;
                self.sections[self.cur].flags = SHF_ALLOC | SHF_WRITE;
            }
            ".bss" => {
                self.switch_section(".bss");
                self.sections[self.cur].ty = SHT_NOBITS;
                self.sections[self.cur].flags = SHF_ALLOC | SHF_WRITE;
            }
            ".rodata" => {
                self.switch_section(".rodata");
                self.sections[self.cur].ty = SHT_PROGBITS;
                self.sections[self.cur].flags = SHF_ALLOC;
            }
            ".sdata" => {
                self.switch_section(".sdata");
                self.sections[self.cur].ty = SHT_PROGBITS;
                self.sections[self.cur].flags = SHF_ALLOC | SHF_WRITE;
            }
            ".sbss" => {
                self.switch_section(".sbss");
                self.sections[self.cur].ty = SHT_NOBITS;
                self.sections[self.cur].flags = SHF_ALLOC | SHF_WRITE;
            }
            ".tdata" => {
                self.switch_section(".tdata");
                self.sections[self.cur].ty = SHT_PROGBITS;
                self.sections[self.cur].flags = SHF_ALLOC | SHF_WRITE | SHF_TLS;
            }
            ".tbss" => {
                self.switch_section(".tbss");
                self.sections[self.cur].ty = SHT_NOBITS;
                self.sections[self.cur].flags = SHF_ALLOC | SHF_WRITE | SHF_TLS;
            }
            ".section" => self.dir_section(rest, false)?,
            ".pushsection" => self.dir_section(rest, true)?,
            ".popsection" => {
                if let Some(idx) = self.push_stack.pop() {
                    self.prev = Some(self.cur);
                    self.cur = idx;
                } else {
                    return Err(self.err(".popsection without matching .pushsection"));
                }
            }
            ".previous" => {
                if let Some(p) = self.prev {
                    self.prev = Some(self.cur);
                    self.cur = p;
                }
            }
            ".subsection" => {
                let num = if rest.trim().is_empty() {
                    0
                } else {
                    self.eval_directive_const(rest.trim())?
                };
                if num < 0 {
                    return Err(self.err("negative subsection"));
                }
                let cur_name = self.sections[self.cur].name.clone();
                let base = {
                    let mut b = cur_name.as_str();
                    if let Some(dot) = b.rfind('.') {
                        let suffix = &b[dot + 1..];
                        if !suffix.is_empty() && suffix.chars().all(|c| c.is_ascii_digit()) {
                            b = &b[..dot];
                        }
                    }
                    b.to_string()
                };
                let target = if num == 0 {
                    base.clone()
                } else {
                    format!("{}.{}", base, num)
                };
                let (ty, flags) = if let Some(idx) =
                    self.sections.iter().position(|s| s.name == base)
                {
                    (self.sections[idx].ty, self.sections[idx].flags)
                } else {
                    (self.sections[self.cur].ty, self.sections[self.cur].flags)
                };
                let base_idx = self.get_or_create_section(&base, Some(ty), Some(flags), None);
                let idx = if num == 0 {
                    base_idx
                } else {
                    let idx = self.get_or_create_section(&target, Some(ty), Some(flags), None);
                    if self.sections[idx].subsection_of.is_none() {
                        self.sections[idx].subsection_of = Some(base_idx);
                        self.sections[idx].subsection_num = num as u64;
                    }
                    idx
                };
                if self.cur != idx {
                    self.prev = Some(self.cur);
                    self.cur = idx;
                }
            }
            ".globl" | ".global" => {
                for tok in split_symbol_list(rest) {
                    let s = self.sym_mut(&tok);
                    s.bind = Some(STB_GLOBAL);
                    s.extern_decl = true;
                }
            }
            ".local" => {
                for tok in split_symbol_list(rest) {
                    let s = self.sym_mut(&tok);
                    s.bind = Some(STB_LOCAL);
                }
            }
            ".weak" | ".weakref" => {
                let toks = split_symbol_list(rest);
                for tok in toks {
                    let s = self.sym_mut(&tok);
                    s.bind = Some(STB_WEAK);
                    // .weakref alias, target: alias weak undefined referencing target.
                    s.extern_decl = true;
                }
            }
            ".hidden" => self.set_vis(rest, 2)?,
            ".protected" => self.set_vis(rest, 3)?,
            ".internal" => self.set_vis(rest, 1)?,
            ".extern" => {
                for tok in split_symbol_list(rest) {
                    self.sym_mut(&tok).extern_decl = true;
                }
            }
            ".type" => {
                let args = split_args(rest)?;
                let (symname, type_str): (String, String) = if args.len() >= 2 {
                    (args[0].trim().to_string(), args[1].trim().to_string())
                } else {
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    if toks.len() < 2 {
                        return Err(self.err(".type requires symbol and type"));
                    }
                    (toks[0].to_string(), toks[1].to_string())
                };
                let symname = symname.as_str();
                let t = type_str.trim_start_matches('@').trim_start_matches('%').to_ascii_lowercase();
                let ty = match t.as_str() {
                    "function" => STT_FUNC,
                    "object" => STT_OBJECT,
                    "tls_object" => STT_TLS,
                    "notype" => STT_NOTYPE,
                    "common" => 5,
                    "gnu_unique_object" => STT_OBJECT,
                    _ => STT_NOTYPE,
                };
                self.sym_mut(symname).ty = ty;
            }
            ".size" => {
                let args = split_args(rest)?;
                if args.len() < 2 {
                    return Err(self.err(".size requires symbol and expression"));
                }
                let symname = args[0].trim();
                let mut nl = self.numlabels.clone();
                let expr = parse_expr_str(args[1].trim(), &mut nl)?;
                let (sec, off) = (self.cur, self.cur_pos());
                let sym = self.sym_mut(symname);
                sym.size_expr = Some((expr, sec, off));
            }
            ".set" | ".equ" | ".equiv" | ".eqv" => {
                let args = split_args(rest)?;
                if args.len() < 2 {
                    return Err(self.err(format!("{} requires symbol and expression", name)));
                }
                let symname = args[0].trim();
                let mut nl = self.numlabels.clone();
                let expr = parse_expr_str(args[1].trim(), &mut nl)?;
                let (sec, off) = (self.cur, self.cur_pos());
                let sym = self.sym_mut(symname);
                if sym.defined && sym.loc.is_none() && sym.abs.is_none() && sym.set_expr.is_none() {
                    // stale placeholder
                }
                sym.set_expr = Some((expr, sec, off));
                sym.defined = true;
            }
            ".comm" | ".common" => {
                let args = split_args(rest)?;
                if args.len() < 2 {
                    return Err(self.err(".comm requires name and size"));
                }
                let symname = args[0].trim();
                let size = self.eval_directive_const(args[1].trim())? as u64;
                let align = if args.len() > 2 {
                    self.eval_directive_const(args[2].trim())? as u64
                } else {
                    1
                };
                let sym = self.sym_mut(symname);
                if !sym.defined || sym.loc.is_none() {
                    if sym.bind.is_none() {
                        sym.bind = Some(STB_GLOBAL);
                    }
                    sym.common = Some((size, align.max(1)));
                    sym.defined = true;
                }
            }
            ".lcomm" => {
                let args = split_args(rest)?;
                if args.len() < 2 {
                    return Err(self.err(".lcomm requires name and size"));
                }
                let symname = args[0].trim();
                let size = self.eval_directive_const(args[1].trim())? as u64;
                let align = if args.len() > 2 {
                    self.eval_directive_const(args[2].trim())? as u64
                } else {
                    1
                };
                let bss = self.get_or_create_section(".bss", Some(SHT_NOBITS), Some(SHF_ALLOC | SHF_WRITE), None);
                let align = align.max(1);
                let cur_off = self.sections[bss].pos();
                let aligned = (cur_off + align - 1) / align * align;
                self.sections[bss].nobits_size = aligned + size;
                if self.sections[bss].align < align {
                    self.sections[bss].align = align;
                }
                let sym = self.sym_mut(symname);
                sym.loc = Some((bss, aligned));
                sym.defined = true;
                sym.size = size;
                if sym.bind.is_none() {
                    sym.bind = Some(STB_LOCAL);
                }
            }
            ".align" | ".p2align" => {
                let args = split_args(rest)?;
                if args.is_empty() {
                    return Err(self.err(".align requires argument"));
                }
                let n = self.eval_directive_const(args[0].trim())?;
                let align = if n >= 0 && n < 32 { 1u64 << n } else { return Err(self.err("bad alignment")); };
                let fill = if args.len() > 1 && !args[1].trim().is_empty() {
                    Some(self.eval_directive_const(args[1].trim())? as u8)
                } else {
                    None
                };
                self.do_align(align, fill)?;
            }
            ".balign" | ".balignw" | ".balignl" => {
                let args = split_args(rest)?;
                if args.is_empty() {
                    return Err(self.err(".balign requires argument"));
                }
                let align = self.eval_directive_const(args[0].trim())?;
                if align <= 0 || align > (1 << 30) {
                    return Err(self.err("bad alignment"));
                }
                let fill = if args.len() > 1 && !args[1].trim().is_empty() {
                    Some(self.eval_directive_const(args[1].trim())? as u8)
                } else {
                    None
                };
                self.do_align(align as u64, fill)?;
            }
            ".org" => {
                let args = split_args(rest)?;
                if args.is_empty() {
                    return Err(self.err(".org requires argument"));
                }
                let new_off = self.eval_directive_org(args[0].trim())?;
                if new_off < 0 {
                    return Err(self.err("negative .org"));
                }
                let cur = self.cur_pos() as i64;
                if new_off < cur {
                    return Err(self.err(".org moves backwards"));
                }
                let fill = if args.len() > 1 {
                    Some(self.eval_directive_const(args[1].trim())? as u8)
                } else {
                    None
                };
                let n = (new_off - cur) as u64;
                if let Some(f) = fill {
                    if f != 0 {
                        let count = if self.cur_section().is_exec() { n / 4 } else { n };
                        if self.cur_section().is_exec() {
                            for _ in 0..count {
                                self.emit_word(nop_word(f))?;
                            }
                        } else {
                            self.sections[self.cur].emit_zero(n);
                        }
                    } else {
                        self.sections[self.cur].emit_zero(n);
                    }
                } else {
                    self.sections[self.cur].emit_zero(n);
                }
            }
            ".insn" => self.dir_insn(rest)?,
            ".byte" | ".1byte" => self.dir_data(rest, 1)?,
            ".2byte" | ".half" | ".short" | ".hword" => self.dir_data(rest, 2)?,
            ".4byte" | ".word" | ".long" | ".int" => self.dir_data(rest, 4)?,
            ".8byte" | ".quad" | ".xword" | ".dword" => self.dir_data(rest, 8)?,
            ".float" => self.dir_float(rest, 4)?,
            ".double" => self.dir_float(rest, 8)?,
            ".ascii" | ".asciz" | ".string" => {
                let nul = name != ".ascii";
                let mut s = rest.trim();
                while !s.is_empty() {
                    let (bytes, used) = parse_string_literal(s)?;
                    self.sections[self.cur].emit_bytes(&bytes)?;
                    if nul {
                        self.sections[self.cur].emit_bytes(&[0])?;
                    }
                    s = s[used..].trim_start();
                    if s.starts_with(',') {
                        s = s[1..].trim_start();
                    } else if !s.is_empty() {
                        return Err(self.err("junk after string literal"));
                    }
                }
            }
            ".zero" | ".space" | ".skip" => {
                let args = split_args(rest)?;
                if args.is_empty() {
                    return Err(self.err("missing size"));
                }
                let n = self.eval_directive_const(args[0].trim())?;
                if n < 0 {
                    return Err(self.err("negative size"));
                }
                let fill = if args.len() > 1 {
                    Some(self.eval_directive_const(args[1].trim())? as u8)
                } else {
                    None
                };
                match fill {
                    Some(f) if f != 0 => {
                        let bytes = vec![f; n as usize];
                        self.sections[self.cur].emit_bytes(&bytes)?;
                    }
                    _ => self.sections[self.cur].emit_zero(n as u64),
                }
            }
            ".fill" => {
                let args = split_args(rest)?;
                if args.is_empty() {
                    return Err(self.err(".fill requires repeat"));
                }
                let rep = self.eval_directive_const(args[0].trim())?;
                let size = if args.len() > 1 && !args[1].trim().is_empty() {
                    self.eval_directive_const(args[1].trim())?
                } else {
                    1
                };
                let value = if args.len() > 2 && !args[2].trim().is_empty() {
                    self.eval_directive_const(args[2].trim())?
                } else {
                    0
                };
                if rep < 0 || !(0..=8).contains(&size) {
                    return Err(self.err("bad .fill arguments"));
                }
                for _ in 0..rep {
                    let bytes: Vec<u8> = (0..size).map(|k| ((value as u64 >> (8 * k)) & 0xff) as u8).collect();
                    self.sections[self.cur].emit_bytes(&bytes)?;
                }
            }
            ".uleb128" | ".sleb128" => {
                let signed = name == ".sleb128";
                for arg in split_args(rest)? {
                    let v = self.eval_directive_const(arg.trim())?;
                    let mut out = Vec::new();
                    if signed {
                        let mut val = v;
                        loop {
                            let mut byte = (val & 0x7f) as u8;
                            val >>= 7;
                            let done = (val == 0 && byte & 0x40 == 0) || (val == -1 && byte & 0x40 != 0);
                            if !done {
                                byte |= 0x80;
                            }
                            out.push(byte);
                            if done {
                                break;
                            }
                        }
                    } else {
                        let mut val = v as u64;
                        loop {
                            let mut byte = (val & 0x7f) as u8;
                            val >>= 7;
                            if val != 0 {
                                byte |= 0x80;
                            }
                            out.push(byte);
                            if val == 0 {
                                break;
                            }
                        }
                    }
                    self.sections[self.cur].emit_bytes(&out)?;
                }
            }
            ".option" => {
                let r = rest.trim();
                if r == "push" {
                    self.option_stack.push(());
                } else if r == "pop" {
                    self.option_stack.pop();
                } else if r == "rvc" {
                    self.rvc = true;
                } else if r == "norvc" {
                    self.rvc = false;
                } else if r.starts_with("arch") || r == "relax" || r == "norelax" || r == "pic" || r == "nopic" || r == "push," || r == "pop," {
                    // accepted, no effect
                } else if r.starts_with("push") || r.starts_with("pop") || r.starts_with("arch") {
                    // ignore options we don't model
                } else {
                    // ignore unknown .option forms (arch extensions etc.)
                }
            }
            ".attribute" | ".file" | ".loc" | ".line" | ".ident" | ".addrsig" | ".addrsig_sym"
            | ".gnu_attribute" | ".weakref" | ".symver" | ".no_dead_strip" | ".insn" => {
                // ignored metadata
            }
            _ if name.starts_with(".cfi_") => {}
            ".p2alignw" | ".p2alignl" => {
                let args = split_args(rest)?;
                if args.is_empty() {
                    return Err(self.err("missing alignment"));
                }
                let n = self.eval_directive_const(args[0].trim())?;
                if n < 0 || n >= 32 {
                    return Err(self.err("bad alignment"));
                }
                self.do_align(1u64 << n, None)?;
            }
            ".end" => {}
            ".incbin" => {
                let args = split_args(rest)?;
                if args.is_empty() {
                    return Err(self.err(".incbin requires a file name"));
                }
                let mut path = unquote_trim(args[0].trim());
                if path.is_empty() {
                    return Err(self.err(".incbin requires a file name"));
                }
                // Try the path as written (relative to the compiler cwd), then
                // relative to the source display path's directory.
                let mut data = match std::fs::read(&path) {
                    Ok(d) => d,
                    Err(_) => {
                        if let Some(dir) = std::path::Path::new(&self.display).parent() {
                            let alt = dir.join(&path);
                            match std::fs::read(&alt) {
                                Ok(d) => d,
                                Err(e) => {
                                    return Err(self.err(format!(".incbin cannot read '{}': {}", path, e)));
                                }
                            }
                        } else {
                            return Err(self.err(format!(".incbin cannot read '{}'", path)));
                        }
                    }
                };
                if args.len() > 1 && !args[1].trim().is_empty() {
                    let skip = self.eval_directive_const(args[1].trim())?;
                    if skip < 0 {
                        return Err(self.err(".incbin negative skip"));
                    }
                    let skip = (skip as usize).min(data.len());
                    data.drain(..skip);
                }
                if args.len() > 2 && !args[2].trim().is_empty() {
                    let cnt = self.eval_directive_const(args[2].trim())?;
                    if cnt < 0 {
                        return Err(self.err(".incbin negative count"));
                    }
                    let cnt = (cnt as usize).min(data.len());
                    data.truncate(cnt);
                }
                self.sections[self.cur].emit_bytes(&data)?;
            }
            _ => {
                // Some directives with arguments separated by spaces (e.g. .option)
                return Err(self.err(format!("unknown directive '{}'", name)));
            }
        }
        Ok(())
    }

    fn set_vis(&mut self, rest: &str, vis: u8) -> Result<(), String> {
        for tok in split_symbol_list(rest) {
            self.sym_mut(&tok).vis = vis;
        }
        Ok(())
    }

    fn do_align(&mut self, align: u64, fill: Option<u8>) -> Result<(), String> {
        if align <= 1 {
            return Ok(());
        }
        let sec = self.cur;
        let pos = self.sections[sec].pos();
        let rem = (align - (pos % align)) % align;
        if self.sections[sec].align < align {
            self.sections[sec].align = align;
        }
        if rem == 0 {
            return Ok(());
        }
        if let Some(f) = fill {
            if f != 0 {
                if self.sections[sec].is_exec() && rem % 4 == 0 && pos % 4 == 0 {
                    for _ in 0..(rem / 4) {
                        self.emit_word(nop_word(f))?;
                    }
                    return Ok(());
                }
                let bytes = vec![f; rem as usize];
                self.sections[sec].emit_bytes(&bytes)?;
                return Ok(());
            }
            self.sections[sec].emit_zero(rem);
            return Ok(());
        }
        if self.sections[sec].is_exec() && rem % 4 == 0 && pos % 4 == 0 {
            for _ in 0..(rem / 4) {
                self.emit_word(0x0000_0013)?; // nop
            }
        } else if self.sections[sec].is_exec() {
            // Odd alignment in code: pad with zero bytes (rare).
            self.sections[sec].emit_zero(rem);
        } else {
            self.sections[sec].emit_zero(rem);
        }
        Ok(())
    }

    fn dir_section(&mut self, rest: &str, push: bool) -> Result<(), String> {
        let args = split_args(rest)?;
        if args.is_empty() || args[0].trim().is_empty() {
            return Err(self.err(".section requires a name"));
        }
        let name = unquote_trim(args[0].trim());
        let mut flags: Option<u64> = None;
        let mut ty: Option<u32> = None;
        let mut entsize: Option<u64> = None;
        if args.len() > 1 && !args[1].trim().is_empty() {
            let fs = unquote_trim(args[1].trim());
            let mut f = 0u64;
            for ch in fs.chars() {
                match ch {
                    'a' => f |= SHF_ALLOC,
                    'w' => f |= SHF_WRITE,
                    'x' => f |= SHF_EXECINSTR,
                    'M' => f |= SHF_MERGE,
                    'S' => f |= SHF_STRINGS,
                    'T' => f |= SHF_TLS,
                    ' ' | ',' => {}
                    _ => {}
                }
            }
            flags = Some(f);
        }
        if args.len() > 2 && !args[2].trim().is_empty() {
            let ts = args[2]
                .trim()
                .trim_start_matches('@')
                .trim_start_matches('%')
                .to_ascii_lowercase();
            ty = Some(match ts.as_str() {
                "nobits" => SHT_NOBITS,
                "progbits" => SHT_PROGBITS,
                "note" => SHT_NOTE,
                "init_array" => SHT_INIT_ARRAY,
                "fini_array" => SHT_FINI_ARRAY,
                "preinit_array" => SHT_PREINIT_ARRAY,
                _ => SHT_PROGBITS,
            });
        }
        if args.len() > 3 && !args[3].trim().is_empty() {
            if let Ok(v) = self.eval_directive_const(args[3].trim()) {
                entsize = Some(v as u64);
            }
        }
        let idx = self.get_or_create_section(&name, ty, flags, entsize);
        if push {
            self.push_stack.push(self.cur);
        }
        if self.cur != idx {
            self.prev = Some(self.cur);
            self.cur = idx;
        }
        Ok(())
    }

    fn dir_insn(&mut self, rest: &str) -> Result<(), String> {
        let t = rest.trim();
        let (fmt, args_str) = match t.find(char::is_whitespace) {
            Some(p) => (&t[..p], t[p..].trim()),
            None => (t, ""),
        };
        let args = split_args(args_str)?;
        let field = |this: &Self, s: &str| -> Result<u32, String> {
            let v = this.eval_directive_const(s.trim())?;
            Ok(v as u32)
        };
        let reg = |this: &Self, s: &str| -> Result<u32, String> {
            let a = s.trim();
            if let Some(x) = xreg(a) {
                return Ok(x as u32);
            }
            if let Some(f) = freg(a) {
                return Ok(f as u32);
            }
            let v = this.eval_directive_const(a)?;
            if !(0..=31).contains(&v) {
                return Err(this.err(format!("bad .insn register '{}'", a)));
            }
            Ok(v as u32)
        };
        let word = match fmt.to_ascii_lowercase().as_str() {
            "r" => {
                if args.len() != 6 {
                    return Err(self.err(".insn r expects 6 operands"));
                }
                let op = field(self, &args[0])? & 0x7f;
                let f3 = field(self, &args[1])? & 7;
                let f7 = field(self, &args[2])? & 0x7f;
                let rd = reg(self, &args[3])? & 31;
                let rs1 = reg(self, &args[4])? & 31;
                let rs2 = reg(self, &args[5])? & 31;
                op | (rd << 7) | (f3 << 12) | (rs1 << 15) | (rs2 << 20) | (f7 << 25)
            }
            "i" => {
                if args.len() != 5 {
                    return Err(self.err(".insn i expects 5 operands"));
                }
                let op = field(self, &args[0])? & 0x7f;
                let f3 = field(self, &args[1])? & 7;
                let rd = reg(self, &args[2])? & 31;
                let rs1 = reg(self, &args[3])? & 31;
                let imm = field(self, &args[4])? & 0xfff;
                op | (rd << 7) | (f3 << 12) | (rs1 << 15) | (imm << 20)
            }
            other => {
                return Err(self.err(format!("unsupported .insn format '{}'", other)));
            }
        };
        self.emit_word(word)
    }

    fn dir_data(&mut self, rest: &str, size: usize) -> Result<(), String> {
        let args = split_args(rest)?;
        for arg in args {
            let arg = arg.trim();
            if arg.is_empty() {
                continue;
            }
            let mut nl = self.numlabels.clone();
            let expr = parse_expr_str(arg, &mut nl)?;
            let off = self.cur_pos();
            let pc_sec = self.cur;
            // Fast path for pure constant expressions with no symbols at all.
            if let Some(v) = pure_const(&expr) {
                self.write_data_value(v, size)?;
                continue;
            }
            // Try immediate evaluation; if it resolves to a constant (e.g., same-section
            // label difference), write it now, else register a fixup. Forward
            // same-section label differences are resolved during finalization.
            let sec = self.cur;
            let evaluated = eval_expr(&expr, &self.symbols, sec, off).unwrap_or(Target::Sym {
                name: String::new(),
                addend: 0,
                loc: None,
            });
            match evaluated {
                Target::Const(v) => {
                    self.write_data_value(v, size)?;
                }
                _ => {
                    // Cross-section or unresolved symbol difference
                    // `lhs - rhs`: emit paired ADD/SUB relocations (RISC-V
                    // psABI), matching GNU as.
                    let mut handled_pair = false;
                    if let Expr::Bin('-', lhs, rhs) = &expr {
                        if matches!(size, 1 | 2 | 4 | 8) {
                            let lt = eval_expr(lhs, &self.symbols, sec, off);
                            let rt = eval_expr(rhs, &self.symbols, sec, off);
                            let split = |t: &Result<Target, String>| -> Option<(Expr, i64)> {
                                match t {
                                    Ok(Target::Sym { name, addend, .. }) if !name.is_empty() => {
                                        Some((Expr::Sym(name.clone()), *addend))
                                    }
                                    Ok(Target::Loc { sec, off, addend }) => Some((
                                        Expr::Sym(section_symbol_key(*sec)),
                                        *off as i64 + *addend,
                                    )),
                                    _ => None,
                                }
                            };
                            if let (Some((lhs_sym, lhs_off)), Some((rhs_sym, rhs_off))) =
                                (split(&lt), split(&rt))
                            {
                                // GNU as keeps symbol-difference SUB relocations at
                                // addend zero (folding any subtrahend offset into a local
                                // label or the ADD addend). GNU ld does not apply a
                                // SUB addend with the same sign as an ADD addend, so put
                                // the offset difference on the ADD side.
                                let add_expr = if lhs_off == rhs_off {
                                    lhs_sym
                                } else {
                                    Expr::Bin(
                                        '+',
                                        Box::new(lhs_sym),
                                        Box::new(Expr::Const(lhs_off.wrapping_sub(rhs_off))),
                                    )
                                };
                                self.sections[sec].emit_zero(size as u64);
                                self.add_fixup(FixKind::DataAdd(size as u8), add_expr, off, sec, off);
                                self.add_fixup(FixKind::DataSub(size as u8), rhs_sym, off, sec, off);
                                handled_pair = true;
                            }
                        }
                    }
                    if handled_pair {
                        continue;
                    }
                    if size == 1 || size == 2 {
                        self.sections[sec].emit_zero(size as u64);
                        self.add_fixup(FixKind::DataSmall(size as u8), expr, off, sec, off);
                        continue;
                    }
                    if size != 4 && size != 8 {
                        return Err(self.err(format!(
                            "unsupported relocation in {}-byte data directive",
                            size
                        )));
                    }
                    self.sections[sec].emit_zero(size as u64);
                    let kind = if size == 4 { FixKind::Data32 } else { FixKind::Data64 };
                    self.add_fixup(kind, expr, off, sec, off);
                }
            }
        }
        Ok(())
    }

    fn write_data_value(&mut self, v: i64, size: usize) -> Result<(), String> {
        let u = v as u64;
        let bytes: Vec<u8> = (0..size).map(|k| ((u >> (8 * k)) & 0xff) as u8).collect();
        self.sections[self.cur].emit_bytes(&bytes)
    }

    fn dir_float(&mut self, rest: &str, size: usize) -> Result<(), String> {
        for arg in split_args(rest)? {
            let arg = arg.trim();
            if arg.is_empty() {
                continue;
            }
            // Accept integer/hex constants through the expression evaluator,
            // or a plain floating literal.
            let val: f64 = if let Ok(v) = arg.parse::<f64>() {
                v
            } else if let Ok(v) = self.eval_directive_const(arg) {
                v as f64
            } else {
                return Err(self.err(format!("bad float literal '{}'", arg)));
            };
            if size == 4 {
                let b = (val as f32).to_bits().to_le_bytes();
                self.sections[self.cur].emit_bytes(&b)?;
            } else {
                let b = val.to_bits().to_le_bytes();
                self.sections[self.cur].emit_bytes(&b)?;
            }
        }
        Ok(())
    }
}

pub(super) fn nop_word(fill: u8) -> u32 {
    // aligned filler nop is standard 4-byte nop; fill byte only matters for data.
    let _ = fill;
    0x0000_0013
}

fn unquote_trim(s: &str) -> String {
    let t = s.trim();
    if t.len() >= 2 && t.starts_with('"') && t.ends_with('"') {
        t[1..t.len() - 1].to_string()
    } else {
        t.to_string()
    }
}

fn split_symbol_list(rest: &str) -> Vec<String> {
    rest.split(|c: char| c == ',' || c.is_whitespace())
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(|s| unquote_trim(s))
        .collect()
}

fn strip_directive<'a>(line: &'a str, dir: &str) -> Option<&'a str> {
    let t = line.trim_start();
    if let Some(rest) = t.strip_prefix(dir) {
        if rest.is_empty() || rest.starts_with(char::is_whitespace) || rest.starts_with(',') {
            return Some(rest.trim());
        }
    }
    None
}

fn unquote_macro_arg(s: &str) -> String {
    let t = s.trim();
    if t.len() >= 2 && t.starts_with('"') && t.ends_with('"') {
        t[1..t.len() - 1].to_string()
    } else {
        t.to_string()
    }
}

fn parse_macro_header(rest: &str) -> Result<(String, Vec<(String, Option<String>)>), String> {
    let t = rest.trim();
    if t.is_empty() {
        return Err(".macro requires a name".to_string());
    }
    let end = t
        .find(|c: char| c.is_whitespace() || c == ',')
        .unwrap_or(t.len());
    let name = t[..end].trim().to_string();
    if name.is_empty() {
        return Err(".macro requires a name".to_string());
    }
    let p = t[end..].trim_start();
    // Tokenize on top-level commas/whitespace, preserving quoted strings and
    // parenthesised expressions. Then re-join `name = default` sequences.
    let mut toks: Vec<String> = Vec::new();
    let mut cur = String::new();
    let mut depth = 0i32;
    let mut in_str = false;
    let bytes = p.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            cur.push(b as char);
            if b == b'\\' && i + 1 < bytes.len() {
                cur.push(bytes[i + 1] as char);
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => {
                in_str = true;
                cur.push('"');
            }
            b'(' => {
                depth += 1;
                cur.push('(');
            }
            b')' => {
                depth -= 1;
                cur.push(')');
            }
            b',' | b' ' | b'\t' | b'\r' | b'\n' if depth == 0 => {
                if !cur.trim().is_empty() {
                    toks.push(cur.trim().to_string());
                }
                cur.clear();
            }
            _ => cur.push(b as char),
        }
        i += 1;
    }
    if !cur.trim().is_empty() {
        toks.push(cur.trim().to_string());
    }
    let mut params: Vec<(String, Option<String>)> = Vec::new();
    let mut i = 0usize;
    while i < toks.len() {
        let tok = toks[i].clone();
        if tok == "=" {
            // `name = default`
            if let Some(last) = params.last_mut() {
                let d = toks.get(i + 1).cloned().unwrap_or_default();
                last.1 = Some(d);
            }
            i += 2;
            continue;
        }
        if i + 1 < toks.len() && toks[i + 1] == "=" {
            let d = toks.get(i + 2).cloned().unwrap_or_default();
            params.push((tok, Some(d)));
            i += 3;
            continue;
        }
        if let Some(eq) = tok.find('=') {
            let lhs = tok[..eq].trim();
            let rhs = tok[eq + 1..].trim();
            if !lhs.is_empty() {
                if rhs.is_empty() && i + 1 < toks.len() {
                    params.push((lhs.to_string(), Some(toks[i + 1].clone())));
                    i += 2;
                    continue;
                }
                params.push((lhs.to_string(), Some(rhs.to_string())));
                i += 1;
                continue;
            }
        }
        params.push((tok, None));
        i += 1;
    }
    Ok((name, params))
}

fn is_symbol_name(s: &str) -> bool {
    if s.is_empty() {
        return false;
    }
    let bytes = s.as_bytes();
    let ok0 = bytes[0].is_ascii_alphabetic() || bytes[0] == b'_' || bytes[0] == b'.' || bytes[0] == b'$';
    ok0 && bytes
        .iter()
        .all(|b| b.is_ascii_alphanumeric() || matches!(*b, b'_' | b'.' | b'$'))
}

fn find_top_level_byte(s: &str, target: u8) -> Option<usize> {
    let mut depth = 0i32;
    let mut in_str = false;
    let mut prev_eq = false;
    for (i, b) in s.bytes().enumerate() {
        if b == b'"' {
            in_str = !in_str;
        }
        if in_str {
            continue;
        }
        match b {
            b'(' => depth += 1,
            b')' => depth -= 1,
            _ => {}
        }
        if depth == 0 && b == target && !(target == b'=' && (prev_eq || s.as_bytes().get(i + 1) == Some(&b'='))) {
            return Some(i);
        }
        prev_eq = b == b'=';
    }
    None
}

/// Strip `#` and `//` comments, honoring quotes and C block comments.
fn strip_comments(line: &str, in_block: &mut bool) -> String {
    let bytes = line.as_bytes();
    let mut out = String::new();
    let mut i = 0;
    let mut in_str = false;
    while i < bytes.len() {
        if *in_block {
            if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                *in_block = false;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        let b = bytes[i];
        if b == b'"' {
            in_str = !in_str;
            out.push('"');
            i += 1;
            continue;
        }
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                out.push(b as char);
                out.push(bytes[i + 1] as char);
                i += 2;
            } else {
                out.push(b as char);
                i += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            *in_block = true;
            i += 2;
            continue;
        }
        if b == b'#' || (b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/') {
            break;
        }
        out.push(b as char);
        i += 1;
    }
    out
}

/// Split GNU-as macro invocation arguments: both commas and whitespace are
/// separators at top level, while quoted strings and parenthesised expressions
/// stay together. An empty slot between commas is preserved.
fn split_macro_args(s: &str) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut depth = 0i32;
    let mut in_str = false;
    let bytes = s.as_bytes();
    let mut idx = 0usize;
    let mut had_comma = false;
    while idx < bytes.len() {
        let b = bytes[idx];
        if in_str {
            cur.push(b as char);
            if b == b'\\' && idx + 1 < bytes.len() {
                cur.push(bytes[idx + 1] as char);
                idx += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            idx += 1;
            continue;
        }
        match b {
            b'"' => {
                in_str = true;
                cur.push('"');
            }
            b'(' | b'[' => {
                depth += 1;
                cur.push(b as char);
            }
            b')' | b']' => {
                depth -= 1;
                cur.push(b as char);
            }
            b',' if depth == 0 => {
                out.push(cur.trim().to_string());
                cur.clear();
                had_comma = true;
                idx += 1;
                // Skip whitespace following a comma.
                while idx < bytes.len() && (bytes[idx] as char).is_whitespace() {
                    idx += 1;
                }
                continue;
            }
            b' ' | b'\t' | b'\r' | b'\n' if depth == 0 => {
                if !cur.trim().is_empty() {
                    // GNU as keeps an argument together across whitespace
                    // when the next token starts with a binary operator
                    // (e.g. `((12) << 16) | 34`, `889f - 888f`).
                    let mut j = idx + 1;
                    while j < bytes.len() && (bytes[j] as char).is_whitespace() {
                        j += 1;
                    }
                    let next_is_op = j < bytes.len()
                        && matches!(
                            bytes[j],
                            b'+' | b'-' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^'
                                | b'<' | b'>' | b'=' | b'!' | b'~'
                        );
                    let cur_trim = cur.trim_end();
                    let cur_ends_op = cur_trim
                        .chars()
                        .last()
                        .map_or(false, |c| {
                            matches!(
                                c,
                                '+' | '-' | '*' | '/' | '%' | '&' | '|' | '^' | '<' | '>'
                                    | '=' | '!' | '~'
                            )
                        });
                    if next_is_op || cur_ends_op {
                        idx = j;
                        continue;
                    }
                    out.push(cur.trim().to_string());
                    cur.clear();
                    had_comma = false;
                }
            }
            _ => cur.push(b as char),
        }
        idx += 1;
    }
    if !cur.trim().is_empty() || had_comma {
        out.push(cur.trim().to_string());
    }
    Ok(out)
}

/// Split comma-separated arguments at top level, respecting parentheses and strings.
pub(super) fn split_args(s: &str) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut depth = 0i32;
    let mut in_str = false;
    let mut chars = s.chars().peekable();
    let bytes = s.as_bytes();
    let mut idx = 0usize;
    while idx < bytes.len() {
        let b = bytes[idx];
        if in_str {
            cur.push(b as char);
            if b == b'\\' && idx + 1 < bytes.len() {
                cur.push(bytes[idx + 1] as char);
                idx += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            idx += 1;
            continue;
        }
        match b {
            b'"' => {
                in_str = true;
                cur.push('"');
            }
            b'(' => {
                depth += 1;
                cur.push('(');
            }
            b')' => {
                depth -= 1;
                cur.push(')');
            }
            b',' if depth == 0 => {
                out.push(cur.trim().to_string());
                cur.clear();
            }
            _ => cur.push(b as char),
        }
        idx += 1;
    }
    let _ = &mut chars;
    if !cur.trim().is_empty() || !out.is_empty() {
        out.push(cur.trim().to_string());
    }
    Ok(out)
}

fn parse_string_literal(s: &str) -> Result<(Vec<u8>, usize), String> {
    let bytes = s.as_bytes();
    if bytes.first() != Some(&b'"') {
        return Err(format!("expected string literal in '{}'", s));
    }
    let mut out = Vec::new();
    let mut i = 1;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            return Ok((out, i + 1));
        }
        if b == b'\\' {
            i += 1;
            if i >= bytes.len() {
                return Err("unterminated escape".to_string());
            }
            let e = bytes[i];
            match e {
                b'n' => out.push(b'\n'),
                b't' => out.push(b'\t'),
                b'r' => out.push(b'\r'),
                b'0' => out.push(0),
                b'\\' => out.push(b'\\'),
                b'"' => out.push(b'"'),
                b'\'' => out.push(b'\''),
                b'a' => out.push(7),
                b'b' => out.push(8),
                b'f' => out.push(12),
                b'v' => out.push(11),
                b'x' => {
                    i += 1;
                    let mut val = 0u8;
                    let mut n = 0;
                    while i < bytes.len() && n < 2 && (bytes[i] as char).is_ascii_hexdigit() {
                        val = val * 16 + (bytes[i] as char).to_digit(16).unwrap() as u8;
                        i += 1;
                        n += 1;
                    }
                    out.push(val);
                    continue;
                }
                c if (b'0'..=b'7').contains(&c) => {
                    let mut val = (c - b'0') as u32;
                    let mut n = 1;
                    while i + 1 < bytes.len() && n < 3 && (b'0'..=b'7').contains(&bytes[i + 1]) {
                        i += 1;
                        val = val * 8 + (bytes[i] - b'0') as u32;
                        n += 1;
                    }
                    out.push(val as u8);
                }
                other => out.push(other),
            }
            i += 1;
            continue;
        }
        out.push(b);
        i += 1;
    }
    Err("unterminated string literal".to_string())
}

/// Split a line into mnemonic and operand strings (for the instruction encoder).
impl Assembler {
    fn assemble_insn_line(&mut self, line: &str) -> Result<(), String> {
        let (mnem, rest) = match line.find(char::is_whitespace) {
            Some(p) => (&line[..p], line[p..].trim()),
            None => (line, ""),
        };
        let mnem_l = mnem.to_ascii_lowercase();
        let ops = if rest.is_empty() {
            Vec::new()
        } else {
            split_args(rest)?
        };
        let ops: Vec<String> = ops.into_iter().map(|s| s.trim().to_string()).collect();
        let start = self.cur_pos();
        self.encode_insn(&mnem_l, &ops, start)
    }
}

// ---------------------------------------------------------------------------
// Expression parser
// ---------------------------------------------------------------------------

struct ExprParser<'a> {
    s: &'a [u8],
    pos: usize,
    nl: &'a mut HashMap<u32, u32>,
}

impl<'a> ExprParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.s.len() && (self.s[self.pos] as char).is_whitespace() {
            self.pos += 1;
        }
    }
    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.s.get(self.pos).copied()
    }
    fn parse(mut self) -> Result<Expr, String> {
        let e = self.parse_or()?;
        self.skip_ws();
        if self.pos != self.s.len() {
            return Err(format!("junk in expression: '{}'", String::from_utf8_lossy(&self.s[self.pos..])));
        }
        Ok(e)
    }
    fn parse_or(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_xor()?;
        loop {
            self.skip_ws();
            if self.pos < self.s.len() && self.s[self.pos] == b'|' && self.s.get(self.pos + 1) != Some(&b'|') {
                self.pos += 1;
                let rhs = self.parse_xor()?;
                lhs = Expr::Bin('|', Box::new(lhs), Box::new(rhs));
            } else {
                break;
            }
        }
        Ok(lhs)
    }
    fn parse_xor(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_and()?;
        loop {
            self.skip_ws();
            if self.pos < self.s.len() && self.s[self.pos] == b'^' {
                self.pos += 1;
                let rhs = self.parse_and()?;
                lhs = Expr::Bin('^', Box::new(lhs), Box::new(rhs));
            } else {
                break;
            }
        }
        Ok(lhs)
    }
    fn parse_and(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_shift()?;
        loop {
            self.skip_ws();
            if self.pos < self.s.len()
                && self.s[self.pos] == b'&'
                && self.s.get(self.pos + 1) != Some(&b'&')
            {
                self.pos += 1;
                let rhs = self.parse_shift()?;
                lhs = Expr::Bin('&', Box::new(lhs), Box::new(rhs));
            } else {
                break;
            }
        }
        Ok(lhs)
    }
    fn parse_shift(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_add()?;
        loop {
            self.skip_ws();
            if self.pos + 1 < self.s.len() {
                let a = self.s[self.pos];
                let b = self.s[self.pos + 1];
                if (a == b'<' && b == b'<') || (a == b'>' && b == b'>') {
                    self.pos += 2;
                    let rhs = self.parse_add()?;
                    lhs = Expr::Bin(if a == b'<' { '<' } else { '>' }, Box::new(lhs), Box::new(rhs));
                    continue;
                }
            }
            break;
        }
        Ok(lhs)
    }
    fn parse_add(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_mul()?;
        loop {
            self.skip_ws();
            match self.s.get(self.pos).copied() {
                Some(b'+') => {
                    self.pos += 1;
                    let rhs = self.parse_mul()?;
                    lhs = Expr::Bin('+', Box::new(lhs), Box::new(rhs));
                }
                Some(b'-') => {
                    self.pos += 1;
                    let rhs = self.parse_mul()?;
                    lhs = Expr::Bin('-', Box::new(lhs), Box::new(rhs));
                }
                _ => break,
            }
        }
        Ok(lhs)
    }
    fn parse_mul(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_unary()?;
        loop {
            self.skip_ws();
            match self.s.get(self.pos).copied() {
                Some(b'*') => {
                    self.pos += 1;
                    let rhs = self.parse_unary()?;
                    lhs = Expr::Bin('*', Box::new(lhs), Box::new(rhs));
                }
                Some(b'/') => {
                    self.pos += 1;
                    let rhs = self.parse_unary()?;
                    lhs = Expr::Bin('/', Box::new(lhs), Box::new(rhs));
                }
                Some(b'%') => {
                    self.pos += 1;
                    let rhs = self.parse_unary()?;
                    lhs = Expr::Bin('%', Box::new(lhs), Box::new(rhs));
                }
                _ => break,
            }
        }
        Ok(lhs)
    }
    fn parse_unary(&mut self) -> Result<Expr, String> {
        self.skip_ws();
        match self.s.get(self.pos).copied() {
            Some(b'-') => {
                self.pos += 1;
                let e = self.parse_unary()?;
                Ok(Expr::Unary('-', Box::new(e)))
            }
            Some(b'+') => {
                self.pos += 1;
                self.parse_unary()
            }
            Some(b'~') => {
                self.pos += 1;
                let e = self.parse_unary()?;
                Ok(Expr::Unary('~', Box::new(e)))
            }
            Some(b'!') => {
                self.pos += 1;
                let e = self.parse_unary()?;
                Ok(Expr::Unary('!', Box::new(e)))
            }
            _ => self.parse_primary(),
        }
    }
    fn parse_primary(&mut self) -> Result<Expr, String> {
        self.skip_ws();
        let Some(b) = self.s.get(self.pos).copied() else {
            return Err("unexpected end of expression".to_string());
        };
        if b == b'(' {
            self.pos += 1;
            let e = self.parse_or()?;
            self.skip_ws();
            if self.s.get(self.pos) != Some(&b')') {
                return Err("missing ')'".to_string());
            }
            self.pos += 1;
            return Ok(e);
        }
        if b == b'%' {
            self.pos += 1;
            let start = self.pos;
            while self.pos < self.s.len()
                && (self.s[self.pos].is_ascii_alphanumeric() || self.s[self.pos] == b'_')
            {
                self.pos += 1;
            }
            let rname = String::from_utf8_lossy(&self.s[start..self.pos]).to_string();
            let rmod = match rname.as_str() {
                "hi" => RelocMod::Hi,
                "lo" => RelocMod::Lo,
                "pcrel_hi" => RelocMod::PcrelHi,
                "pcrel_lo" => RelocMod::PcrelLo,
                "got_pcrel_hi" => RelocMod::GotPcrelHi,
                "tprel_hi" => RelocMod::TprelHi,
                "tprel_lo" => RelocMod::TprelLo,
                "tprel_add" => RelocMod::TprelAdd,
                "gp_rel" => RelocMod::GpRel,
                "plt" => RelocMod::Plt,
                _ => return Err(format!("unknown relocation modifier '%{}'", rname)),
            };
            self.skip_ws();
            if self.s.get(self.pos) != Some(&b'(') {
                return Err(format!("expected '(' after %{}", rname));
            }
            self.pos += 1;
            let inner = self.parse_or()?;
            self.skip_ws();
            if self.s.get(self.pos) != Some(&b')') {
                return Err(format!("missing ')' after %{}", rname));
            }
            self.pos += 1;
            return Ok(Expr::Reloc(rmod, Box::new(inner)));
        }
        if b == b'\'' {
            // character constant
            self.pos += 1;
            let mut val: i64 = 0;
            if self.s.get(self.pos) == Some(&b'\\') {
                self.pos += 1;
                let c = *self.s.get(self.pos).ok_or("bad char constant")?;
                self.pos += 1;
                val = match c {
                    b'n' => b'\n' as i64,
                    b't' => b'\t' as i64,
                    b'r' => b'\r' as i64,
                    b'0' => 0,
                    b'\\' => b'\\' as i64,
                    b'\'' => b'\'' as i64,
                    b'"' => b'"' as i64,
                    other => other as i64,
                };
            } else if let Some(&c) = self.s.get(self.pos) {
                val = c as i64;
                self.pos += 1;
            }
            while self.pos < self.s.len() && self.s[self.pos] != b'\'' {
                self.pos += 1;
            }
            if self.s.get(self.pos) == Some(&b'\'') {
                self.pos += 1;
            }
            return Ok(Expr::Const(val));
        }
        if b.is_ascii_digit() {
            let start = self.pos;
            // Check binary/hex literals first.
            if b == b'0' && self.pos + 1 < self.s.len() {
                let n = self.s[self.pos + 1];
                if (n == b'x' || n == b'X')
                    && self.s.get(self.pos + 2).map_or(false, |c| (*c as char).is_ascii_hexdigit())
                {
                    self.pos += 2;
                    while self.pos < self.s.len() && (self.s[self.pos] as char).is_ascii_hexdigit() {
                        self.pos += 1;
                    }
                    let txt = String::from_utf8_lossy(&self.s[start + 2..self.pos]);
                    let v = u64::from_str_radix(&txt, 16).map_err(|_| "bad hex literal")?;
                    return Ok(Expr::Const(v as i64));
                }
                if (n == b'b' || n == b'B')
                    && matches!(self.s.get(self.pos + 2), Some(b'0') | Some(b'1'))
                {
                    self.pos += 2;
                    while self.pos < self.s.len() && matches!(self.s[self.pos], b'0' | b'1') {
                        self.pos += 1;
                    }
                    let txt = String::from_utf8_lossy(&self.s[start + 2..self.pos]);
                    let v = u64::from_str_radix(&txt, 2).map_err(|_| "bad binary literal")?;
                    return Ok(Expr::Const(v as i64));
                }
            }
            while self.pos < self.s.len() && self.s[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
            let numtxt = String::from_utf8_lossy(&self.s[start..self.pos]).to_string();
            // numeric local label reference: 1b / 1f
            if let Some(&c) = self.s.get(self.pos) {
                if (c == b'b' || c == b'f')
                    && !self
                        .s
                        .get(self.pos + 1)
                        .map_or(false, |n| n.is_ascii_alphanumeric() || *n == b'_' || *n == b'.')
                {
                    let num: u32 = numtxt.parse().map_err(|_| "bad numeric label")?;
                    self.pos += 1;
                    let cnt = *self.nl.get(&num).unwrap_or(&0);
                    let target = if c == b'b' { cnt } else { cnt + 1 };
                    return Ok(Expr::Sym(format!(".Lnum_{}_{}", num, target)));
                }
            }
            let v = parse_decimal_i64(&numtxt)?;
            return Ok(Expr::Const(v));
        }
        if b == b'.' {
            // '.' alone is Dot; '.Lfoo' is a symbol
            let next = self.s.get(self.pos + 1).copied();
            if next.map_or(true, |n| !(n.is_ascii_alphanumeric() || n == b'_' || n == b'.' || n == b'$')) {
                self.pos += 1;
                return Ok(Expr::Dot);
            }
        }
        if b.is_ascii_alphabetic() || b == b'_' || b == b'.' || b == b'$' {
            let start = self.pos;
            self.pos += 1;
            while self.pos < self.s.len()
                && (self.s[self.pos].is_ascii_alphanumeric()
                    || matches!(self.s[self.pos], b'_' | b'.' | b'$' | b'@'))
            {
                self.pos += 1;
            }
            let mut name = String::from_utf8_lossy(&self.s[start..self.pos]).to_string();
            if let Some(stripped) = name.strip_suffix("@plt") {
                name = stripped.to_string();
            }
            return Ok(Expr::Sym(name));
        }
        Err(format!(
            "unexpected character '{}' in expression",
            b as char
        ))
    }
}

fn parse_decimal_i64(s: &str) -> Result<i64, String> {
    let v = s.parse::<u64>().map_err(|_| format!("bad number '{}'", s))?;
    Ok(v as i64)
}

pub(super) fn parse_expr_str(s: &str, nl: &mut HashMap<u32, u32>) -> Result<Expr, String> {
    let p = ExprParser {
        s: s.as_bytes(),
        pos: 0,
        nl,
    };
    p.parse()
}

fn pure_const(e: &Expr) -> Option<i64> {
    match e {
        Expr::Const(v) => Some(*v),
        Expr::Unary(op, a) => {
            let v = pure_const(a)?;
            match op {
                '-' => Some(v.wrapping_neg()),
                '~' => Some(!v),
                '!' => Some(if v == 0 { 1 } else { 0 }),
                _ => None,
            }
        }
        Expr::Bin(op, a, b) => {
            let x = pure_const(a)?;
            let y = pure_const(b)?;
            Some(match op {
                '+' => x.wrapping_add(y),
                '-' => x.wrapping_sub(y),
                '*' => x.wrapping_mul(y),
                '/' => if y == 0 { 0 } else { x.wrapping_div(y) },
                '%' => if y == 0 { 0 } else { x.wrapping_rem(y) },
                '&' => x & y,
                '|' => x | y,
                '^' => x ^ y,
                '<' => x.wrapping_shl(y as u32),
                '>' => x.wrapping_shr(y as u32),
                _ => return None,
            })
        }
        _ => None,
    }
}

/// If `e` is a simple reference to a symbol defined with an absolute value
/// (e.g. `.set name, 42`), return (name, addend) so relocation fixups can
/// reference the ELF SHN_ABS symbol instead of folding it to a constant.
fn abs_sym_expr_ref(e: &Expr, symbols: &HashMap<String, Symbol>) -> Option<(String, i64)> {
    match e {
        Expr::Sym(n) => symbols
            .get(n)
            .filter(|s| s.abs.is_some())
            .map(|_| (n.clone(), 0)),
        Expr::Bin(op @ ('+' | '-'), a, b) => {
            if let Some((n, add)) = abs_sym_expr_ref(a, symbols) {
                if let Some(v) = pure_const(b) {
                    return Some((n, if *op == '+' { add.wrapping_add(v) } else { add.wrapping_sub(v) }));
                }
            }
            if *op == '+' {
                if let Some((n, add)) = abs_sym_expr_ref(b, symbols) {
                    if let Some(v) = pure_const(a) {
                        return Some((n, add.wrapping_add(v)));
                    }
                }
            }
            None
        }
        _ => None,
    }
}

pub(super) fn eval_expr(
    e: &Expr,
    symbols: &HashMap<String, Symbol>,
    pc_sec: usize,
    pc_off: u64,
) -> Result<Target, String> {
    match e {
        Expr::Const(v) => Ok(Target::Const(*v)),
        Expr::Dot => Ok(Target::Loc {
            sec: pc_sec,
            off: pc_off,
            addend: 0,
        }),
        Expr::Sym(name) => {
            if let Some(sym) = symbols.get(name) {
                if let Some(abs) = sym.abs {
                    return Ok(Target::Const(abs));
                }
                if let Some((sec, off)) = sym.loc {
                    return Ok(Target::Sym {
                        name: name.clone(),
                        addend: 0,
                        loc: Some((sec, off)),
                    });
                }
                Ok(Target::Sym {
                    name: name.clone(),
                    addend: 0,
                    loc: None,
                })
            } else {
                Ok(Target::Sym {
                    name: name.clone(),
                    addend: 0,
                    loc: None,
                })
            }
        }
        Expr::Unary(op, a) => {
            let t = eval_expr(a, symbols, pc_sec, pc_off)?;
            match (op, t) {
                ('-', Target::Const(v)) => Ok(Target::Const(v.wrapping_neg())),
                ('~', Target::Const(v)) => Ok(Target::Const(!v)),
                ('!', Target::Const(v)) => Ok(Target::Const(if v == 0 { 1 } else { 0 })),
                ('+', t) => Ok(t),
                _ => Err("invalid unary operator on symbol".to_string()),
            }
        }
        Expr::Reloc(_, _) => Err("relocation modifier not valid in this expression".to_string()),
        Expr::Bin(op, a, b) => {
            let ta = eval_expr(a, symbols, pc_sec, pc_off)?;
            let tb = eval_expr(b, symbols, pc_sec, pc_off)?;
            match op {
                '+' => match (ta, tb) {
                    (Target::Const(x), Target::Const(y)) => Ok(Target::Const(x.wrapping_add(y))),
                    (Target::Const(k), t) | (t, Target::Const(k)) => t.add_const(k),
                    _ => Err("cannot add two symbols".to_string()),
                },
                '-' => {
                    if let (Some((sa, va)), Some((sb, vb))) = (ta.loc_value(), tb.loc_value()) {
                        if sa == sb {
                            return Ok(Target::Const(va.wrapping_sub(vb)));
                        }
                    }
                    if let Target::Const(k) = tb {
                        return ta.add_const(k.wrapping_neg());
                    }
                    Err("cannot subtract unresolved symbols".to_string())
                }
                _ => {
                    if let (Target::Const(x), Target::Const(y)) = (ta, tb) {
                        let r = match op {
                            '*' => x.wrapping_mul(y),
                            '/' => {
                                if y == 0 {
                                    return Err("division by zero in expression".to_string());
                                }
                                x.wrapping_div(y)
                            }
                            '%' => {
                                if y == 0 {
                                    return Err("division by zero in expression".to_string());
                                }
                                x.wrapping_rem(y)
                            }
                            '&' => x & y,
                            '|' => x | y,
                            '^' => x ^ y,
                            '<' => x.wrapping_shl(y as u32),
                            '>' => x.wrapping_shr(y as u32),
                            _ => return Err("bad binary operator".to_string()),
                        };
                        Ok(Target::Const(r))
                    } else {
                        Err("operator requires constant operands".to_string())
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Finalization: resolve symbols/sets, apply fixups, write ELF
// ---------------------------------------------------------------------------

impl Assembler {
    fn resolve_sets(&mut self) -> Result<(), String> {
        // Resolve .set / = expressions; iterate because sets can reference sets.
        let names: Vec<String> = self.sym_order.clone();
        for _round in 0..16 {
            let mut changed = false;
            for name in &names {
                let Some((expr, sec, off)) = self.symbols.get(name).and_then(|s| s.set_expr.clone()) else {
                    continue;
                };
                let res = eval_expr(&expr, &self.symbols, sec, off);
                match res {
                    Ok(Target::Const(v)) => {
                        let sym = self.sym_mut(name);
                        if sym.abs != Some(v) || sym.loc.is_some() {
                            sym.abs = Some(v);
                            sym.loc = None;
                            sym.defined = true;
                            changed = true;
                        }
                    }
                    Ok(Target::Sym { loc: Some((lsec, loff)), addend, .. }) => {
                        let sym = self.sym_mut(name);
                        let newloc = Some((lsec, (loff as i64 + addend) as u64));
                        if sym.loc != newloc || sym.abs.is_some() {
                            sym.loc = newloc;
                            sym.abs = None;
                            sym.defined = true;
                            changed = true;
                        }
                    }
                    Ok(Target::Loc { sec: lsec, off: loff, addend }) => {
                        let sym = self.sym_mut(name);
                        let newloc = Some((lsec, (loff as i64 + addend) as u64));
                        if sym.loc != newloc || sym.abs.is_some() {
                            sym.loc = newloc;
                            sym.abs = None;
                            sym.defined = true;
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
            if !changed {
                break;
            }
        }
        Ok(())
    }

    fn resolve_sizes(&mut self) -> Result<(), String> {
        let names: Vec<String> = self.sym_order.clone();
        for name in &names {
            let Some((expr, sec, off)) = self.symbols.get(name).and_then(|s| s.size_expr.clone()) else {
                continue;
            };
            match eval_expr(&expr, &self.symbols, sec, off) {
                Ok(Target::Const(v)) => {
                    if v >= 0 {
                        self.sym_mut(name).size = v as u64;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn finish(mut self) -> Result<Vec<u8>, String> {
        self.resolve_sets()?;
        self.resolve_sizes()?;
        // Ensure default symbols exist for anything referenced.
        let fixups = self.fixups.clone();
        for f in &fixups {
            collect_refs(&f.expr, &mut |name| {
                if !self.symbols.contains_key(name) {
                    self.sym_order.push(name.to_string());
                    self.symbols.insert(name.to_string(), Symbol::new(name));
                }
                if let Some(sym) = self.symbols.get_mut(name) {
                    sym.referenced = true;
                }
            });
        }
        // Resolve fixups, collecting relocations by symbol name.
        struct PendingReloc {
            section: usize,
            offset: u64,
            ty: u32,
            sym_name: String,
            addend: i64,
        }
        let mut prelocs: Vec<PendingReloc> = Vec::new();
        for f in &fixups {
            self.cur_line = f.line;
            let sec_data_len = if self.sections[f.sec].ty == SHT_NOBITS {
                self.sections[f.sec].nobits_size as usize
            } else {
                self.sections[f.sec].data.len()
            };
            let mut write_word = |this: &mut Self, off: u64, w: u32| -> Result<(), String> {
                let o = off as usize;
                if o + 4 > sec_data_len {
                    return Err(this.err("internal: fixup offset out of range"));
                }
                if this.sections[f.sec].ty != SHT_NOBITS {
                    this.sections[f.sec].data[o..o + 4].copy_from_slice(&w.to_le_bytes());
                }
                Ok(())
            };
            let target = eval_expr(&f.expr, &self.symbols, f.pc_sec, f.pc_off).map_err(|e| {
                format!("{}:{}: Error: {}", self.display, f.line, e)
            })?;
            match &f.kind {
                FixKind::Data32 | FixKind::Data64 => {
                    let size = if matches!(f.kind, FixKind::Data32) { 4 } else { 8 };
                    let ty = if size == 4 { R_RISCV_32 } else { R_RISCV_64 };
                    match &target {
                        Target::Const(v) => {
                            let u = *v as u64;
                            let o = f.off as usize;
                            if o + size <= self.sections[f.sec].data.len() {
                                for k in 0..size {
                                    self.sections[f.sec].data[o + k] = ((u >> (8 * k)) & 0xff) as u8;
                                }
                            }
                        }
                        Target::Sym { name, addend, .. } => {
                            prelocs.push(PendingReloc {
                                section: f.sec,
                                offset: f.off,
                                ty,
                                sym_name: name.clone(),
                                addend: *addend,
                            });
                        }
                        Target::Loc { sec, off, addend } => {
                            prelocs.push(PendingReloc {
                                section: f.sec,
                                offset: f.off,
                                ty,
                                sym_name: section_symbol_key(*sec),
                                addend: *off as i64 + *addend,
                            });
                        }
                    }
                }
                FixKind::DataSmall(sz) => {
                    let size = *sz as usize;
                    match &target {
                        Target::Const(v) => {
                            let o = f.off as usize;
                            if o + size <= self.sections[f.sec].data.len() {
                                let u = *v as u64;
                                for k in 0..size {
                                    self.sections[f.sec].data[o + k] = ((u >> (8 * k)) & 0xff) as u8;
                                }
                            }
                        }
                        _ => {
                            return Err(self.err(format!(
                                "unresolved symbol in {}-byte data directive",
                                size
                            )));
                        }
                    }
                }
                FixKind::DataAdd(sz) | FixKind::DataSub(sz) => {
                    let size = *sz as usize;
                    let is_add = matches!(f.kind, FixKind::DataAdd(_));
                    let ty = match (size, is_add) {
                        (1, true) => 33,  // R_RISCV_ADD8
                        (2, true) => 34,  // R_RISCV_ADD16
                        (4, true) => 35,  // R_RISCV_ADD32
                        (8, true) => 36,  // R_RISCV_ADD64
                        (1, false) => 37, // R_RISCV_SUB8
                        (2, false) => 38, // R_RISCV_SUB16
                        (4, false) => 39, // R_RISCV_SUB32
                        _ => 40,          // R_RISCV_SUB64
                    };
                    match &target {
                        Target::Sym { name, addend, .. } => prelocs.push(PendingReloc {
                            section: f.sec,
                            offset: f.off,
                            ty,
                            sym_name: name.clone(),
                            addend: *addend,
                        }),
                        Target::Loc { sec, off, addend } => prelocs.push(PendingReloc {
                            section: f.sec,
                            offset: f.off,
                            ty,
                            sym_name: section_symbol_key(*sec),
                            addend: *off as i64 + *addend,
                        }),
                        Target::Const(v) => {
                            let o = f.off as usize;
                            if o + size <= self.sections[f.sec].data.len() {
                                let mut cur: i64 = 0;
                                for k in 0..size {
                                    cur |= (self.sections[f.sec].data[o + k] as i64) << (8 * k);
                                }
                                let nv = if is_add { cur.wrapping_add(*v) } else { cur.wrapping_sub(*v) };
                                let u = nv as u64;
                                for k in 0..size {
                                    self.sections[f.sec].data[o + k] = ((u >> (8 * k)) & 0xff) as u8;
                                }
                            }
                        }
                    }
                }
                FixKind::Hi20 | FixKind::Lo12I | FixKind::Lo12S => {
                    let absref = abs_sym_expr_ref(&f.expr, &self.symbols);
                    match &target {
                        Target::Sym { name, addend, .. } => {
                            let ty = match f.kind {
                                FixKind::Hi20 => R_RISCV_HI20,
                                FixKind::Lo12I => R_RISCV_LO12_I,
                                FixKind::Lo12S => R_RISCV_LO12_S,
                                _ => unreachable!(),
                            };
                            prelocs.push(PendingReloc {
                                section: f.sec,
                                offset: f.off,
                                ty,
                                sym_name: name.clone(),
                                addend: *addend,
                            });
                        }
                        Target::Loc { sec, off, addend } => {
                            let ty = match f.kind {
                                FixKind::Hi20 => R_RISCV_HI20,
                                FixKind::Lo12I => R_RISCV_LO12_I,
                                FixKind::Lo12S => R_RISCV_LO12_S,
                                _ => unreachable!(),
                            };
                            prelocs.push(PendingReloc {
                                section: f.sec,
                                offset: f.off,
                                ty,
                                sym_name: section_symbol_key(*sec),
                                addend: *off as i64 + *addend,
                            });
                        }
                        Target::Const(v) => {
                            if let Some((sname, sadd)) = &absref {
                                let ty = match f.kind {
                                    FixKind::Hi20 => R_RISCV_HI20,
                                    FixKind::Lo12I => R_RISCV_LO12_I,
                                    FixKind::Lo12S => R_RISCV_LO12_S,
                                    _ => unreachable!(),
                                };
                                prelocs.push(PendingReloc {
                                    section: f.sec,
                                    offset: f.off,
                                    ty,
                                    sym_name: sname.clone(),
                                    addend: *sadd,
                                });
                            } else {
                                let o = f.off as usize;
                                if o + 4 > self.sections[f.sec].data.len() {
                                    return Err(self.err("fixup offset out of range"));
                                }
                                let old = u32::from_le_bytes(
                                    self.sections[f.sec].data[o..o + 4].try_into().unwrap(),
                                );
                                let w = match f.kind {
                                    FixKind::Hi20 => {
                                        let hi = ((*v + 0x800) >> 12) as u32 & 0xfffff;
                                        (old & 0xfff) | (hi << 12)
                                    }
                                    FixKind::Lo12I => (old & !(0xfffu32 << 20)) | (((*v as u32) & 0xfff) << 20),
                                    FixKind::Lo12S => {
                                        let u = *v as u32;
                                        (old & !((0x7fu32 << 25) | (0x1fu32 << 7)))
                                            | (((u >> 5) & 0x7f) << 25)
                                            | ((u & 0x1f) << 7)
                                    }
                                    _ => unreachable!(),
                                };
                                write_word(&mut self, f.off, w)?;
                            }
                        }
                    }
                }
                FixKind::PcrelHi20 | FixKind::GotHi20 | FixKind::TprelHi20 => {
                    let ty = match f.kind {
                        FixKind::PcrelHi20 => R_RISCV_PCREL_HI20,
                        FixKind::GotHi20 => R_RISCV_GOT_HI20,
                        FixKind::TprelHi20 => R_RISCV_TPREL_HI20,
                        _ => unreachable!(),
                    };
                    match &target {
                        Target::Sym { name, addend, .. } => prelocs.push(PendingReloc {
                            section: f.sec,
                            offset: f.off,
                            ty,
                            sym_name: name.clone(),
                            addend: *addend,
                        }),
                        Target::Loc { sec, off, addend } => prelocs.push(PendingReloc {
                            section: f.sec,
                            offset: f.off,
                            ty,
                            sym_name: section_symbol_key(*sec),
                            addend: *off as i64 + *addend,
                        }),
                        Target::Const(_) => {
                            if let Some((sname, sadd)) = abs_sym_expr_ref(&f.expr, &self.symbols) {
                                prelocs.push(PendingReloc {
                                    section: f.sec,
                                    offset: f.off,
                                    ty,
                                    sym_name: sname,
                                    addend: sadd,
                                });
                            } else {
                                return Err(self.err("PC-relative relocation modifier requires a symbol"));
                            }
                        }
                    }
                }
                FixKind::PcrelLo12I | FixKind::PcrelLo12S | FixKind::TprelLo12I | FixKind::TprelLo12S => {
                    let ty = match f.kind {
                        FixKind::PcrelLo12I => R_RISCV_PCREL_LO12_I,
                        FixKind::PcrelLo12S => R_RISCV_PCREL_LO12_S,
                        FixKind::TprelLo12I => R_RISCV_TPREL_LO12_I,
                        FixKind::TprelLo12S => R_RISCV_TPREL_LO12_S,
                        _ => unreachable!(),
                    };
                    match &target {
                        Target::Sym { name, addend, .. } => prelocs.push(PendingReloc {
                            section: f.sec,
                            offset: f.off,
                            ty,
                            sym_name: name.clone(),
                            addend: *addend,
                        }),
                        _ => {
                            return Err(self.err(format!(
                                "{} expects a label symbol",
                                if ty == R_RISCV_PCREL_LO12_I || ty == R_RISCV_PCREL_LO12_S {
                                    "%pcrel_lo"
                                } else {
                                    "%tprel_lo"
                                }
                            )))
                        }
                    }
                }
                FixKind::Branch => {
                    let o = f.off as usize;
                    let old = u32::from_le_bytes(self.sections[f.sec].data[o..o + 4].try_into().unwrap());
                    let local_delta = match &target {
                        Target::Sym { name, addend, loc: Some((sec, off)) }
                            if *sec == f.sec && name.starts_with(".L") =>
                        {
                            Some(*off as i64 + *addend - f.pc_off as i64)
                        }
                        Target::Loc { sec, off, addend } if *sec == f.sec => {
                            Some(*off as i64 + *addend - f.pc_off as i64)
                        }
                        _ => None,
                    };
                    if let Some(delta) = local_delta {
                        if delta % 2 != 0 || !(-4096..=4094).contains(&delta) {
                            return Err(self.err(format!("branch target out of range (offset {})", delta)));
                        }
                        let enc = b_type(0, 0, 0, 0, delta as i32);
                        let w = (old & !0xfe00_0f80) | (enc & 0xfe00_0f80);
                        write_word(&mut self, f.off, w)?;
                    } else {
                        match &target {
                            Target::Sym { name, addend, .. } => {
                                prelocs.push(PendingReloc {
                                    section: f.sec,
                                    offset: f.off,
                                    ty: R_RISCV_BRANCH,
                                    sym_name: name.clone(),
                                    addend: *addend,
                                });
                            }
                            Target::Loc { sec, off, addend } => {
                                prelocs.push(PendingReloc {
                                    section: f.sec,
                                    offset: f.off,
                                    ty: R_RISCV_BRANCH,
                                    sym_name: section_symbol_key(*sec),
                                    addend: *off as i64 + *addend,
                                });
                            }
                            Target::Const(v) => {
                                let delta = *v;
                                if delta % 2 != 0 || !(-4096..=4094).contains(&delta) {
                                    return Err(self.err(format!("branch target out of range (offset {})", delta)));
                                }
                                let enc = b_type(0, 0, 0, 0, delta as i32);
                                let w = (old & !0xfe00_0f80) | (enc & 0xfe00_0f80);
                                write_word(&mut self, f.off, w)?;
                            }
                        }
                    }
                }
                FixKind::Jal => {
                    let o = f.off as usize;
                    let old = u32::from_le_bytes(self.sections[f.sec].data[o..o + 4].try_into().unwrap());
                    let local_delta = match &target {
                        Target::Sym { name, addend, loc: Some((sec, off)) }
                            if *sec == f.sec && name.starts_with(".L") =>
                        {
                            Some(*off as i64 + *addend - f.pc_off as i64)
                        }
                        Target::Loc { sec, off, addend } if *sec == f.sec => {
                            Some(*off as i64 + *addend - f.pc_off as i64)
                        }
                        _ => None,
                    };
                    if let Some(delta) = local_delta {
                        if delta % 2 != 0 || !(-(1 << 20)..=(1 << 20) - 2).contains(&delta) {
                            return Err(self.err(format!("jump target out of range (offset {})", delta)));
                        }
                        let enc = j_type(0, 0, delta as i32);
                        let w = (old & 0xfff) | (enc & 0xffff_f000);
                        write_word(&mut self, f.off, w)?;
                    } else {
                        match &target {
                            Target::Sym { name, addend, .. } => {
                                prelocs.push(PendingReloc {
                                    section: f.sec,
                                    offset: f.off,
                                    ty: R_RISCV_JAL,
                                    sym_name: name.clone(),
                                    addend: *addend,
                                });
                            }
                            Target::Loc { sec, off, addend } => {
                                prelocs.push(PendingReloc {
                                    section: f.sec,
                                    offset: f.off,
                                    ty: R_RISCV_JAL,
                                    sym_name: section_symbol_key(*sec),
                                    addend: *off as i64 + *addend,
                                });
                            }
                            Target::Const(v) => {
                                let delta = *v;
                                if delta % 2 != 0 || !(-(1 << 20)..=(1 << 20) - 2).contains(&delta) {
                                    return Err(self.err(format!("jump target out of range (offset {})", delta)));
                                }
                                let enc = j_type(0, 0, delta as i32);
                                let w = (old & 0xfff) | (enc & 0xffff_f000);
                                write_word(&mut self, f.off, w)?;
                            }
                        }
                    }
                }
                FixKind::CBranch => {
                    let o = f.off as usize;
                    let old = u16::from_le_bytes(self.sections[f.sec].data[o..o + 2].try_into().unwrap());
                    let local_delta = match &target {
                        Target::Sym { name, addend, loc: Some((sec, off)) }
                            if *sec == f.sec && name.starts_with(".L") =>
                        {
                            Some(*off as i64 + *addend - f.pc_off as i64)
                        }
                        Target::Loc { sec, off, addend } if *sec == f.sec => {
                            Some(*off as i64 + *addend - f.pc_off as i64)
                        }
                        _ => None,
                    };
                    if let Some(delta) = local_delta {
                        if delta % 2 != 0 || !(-256..=254).contains(&delta) {
                            return Err(self.err(format!("compressed branch out of range (offset {})", delta)));
                        }
                        let w = (old & !0x1c7c) | c_branch_imm(delta as i32);
                        if self.sections[f.sec].ty != SHT_NOBITS {
                            self.sections[f.sec].data[o..o + 2].copy_from_slice(&w.to_le_bytes());
                        }
                    } else {
                        match &target {
                            Target::Sym { name, addend, .. } => prelocs.push(PendingReloc {
                                section: f.sec,
                                offset: f.off,
                                ty: 44,
                                sym_name: name.clone(),
                                addend: *addend,
                            }),
                            Target::Loc { sec, off, addend } => prelocs.push(PendingReloc {
                                section: f.sec,
                                offset: f.off,
                                ty: 44,
                                sym_name: section_symbol_key(*sec),
                                addend: *off as i64 + *addend,
                            }),
                            Target::Const(v) => {
                                let delta = *v;
                                if delta % 2 != 0 || !(-256..=254).contains(&delta) {
                                    return Err(self.err(format!("compressed branch out of range (offset {})", delta)));
                                }
                                let w = (old & !0x1c7c) | c_branch_imm(delta as i32);
                                if self.sections[f.sec].ty != SHT_NOBITS {
                                    self.sections[f.sec].data[o..o + 2].copy_from_slice(&w.to_le_bytes());
                                }
                            }
                        }
                    }
                }
                FixKind::CJ => {
                    let o = f.off as usize;
                    let old = u16::from_le_bytes(self.sections[f.sec].data[o..o + 2].try_into().unwrap());
                    let local_delta = match &target {
                        Target::Sym { name, addend, loc: Some((sec, off)) }
                            if *sec == f.sec && name.starts_with(".L") =>
                        {
                            Some(*off as i64 + *addend - f.pc_off as i64)
                        }
                        Target::Loc { sec, off, addend } if *sec == f.sec => {
                            Some(*off as i64 + *addend - f.pc_off as i64)
                        }
                        _ => None,
                    };
                    if let Some(delta) = local_delta {
                        if delta % 2 != 0 || !(-2048..=2046).contains(&delta) {
                            return Err(self.err(format!("compressed jump out of range (offset {})", delta)));
                        }
                        let w = (old & !0x1ffc) | c_jump_imm(delta as i32);
                        if self.sections[f.sec].ty != SHT_NOBITS {
                            self.sections[f.sec].data[o..o + 2].copy_from_slice(&w.to_le_bytes());
                        }
                    } else {
                        match &target {
                            Target::Sym { name, addend, .. } => prelocs.push(PendingReloc {
                                section: f.sec,
                                offset: f.off,
                                ty: 45,
                                sym_name: name.clone(),
                                addend: *addend,
                            }),
                            Target::Loc { sec, off, addend } => prelocs.push(PendingReloc {
                                section: f.sec,
                                offset: f.off,
                                ty: 45,
                                sym_name: section_symbol_key(*sec),
                                addend: *off as i64 + *addend,
                            }),
                            Target::Const(v) => {
                                let delta = *v;
                                if delta % 2 != 0 || !(-2048..=2046).contains(&delta) {
                                    return Err(self.err(format!("compressed jump out of range (offset {})", delta)));
                                }
                                let w = (old & !0x1ffc) | c_jump_imm(delta as i32);
                                if self.sections[f.sec].ty != SHT_NOBITS {
                                    self.sections[f.sec].data[o..o + 2].copy_from_slice(&w.to_le_bytes());
                                }
                            }
                        }
                    }
                }
                FixKind::CallPlt => match &target {
                    Target::Sym { name, addend, .. } => prelocs.push(PendingReloc {
                        section: f.sec,
                        offset: f.off,
                        ty: R_RISCV_CALL_PLT,
                        sym_name: name.clone(),
                        addend: *addend,
                    }),
                    Target::Loc { sec, off, addend } => prelocs.push(PendingReloc {
                        section: f.sec,
                        offset: f.off,
                        ty: R_RISCV_CALL_PLT,
                        sym_name: section_symbol_key(*sec),
                        addend: *off as i64 + *addend,
                    }),
                    Target::Const(_) => return Err(self.err("call target must be a symbol")),
                },
                FixKind::Li { rd, slots } => {
                    let v = match &target {
                        Target::Const(v) => *v,
                        _ => return Err(self.err("li requires an absolute constant expression")),
                    };
                    let words = li_words(*rd, v, *slots);
                    let o = f.off as usize;
                    if o + words.len() * 4 > self.sections[f.sec].data.len() {
                        return Err(self.err("internal: li fixup out of range"));
                    }
                    for (k, w) in words.iter().enumerate() {
                        self.sections[f.sec].data[o + k * 4..o + k * 4 + 4]
                            .copy_from_slice(&w.to_le_bytes());
                    }
                }
            }
        }
        // Merge `.subsection N` streams into their base ELF sections. GNU as
        // emits one section per base name with subsection 0 content first and
        // higher subsections appended in numeric order; labels, section keys,
        // and relocations must be rebased accordingly.
        {
            let old_n = self.sections.len();
            let mut new_sections: Vec<Section> = Vec::new();
            let mut sec_map: Vec<usize> = vec![0; old_n];
            let mut sec_delta: Vec<i64> = vec![0; old_n];
            for i in 0..old_n {
                if self.sections[i].subsection_of.is_some() {
                    continue;
                }
                let ni = new_sections.len();
                sec_map[i] = ni;
                sec_delta[i] = 0;
                let mut merged = self.sections[i].clone();
                merged.subsection_of = None;
                merged.subsection_num = 0;
                let mut subs: Vec<usize> = (0..old_n)
                    .filter(|&j| self.sections[j].subsection_of == Some(i))
                    .collect();
                subs.sort_by_key(|&j| (self.sections[j].subsection_num, j));
                for j in subs {
                    let delta = merged.pos();
                    let sub = &self.sections[j];
                    if merged.ty == SHT_NOBITS && sub.ty == SHT_NOBITS {
                        merged.nobits_size += sub.nobits_size;
                    } else if sub.ty == SHT_NOBITS {
                        merged.data.resize(merged.data.len() + sub.nobits_size as usize, 0);
                    } else {
                        if merged.ty == SHT_NOBITS {
                            merged.ty = SHT_PROGBITS;
                            if merged.nobits_size > 0 {
                                merged.data.resize(merged.nobits_size as usize, 0);
                            }
                        }
                        merged.data.extend_from_slice(&sub.data);
                    }
                    merged.align = merged.align.max(sub.align);
                    sec_map[j] = ni;
                    sec_delta[j] = delta as i64;
                }
                new_sections.push(merged);
            }
            self.sections = new_sections;
            for sym in self.symbols.values_mut() {
                if let Some((sec, off)) = &mut sym.loc {
                    let old = *sec;
                    if old < sec_map.len() {
                        let d = sec_delta[old];
                        *sec = sec_map[old];
                        *off = (*off as i64 + d) as u64;
                    }
                }
                if let Some(e) = &mut sym.set_expr {
                    let old = e.1;
                    if old < sec_map.len() {
                        let d = sec_delta[old];
                        e.1 = sec_map[old];
                        e.2 = (e.2 as i64 + d) as u64;
                    }
                }
                if let Some(e) = &mut sym.size_expr {
                    let old = e.1;
                    if old < sec_map.len() {
                        let d = sec_delta[old];
                        e.1 = sec_map[old];
                        e.2 = (e.2 as i64 + d) as u64;
                    }
                }
            }
            for p in &mut prelocs {
                let old = p.section;
                if old < sec_map.len() {
                    let d = sec_delta[old];
                    p.section = sec_map[old];
                    p.offset = (p.offset as i64 + d) as u64;
                }
                if let Some(rest) = p.sym_name.strip_prefix('\x01') {
                    if let Ok(oldsec) = rest.parse::<usize>() {
                        if oldsec < sec_map.len() {
                            let newsec = sec_map[oldsec];
                            p.sym_name = format!("\x01{}", newsec);
                            p.addend += sec_delta[oldsec];
                        }
                    }
                }
            }
        }
        // Build symbol table.
        let nsections = self.sections.len();
        // Which symbols need to appear in symtab.
        let mut needed: HashSet<String> = HashSet::new();
        for p in &prelocs {
            if !p.sym_name.starts_with('\x01') {
                needed.insert(p.sym_name.clone());
            }
        }
        for name in &self.sym_order {
            let s = &self.symbols[name];
            let is_local_label = name.starts_with(".L");
            if is_local_label && !needed.contains(name) {
                continue;
            }
            if s.defined || s.bind != Some(STB_LOCAL) || needed.contains(name) || s.extern_decl || s.common.is_some() {
                if s.defined || needed.contains(name) || s.extern_decl || s.common.is_some() || s.bind == Some(STB_GLOBAL) || s.bind == Some(STB_WEAK) {
                    needed.insert(name.clone());
                }
            }
        }
        // Build ELF symbols in order: null, section symbols, locals, globals.
        let mut symbols: Vec<ObjSymbol> = Vec::new();
        let mut sec_sym_map: Vec<Option<usize>> = vec![None; nsections];
        let mut name_to_img: HashMap<String, usize> = HashMap::new();
        symbols.push(ObjSymbol::new("", STB_LOCAL, STT_NOTYPE, Shndx::Undef, 0, 0));
        for (i, sec) in self.sections.iter().enumerate() {
            if sec.data.is_empty() && sec.nobits_size == 0 {
                // still include section symbols for all created sections
            }
            sec_sym_map[i] = Some(symbols.len());
            symbols.push(ObjSymbol::new("", STB_LOCAL, STT_SECTION, Shndx::Index(i), 0, 0));
        }
        // Determine which symbols are local and global.
        let mut local_names: Vec<String> = Vec::new();
        let mut global_names: Vec<String> = Vec::new();
        for name in &self.sym_order {
            if !needed.contains(name) {
                continue;
            }
            let s = &self.symbols[name];
            if s.bind_of() == STB_LOCAL {
                local_names.push(name.clone());
            } else {
                global_names.push(name.clone());
            }
        }
        local_names.sort();
        local_names.dedup();
        // preserve declaration order for globals
        let mut emitted: HashSet<String> = HashSet::new();
        for name in local_names.iter().chain(global_names.iter()) {
            if !emitted.insert(name.clone()) {
                continue;
            }
            let s = &self.symbols[name];
            let (shndx, value) = if let Some((sec, off)) = s.loc {
                (Shndx::Index(sec), off)
            } else if let Some(abs) = s.abs {
                (Shndx::Abs, abs as u64)
            } else if let Some((_, align)) = s.common {
                (Shndx::Common, align)
            } else {
                (Shndx::Undef, 0)
            };
            let size = if let Some((sz, _)) = s.common { sz } else { s.size };
            let bind = s.bind_of();
            let info = (bind << 4) | (s.ty & 0xf);
            name_to_img.insert(name.clone(), symbols.len());
            symbols.push(ObjSymbol {
                name: name.clone(),
                info,
                other: s.vis & 3,
                shndx,
                value,
                size,
            });
        }
        // Convert pending relocs to ObjReloc.
        let mut relocs: Vec<ObjReloc> = Vec::new();
        for p in &prelocs {
            let sym = if let Some(rest) = p.sym_name.strip_prefix('\x01') {
                let sec: usize = rest.parse().map_err(|_| "bad section key".to_string())?;
                sec_sym_map[sec].unwrap()
            } else if let Some(&idx) = name_to_img.get(&p.sym_name) {
                idx
            } else {
                // Define an undefined global symbol on the fly.
                let idx = symbols.len();
                symbols.push(ObjSymbol::new(
                    &p.sym_name,
                    STB_GLOBAL,
                    STT_NOTYPE,
                    Shndx::Undef,
                    0,
                    0,
                ));
                name_to_img.insert(p.sym_name.clone(), idx);
                idx
            };
            relocs.push(ObjReloc {
                section: p.section,
                offset: p.offset,
                ty: p.ty,
                sym,
                addend: p.addend,
            });
        }
        // Section table.
        let mut sections: Vec<ObjSection> = Vec::new();
        for sec in &self.sections {
            if sec.ty == SHT_NOBITS {
                sections.push(ObjSection {
                    name: sec.name.clone(),
                    ty: SHT_NOBITS,
                    flags: sec.flags,
                    align: sec.align.max(1),
                    data: vec![0u8; sec.nobits_size as usize],
                    entsize: sec.entsize,
                    link: 0,
                    info: 0,
                });
            } else {
                sections.push(ObjSection {
                    name: sec.name.clone(),
                    ty: sec.ty,
                    flags: sec.flags,
                    align: sec.align.max(1),
                    data: sec.data.clone(),
                    entsize: sec.entsize,
                    link: 0,
                    info: 0,
                });
            }
        }
        let obj = ObjectFile {
            sections,
            symbols,
            relocs,
        };
        let mut bytes = write_object(&obj, 243, true);
        // e_flags carries the RISC-V float ABI (0 soft, 2 single, 4 double).
        if bytes.len() >= 52 {
            bytes[48..52].copy_from_slice(&self.eflags.to_le_bytes());
        }
        Ok(bytes)
    }
}

pub(super) fn section_symbol_key(sec: usize) -> String {
    format!("\x01{}", sec)
}

fn matching_outer_parens(s: &str) -> bool {
    let mut depth = 0i32;
    for (i, b) in s.bytes().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 && i + 1 != s.len() {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0
}

fn find_top_op(s: &str, op: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let ob = op.as_bytes();
    let mut depth = 0i32;
    let mut i = 0usize;
    while i + ob.len() <= bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            _ => {}
        }
        if depth == 0 && &bytes[i..i + ob.len()] == ob {
            // avoid matching '<' inside '<<', '>' inside '>>', '&' inside '&&' etc.
            if ob.len() == 1 && i + 1 < bytes.len() && bytes[i + 1] == ob[0] {
                i += 1;
                continue;
            }
            if ob.len() == 1 && i > 0 && bytes[i - 1] == ob[0] {
                i += 1;
                continue;
            }
            // '==' must not match the second '=' of '!=' etc.
            if op == "==" && i > 0 && matches!(bytes[i - 1], b'!' | b'<' | b'>' | b'=') {
                i += 1;
                continue;
            }
            return Some(i);
        }
        i += 1;
    }
    None
}

fn c_branch_imm(delta: i32) -> u16 {
    let u = delta as u32;
    ((((u >> 8) & 1) << 12)
        | (((u >> 3) & 3) << 10)
        | (((u >> 6) & 3) << 5)
        | (((u >> 1) & 3) << 3)
        | (((u >> 5) & 1) << 2)) as u16
}

fn c_jump_imm(delta: i32) -> u16 {
    let u = delta as u32;
    ((((u >> 11) & 1) << 12)
        | (((u >> 4) & 1) << 11)
        | (((u >> 8) & 3) << 9)
        | (((u >> 10) & 1) << 8)
        | (((u >> 6) & 1) << 7)
        | (((u >> 7) & 1) << 6)
        | (((u >> 1) & 7) << 3)
        | (((u >> 5) & 1) << 2)) as u16
}

/// Split a source line at top-level semicolons, honoring quoted strings.
fn split_semicolons(line: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_str = false;
    let bytes = line.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            cur.push(b as char);
            if b == b'\\' && i + 1 < bytes.len() {
                cur.push(bytes[i + 1] as char);
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => {
                in_str = true;
                cur.push('"');
            }
            b';' => {
                out.push(cur.clone());
                cur.clear();
            }
            _ => cur.push(b as char),
        }
        i += 1;
    }
    out.push(cur);
    out
}

fn collect_refs(e: &Expr, f: &mut impl FnMut(&str)) {
    match e {
        Expr::Sym(n) => f(n),
        Expr::Dot | Expr::Const(_) => {}
        Expr::Unary(_, a) => collect_refs(a, f),
        Expr::Bin(_, a, b) => {
            collect_refs(a, f);
            collect_refs(b, f);
        }
        Expr::Reloc(_, a) => collect_refs(a, f),
    }
}

/// Encode `li rd, v` into the minimal natural instruction sequence.
pub(super) fn li_encode(rd: u8, v: i64) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    if (-2048..=2047).contains(&v) {
        out.push(i_type(OPCODE_OP_IMM, 0, rd, 0, v as i32));
    } else if (i32::MIN as i64..=i32::MAX as i64).contains(&v) {
        let hi = ((v + 0x800) >> 12) & 0xfffff;
        let lo = v - (hi << 12);
        // lo is in [-2048, 2047]
        out.push(u_type(OPCODE_LUI, rd, hi as u32));
        if lo != 0 {
            out.push(i_type(OPCODE_OP_IMM32, 0, rd, rd, lo as i32));
        }
    } else {
        let u = v as u64;
        let chunks: [u64; 6] = [
            (u >> 53) & 0x7ff,
            (u >> 42) & 0x7ff,
            (u >> 31) & 0x7ff,
            (u >> 20) & 0x7ff,
            (u >> 9) & 0x7ff,
            u & 0x1ff,
        ];
        out.push(i_type(OPCODE_OP_IMM, 0, rd, 0, chunks[0] as i32));
        let shifts = [11u32, 11, 11, 11, 9];
        for k in 0..5 {
            out.push(i_type(OPCODE_OP_IMM, 1, rd, rd, shifts[k] as i32));
            out.push(i_type(OPCODE_OP_IMM, 0, rd, rd, chunks[k + 1] as i32));
        }
    }
    out
}

/// Encode `li rd, v` into exactly `slots` instructions (padding with nops).
pub(super) fn li_words(rd: u8, v: i64, slots: usize) -> Vec<u32> {
    let mut out = li_encode(rd, v);
    if out.len() > slots {
        out.truncate(slots);
    }
    while out.len() < slots {
        out.push(0x0000_0013);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elf::parse_elf;

    fn asm(text: &str) -> Vec<u8> {
        assemble_text(text, "test.s").expect("assemble")
    }

    fn text_bytes(text: &str) -> Vec<u8> {
        let bytes = asm(text);
        let elf = parse_elf(&bytes).expect("parse elf");
        assert_eq!(elf.machine, 243);
        assert!(elf.is64);
        elf.sections
            .iter()
            .find(|s| s.name == ".text")
            .map(|s| s.data.clone())
            .unwrap_or_default()
    }

    #[test]
    fn encodes_instructions_like_gnu_as() {
        // Expected words from GNU as for the equivalent instruction list.
        let bytes = text_bytes(
            "\t.text\n\
             \tadd a0,a1,a2\n\
             \tsub a0,a1,a2\n\
             \tsra a0,a1,a2\n\
             \tmul a0,a1,a2\n\
             \tdivu a0,a1,a2\n\
             \taddi a0,a1,-123\n\
             \tslli a0,a1,37\n\
             \tld a0,-123(a1)\n\
             \tsd a0,-123(a1)\n\
             \tjalr a0,a1,-123\n\
             \tlui a0,0x12345\n\
             \tauipc a0,0x12345\n\
             \tfadd.d f0,f1,f2\n\
             \tfcvt.w.d a0,f1\n\
             \tfmv.x.w a0,f1\n\
             \tfeq.s a0,f1,f2\n\
             \tfmadd.d f0,f1,f2,f3\n\
             \tamoadd.d.aqrl a0,a2,(a1)\n\
             \tlr.d a0,(a1)\n\
             \tcsrrw a0,0x300,a1\n\
             \tfence rw,rw\n\
             \tecall\n",
        );
        let mut words = Vec::new();
        for chunk in bytes.chunks_exact(4) {
            words.push(u32::from_le_bytes(chunk.try_into().unwrap()));
        }
        let expected: Vec<u32> = vec![
            0x00c58533, // add
            0x40c58533, // sub
            0x40c5d533, // sra
            0x02c58533, // mul
            0x02c5d533, // divu
            0xf8558513, // addi
            0x02559513, // slli
            0xf855b503, // ld
            0xf8a5b2a3, // sd
            0xf8558567, // jalr
            0x12345537, // lui
            0x12345517, // auipc
            0x0220f053, // fadd.d
            0xc200f553, // fcvt.w.d
            0xe0008553, // fmv.x.w
            0xa020a553, // feq.s
            0x1a20f043, // fmadd.d
            0x06c5b52f, // amoadd.d.aqrl
            0x1005b52f, // lr.d
            0x30059573, // csrrw
            0x0330000f, // fence rw,rw
            0x00000073, // ecall
        ];
        assert_eq!(words, expected);
    }

    #[test]
    fn branches_and_labels_resolve_locally() {
        let b = text_bytes(
            "\t.text\n\
             \t.Lstart:\n\
             \tbeq a0, a1, .Ldone\n\
             \tbne a0, a1, .Lstart\n\
             \tj .Ldone\n\
             \t.Ldone:\n\
             \tret\n",
        );
        assert_eq!(b.len(), 16);
        let w = |i: usize| u32::from_le_bytes(b[i * 4..i * 4 + 4].try_into().unwrap());
        // beq a0,a1,+12 (to done)
        assert_eq!(w(0), crate::riscv64::isa::b_type(OPCODE_BRANCH, 0, 10, 11, 12));
        // bne a0,a1,-4 (back to start)
        assert_eq!(w(1), crate::riscv64::isa::b_type(OPCODE_BRANCH, 1, 10, 11, -4));
        // j +4
        assert_eq!(w(2), crate::riscv64::isa::j_type(OPCODE_JAL, 0, 4));
        assert_eq!(w(3), 0x0000_8067); // ret
    }

    #[test]
    fn data_layout_relsyms_and_flags() {
        let bytes = asm(
            "\t.data\n\
             \t.globl gvar\n\
             \t.type gvar, @object\n\
             gvar:\n\
             \t.8byte ext+8\n\
             \t.4byte ext\n\
             \t.byte 1,2,3\n\
             \t.p2align 3\n\
             loc:\n\
             \t.zero 4\n\
             \t.set absval, 42\n\
             \t.weak wfn\n\
             \t.set wfn, gvar\n\
             \t.section .mysec,\"aw\",@progbits\n\
             \t.4byte loc-gvar\n",
        );
        let eflags = u32::from_le_bytes(bytes[48..52].try_into().unwrap());
        assert_eq!(eflags, 4);
        let elf = parse_elf(&bytes).unwrap();
        let data = elf.sections.iter().find(|s| s.name == ".data").unwrap();
        assert_eq!(&data.data[0..12], &[0u8; 12]); // reloc targets zeroed
        assert_eq!(&data.data[12..15], &[1, 2, 3]);
        // loc aligned to 8 bytes after 15 -> offset 16
        let gvar = elf.symbols.iter().find(|s| s.name == "gvar").unwrap();
        assert_eq!(gvar.value, 0);
        assert_eq!(gvar.size, 0);
        assert_eq!(gvar.bind(), STB_GLOBAL);
        let loc = elf.symbols.iter().find(|s| s.name == "loc").unwrap();
        assert_eq!(loc.value, 16);
        assert_eq!(loc.bind(), STB_LOCAL);
        let absval = elf.symbols.iter().find(|s| s.name == "absval").unwrap();
        assert_eq!(absval.shndx, 0xfff1);
        assert_eq!(absval.value, 42);
        let wfn = elf.symbols.iter().find(|s| s.name == "wfn").unwrap();
        assert_eq!(wfn.bind(), STB_WEAK);
        assert_eq!(wfn.value, 0);
        let rel_types: Vec<(u32, i64)> = elf
            .relocs
            .iter()
            .filter(|r| elf.sections[r.section].name == ".data")
            .map(|r| (r.ty, r.addend))
            .collect();
        assert_eq!(rel_types, vec![(R_RISCV_64, 8), (R_RISCV_32, 0)]);
        let mysec = elf.sections.iter().find(|s| s.name == ".mysec").unwrap();
        assert_eq!(mysec.data.len(), 4);
        assert_eq!(mysec.data, 16u32.to_le_bytes()); // loc - gvar resolved
    }

    #[test]
    fn cross_section_symbol_difference_keeps_sub_addend_zero() {
        let bytes = asm(
            "\t.text\n\
             886:\n\
             \tnop\n\
             \t.section .alternative,\"a\"\n\
             \t.4byte 886b - .\n\
             \t.4byte 886b - .\n",
        );
        let elf = parse_elf(&bytes).unwrap();
        let alt_sec = elf
            .sections
            .iter()
            .position(|s| s.name == ".alternative")
            .unwrap();
        let mut rels: Vec<(u64, u32, i64)> = elf
            .relocs
            .iter()
            .filter(|r| r.section == alt_sec)
            .map(|r| (r.offset, r.ty, r.addend))
            .collect();
        rels.sort();
        assert_eq!(
            rels,
            vec![(0, 35, 0), (0, 39, 0), (4, 35, -4), (4, 39, 0)]
        );
    }

    #[test]
    fn pcrel_call_and_la_relocations() {
        let bytes = asm(
            "\t.text\n\
             .Lla0:\n\
             \tauipc a0, %pcrel_hi(sym+4)\n\
             \taddi a0, a0, %pcrel_lo(.Lla0)\n\
             \tauipc a1, %got_pcrel_hi(sym)\n\
             \tld a1, %pcrel_lo(.Lla1)(a1)\n\
             .Lla1:\n\
             \tcall extfn\n\
             \ttail extfn\n\
             \tlui a2, %hi(sym)\n\
             \taddi a2, a2, %lo(sym)\n\
             \tsw a2, %lo(sym)(a3)\n",
        );
        let elf = parse_elf(&bytes).unwrap();
        let mut types: Vec<u32> = elf
            .relocs
            .iter()
            .filter(|r| elf.sections[r.section].name == ".text")
            .map(|r| r.ty)
            .collect();
        types.sort();
        for t in [
            R_RISCV_PCREL_HI20,
            R_RISCV_PCREL_LO12_I,
            R_RISCV_GOT_HI20,
            R_RISCV_CALL_PLT,
            R_RISCV_HI20,
            R_RISCV_LO12_I,
            R_RISCV_LO12_S,
        ] {
            assert!(types.contains(&t), "missing relocation type {}", t);
        }
        // PCREL_HI20 addend for sym+4
        let hi = elf
            .relocs
            .iter()
            .find(|r| r.ty == R_RISCV_PCREL_HI20)
            .unwrap();
        assert_eq!(hi.addend, 4);
        // LO12 references local label at the auipc
        let lo = elf
            .relocs
            .iter()
            .find(|r| r.ty == R_RISCV_PCREL_LO12_I)
            .unwrap();
        let lsym = &elf.symbols[lo.sym];
        assert_eq!(lsym.name, ".Lla0");
        assert_eq!(lsym.value, 0);
    }

    #[test]
    fn pseudo_li_and_64bit_constant() {
        let bytes = text_bytes("\t.text\n\tli a0, 5\n\tli a1, 0x12345678\n\tli a2, 0x123456789abcdef0\n");
        let words: Vec<u32> = bytes
            .chunks_exact(4)
            .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
            .collect();
        assert_eq!(words[0], 0x00500513); // addi a0,zero,5
        assert_eq!(words[1], 0x123455b7); // lui a1,0x12345
        assert_eq!(words[2], 0x6785859b); // addiw a1,a1,1656
        // 64-bit sequence has 11 instructions
        assert_eq!(words.len(), 3 + 11);
    }

    #[test]
    fn va_and_global_sections() {
        let bytes = asm(
            "\t.bss\n\
             \t.globl bvar\n\
             \t.type bvar, @object\n\
             bvar:\n\
             \t.zero 16\n\
             \t.section .rodata,\"a\",@progbits\n\
             cro:\n\
             \t.ascii \"hi\\0\"\n",
        );
        let elf = parse_elf(&bytes).unwrap();
        let bss = elf.sections.iter().find(|s| s.name == ".bss").unwrap();
        assert_eq!(bss.ty, SHT_NOBITS);
        assert_eq!(bss.data.len(), 16);
        let ro = elf.sections.iter().find(|s| s.name == ".rodata").unwrap();
        assert_eq!(&ro.data[..3], b"hi\0");
    }
}

use super::*;
use super::assemble::SYMDIFF_SEP;
use super::encode::{cc_code, encode_insn, is_prefix_word, suffix_size, NO_STRIP};
use super::expr::{eval_expr, lin_to_data, lin_to_imm, ExprData};
use super::prep::*;

// ============================ text: main parser ============================

pub(super) struct CondFrame { parent: bool, active: bool, taken: bool, else_seen: bool }

pub(super) struct TextParser {
    prog: AsmProgram,
    is64: bool,
    consts: HashMap<String, i64>,
    set_syms: HashMap<String, (String, i64)>,
    sym_index: HashMap<String, usize>,
    labels_defined: HashSet<String>,
    label_offs: HashMap<String, (String, u64)>,
    dotdiff_sets: HashMap<String, (String, i64)>,
    cur_section: String,
    sec_offsets: HashMap<String, u64>,
    sec_mem: HashMap<String, (u64, u64)>,
    prev_stack: Vec<String>,
    push_stack: Vec<(String, u64, u64)>,
    nobits: HashSet<String>,
    conds: Vec<CondFrame>,
    cur_file: u32,
    cur_line: u32,
    file_ids: HashMap<String, u32>,
    next_file: u32,
    pending_prefixes: Vec<String>,
    /// 0 = native, 1 = .code32, 2 = .code16, 3 = .code16gcc
    code_mode: u8,
}

pub(super) fn reg_size_from_token(tok: &str) -> Option<u8> {
    let t = tok.trim().strip_prefix('%').unwrap_or(tok.trim()).to_lowercase();
    Some(match t.as_str() {
        "al" | "ah" | "bl" | "bh" | "cl" | "ch" | "dl" | "dh" | "sil" | "dil" | "bpl" | "spl"
        | "r8b" | "r9b" | "r10b" | "r11b" | "r12b" | "r13b" | "r14b" | "r15b" => 1,
        "ax" | "bx" | "cx" | "dx" | "si" | "di" | "bp" | "sp"
        | "r8w" | "r9w" | "r10w" | "r11w" | "r12w" | "r13w" | "r14w" | "r15w" => 2,
        "eax" | "ebx" | "ecx" | "edx" | "esi" | "edi" | "ebp" | "esp"
        | "r8d" | "r9d" | "r10d" | "r11d" | "r12d" | "r13d" | "r14d" | "r15d" => 4,
        "rax" | "rbx" | "rcx" | "rdx" | "rsi" | "rdi" | "rbp" | "rsp"
        | "r8" | "r9" | "r10" | "r11" | "r12" | "r13" | "r14" | "r15" => 8,
        _ => return None,
    })
}

pub(super) const KNOWN_BASES: &[&str] = &[
    "mov", "add", "or", "adc", "sbb", "and", "sub", "xor", "cmp", "test", "inc", "dec", "neg", "not",
    "lea", "push", "pop", "call", "jmp", "ret", "enter", "leave", "int", "into", "iret", "imul", "mul",
    "div", "idiv", "shl", "shr", "sar", "rol", "ror", "rcl", "rcr", "shld", "shrd", "bt", "bts", "btr",
    "btc", "bswap", "xchg", "cmpxchg", "xadd", "movbe", "movabs", "movnti", "crc32", "popcnt", "lzcnt",
    "tzcnt", "bsr", "bsf", "in", "out", "loop", "loope", "loopz", "loopne", "loopnz", "jcxz", "jecxz",
    "jrcxz", "nop", "fxsave", "fxrstor", "xsave", "xrstor", "xsaveopt", "clflush", "lgdt", "lidt", "sgdt",
    "sidt", "lmsw", "smsw", "invlpg", "verr", "verw", "lar", "lsl", "arpl", "rdfsbase", "wrfsbase",
    "movzx", "movsx", "movs", "lods", "stos", "cmps", "scas", "ins", "outs", "xlat",
];

pub(super) fn is_cc_mnemonic(w: &str) -> bool {
    if let Some(r) = w.strip_prefix("set") { if cc_code(r).is_some() { return true; } }
    if let Some(r) = w.strip_prefix("cmov") { if cc_code(r).is_some() { return true; } }
    if w.starts_with('j') && w.len() >= 2 && w != "jmp" && cc_code(&w[1..]).is_some() { return true; }
    false
}

pub(super) fn parse_mnemonic_token(w: &str) -> (String, Option<u8>) {
    let w = w.to_lowercase();
    // string ops with implicit size
    let soff: Option<u8> = match w.as_str() {
        "movsb" | "lodsb" | "stosb" | "cmpsb" | "scasb" | "insb" | "outsb" | "xlatb" => Some(1),
        "movsw" | "lodsw" | "stosw" | "cmpsw" | "scasw" | "insw" | "outsw" => Some(2),
        "movsl" | "lodsl" | "stosl" | "cmpsl" | "scasl" | "insl" | "outsl" => Some(4),
        "movsq" | "lodsq" | "stosq" | "cmpsq" | "scasq" | "insq" | "outsq" => Some(8),
        _ => None,
    };
    if let Some(sz) = soff { return (w, Some(sz)); }
    if w == "movslq" { return ("movsxd".to_string(), Some(8)); }
    // movzx/movsx family with two suffix letters
    if w.len() == 6 && (w.starts_with("movz") || w.starts_with("movs")) {
        let b1 = w.as_bytes()[4] as char;
        let b2 = w.as_bytes()[5] as char;
        if b1 == 'b' || b1 == 'w' {
            if let Some(dsz) = suffix_size(b2) {
                // movsbl/movsbq/movswl collide with the movsb/movsw string
                // opcodes if reduced to their first five letters; keep the
                // sign-extending family distinct and let normalize strip b/w
                // back to the movsx base and source size.
                if w.starts_with("movs") {
                    return (format!("movsx{}", b1), Some(dsz));
                }
                return (format!("{}{}", &w[..4], b1), Some(dsz));
            }
        }
    }
    if NO_STRIP.contains(&w.as_str()) { return (w, None); }
    if is_cc_mnemonic(&w) { return (w, None); }
    if KNOWN_BASES.contains(&w.as_str()) { return (w, None); }
    // SSE/scalar exact names (movss, addss, cvtss2sd, ucomiss, pinsrb, ...)
    if w == "movq" { return ("movq".to_string(), Some(8)); }
    if w == "movd" { return ("movd".to_string(), Some(4)); }
    {
        let sfx_ok = ["ss", "sd", "ps", "pd"].iter().any(|s| w.ends_with(s));
        if sfx_ok || w.starts_with("cvt") || w.starts_with("ucomi") || w.starts_with("comi") || w.starts_with("movmsk") {
            return (w, None);
        }
    }
    // generic size suffix strip when stem is a known base
    if w.len() > 2 {
        let last = w.chars().last().unwrap();
        if let Some(sz) = suffix_size(last) {
            let stem = &w[..w.len() - 1];
            if KNOWN_BASES.contains(&stem) || NO_STRIP.contains(&stem) {
                return (stem.to_string(), Some(sz));
            }
            // cmov/set/jcc with size suffix after cc, e.g. cmovneq
            if is_cc_mnemonic(stem) { return (stem.to_string(), Some(sz)); }
        }
    }
    (w, None)
}

pub(super) fn lin_to_mem(lin: &Lin, hint: RelocHint, cur_off: u64) -> Result<(i64, Option<(String, i64)>, RelocHint), String> {
    if lin.terms.is_empty() { return Ok((lin.k, None, RelocHint::None)); }
    if lin.terms.len() == 1 {
        let (n, c) = &lin.terms[0];
        if *c == 1 {
            if n == "." { return Ok((cur_off as i64 + lin.k, None, RelocHint::None)); }
            return Ok((0, Some((n.clone(), lin.k)), hint));
        }
        return Err("unsupported displacement expression: negative symbol".to_string());
    }
    if lin.terms.len() == 2 {
        let pos = lin.terms.iter().find(|t| t.1 == 1);
        let neg = lin.terms.iter().find(|t| t.1 == -1);
        if let (Some((a, _)), Some((b, _))) = (pos, neg) {
            if b == "." { return Ok((0, Some((a.clone(), lin.k)), RelocHint::PcRel)); }
            if a == "." { return Err("unsupported displacement expression: '. - symbol'".to_string()); }
            return Ok((0, Some((format!("{}{}{}", a, SYMDIFF_SEP, b), lin.k)), RelocHint::None));
        }
    }
    Err("unsupported displacement expression: multiple symbols".to_string())
}

pub(super) fn bare_reg(t: &str) -> Option<Reg> {
    let low = t.to_lowercase();
    if low.starts_with("xmm") || low.starts_with("st(")
        || ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15", "rip"].contains(&low.as_str()) {
        Reg::from_name(t)
    } else { None }
}

impl TextParser {
    pub(super) fn new(is64: bool, file_name: &str, seed_consts: HashMap<String, i64>, init_section: &str) -> Self {
        let mut p = TextParser {
            prog: AsmProgram::default(), is64,
            consts: seed_consts, set_syms: HashMap::new(), sym_index: HashMap::new(),
            labels_defined: HashSet::new(), label_offs: HashMap::new(), dotdiff_sets: HashMap::new(), cur_section: init_section.to_string(),
            sec_offsets: HashMap::new(), sec_mem: HashMap::new(), prev_stack: Vec::new(),
            push_stack: Vec::new(), nobits: HashSet::new(), conds: Vec::new(),
            cur_file: 0, cur_line: 0, file_ids: HashMap::new(), next_file: 1,
            pending_prefixes: Vec::new(), code_mode: 0,
        };
        p.sec_offsets.insert(".text".to_string(), 0);
        p.sec_offsets.entry(init_section.to_string()).or_insert(0);
        if !file_name.is_empty() {
            p.file_ids.insert(file_name.to_string(), 1);
            p.next_file = 2;
            p.cur_file = 1;
        }
        p
    }
    pub(super) fn cur_off(&self) -> u64 { self.sec_offsets.get(&self.cur_section).copied().unwrap_or(0) }
    pub(super) fn active(&self) -> bool { self.conds.last().map(|c| c.active).unwrap_or(true) }
    pub(super) fn sym_entry(&mut self, name: &str) -> usize {
        if let Some(&i) = self.sym_index.get(name) { return i; }
        let idx = self.prog.symbols.len();
        self.prog.symbols.push(AsmSymbol { name: name.to_string(), section: None, bind: STB_LOCAL, abs: None,
            ty: STT_NOTYPE, weak: false, size: 0, common_align: None, alias: None, hidden: false });
        self.sym_index.insert(name.to_string(), idx);
        idx
    }
    pub(super) fn item_len(&self, item: &AsmItem) -> Result<usize, String> {
        Ok(match item {
            AsmItem::Section { .. } | AsmItem::Label(_) | AsmItem::SwitchLine { .. } | AsmItem::SymbolSize { .. } => 0,
            AsmItem::Instr(insn) => encode_insn(insn, Ctx { is64: self.is64, addr16: false, pic: false })?.0.len(),
            AsmItem::Bytes(b) => b.len(),
            AsmItem::DataExpr { size, .. } => *size as usize,
            AsmItem::DataSkip { .. } => 0,
            AsmItem::Space(n) => *n,
            AsmItem::DataReloc { kind, .. } => match kind {
                RelocKind::Abs64 | RelocKind::Pc64 => 8, RelocKind::Abs32 | RelocKind::Pc32 => 4,
                RelocKind::Abs16 | RelocKind::Pc16 => 2, RelocKind::Abs8 => 1,
            },
            AsmItem::Align(n) => {
                if *n == 0 { 0 } else { let cur = self.cur_off() as usize; (*n - (cur % *n)) % *n }
            }
            AsmItem::RawText(_) => 0,
        })
    }
    pub(super) fn emit(&mut self, item: AsmItem) -> Result<(), String> {
        if let AsmItem::Section { name, flags, entsize } = &item {
            self.cur_section = name.clone();
            self.sec_offsets.entry(name.clone()).or_insert(0);
            if *flags != 0 || !self.sec_mem.contains_key(name) {
                self.sec_mem.insert(name.clone(), (*flags, *entsize));
            }
            self.prog.items.push(item);
            return Ok(());
        }
        let sz = self.item_len(&item)?;
        let cur = self.cur_section.clone();
        *self.sec_offsets.entry(cur).or_insert(0) += sz as u64;
        self.prog.items.push(item);
        Ok(())
    }
    pub(super) fn goto_section(&mut self, name: &str, flags: u64, entsize: u64, nobits: bool) -> Result<(), String> {
        if nobits { self.nobits.insert(name.to_string()); }
        if name != self.cur_section {
            let old = self.cur_section.clone();
            self.prev_stack.push(old);
        }
        self.emit(AsmItem::Section { name: name.to_string(), flags, entsize })
    }
    pub(super) fn eval_const(&self, expr: &str, dot_val: Option<i64>) -> Result<i64, String> {
        let (lin, _) = eval_expr(expr, &self.consts, &self.set_syms, dot_val)?;
        if lin.is_const() { Ok(lin.k) }
        else { Err(format!("expected constant expression '{}'", expr)) }
    }
    pub(super) fn subst_consts_in_expr(&self, expr: &str) -> String {
        // Replace whole-word identifiers that are parse-time constants
        // (.set variables like the idtentry rept counter `i`) with their
        // values, so core prescan (labels only) can evaluate deferred
        // .skip/.fill expressions.
        let chars: Vec<char> = expr.chars().collect();
        let mut out = String::new();
        let mut i = 0usize;
        while i < chars.len() {
            let c = chars[i];
            if c.is_ascii_alphabetic() || c == '_' {
                let start = i;
                while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_' || chars[i] == '$') { i += 1; }
                let word: String = chars[start..i].iter().collect();
                if let Some(v) = self.consts.get(&word) {
                    out.push_str(&format!("({})", v));
                } else if let Some((target, _add)) = self.set_syms.get(&word) {
                    out.push_str(target);
                } else {
                    out.push_str(&word);
                }
            } else {
                out.push(c);
                i += 1;
            }
        }
        out
    }

    pub(super) fn handle_set(&mut self, name: &str, expr: &str, dot_val: Option<i64>) -> Result<(), String> {
        let (lin, _) = eval_expr(expr, &self.consts, &self.set_syms, dot_val)
            .map_err(|e| format!(".set {}: {}", name, e))?;
        if lin.is_const() {
            self.consts.insert(name.to_string(), lin.k);
            self.set_syms.remove(name);
            // GAS defines `sym = const` / `.set sym, const` symbols as
            // SHN_ABS when they have been mentioned (e.g. `.globl z_input_len`
            // followed by `z_input_len = 4087868` in compressed/piggy.S).
            if let Some(&idx) = self.sym_index.get(name) {
                self.prog.symbols[idx].abs = Some(lin.k as u64);
                self.prog.symbols[idx].alias = None;
            }
            return Ok(());
        }
        if lin.terms.len() == 1 && lin.terms[0].1 == 1 && lin.terms[0].0 != "." {
            let target = lin.terms[0].0.clone();
            let add = lin.k;
            self.set_syms.insert(name.to_string(), (target.clone(), add));
            self.consts.remove(name);
            if let Some(&idx) = self.sym_index.get(name) {
                self.prog.symbols[idx].alias = Some(target);
            }
            return Ok(());
        }
        // `.set X, .-sym` (linkage.h SYM_END): when the dot was substituted
        // callers pass lin = -sym + cur; otherwise terms are [., +sym-].
        // Resolvable iff sym is an already-defined label in this section.
        let dotdiff: Option<(String, i64, i64)> = if lin.terms.len() == 1 && lin.terms[0].1 == -1 && lin.terms[0].0 != "." {
            Some((lin.terms[0].0.clone(), lin.k, lin.k - dot_val.unwrap_or(0)))
        } else if lin.terms.len() == 2 {
            let d = lin.terms.iter().find(|t| t.0 == ".");
            let s = lin.terms.iter().find(|t| t.0 != ".");
            match (d, s) {
                (Some(d), Some(s)) if d.1 == 1 && s.1 == -1 => {
                    Some((s.0.clone(), dot_val.unwrap_or(self.cur_off() as i64) + lin.k, lin.k))
                }
                _ => None,
            }
        } else { None };
        if let Some((sym, base, extra)) = dotdiff {
            // Record for deferred .size resolution: parse-time label offsets
            // are provisional when deferred .skip padding precedes them, so
            // .size must recompute from core offsets (see .size arm).
            self.dotdiff_sets.insert(name.to_string(), (sym.clone(), extra));
            if let Some((sec, off)) = self.label_offs.get(&sym) {
                if *sec == self.cur_section {
                    self.consts.insert(name.to_string(), base - *off as i64);
                    self.set_syms.remove(name);
                    return Ok(());
                }
            }
            // Forward label: value unresolvable now; .size deferral may
            // still resolve it in core.
            self.set_syms.remove(name);
            return Ok(());
        }
        Err(format!(".set {}: unsupported expression '{}'", name, expr))
    }
    pub(super) fn file_id_for(&mut self, name: &str) -> u32 {
        if let Some(&id) = self.file_ids.get(name) { return id; }
        let id = self.next_file;
        self.next_file += 1;
        self.file_ids.insert(name.to_string(), id);
        id
    }
    pub(super) fn parse_reg_component(&self, tok: &str) -> Result<Reg, String> {
        // Tolerate whitespace inside register tokens (e.g. "% rip" produced by
        // _ASM_RIP macro expansion in kernel asm templates).
        let t_owned: String = tok.chars().filter(|c| !c.is_whitespace()).collect();
        let t = t_owned.as_str();
        if t.starts_with('%') {
            Reg::from_name(t).ok_or_else(|| format!("unknown register '{}'", t))
        } else if let Some(r) = bare_reg(t) { Ok(r) }
        else { Err(format!("expected register, got '{}'", t)) }
    }
    pub(super) fn parse_operand(&self, raw: &str) -> Result<Operand, String> {
        let mut s = raw.trim().to_string();
        if s.is_empty() { return Err("empty operand".to_string()); }
        let mut seg: u8 = 0;
        loop {
            let low = s.to_lowercase();
            let mut matched: Option<(u8, usize)> = None;
            for (nm, b) in [("fs", 0x64u8), ("gs", 0x65), ("cs", 0x2E), ("ds", 0x3E), ("ss", 0x36), ("es", 0x26)] {
                let pat = format!("%{}:", nm);
                if low.starts_with(&pat) { matched = Some((b, pat.len())); break; }
            }
            match matched {
                Some((b, n)) if seg == 0 => { seg = b; s = s[n..].trim_start().to_string(); }
                _ => break,
            }
        }
        if s.starts_with('*') { s = s[1..].trim_start().to_string(); }
        if s.starts_with('%') {
            if let Some(r) = Reg::from_name(&s) {
                if seg != 0 { return Err(format!("segment prefix with register operand '{}'", raw)); }
                return Ok(Operand::Reg(r));
            }
            if !s.contains('(') { return Err(format!("unknown register '{}'", s)); }
        }
        if let Some(expr) = s.strip_prefix('$') {
            let (lin, hint) = eval_expr(expr, &self.consts, &self.set_syms, None)?;
            return lin_to_imm(&lin, hint);
        }
        // memory operand: find '(' whose matching ')' is the last char
        let char_count = s.chars().count();
        let mut mem_open: Option<usize> = None;
        for (ci, ch) in s.chars().enumerate() {
            if ch == '(' {
                if let Some(close) = find_matching_paren(&s, ci) {
                    if close == char_count - 1 { mem_open = Some(ci); break; }
                }
            }
        }
        if let Some(open) = mem_open {
            let byte_idx: Vec<usize> = s.char_indices().map(|(b, _)| b).collect();
            let byte_open = byte_idx[open];
            let close = find_matching_paren(&s, open).unwrap();
            let byte_close = if close + 1 < byte_idx.len() { byte_idx[close + 1] } else { s.len() };
            let disp_str = s[..byte_open].trim().to_string();
            let inside: String = s.chars().skip(open + 1).take(close - open - 1).collect();
            let _ = byte_close;
            let comps = split_top(&inside, ',');
            let (base, index, scale): (Option<Reg>, Option<Reg>, u32) = if comps.len() == 1 {
                let c = comps[0].trim();
                if c.is_empty() { (None, None, 0) } else {
                    match self.parse_reg_component(c) {
                        Ok(r) => (Some(r), None, 0),
                        Err(_) => {
                            // Parenthesized absolute displacement: `(expr)`
                            let (lin, h) = eval_expr(c, &self.consts, &self.set_syms, None)?;
                            let (disp, sym, hint) = lin_to_mem(&lin, h, self.cur_off())?;
                            return Ok(Operand::Mem(Mem { base: None, index: None, scale: 0, disp, sym, hint, seg }));
                        }
                    }
                }
            } else if comps.len() == 2 {
                let b = if comps[0].trim().is_empty() { None } else { Some(self.parse_reg_component(&comps[0])?) };
                if comps[1].trim().is_empty() { return Err(format!("bad memory operand '{}'", raw)); }
                (b, Some(self.parse_reg_component(&comps[1])?), 1)
            } else if comps.len() == 3 {
                let b = if comps[0].trim().is_empty() { None } else { Some(self.parse_reg_component(&comps[0])?) };
                let ix = if comps[1].trim().is_empty() { None } else { Some(self.parse_reg_component(&comps[1])?) };
                let sc = self.eval_const(comps[2].trim(), None).map_err(|e| format!("bad scale in '{}': {}", raw, e))?;
                if ![1i64, 2, 4, 8].contains(&sc) { return Err(format!("bad scale {} in '{}'", sc, raw)); }
                (b, ix, sc as u32)
            } else {
                return Err(format!("bad memory operand '{}'", raw));
            };
            let (disp, sym, hint) = if disp_str.is_empty() { (0i64, None, RelocHint::None) } else {
                let (lin, h) = eval_expr(&disp_str, &self.consts, &self.set_syms, None)?;
                lin_to_mem(&lin, h, self.cur_off())?
            };
            return Ok(Operand::Mem(Mem { base, index, scale: if index.is_some() { scale } else { 0 }, disp, sym, hint, seg }));
        }
        if let Some(r) = bare_reg(&s) { return Ok(Operand::Reg(r)); }
        let (lin, hint) = eval_expr(&s, &self.consts, &self.set_syms, None)?;
        match lin_to_imm(&lin, hint)? {
            Operand::ImmSym(n, a, h) => Ok(Operand::Sym(n, a, h)),
            Operand::Imm(v) => Ok(Operand::Mem(Mem { base: None, index: None, scale: 0, disp: v, sym: None, hint: RelocHint::None, seg })),
            other => Ok(other),
        }
    }
}
pub(super) fn take_token(s: &str) -> (&str, &str) {
    let t = s.trim_start();
    match t.find(|c: char| c.is_whitespace()) {
        Some(i) => (&t[..i], t[i..].trim_start()),
        None => (t, ""),
    }
}

pub(super) fn is_cond_directive(w: &str) -> bool {
    matches!(w, ".if" | ".ifdef" | ".ifndef" | ".else" | ".elseif" | ".endif" | ".ifeq" | ".ifne" | ".iflt" | ".ifle" | ".ifgt" | ".ifge" | ".ifnc")
}

impl TextParser {
    pub(super) fn sym_defined(&self, name: &str) -> bool {
        self.consts.contains_key(name) || self.set_syms.contains_key(name)
            || self.labels_defined.contains(name) || self.sym_index.contains_key(name)
    }
    pub(super) fn handle_cond(&mut self, name: &str, args: &str) -> Result<(), String> {
        match name {
            ".elseif" => {
                let (parent, taken, else_seen) = {
                    let f = self.conds.last().ok_or_else(|| ".elseif without .if".to_string())?;
                    (f.parent, f.taken, f.else_seen)
                };
                if else_seen { return Err(".elseif after .else".to_string()); }
                let mut active = false;
                if parent && !taken {
                    active = match self.eval_const(args, None) {
                        Ok(v) => v != 0,
                        Err(_) => {
                            let t = args.trim();
                            if !t.is_empty() && t.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.' || c == '$') {
                                self.sym_defined(t)
                            } else { return Err(format!(".elseif: expected constant expression '{}'", args)); }
                        }
                    };
                }
                let frame = self.conds.last_mut().unwrap();
                frame.active = active;
                if active { frame.taken = true; }
                Ok(())
            }
            ".else" => {
                let frame = self.conds.last_mut().ok_or_else(|| ".else without .if".to_string())?;
                if frame.else_seen { return Err("duplicate .else".to_string()); }
                frame.else_seen = true;
                frame.active = frame.parent && !frame.taken;
                if frame.active { frame.taken = true; }
                Ok(())
            }
            ".endif" => {
                if self.conds.pop().is_none() { return Err(".endif without .if".to_string()); }
                Ok(())
            }
            _ => {
                let parent = self.active();
                let mut value = false;
                if parent {
                    value = match name {
                        ".ifdef" => self.sym_defined(args.trim()),
                        ".ifndef" => !self.sym_defined(args.trim()),
                        ".if" => {
                            match self.eval_const(args, None) {
                                Ok(v) => v != 0,
                                Err(_) => {
                                    // symbol-valued .if: definedness of a plain identifier
                                    let t = args.trim();
                                    if !t.is_empty() && t.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.' || c == '$') {
                                        self.sym_defined(t)
                                    } else { return Err(format!(".if: expected constant expression '{}'", args)); }
                                }
                            }
                        }
                        ".ifeq" | ".ifne" | ".iflt" | ".ifle" | ".ifgt" | ".ifge" => {
                            let parts = split_top(args, ',');
                            if parts.len() != 2 { return Err(format!("{} expects two expressions", name)); }
                            let a = self.eval_const(parts[0].trim(), None)?;
                            let b = self.eval_const(parts[1].trim(), None)?;
                            match name {
                                ".ifeq" => a == b, ".ifne" => a != b, ".iflt" => a < b,
                                ".ifle" => a <= b, ".ifgt" => a > b, _ => a >= b,
                            }
                        }
                        ".ifnc" => true,
                        _ => unreachable!(),
                    };
                }
                self.conds.push(CondFrame { parent, active: parent && value, taken: parent && value, else_seen: false });
                Ok(())
            }
        }
    }

    pub(super) fn parse_instruction(&mut self, stmt: &str) -> Result<(), String> {
        let mut prefixes: Vec<String> = std::mem::take(&mut self.pending_prefixes);
        match self.code_mode {
            1 => prefixes.push("__code32".to_string()),
            2 => prefixes.push("__code16".to_string()),
            3 => prefixes.push("__code16gcc".to_string()),
            4 => prefixes.push("__code64".to_string()),
            _ => {}
        }
        let mut cur: &str = stmt;
        let cur_owned: String;
        let mn_word: String;
        loop {
            let (w, rest) = take_token(cur);
            if w.is_empty() {
                if !prefixes.is_empty() { self.pending_prefixes = prefixes; }
                return Ok(());
            }
            let wl = w.to_lowercase();
            if is_prefix_word(&wl) {
                prefixes.push(wl);
                if rest.is_empty() {
                    // Prefix alone on its line (multiline templates like "rep\n\tmovsq"):
                    // carry it to the next instruction.
                    self.pending_prefixes = prefixes;
                    return Ok(());
                }
                cur = rest;
                continue;
            }
            if let Some(dot) = wl.find('.') {
                if is_prefix_word(&wl[..dot]) && dot + 1 < wl.len() {
                    prefixes.push(wl[..dot].to_string());
                    mn_word = wl[dot + 1..].to_string();
                    cur = rest;
                    break;
                }
            }
            // No-whitespace mnemonic/operand junction: preprocessor output
            // can glue an operand starting with '(' or '%' directly onto
            // the mnemonic (`movq(pcpu_hot + 16)(%rip), ...` from
            // PER_CPU_VAR, `dec%r12` from stringified GAS macro params).
            if let Some(p) = w.find(['(', '%']) {
                if p > 0 {
                    mn_word = wl[..p].to_string();
                    cur_owned = if rest.is_empty() {
                        w[p..].to_string()
                    } else {
                        format!("{} {}", &w[p..], rest)
                    };
                    cur = &cur_owned;
                    break;
                }
            }
            mn_word = wl;
            cur = rest;
            break;
        }
        let (base, suffix_sz) = parse_mnemonic_token(&mn_word);
        // operand strings
        let operand_str = cur.trim();
        let mut op_strs: Vec<String> = Vec::new();
        if !operand_str.is_empty() {
            let parts = split_top(operand_str, ',');
            if parts.len() == 1 && !operand_str.contains('(') {
                let toks: Vec<&str> = operand_str.split_whitespace().collect();
                let looks = toks.len() > 1 && toks.iter().all(|t| {
                    t.starts_with('%') || t.starts_with('$') || t.starts_with('*') || t.starts_with('.')
                        || t.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.' || c == '$' || c == '+' || c == '-' || c == '\'')
                });
                if looks { op_strs = toks.iter().map(|x| x.to_string()).collect(); }
                else { op_strs = parts; }
            } else { op_strs = parts; }
        }
        // register sizes + hi-byte markers
        let mut first_reg_size: Option<u8> = None;
        for (i, os) in op_strs.iter().enumerate() {
            let t = os.trim().trim_start_matches('*');
            if t.starts_with('%') {
                if first_reg_size.is_none() {
                    if let Some(sz) = reg_size_from_token(t) { first_reg_size = Some(sz); }
                }
                let code: Option<u32> = match t.to_lowercase().as_str() {
                    "%ah" => Some(4), "%ch" => Some(5), "%dh" => Some(6), "%bh" => Some(7), _ => None,
                };
                if let Some(c) = code { prefixes.push(format!("hi{}:{}", i, c)); }
            }
        }
        let zero_default = ["push", "pop", "call", "jmp", "ret", "leave", "nop", "enter", "int", "loop",
            "loope", "loopz", "loopne", "loopnz", "jcxz", "jecxz", "jrcxz", "cli", "sti", "hlt", "int3",
            "ud2", "syscall", "sysenter", "pause", "cpuid", "rdtsc", "rdtscp", "wrmsr", "rdmsr", "swapgs",
            "mfence", "sfence", "lfence", "clac", "stac", "endbr64", "endbr32", "pushf", "popf", "iret",
            "cbw", "cwd", "cwde", "cdq", "cdqe", "cqo", "xlat", "movs", "lods", "stos", "cmps", "scas", "ins", "outs"]
            .contains(&base.as_str())
            || base.starts_with('j') || base.starts_with("set");
        let size: u8 = if let Some(s) = suffix_sz { s }
            else if let Some(rs) = first_reg_size { rs }
            else if zero_default { 0 }
            else if norm_is_sse_name(&base) { 0 }
            else { 4 };
        let mut args: Vec<Operand> = Vec::new();
        for os in &op_strs {
            args.push(self.parse_operand(os)?);
        }
        let insn = Insn { op: base, prefixes, size, args, line: self.cur_line, file: self.cur_file };
        self.emit(AsmItem::Instr(insn))
    }
}

pub(super) fn norm_is_sse_name(b: &str) -> bool {
    ["ss", "sd", "ps", "pd"].iter().any(|s| b.ends_with(s)) && !["push"].contains(&b)
}

pub(super) fn abs_kind_for_size(size: u8) -> RelocKind {
    match size { 1 => RelocKind::Abs8, 2 => RelocKind::Abs16, 4 => RelocKind::Abs32, _ => RelocKind::Abs64 }
}
pub(super) fn pc_kind_for_size(size: u8) -> Result<RelocKind, String> {
    match size { 2 => Ok(RelocKind::Pc16), 4 => Ok(RelocKind::Pc32), 8 => Ok(RelocKind::Pc64),
                 _ => Err("pc-relative expression with 1-byte field".to_string()) }
}

impl TextParser {
    pub(super) fn data_directive(&mut self, size: u8, args: &str) -> Result<(), String> {
        let parts = split_top(args, ',');
        let mut buf: Vec<u8> = Vec::new();
        for part in &parts {
            let p = part.trim();
            if p.is_empty() { continue; }
            if size == 1 && p.starts_with('"') {
                for s in parse_c_strings(p)? { buf.extend_from_slice(&s); }
                continue;
            }
            let (lin, _h) = match eval_expr(p, &self.consts, &self.set_syms, None) {
                Ok(v) => v,
                Err(_) => {
                    // Defer to assembly-core evaluation (cross-statement labels).
                    if !buf.is_empty() { self.emit(AsmItem::Bytes(std::mem::take(&mut buf)))?; }
                    self.emit(AsmItem::DataExpr { size, expr: p.to_string() })?;
                    continue;
                }
            };
            match lin_to_data(&lin) {
                Err(_) => {
                    if !buf.is_empty() { self.emit(AsmItem::Bytes(std::mem::take(&mut buf)))?; }
                    self.emit(AsmItem::DataExpr { size, expr: p.to_string() })?;
                    continue;
                }
                Ok(v) => match v {
                ExprData::Const(v) => {
                    let uv = v as u64;
                    for i in 0..size { buf.push(((uv >> (8 * i)) & 0xff) as u8); }
                }
                ExprData::Abs(name, add) => {
                    if !buf.is_empty() { self.emit(AsmItem::Bytes(std::mem::take(&mut buf)))?; }
                    self.emit(AsmItem::DataReloc { kind: abs_kind_for_size(size), sym: name, addend: add })?;
                }
                ExprData::Pc(name, add) => {
                    if !buf.is_empty() { self.emit(AsmItem::Bytes(std::mem::take(&mut buf)))?; }
                    self.emit(AsmItem::DataReloc { kind: pc_kind_for_size(size)?, sym: name, addend: add })?;
                }
                }
            }
        }
        if !buf.is_empty() { self.emit(AsmItem::Bytes(buf))?; }
        Ok(())
    }

    pub(super) fn handle_section_args(&mut self, args: &str, push: bool) -> Result<(), String> {
        let parts = split_top(args, ',');
        if parts.is_empty() || parts[0].trim().is_empty() { return Err(".section without a name".to_string()); }
        let name = parts[0].trim().trim_matches('"').to_string();
        let mut flags: u64 = 0;
        if parts.len() > 1 && parts[1].trim().starts_with('"') {
            let strs = parse_c_strings(parts[1].trim())?;
            for s in &strs {
                for &b in s {
                    flags |= match b { b'a' => 0x2, b'w' => 0x1, b'x' => 0x4, b'M' => 0x10, b'S' => 0x20, b'G' => 0x200, _ => 0 };
                }
            }
        }
        let nobits = args.contains("@nobits");
        let entsize: u64 = if parts.len() >= 4 {
            let v = self.eval_const(parts[3].trim(), None)?;
            if v < 0 { 0 } else { v as u64 }
        } else { 0 };
        if push {
            let cur = self.cur_section.clone();
            let (f, e) = self.sec_mem.get(&cur).copied().unwrap_or((0, 0));
            self.push_stack.push((cur, f, e));
        }
        self.goto_section(&name, flags, entsize, nobits)
    }

    pub(super) fn handle_directive(&mut self, stmt: &str) -> Result<(), String> {
        let (dtok, rest) = take_token(stmt);
        let mut name = dtok.to_lowercase();
        let args_owned: String;
        let mut args = rest.trim();
        // GAS accepts directive names glued to their first argument token
        // (e.g. `.byte0xf2` in kernel extable templates). Split longest
        // known directive prefix followed by a non-letter.
        {
            const KNOWN_DIRS: &[&str] = &[
                ".pushsection", ".popsection", ".previous", ".2byte", ".4byte", ".8byte",
                ".section", ".p2align", ".balign", ".uleb128", ".sleb128", ".asciz", ".ascii",
                ".string", ".globl", ".global", ".hidden", ".local", ".macro", ".endm",
                ".rept", ".endr", ".irp", ".irpc", ".ifc", ".ifnc", ".ifdef", ".ifndef",
                ".purgem", ".warning", ".error", ".comm", ".type", ".size", ".fill",
                ".byte", ".word", ".short", ".hword", ".long", ".int", ".quad", ".xword",
                ".skip", ".space", ".zero", ".align", ".org", ".set", ".equ", ".equiv",
                ".text", ".data", ".bss", ".rodata", ".value", ".32bit", ".64bit",
            ];
            if !KNOWN_DIRS.contains(&name.as_str()) {
                let mut best: Option<&str> = None;
                for k in KNOWN_DIRS {
                    if name.starts_with(k) && name.len() > k.len() {
                        let nxt = name[k.len()..].chars().next().unwrap();
                        if !nxt.is_alphabetic() && nxt != '_' {
                            if best.map_or(true, |b| k.len() > b.len()) { best = Some(k); }
                        }
                    }
                }
                if let Some(k) = best {
                    let rem = name[k.len()..].to_string();
                    args_owned = if args.is_empty() { rem } else { format!("{} {}", rem, args) };
                    name = k.to_string();
                    args = &args_owned;
                }
            }
        }
        if name.starts_with(".cfi") { return Ok(()); }
        match name.as_str() {
            ".text" | ".data" | ".bss" | ".rodata" => {
                let nm = name.clone();
                let nob = nm == ".bss";
                self.goto_section(&nm, 0, 0, nob)
            }
            ".section" => self.handle_section_args(args, false),
            ".pushsection" => self.handle_section_args(args, true),
            ".popsection" => {
                let (nm, f, e) = self.push_stack.pop().ok_or_else(|| ".popsection without .pushsection".to_string())?;
                let nob = self.nobits.contains(&nm);
                self.goto_section(&nm, f, e, nob)
            }
            ".previous" => {
                let target = self.prev_stack.pop().unwrap_or_else(|| self.cur_section.clone());
                let (f, e) = self.sec_mem.get(&target).copied().unwrap_or((0, 0));
                let nob = self.nobits.contains(&target);
                self.goto_section(&target, f, e, nob)
            }
            ".globl" | ".global" => {
                for n in split_top(args, ',') {
                    let n = n.trim(); if n.is_empty() { continue; }
                    let idx = self.sym_entry(n);
                    self.prog.symbols[idx].bind = STB_GLOBAL;
                    self.prog.symbols[idx].weak = false;
                    if let Some(&v) = self.consts.get(n) { self.prog.symbols[idx].abs = Some(v as u64); }
                }
                Ok(())
            }
            ".weak" => {
                for n in split_top(args, ',') {
                    let n = n.trim(); if n.is_empty() { continue; }
                    let idx = self.sym_entry(n);
                    self.prog.symbols[idx].bind = STB_WEAK;
                    self.prog.symbols[idx].weak = true;
                    if let Some(&v) = self.consts.get(n) { self.prog.symbols[idx].abs = Some(v as u64); }
                }
                Ok(())
            }
            ".local" => {
                for n in split_top(args, ',') {
                    let n = n.trim(); if n.is_empty() { continue; }
                    let idx = self.sym_entry(n);
                    self.prog.symbols[idx].bind = STB_LOCAL;
                    self.prog.symbols[idx].weak = false;
                    if let Some(&v) = self.consts.get(n) { self.prog.symbols[idx].abs = Some(v as u64); }
                }
                Ok(())
            }
            ".hidden" => {
                for n in split_top(args, ',') {
                    let n = n.trim(); if n.is_empty() { continue; }
                    let idx = self.sym_entry(n);
                    self.prog.symbols[idx].hidden = true;
                }
                Ok(())
            }
            ".protected" | ".internal" => {
                for n in split_top(args, ',') {
                    let n = n.trim(); if n.is_empty() { continue; }
                    let _ = self.sym_entry(n);
                }
                Ok(())
            }
            ".type" => {
                // GAS accepts both `.type name, spec` and `.type name spec`.
                let parts = split_top(args, ',');
                let (sym, spec) = if parts.len() >= 2 {
                    (parts[0].trim().to_string(), parts[1..].join(",").trim().to_lowercase())
                } else {
                    let toks: Vec<&str> = args.split_whitespace().collect();
                    if toks.len() < 2 { return Err(format!(".type expects name and type in '{}'", stmt)); }
                    (toks[0].to_string(), toks[1..].join(" ").to_lowercase())
                };
                let idx = self.sym_entry(&sym);
                let spec_bare = spec.trim_start_matches('@').trim_start_matches('%').trim().to_string();
                let stt_map = |s: &str| -> Option<u8> {
                    Some(match s {
                        "stt_notype" => STT_NOTYPE, "stt_object" => STT_OBJECT,
                        "stt_func" => STT_FUNC, "stt_section" => 3, "stt_file" => 4,
                        "stt_common" => 5, "stt_tls" => 6, "stt_gnu_ifunc" => 10,
                        _ => return None,
                    })
                };
                let ty: u8 = if let Some(t) = stt_map(&spec_bare) { t }
                    else if spec.contains("function") { STT_FUNC }
                    else if spec.contains("object") {
                        if spec.contains("unique") { self.prog.symbols[idx].bind = STB_GLOBAL; }
                        STT_OBJECT
                    }
                    else if spec.contains("notype") { STT_NOTYPE }
                    else if spec.contains("ifunc") { 10 }
                    else {
                        let v = self.eval_const(spec.trim_start_matches('@').trim_start_matches('%'), None)
                            .map_err(|_| format!(".type: unknown type '{}'", spec))?;
                        (v & 0xf) as u8
                    };
                self.prog.symbols[idx].ty = ty;
                Ok(())
            }
            ".size" => {
                let comma = args.find(',').ok_or_else(|| format!(".size expects name and size in '{}'", stmt))?;
                let sym = args[..comma].trim().to_string();
                let expr = args[comma + 1..].trim();
                let _ = self.sym_entry(&sym);
                // `.size foo, .L__sym_size_foo` where the set was `.-foo`:
                // defer to core offsets (provisional parse offsets would
                // mis-size functions containing deferred .skip padding).
                if let Some((dsym, extra)) = self.dotdiff_sets.get(expr) {
                    if dsym == &sym && *extra == 0 {
                        return self.emit(AsmItem::SymbolSize { name: sym, size: -1 });
                    }
                }
                let (lin, _) = eval_expr(expr, &self.consts, &self.set_syms, None)?;
                if lin.is_const() {
                    let idx = self.sym_entry(&sym);
                    self.prog.symbols[idx].size = lin.k.max(0) as u64;
                    self.emit(AsmItem::SymbolSize { name: sym, size: lin.k })
                } else {
                    // .-sym form
                    let has_dot = lin.terms.iter().any(|t| t.0 == "." && t.1 == 1);
                    let has_sym = lin.terms.iter().any(|t| t.0 == sym && t.1 == -1);
                    if has_dot && (has_sym || lin.terms.len() == 2) {
                        self.emit(AsmItem::SymbolSize { name: sym, size: -1 })
                    } else { Err(format!(".size: unsupported size expression '{}'", expr)) }
                }
            }
            ".comm" => {
                let parts = split_top(args, ',');
                if parts.len() < 2 { return Err(format!(".comm expects name and size in '{}'", stmt)); }
                let sym = parts[0].trim().to_string();
                let existed = self.sym_index.contains_key(&sym);
                let idx = self.sym_entry(&sym);
                let size = self.eval_const(parts[1].trim(), None)?;
                let align: u64 = if parts.len() >= 3 {
                    let a = self.eval_const(parts[2].trim(), None)?;
                    if a <= 0 { 8 } else { a as u64 }
                } else {
                    let sz = size.max(1) as u64;
                    let mut a: u64 = 1;
                    while a * 2 <= sz && a < 16 { a *= 2; }
                    if a == 0 { 8 } else { a }
                };
                if !existed { self.prog.symbols[idx].bind = STB_GLOBAL; }
                self.prog.symbols[idx].size = size.max(0) as u64;
                self.prog.symbols[idx].common_align = Some(align);
                self.prog.symbols[idx].section = None;
                Ok(())
            }
            ".set" | ".equ" | ".equiv" => {
                let comma = args.find(',').ok_or_else(|| format!("{} expects name and value", name))?;
                let sym = args[..comma].trim().to_string();
                let expr = args[comma + 1..].trim();
                self.handle_set(&sym, expr, None)
            }
            ".align" | ".balign" => {
                let first = split_top(args, ',').into_iter().next().unwrap_or_default();
                let v = self.eval_const(first.trim(), Some(self.cur_off() as i64))?;
                if v < 0 { return Err(format!("{} with negative alignment", name)); }
                if v == 0 { return Ok(()); }
                self.emit(AsmItem::Align(v as usize))
            }
            ".p2align" => {
                let first = split_top(args, ',').into_iter().next().unwrap_or_default();
                let v = self.eval_const(first.trim(), None)?;
                if !(0..31).contains(&v) { return Err(format!(".p2align exponent out of range: {}", v)); }
                self.emit(AsmItem::Align(1usize << v))
            }
            ".space" | ".zero" | ".skip" => {
                let parts = split_top(args, ',');
                let n = match self.eval_const(parts[0].trim(), Some(self.cur_off() as i64)) {
                    Ok(v) => v,
                    Err(_) => {
                        // Deferred: size depends on labels defined elsewhere
                        // (alternative-instruction padding). Core evaluates it.
                        let fill: u8 = if parts.len() >= 2 {
                            self.eval_const(parts[1].trim(), None).unwrap_or(0) as u8
                        } else { 0 };
                        return self.emit(AsmItem::DataSkip { expr: self.subst_consts_in_expr(parts[0].trim()), fill });
                    }
                };
                if n < 0 { return self.emit(AsmItem::Space(0)); }
                if parts.len() >= 2 {
                    let fill = self.eval_const(parts[1].trim(), None)?;
                    if fill != 0 {
                        return self.emit(AsmItem::Bytes(vec![fill as u8; n as usize]));
                    }
                }
                self.emit(AsmItem::Space(n as usize))
            }
            ".fill" => {
                let parts = split_top(args, ',');
                if parts.is_empty() { return Err(".fill without count".to_string()); }
                let sz: u8 = if parts.len() >= 2 { let v = self.eval_const(parts[1].trim(), None)?; if !(1..=8).contains(&v) { return Err(format!(".fill size out of range: {}", v)); } v as u8 } else { 1 };
                let val_expr = if parts.len() >= 3 { parts[2..].join(",") } else { "0".to_string() };
                let repeat = match self.eval_const(parts[0].trim(), None) {
                    Ok(v) => v,
                    Err(e) => {
                        // Deferred repeat count (label-relative expressions
                        // like idtentry's `.fill 0b + 8 - ., 1, 0xcc`):
                        // core prescan evaluates via the DataSkip path.
                        if sz == 1 {
                            let (lin, _) = eval_expr(val_expr.trim(), &self.consts, &self.set_syms, None)?;
                            if let ExprData::Const(v) = lin_to_data(&lin)? {
                                return self.emit(AsmItem::DataSkip { expr: self.subst_consts_in_expr(parts[0].trim()), fill: v as u8 });
                            }
                        }
                        return Err(e);
                    }
                };
                if repeat < 0 || repeat > 10_000_000 { return Err(format!(".fill count out of range: {}", repeat)); }
                let (lin, _) = eval_expr(val_expr.trim(), &self.consts, &self.set_syms, None)?;
                match lin_to_data(&lin)? {
                    ExprData::Const(v) => {
                        let mut b: Vec<u8> = Vec::new();
                        let uv = v as u64;
                        for _ in 0..repeat { for i in 0..sz { b.push(((uv >> (8 * i)) & 0xff) as u8); } }
                        self.emit(AsmItem::Bytes(b))
                    }
                    ExprData::Abs(nm, add) => {
                        for _ in 0..repeat { self.emit(AsmItem::DataReloc { kind: abs_kind_for_size(sz), sym: nm.clone(), addend: add })?; }
                        Ok(())
                    }
                    ExprData::Pc(nm, add) => {
                        for _ in 0..repeat { self.emit(AsmItem::DataReloc { kind: pc_kind_for_size(sz)?, sym: nm.clone(), addend: add })?; }
                        Ok(())
                    }
                }
            }
            ".byte" => self.data_directive(1, args),
            ".short" | ".word" | ".hword" | ".2byte" | ".value" => self.data_directive(2, args),
            ".long" | ".int" | ".4byte" | ".32bit" => self.data_directive(4, args),
            ".quad" | ".xword" | ".8byte" | ".64bit" => self.data_directive(8, args),
            ".ascii" => {
                let strs = parse_c_strings(args)?;
                let mut b: Vec<u8> = Vec::new();
                for s in &strs { b.extend_from_slice(s); }
                self.emit(AsmItem::Bytes(b))
            }
            ".asciz" | ".string" => {
                let strs = parse_c_strings(args)?;
                let mut b: Vec<u8> = Vec::new();
                for s in &strs { b.extend_from_slice(s); b.push(0); }
                self.emit(AsmItem::Bytes(b))
            }
            ".uleb128" | ".sleb128" => {
                for part in split_top(args, ',') {
                    let val = self.eval_const(part.trim(), None)?;
                    if name == ".sleb128" {
                        let mut v = val;
                        loop {
                            let mut byte = (v & 0x7f) as u8;
                            v >>= 7;
                            let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
                            if !done { byte |= 0x80; }
                            self.emit(AsmItem::Bytes(vec![byte]))?;
                            if done { break; }
                        }
                    } else {
                        let mut uv = val as u64;
                        loop {
                            let mut byte = (uv & 0x7f) as u8;
                            uv >>= 7;
                            if uv != 0 { byte |= 0x80; }
                            self.emit(AsmItem::Bytes(vec![byte]))?;
                            if uv == 0 { break; }
                        }
                    }
                }
                Ok(())
            }
            ".org" => {
                let cur = self.cur_off() as i64;
                let target = match self.eval_const(args, Some(cur)) {
                    Ok(v) => v,
                    Err(_) => {
                        // Label-relative: `.org tramp_label + SIZE` with the
                        // label defined earlier in this section.
                        let (lin, _) = eval_expr(args, &self.consts, &self.set_syms, Some(cur))
                            .map_err(|e| format!(".org: {}", e))?;
                        if lin.terms.len() == 1 && lin.terms[0].1 == 1 {
                            match self.label_offs.get(&lin.terms[0].0) {
                                Some((sec, off)) if *sec == self.cur_section => *off as i64 + lin.k,
                                _ => return Err(format!(".org: unresolvable expression '{}'", args)),
                            }
                        } else {
                            return Err(format!(".org: unresolvable expression '{}'", args));
                        }
                    }
                };
                if target > cur { self.emit(AsmItem::Space((target - cur) as usize)) }
                else if target == cur { Ok(()) }
                else { Err(format!(".org moves backwards ({} < {})", target, cur)) }
            }
            ".file" => {
                let strs = parse_c_strings(args)?;
                if let Some(first) = strs.first() {
                    let nm = String::from_utf8_lossy(first).to_string();
                    let id = self.file_id_for(&nm);
                    self.cur_file = id;
                    if self.cur_line > 0 {
                        return self.emit(AsmItem::SwitchLine { file: id, line: self.cur_line });
                    }
                }
                Ok(())
            }
            ".loc" => {
                let toks: Vec<String> = args.split(|c: char| c == ',' || c.is_whitespace())
                    .filter(|x| !x.is_empty()).map(|x| x.to_string()).collect();
                if toks.len() < 2 { return Err(format!(".loc expects file and line in '{}'", stmt)); }
                let f = self.eval_const(&toks[0], None)?;
                let l = self.eval_const(&toks[1], None)?;
                self.cur_file = f.max(0) as u32;
                self.cur_line = l.max(0) as u32;
                self.emit(AsmItem::SwitchLine { file: self.cur_file, line: self.cur_line })
            }
            ".linemarker" => {
                let (ltok, rest2) = take_token(args);
                let lno: i64 = ltok.trim().parse().map_err(|_| format!(".linemarker bad line '{}'", ltok))?;
                let strs = parse_c_strings(rest2)?;
                if let Some(first) = strs.first() {
                    let nm = String::from_utf8_lossy(first).to_string();
                    let id = self.file_id_for(&nm);
                    self.cur_file = id;
                    self.cur_line = lno.max(0) as u32;
                    // register the id in next_file ordering if it was just created above id range: file_id_for handles
                    return self.emit(AsmItem::SwitchLine { file: id, line: self.cur_line });
                }
                Ok(())
            }
            ".code16" => { self.code_mode = 2; Ok(()) }
            ".code16gcc" => { self.code_mode = 3; Ok(()) }
            ".code32" => { self.code_mode = 1; Ok(()) }
            ".code64" => { self.code_mode = 4; Ok(()) }
            ".ident" | ".version" | ".end" | ".ltorg" | ".att_syntax" => Ok(()),
            ".warning" => Ok(()),
            ".error" => {
                let msg = args.trim().trim_matches('"').to_string();
                Err(format!(".error: {}", if msg.is_empty() { "assembly error".to_string() } else { msg }))
            }
            ".intel_syntax" => Err("unsupported directive '.intel_syntax'".to_string()),
            ".incbin" => {
                let strs = parse_c_strings(args.trim())?;
                let fname = strs.first().map(|b| String::from_utf8_lossy(b).into_owned())
                    .ok_or_else(|| ".incbin needs a file name".to_string())?;
                let parts = split_top(args, ',');
                let skipn: usize = if parts.len() >= 2 { self.eval_const(parts[1].trim(), None)?.max(0) as usize } else { 0 };
                let data = {
                    let direct = std::fs::read(&fname);
                    match direct {
                        Ok(d) => d,
                        Err(_) => {
                            // resolve relative to the main source file's directory
                            let main = self.file_ids.iter().find(|(_, &id)| id == 1).map(|(n, _)| n.clone()).unwrap_or_default();
                            let dir = std::path::Path::new(&main).parent().map(|p| p.to_path_buf()).unwrap_or_default();
                            std::fs::read(dir.join(&fname))
                                .map_err(|e| format!(".incbin '{}': {}", fname, e))?
                        }
                    }
                };
                let mut bytes = if skipn < data.len() { data[skipn..].to_vec() } else { Vec::new() };
                if parts.len() >= 3 {
                    let count = self.eval_const(parts[2].trim(), None)?.max(0) as usize;
                    bytes.truncate(count);
                }
                self.emit(AsmItem::Bytes(bytes))
            }
            ".reloc" | ".insn" => Err(format!("unsupported directive '{}'", name)),
            ".rept" | ".endr" | ".macro" | ".endm" => Err(format!("unexpected directive '{}'", name)),
            _ => Err(format!("unsupported directive '{}'", name)),
        }
    }

    pub(super) fn process_stmt(&mut self, stmt: &str) -> Result<(), String> {
        let t = stmt.trim();
        if t.is_empty() { return Ok(()); }
        let (w0, wrest) = take_token(t);
        let wl = w0.to_lowercase();
        if is_cond_directive(&wl) {
            return self.handle_cond(&wl, wrest);
        }
        if !self.active() { return Ok(()); }
        let (labels, rest) = split_leading_labels(t);
        for lb in labels {
            self.labels_defined.insert(lb.clone());
            self.label_offs.insert(lb.clone(), (self.cur_section.clone(), self.cur_off()));
            self.emit(AsmItem::Label(lb))?;
        }
        let t2 = rest.trim();
        if t2.is_empty() { return Ok(()); }
        // assignment name = expr
        if !t2.starts_with('.') {
            if let Some(eq) = find_assign_eq(t2) {
                let nm = t2[..eq].trim().to_string();
                let expr = t2[eq + 1..].trim().to_string();
                let cur = self.cur_off() as i64;
                return self.handle_set(&nm, &expr, Some(cur));
            }
        }
        if t2.starts_with('.') { return self.handle_directive(t2); }
        self.parse_instruction(t2)
    }
}

pub(super) fn find_assign_eq(s: &str) -> Option<usize> {
    let chars: Vec<char> = s.chars().collect();
    let mut depth = 0i32;
    #[derive(PartialEq)] enum St { Normal, Dq, Sq }
    let mut st = St::Normal;
    let mut i = 0usize;
    while i < chars.len() {
        let c = chars[i];
        match st {
            St::Normal => {
                if c == '"' { st = St::Dq; }
                else if c == '\'' { st = St::Sq; }
                else if c == '(' || c == '[' { depth += 1; }
                else if c == ')' || c == ']' { depth -= 1; }
                else if c == '=' && depth == 0 {
                    // lhs must be a bare identifier
                    let lhs: String = chars[..i].iter().collect();
                    let lhs = lhs.trim();
                    if !lhs.is_empty() && lhs.chars().all(|x| x.is_alphanumeric() || x == '_' || x == '.' || x == '$') {
                        return Some(s.char_indices().nth(i).map(|(b, _)| b).unwrap_or(i));
                    }
                    return None;
                }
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

pub(super) fn parse_text_program(text: &str, arch: Arch, file_name: &str, raw_scope: Option<u32>, init_section: Option<&str>) -> Result<(AsmProgram, HashSet<String>), String> {
    let is64 = arch == Arch::X86_64;
    let no_block = strip_block_comments(text);
    let mut stmts: Vec<String> = Vec::new();
    for line in no_block.lines() {
        let trimmed = line.trim();
        // linemarker: # <num> "file" ...  or  #line <num> "file"
        let is_marker = trimmed.starts_with('#');
        if is_marker {
            if let Some(rest) = trimmed.strip_prefix('#') {
                let r = rest.trim();
                let r2 = r.strip_prefix("line").map(|x| x.trim()).unwrap_or(r);
                let (numtok, remain) = take_token(r2);
                if let Ok(lno) = numtok.parse::<i64>() {
                    if remain.trim_start().starts_with('"') {
                        if let Ok(strs) = parse_c_strings(remain.trim()) {
                            if let Some(first) = strs.first() {
                                let nm = String::from_utf8_lossy(first).to_string()
                                    .replace('\\', "\\\\").replace('"', "\\\"");
                                stmts.push(format!(".linemarker {} \"{}\"", lno, nm));
                                continue;
                            }
                        }
                    }
                }
            }
            // plain # comment line: strip_line_comment below handles it (only if not marker)
            if trimmed.starts_with("# ") || trimmed.starts_with("#\t") || trimmed.chars().nth(1).map(|c| c.is_ascii_digit()).unwrap_or(false) {
                // marker-shaped but unparsable: skip line
                if trimmed.starts_with("# ") && trimmed[2..].chars().next().map(|c| c.is_ascii_digit()).unwrap_or(false) {
                    continue;
                }
            }
        }
        let stripped = strip_line_comment(line);
        for part in split_top(&stripped, ';') {
            let p = part.trim().to_string();
            if !p.is_empty() { stmts.push(p); }
        }
    }
    let mut expander = Expander { macros: HashMap::new(), consts: HashMap::new(), counter: 0 };
    let stmts = expander.expand(&stmts, 0)?;
    // Macro substitution can materialize ';' statement separators from
    // quoted arguments (`ALTERNATIVE "testb %al, %al; jz ..."`) that the
    // pre-expansion split (quote-aware) correctly kept whole.
    let stmts: Vec<String> = stmts.iter().flat_map(|s| split_top(s, ';')).map(|p| p.trim().to_string()).filter(|p| !p.is_empty()).collect();
    let stmts = rewrite_numeric_labels(&stmts, raw_scope);
    let stmts = match raw_scope { Some(scope) => rename_dot_l(&stmts, scope), None => stmts };
    let mut parser = TextParser::new(is64, file_name, expander.consts.clone(), init_section.unwrap_or(".text"));
    for stmt in &stmts {
        if let Err(e) = parser.process_stmt(stmt) {
            if std::env::var_os("RCC_DEBUG_ASM").is_some() {
                return Err(format!("{} | stmt={:?}", e, stmt));
            }
            return Err(e);
        }
    }
    if !parser.conds.is_empty() { return Err("unterminated .if conditional".to_string()); }
    let mut prog = parser.prog;
    prog.machine = if is64 { 62 } else { 3 };
    prog.is64 = is64;
    Ok((prog, parser.nobits))
}

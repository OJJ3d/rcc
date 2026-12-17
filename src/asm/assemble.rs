use super::*;
use super::encode::{cc_code, encode_insn};
use super::expr::eval_expr;
use super::text::parse_text_program;

pub fn assemble(prog: &AsmProgram, arch: Arch) -> Result<Vec<u8>, String> {
    let (obj, _info) = assemble_to_object(prog, arch)?;
    Ok(crate::elf::write_object(&obj, prog.machine, prog.is64))
}

// ============================ core assembler ============================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum FixKind { Abs64, Abs32, Abs32S, Abs16, Abs8, Pc32, Pc64, Pc16, Pc8, GotPcRel, Plt32, Gotoff, Got32,
                          Tpoff32, Dtpoff32, GotTpOff, TlsGd, TlsLd }

pub(super) fn reloc_ty(kind: FixKind, is64: bool) -> u32 {
    if is64 {
        match kind {
            FixKind::Abs64 => 1, FixKind::Pc32 => 2, FixKind::Got32 => 3, FixKind::Plt32 => 4,
            FixKind::GotPcRel => 9, FixKind::Abs32 => 10, FixKind::Abs32S => 11,
            FixKind::Abs16 => 12, FixKind::Pc16 => 13, FixKind::Abs8 => 14, FixKind::Pc8 => 15,
            FixKind::Pc64 => 24, FixKind::Gotoff => 25,
            FixKind::Tpoff32 => 23, FixKind::Dtpoff32 => 21, FixKind::GotTpOff => 22,
            FixKind::TlsGd => 19, FixKind::TlsLd => 20,
        }
    } else {
        match kind {
            FixKind::Abs64 => 1, FixKind::Abs32 | FixKind::Abs32S => 1, FixKind::Pc32 => 2,
            FixKind::Got32 | FixKind::GotPcRel => 3, FixKind::Plt32 => 4, FixKind::Gotoff => 9,
            FixKind::Abs16 => 20, FixKind::Pc16 => 21, FixKind::Abs8 => 22, FixKind::Pc8 => 23,
            FixKind::Pc64 => 1,
            FixKind::Tpoff32 => 14, FixKind::Dtpoff32 => 36, FixKind::GotTpOff => 15,
            FixKind::TlsGd => 18, FixKind::TlsLd => 19,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Pending {
    sec: usize,
    instr_off: u64,
    instr_len: usize,
    pos: usize, // byte offset of field inside instruction (or item)
    size: u8,
    kind: FixKind,
    sym: String,
    add: i64,
    pc_start: bool, // value = sym+add - instr_start (immediates written as sym-.)
    data_pc: bool,  // DataReloc Pc: value = sym+add - field_start, raw addend = add
}

pub(super) struct SecBuild {
    name: String,
    flags: u64,
    entsize: u64,
    ty: u32,
    align: u64,
    data: Vec<u8>,
    explicit_flags: bool,
}

pub(super) fn infer_flags(name: &str) -> u64 {
    const W: u64 = 0x1; const A: u64 = 0x2; const X: u64 = 0x4;
    if name == ".note.GNU-stack" || name == ".comment" || name == ".symtab" || name == ".strtab" || name == ".shstrtab" {
        return 0;
    }
    if name.contains("rodata") || name.starts_with(".rodata") { return A; }
    if name.contains("text") { return A | X; }
    if name == ".bss" || name.starts_with(".bss.") || name.starts_with(".tbss") || name.ends_with(".bss") { return A | W; }
    if name.starts_with(".data") || name.contains(".data") { return A | W; }
    if name.starts_with(".note") || name.starts_with(".eh_frame") || name.starts_with(".gcc_except") { return A; }
    A
}

pub(super) fn infer_nobits(name: &str) -> bool {
    name == ".bss" || name.starts_with(".bss.") || name.starts_with(".tbss") || name.ends_with(".bss") || name == ".tbss"
}

pub(super) const SYMDIFF_SEP: char = '\x1f';

pub(super) struct Core {
    secs: Vec<SecBuild>,
    sec_map: HashMap<String, usize>,
    labels: HashMap<String, (usize, u64)>,
    deferred: Vec<(usize, u64, u8, String)>,
    skip_sizes: HashMap<usize, i64>,
    label_order: Vec<String>,
    cur: Option<usize>,
    pendings: Vec<Pending>,
    sizes: Vec<(String, i64, Option<usize>, u64)>,
    rows: Vec<(String, u64, u32, u32)>,
    cur_file: u32,
    cur_line: u32,
    is64: bool,
    addr16: bool,
    pic: bool,
    nobits_over: HashSet<String>,
}

impl Core {
    pub(super) fn new(is64: bool, nobits_over: HashSet<String>) -> Self {
        Core { secs: Vec::new(), sec_map: HashMap::new(), labels: HashMap::new(), label_order: Vec::new(), deferred: Vec::new(),
               cur: None, pendings: Vec::new(), sizes: Vec::new(), rows: Vec::new(), cur_file: 0, cur_line: 0,
               skip_sizes: HashMap::new(), is64, addr16: false, pic: false, nobits_over }
    }
    pub(super) fn ctx(&self) -> Ctx { Ctx { is64: self.is64, addr16: self.addr16, pic: self.pic } }
    pub(super) fn get_sec(&mut self, name: &str, flags: u64, entsize: u64) -> usize {
        if let Some(&i) = self.sec_map.get(name) {
            if flags != 0 && !self.secs[i].explicit_flags {
                self.secs[i].flags = flags; self.secs[i].explicit_flags = true;
            }
            if entsize != 0 { self.secs[i].entsize = entsize; }
            return i;
        }
        let fl = if flags != 0 { flags } else { infer_flags(name) };
        let nob = infer_nobits(name) || self.nobits_over.contains(name);
        let idx = self.secs.len();
        self.secs.push(SecBuild { name: name.to_string(), flags: fl, entsize,
            ty: if nob { SHT_NOBITS } else { SHT_PROGBITS }, align: 1, data: Vec::new(),
            explicit_flags: flags != 0 });
        self.sec_map.insert(name.to_string(), idx);
        idx
    }
    pub(super) fn ensure_cur(&mut self) -> usize {
        match self.cur {
            Some(i) => i,
            None => { let i = self.get_sec(".text", 0, 0); self.cur = Some(i); i }
        }
    }
    pub(super) fn cur_off(&self) -> u64 {
        match self.cur { Some(i) => self.secs[i].data.len() as u64, None => 0 }
    }
    pub(super) fn record_row(&mut self, sec: usize, off: u64, file: u32, line: u32) {
        if line == 0 { return; }
        let name = self.secs[sec].name.clone();
        let row = (name, off, file, line);
        if let Some(last) = self.rows.last() { if *last == row { return; } }
        self.rows.push(row);
    }
    /// Pre-scan item sizes/offsets so deferred .skip expressions (which may
    /// reference labels in other sections, e.g. alternative replacements)
    /// can be evaluated before emission. Labels after a deferred skip in the
    /// same section get provisional offsets (documented limitation; kernel
    /// cross-section cases are exact).
    pub(super) fn prescan(&self, items: &[AsmItem]) -> Result<HashMap<usize, i64>, String> {
        let empty: HashMap<String, (String, i64)> = HashMap::new();
        let mut sizes: HashMap<usize, i64> = HashMap::new();
        for _round in 0..64 {
            let mut offsets: HashMap<String, u64> = HashMap::new();
            let mut labels: HashMap<String, i64> = HashMap::new();
            let mut cur = ".text".to_string();
            let mut skips: Vec<(usize, String, i64)> = Vec::new();
            for (idx, item) in items.iter().enumerate() {
                let off = offsets.entry(cur.clone()).or_insert(0);
                match item {
                    AsmItem::Section { name, .. } => { cur = name.clone(); }
                    AsmItem::Label(name) => { labels.insert(name.clone(), *off as i64); }
                    AsmItem::Instr(insn) => { *off += encode_insn(insn, self.ctx())?.0.len() as u64; }
                    AsmItem::Bytes(b) => { *off += b.len() as u64; }
                    AsmItem::Space(n) => { *off += *n as u64; }
                    AsmItem::DataReloc { kind, .. } => {
                        *off += match kind {
                            RelocKind::Abs64 | RelocKind::Pc64 => 8,
                            RelocKind::Abs32 | RelocKind::Pc32 => 4,
                            RelocKind::Abs16 | RelocKind::Pc16 => 2,
                            RelocKind::Abs8 => 1,
                        };
                    }
                    AsmItem::DataExpr { size, .. } => { *off += *size as u64; }
                    AsmItem::DataSkip { expr, .. } => {
                        skips.push((idx, expr.clone(), *off as i64));
                        let n = sizes.get(&idx).copied().unwrap_or(0);
                        if n > 0 { *off += n as u64; }
                    }
                    AsmItem::Align(n) => {
                        if *n > 0 {
                            let pad = (*n as u64 - (*off % *n as u64)) % *n as u64;
                            *off += pad;
                        }
                    }
                    AsmItem::SwitchLine { .. } | AsmItem::SymbolSize { .. } | AsmItem::RawText(_) => {}
                }
            }
            let mut new_sizes: HashMap<usize, i64> = HashMap::new();
            for (idx, expr, dot) in skips {
                let (lin, _h) = eval_expr(&expr, &labels, &empty, Some(dot))
                    .map_err(|e| format!("deferred .skip expression '{}': {}", expr, e))?;
                if !lin.terms.is_empty() {
                    return Err(format!("unsupported deferred .skip expression '{}'", expr));
                }
                // GAS semantics: negative .skip repeat count is ignored (with warning).
                new_sizes.insert(idx, if lin.k < 0 { 0 } else { lin.k });
            }
            if new_sizes == sizes {
                return Ok(sizes);
            }
            sizes = new_sizes;
        }
        Ok(sizes)
    }

    pub(super) fn process(&mut self, items: &[AsmItem]) -> Result<(), String> {
        for (item_idx, item) in items.iter().enumerate() {
            match item {
                AsmItem::Section { name, flags, entsize } => {
                    let i = self.get_sec(name, *flags, *entsize);
                    self.cur = Some(i);
                }
                AsmItem::Label(name) => {
                    let sec = self.ensure_cur();
                    let off = self.cur_off();
                    if self.labels.contains_key(name) {
                        // Per-function numeric-label aliases (.L<n>.__rccF<fn>) may be
                        // defined by several statements mapping the same number;
                        // first definition wins (cross-statement numbers are
                        // unique per function in kernel practice).
                        if name.contains(".__rccF") { continue; }
                        return Err(format!("duplicate label '{}'", name));
                    }
                    self.labels.insert(name.clone(), (sec, off));
                    self.label_order.push(name.clone());
                }
                AsmItem::Instr(insn) => {
                    let sec = self.ensure_cur();
                    let off = self.cur_off();
                    let (bytes, pends) = encode_insn(insn, self.ctx())?;
                    for p in pends { self.pendings.push(Pending { sec, instr_off: off, instr_len: bytes.len(),
                        pos: p.pos, size: p.size, kind: p.kind, sym: p.sym, add: p.add, pc_start: p.pc_start, data_pc: false }); }
                    self.secs[sec].data.extend_from_slice(&bytes);
                    let (f, l) = if insn.line != 0 { (if insn.file != 0 { insn.file } else { self.cur_file }, insn.line) }
                                 else { (self.cur_file, self.cur_line) };
                    self.record_row(sec, off, f, l);
                }
                AsmItem::Bytes(b) => { let s = self.ensure_cur(); self.secs[s].data.extend_from_slice(b); }
                AsmItem::Space(n) => { let s = self.ensure_cur(); let v = vec![0u8; *n]; self.secs[s].data.extend_from_slice(&v); }
                AsmItem::DataReloc { kind, sym, addend } => {
                    let sec = self.ensure_cur();
                    let off = self.cur_off();
                    let (size, fk, dpc) = match kind {
                        RelocKind::Abs64 => (8u8, FixKind::Abs64, false),
                        RelocKind::Abs32 => (4u8, FixKind::Abs32, false),
                        RelocKind::Abs16 => (2u8, FixKind::Abs16, false),
                        RelocKind::Abs8 => (1u8, FixKind::Abs8, false),
                        RelocKind::Pc32 => (4u8, FixKind::Pc32, true),
                        RelocKind::Pc64 => (8u8, FixKind::Pc64, true),
                        RelocKind::Pc16 => (2u8, FixKind::Pc16, true),
                    };
                    self.pendings.push(Pending { sec, instr_off: off, instr_len: size as usize, pos: 0,
                        size, kind: fk, sym: sym.clone(), add: *addend, pc_start: false, data_pc: dpc });
                    self.secs[sec].data.extend_from_slice(&vec![0u8; size as usize]);
                }
                AsmItem::DataExpr { size, expr } => {
                    let sec = self.ensure_cur();
                    let off = self.cur_off();
                    self.deferred.push((sec, off, *size, expr.clone()));
                    self.secs[sec].data.extend_from_slice(&vec![0u8; *size as usize]);
                }
                AsmItem::DataSkip { fill, .. } => {
                    let sec = self.ensure_cur();
                    let n = self.skip_sizes.get(&item_idx).copied().unwrap_or(0);
                    let n = if n < 0 { 0 } else { n as usize };
                    self.secs[sec].data.extend_from_slice(&vec![*fill; n]);
                }
                AsmItem::SwitchLine { file, line } => {
                    self.cur_file = *file; self.cur_line = *line;
                    if let Some(sec) = self.cur { let off = self.cur_off(); self.record_row(sec, off, *file, *line); }
                }
                AsmItem::Align(n) => {
                    if *n == 0 { continue; }
                    let sec = self.ensure_cur();
                    if (*n as u64) > self.secs[sec].align { self.secs[sec].align = *n as u64; }
                    let len = self.secs[sec].data.len();
                    let pad = (*n - (len % *n)) % *n;
                    // GAS pads .align in executable sections with NOPs
                    // (0x90), which tools like objtool can decode through;
                    // zero padding desynchronizes instruction decoding.
                    let fill: u8 = if self.secs[sec].flags & 0x4 != 0 { 0x90 } else { 0 };
                    self.secs[sec].data.extend_from_slice(&vec![fill; pad]);
                }
                AsmItem::SymbolSize { name, size } => {
                    let sec = self.cur; let off = self.cur_off();
                    self.sizes.push((name.clone(), *size, sec, off));
                }
                AsmItem::RawText(_) => return Err("asm: internal raw text item not expanded".to_string()),
            }
        }
        Ok(())
    }
}
#[derive(Clone, Debug)]
pub(super) struct SymB {
    name: String,
    bind: u8,
    ty: u8,
    other: u8,
    shndx: Shndx,
    value: u64,
    size: u64,
    ord: usize,
}

pub(super) fn write_field(data: &mut [u8], off: usize, size: u8, val: i64) {
    let v = val as u64;
    for i in 0..size as usize {
        if off + i < data.len() { data[off + i] = ((v >> (8 * i)) & 0xff) as u8; }
    }
}

pub(super) fn short_branch_target(insn: &Insn) -> Option<String> {
    if !insn.prefixes.is_empty() || insn.args.len() != 1 {
        return None;
    }
    let Operand::Label(name) = &insn.args[0] else { return None };
    // Only compiler-internal local labels; never alter user assembly labels.
    if !(name.starts_with(".Lrcc") || name.contains(".__rcc")) {
        return None;
    }
    let op = insn.op.trim().to_ascii_lowercase();
    if op == "jmp" {
        return Some(name.clone());
    }
    if let Some(rest) = op.strip_prefix('j') {
        if cc_code(rest).is_some() {
            return Some(name.clone());
        }
    }
    None
}

/// Mark generated jmp/jcc instructions whose same-section target fits in rel8
/// with a private prefix; encode_insn then emits the 2-byte short opcode.
/// Shortening is iterated to a fixed point (branch shortening only shrinks
/// distances, so selections are monotonic). Disabled when deferred .skip
/// sizing depends on label distances.
pub(super) fn relax_short_branches(items: &mut Vec<AsmItem>, is64: bool, addr16: bool, pic: bool) -> Result<(), String> {
    if items.iter().any(|it| matches!(it, AsmItem::DataSkip { .. })) {
        return Ok(());
    }
    let ctx = Ctx { is64, addr16, pic };
    let n = items.len();
    let mut near_len: Vec<usize> = vec![0; n];
    let mut targets: Vec<Option<String>> = vec![None; n];
    let mut shortable: Vec<bool> = vec![false; n];
    for (i, it) in items.iter().enumerate() {
        match it {
            AsmItem::Instr(insn) => {
                near_len[i] = encode_insn(insn, ctx)?.0.len();
                if let Some(t) = short_branch_target(insn) {
                    targets[i] = Some(t);
                    shortable[i] = true;
                }
            }
            AsmItem::Bytes(b) => near_len[i] = b.len(),
            AsmItem::Space(k) => near_len[i] = *k,
            AsmItem::DataReloc { kind, .. } => {
                near_len[i] = match kind {
                    RelocKind::Abs64 | RelocKind::Pc64 => 8,
                    RelocKind::Abs32 | RelocKind::Pc32 => 4,
                    RelocKind::Abs16 | RelocKind::Pc16 => 2,
                    RelocKind::Abs8 => 1,
                };
            }
            AsmItem::DataExpr { size, .. } => near_len[i] = *size as usize,
            _ => {}
        }
    }
    let mut short_set: Vec<bool> = vec![false; n];
    for _ in 0..32 {
        let mut sec_offsets: HashMap<String, u64> = HashMap::new();
        sec_offsets.insert(".text".to_string(), 0);
        let mut cur = ".text".to_string();
        let mut labels: HashMap<String, (String, u64, usize)> = HashMap::new();
        let mut item_off: Vec<u64> = vec![0; n];
        let mut item_sec: Vec<String> = vec![String::new(); n];
        for (i, it) in items.iter().enumerate() {
            let off = *sec_offsets.entry(cur.clone()).or_insert(0);
            item_off[i] = off;
            match it {
                AsmItem::Section { name, .. } => {
                    cur = name.clone();
                    sec_offsets.entry(cur.clone()).or_insert(0);
                }
                AsmItem::Label(name) => {
                    labels.entry(name.clone()).or_insert((cur.clone(), off, i));
                }
                AsmItem::Instr(_) => {
                    if shortable[i] {
                        item_sec[i] = cur.clone();
                    }
                    let sz = if short_set[i] { 2 } else { near_len[i] };
                    *sec_offsets.get_mut(&cur).unwrap() += sz as u64;
                }
                AsmItem::Bytes(b) => {
                    *sec_offsets.get_mut(&cur).unwrap() += b.len() as u64;
                }
                AsmItem::Space(k) => {
                    *sec_offsets.get_mut(&cur).unwrap() += *k as u64;
                }
                AsmItem::DataReloc { .. } | AsmItem::DataExpr { .. } => {
                    *sec_offsets.get_mut(&cur).unwrap() += near_len[i] as u64;
                }
                AsmItem::Align(k) => {
                    if *k > 0 {
                        let pad = (*k as u64 - (off % *k as u64)) % *k as u64;
                        *sec_offsets.get_mut(&cur).unwrap() += pad;
                    }
                }
                _ => {}
            }
        }
        let mut changed = false;
        for i in 0..n {
            if !shortable[i] || short_set[i] {
                continue;
            }
            let Some(name) = &targets[i] else { continue };
            let Some((tsec, toff, tidx)) = labels.get(name) else { continue };
            if *tsec != item_sec[i] {
                continue;
            }
            let near = near_len[i];
            if near <= 2 {
                continue;
            }
            let off = item_off[i];
            let near_disp = *toff as i64 - (off as i64 + near as i64);
            let short_disp = if *tidx > i {
                near_disp
            } else {
                near_disp + near as i64 - 2
            };
            if (-128..=127).contains(&short_disp) {
                short_set[i] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for (i, it) in items.iter_mut().enumerate() {
        if short_set[i] {
            if let AsmItem::Instr(insn) = it {
                insn.prefixes.push("__rcc_short".to_string());
            }
        }
    }
    Ok(())
}

pub(super) fn assemble_core(prog: &AsmProgram, arch: Arch, nobits_over: HashSet<String>) -> Result<(ObjectFile, AssemblyInfo), String> {
    let is64 = arch == Arch::X86_64;
    // Expand RawText items through the text parser (one block at a time).
    let mut items: Vec<AsmItem> = Vec::new();
    let mut raw_idx: u32 = 0;
    // Symbol metadata (.globl/.weak/.type/.size/.set/...) declared inside raw
    // asm fragments is collected here and merged with codegen's symbols.
    let mut raw_syms: Vec<AsmSymbol> = Vec::new();
    // Track the enclosing section so .previous/.popsection inside a raw
    // fragment return to it instead of the text parser's ".text" default.
    let mut cur_sec = ".text".to_string();
    for it in &prog.items {
        if let AsmItem::RawText(s) = it {
            if s.trim().is_empty() { continue; }
            raw_idx += 1;
            let (sub, _) = parse_text_program(s, arch, "", Some(0x7000_0000u32.wrapping_add(raw_idx)), Some(&cur_sec))?;
            for sub_it in &sub.items {
                if let AsmItem::Section { name, .. } = sub_it { cur_sec = name.clone(); }
            }
            raw_syms.extend(sub.symbols.into_iter());
            items.extend(sub.items);
        } else {
            if let AsmItem::Section { name, .. } = it { cur_sec = name.clone(); }
            items.push(it.clone());
        }
    }
    let mut core = Core::new(is64, nobits_over);
    core.addr16 = arch == Arch::X86_16;
    core.pic = prog.pic;
    let addr16 = core.addr16;
    if std::env::var_os("RCC_NO_SHORT").is_none() {
        relax_short_branches(&mut items, is64, addr16, prog.pic)?;
    }
    core.skip_sizes = core.prescan(&items)?;
    core.process(&items)?;
    // Evaluate deferred data expressions now that all label offsets are known.
    {
        let deferred = std::mem::take(&mut core.deferred);
        for (sec, off, size, expr) in deferred {
            let mut consts: HashMap<String, i64> = HashMap::new();
            for (lname, (lsec, loff)) in &core.labels {
                if *lsec == sec { consts.insert(lname.clone(), *loff as i64); }
            }
            let empty: HashMap<String, (String, i64)> = HashMap::new();
            let (lin, _h) = eval_expr(&expr, &consts, &empty, Some(off as i64))
                .map_err(|e| format!("deferred expression '{}': {}", expr, e))?;
            if !lin.terms.is_empty() {
                return Err(format!("unsupported deferred expression '{}': symbol terms remain", expr));
            }
            let uv = lin.k as u64;
            let data = &mut core.secs[sec].data;
            for i in 0..size as usize {
                if (off as usize) + i < data.len() {
                    data[(off as usize) + i] = ((uv >> (8 * i)) & 0xff) as u8;
                }
            }
        }
    }
    if core.secs.is_empty() { core.get_sec(".text", 0, 0); }

    // ---- build named symbols ----
    let mut builders: Vec<SymB> = Vec::new();
    let mut by_name: HashMap<String, usize> = HashMap::new();
    let mut aliases: Vec<(usize, String)> = Vec::new();
    let labels_snapshot = core.labels.clone();
    for s in prog.symbols.iter().chain(raw_syms.iter()) {
        if s.name.is_empty() { continue; }
        if let Some(&bi) = by_name.get(&s.name) {
            let b = &mut builders[bi];
            if s.size > 0 { b.size = s.size; }
            if s.ty != 0 { b.ty = s.ty; }
            if s.hidden { b.other = 2; }
            if s.weak || s.bind == STB_WEAK { b.bind = STB_WEAK; }
            else if s.bind == STB_GLOBAL && b.bind == STB_LOCAL { b.bind = STB_GLOBAL; }
            if s.common_align.is_some() { b.shndx = Shndx::Common; b.value = s.common_align.unwrap(); }
            if let Some(v) = s.abs { b.shndx = Shndx::Abs; b.value = v; }
            if let Some(target) = &s.alias {
                b.shndx = Shndx::Undef;
                aliases.push((bi, target.clone()));
            }
            continue;
        }
        let is_defined = s.abs.is_some()
            || s.common_align.is_some()
            || s.alias.is_some()
            || labels_snapshot.contains_key(&s.name)
            || s.section.as_ref().map(|sn| core.sec_map.contains_key(sn)).unwrap_or(false);
        // An undefined symbol that only appeared in directives such as
        // `.hidden` (e.g. `.hidden _bss` in compressed/head_64.S) is still a
        // global undefined reference in ELF. Keeping it local makes GNU ld
        // resolve it as zero instead of the linker-script definition.
        let forced_global = s.hidden && !is_defined && s.bind == STB_LOCAL;
        let bind = if s.weak || s.bind == STB_WEAK { STB_WEAK } else if s.bind == STB_LOCAL && !forced_global { STB_LOCAL } else { STB_GLOBAL };
        let mut b = SymB { name: s.name.clone(), bind, ty: s.ty, other: if s.hidden { 2 } else { 0 },
                           shndx: Shndx::Undef, value: 0, size: s.size, ord: builders.len() };
        if let Some(v) = s.abs {
            b.shndx = Shndx::Abs; b.value = v;
        } else if let Some(al) = &s.common_align {
            b.shndx = Shndx::Common; b.value = if *al == 0 { 1 } else { *al };
        } else if let Some(target) = &s.alias {
            aliases.push((builders.len(), target.clone()));
        } else if let Some((lsec, loff)) = labels_snapshot.get(&s.name) {
            b.shndx = Shndx::Index(*lsec); b.value = *loff;
        } else if let Some(secname) = &s.section {
            if let Some(&si) = core.sec_map.get(secname) { b.shndx = Shndx::Index(si); b.value = 0; }
        }
        by_name.insert(s.name.clone(), builders.len());
        builders.push(b);
    }
    // auto local symbols for plain labels not listed
    for lname in core.label_order.clone() {
        if lname.starts_with('.') || by_name.contains_key(&lname) { continue; }
        let (lsec, loff) = labels_snapshot[&lname];
        by_name.insert(lname.clone(), builders.len());
        builders.push(SymB { name: lname.clone(), bind: STB_LOCAL, ty: STT_NOTYPE, other: 0,
                             shndx: Shndx::Index(lsec), value: loff, size: 0, ord: builders.len() });
    }
    // alias resolution (allow chains, a few rounds)
    for _ in 0..4 {
        let mut progress = false;
        let cur_aliases = aliases.clone();
        for (bi, target) in &cur_aliases {
            if let Some(&ti) = by_name.get(target) {
                let (sh, val) = { let t = &builders[ti]; (t.shndx.clone(), t.value) };
                if builders[*bi].shndx != sh || builders[*bi].value != val {
                    builders[*bi].shndx = sh; builders[*bi].value = val; progress = true;
                }
            } else if let Some((lsec, loff)) = labels_snapshot.get(target) {
                builders[*bi].shndx = Shndx::Index(*lsec); builders[*bi].value = *loff; progress = true;
            }
        }
        if !progress { break; }
    }
    // .size application
    for (name, raw, sec_at, off_at) in core.sizes.clone() {
        let bi = if let Some(&i) = by_name.get(&name) { Some(i) } else if let Some(&(lsec, loff)) = labels_snapshot.get(&name) {
            by_name.insert(name.clone(), builders.len());
            builders.push(SymB { name: name.clone(), bind: STB_LOCAL, ty: STT_NOTYPE, other: 0,
                                 shndx: Shndx::Index(lsec), value: loff, size: 0, ord: builders.len() });
            Some(builders.len() - 1)
        } else { None };
        if let Some(bi) = bi {
            if raw >= 0 { builders[bi].size = raw as u64; }
            else {
                let bsec_ok = match sec_at {
                    Some(sa) => match builders[bi].shndx { Shndx::Index(si) => si == sa, _ => false },
                    None => false,
                };
                if bsec_ok && off_at >= builders[bi].value {
                    builders[bi].size = off_at - builders[bi].value;
                } else if let Some(&(lsec, loff)) = labels_snapshot.get(&name) {
                    if Some(lsec) == sec_at && off_at >= loff { builders[bi].size = off_at - loff; }
                }
            }
        }
    }
    // Alias symbols inherit the target symbol's size when they have no size
    // of their own. GCC/gas do the same for function aliases and objtool
    // rejects STT_FUNC symbols with st_size 0 ("missing an ELF size annotation").
    for _ in 0..4 {
        let mut progress = false;
        for (bi, target) in &aliases {
            if builders[*bi].size != 0 {
                continue;
            }
            let target_size = match by_name.get(target) {
                Some(&ti) => builders[ti].size,
                None => 0,
            };
            if target_size != 0 {
                builders[*bi].size = target_size;
                progress = true;
            }
        }
        if !progress {
            break;
        }
    }
    // discover undefined symbols referenced by fixups, in encounter order
    for p in &core.pendings {
        let sym = &p.sym;
        if sym == "." || sym.contains(SYMDIFF_SEP) { continue; }
        if by_name.contains_key(sym) || labels_snapshot.contains_key(sym) { continue; }
        let ty = if matches!(p.kind, FixKind::Tpoff32 | FixKind::Dtpoff32 | FixKind::GotTpOff | FixKind::TlsGd | FixKind::TlsLd) {
            STT_TLS
        } else {
            STT_NOTYPE
        };
        by_name.insert(sym.clone(), builders.len());
        builders.push(SymB { name: sym.clone(), bind: STB_GLOBAL, ty, other: 0,
                             shndx: Shndx::Undef, value: 0, size: 0, ord: builders.len() });
    }

    // ---- final symbol order: null, section syms, locals, globals/weaks ----
    let mut symbols: Vec<ObjSymbol> = Vec::new();
    symbols.push(ObjSymbol::new("", STB_LOCAL, STT_NOTYPE, Shndx::Undef, 0, 0));
    let mut sec_sym_idx: Vec<usize> = Vec::new();
    for i in 0..core.secs.len() {
        sec_sym_idx.push(symbols.len());
        symbols.push(ObjSymbol::new("", STB_LOCAL, STT_SECTION, Shndx::Index(i), 0, 0));
    }
    let mut final_idx: HashMap<String, usize> = HashMap::new();
    let emit_builder = |b: &SymB, symbols: &mut Vec<ObjSymbol>, final_idx: &mut HashMap<String, usize>| {
        final_idx.insert(b.name.clone(), symbols.len());
        symbols.push(ObjSymbol { name: b.name.clone(), info: (b.bind << 4) | (b.ty & 0xf), other: b.other,
                                 shndx: b.shndx.clone(), value: b.value, size: b.size });
    };
    let mut sorted: Vec<&SymB> = builders.iter().filter(|b| b.bind == STB_LOCAL).collect();
    sorted.sort_by_key(|b| b.ord);
    for b in sorted { emit_builder(b, &mut symbols, &mut final_idx); }
    let mut sorted: Vec<&SymB> = builders.iter().filter(|b| b.bind != STB_LOCAL).collect();
    sorted.sort_by_key(|b| b.ord);
    for b in sorted { emit_builder(b, &mut symbols, &mut final_idx); }

    // ---- resolve fixups ----
    let mut relocs: Vec<ObjReloc> = Vec::new();
    let pendings = core.pendings.clone();
    for p in &pendings {
        let field_off = p.instr_off + p.pos as u64;
        let suffix = (p.instr_len - p.pos) as i64;
        let sym = p.sym.as_str();
        // symbol difference hack: "a<US>b"
        if let Some(sep) = sym.find(SYMDIFF_SEP) {
            let (a, bname) = (&sym[..sep], &sym[sep + 1..]);
            let off_of = |n: &str| -> Option<(usize, u64)> {
                if let Some(v) = labels_snapshot.get(n) { Some(*v) }
                else if let Some(&bi) = by_name.get(n) {
                    match builders[bi].shndx { Shndx::Index(si) => Some((si, builders[bi].value)), _ => None }
                } else { None }
            };
            match (off_of(a), off_of(bname)) {
                (Some((sa, oa)), Some((sb, ob))) if sa == sb => {
                    let v = (oa as i64 - ob as i64) + p.add;
                    write_field(&mut core.secs[p.sec].data, field_off as usize, p.size, v);
                    continue;
                }
                // Cross-section `A - B` where B lives in the same section as
                // the field (GAS's compressed-kernel `rva(X)` idiom:
                // `leal (gdt - startup_32)(%ebp), %eax` in .head.text with
                // gdt in .data). S(B) cancels the implicit -P subtraction of
                // a PC-relative relocation against A; pre-add field_off so
                // the stored value is exactly A - B + addend. A may be an
                // external/linker-script symbol (`_end - startup_32`).
                (_, Some((sb, ob))) if sb == p.sec
                    && matches!(p.kind, FixKind::Abs8 | FixKind::Abs16 | FixKind::Abs32 | FixKind::Abs32S | FixKind::Abs64) => {
                    let (rsym, base_off) = if let Some(&idx) = final_idx.get(a) {
                        (idx, 0i64)
                    } else if let Some((lsec, loff)) = labels_snapshot.get(a) {
                        (sec_sym_idx[*lsec], *loff as i64)
                    } else {
                        return Err(format!("unsupported symbol difference '{}-{}'", a, bname));
                    };
                    let rk = match p.size {
                        1 => FixKind::Pc8,
                        2 => FixKind::Pc16,
                        4 => FixKind::Pc32,
                        8 => FixKind::Pc64,
                        _ => return Err(format!("unsupported symbol difference '{}-{}'", a, bname)),
                    };
                    let radd = base_off - ob as i64 + field_off as i64 + p.add;
                    relocs.push(ObjReloc {
                        section: p.sec,
                        offset: field_off,
                        ty: reloc_ty(rk, is64),
                        sym: rsym,
                        addend: radd,
                    });
                    continue;
                }
                _ => return Err(format!("unsupported symbol difference '{}-{}'", a, bname)),
            }
        }
        if sym == "." {
            if p.pc_start || p.data_pc {
                write_field(&mut core.secs[p.sec].data, field_off as usize, p.size, p.add);
                continue;
            }
            // absolute reference to current location: section + field offset
            relocs.push(ObjReloc { section: p.sec, offset: field_off, ty: reloc_ty(p.kind, is64),
                                   sym: sec_sym_idx[p.sec], addend: field_off as i64 + p.add });
            continue;
        }
        // target classification
        let label = labels_snapshot.get(sym).copied();
        let builder = by_name.get(sym).map(|&i| &builders[i]);
        let is_pc_end = matches!(p.kind, FixKind::Pc32 | FixKind::Pc64 | FixKind::Pc16 | FixKind::Pc8 | FixKind::Plt32)
            && !p.pc_start && !p.data_pc;
        let is_rip_pc = is64
            && matches!(p.kind, FixKind::GotPcRel | FixKind::GotTpOff | FixKind::TlsGd | FixKind::TlsLd);
        let local_val: Option<i64> = if is_pc_end && p.kind != FixKind::Plt32 {
            if let Some((lsec, loff)) = label { if lsec == p.sec { Some(loff as i64 + p.add - (field_off as i64 + suffix)) } else { None } }
            else if let Some(b) = builder {
                match b.shndx { Shndx::Index(si) if si == p.sec => Some(b.value as i64 + p.add - (field_off as i64 + suffix)), _ => None }
            } else { None }
        } else if p.pc_start {
            if let Some((lsec, loff)) = label { if lsec == p.sec { Some(loff as i64 + p.add - p.instr_off as i64) } else { None } }
            else if let Some(b) = builder {
                match b.shndx { Shndx::Index(si) if si == p.sec => Some(b.value as i64 + p.add - p.instr_off as i64), _ => None }
            } else { None }
        } else if p.data_pc {
            if let Some((lsec, loff)) = label { if lsec == p.sec { Some(loff as i64 + p.add - field_off as i64) } else { None } }
            else if let Some(b) = builder {
                match b.shndx { Shndx::Index(si) if si == p.sec => Some(b.value as i64 + p.add - field_off as i64), _ => None }
            } else { None }
        } else { None };
        if let Some(v) = local_val {
            if p.kind == FixKind::Pc8 && !(-128..=127).contains(&v) {
                return Err(format!("pc-relative branch out of range for '{}'", sym));
            }
            if p.kind == FixKind::Pc16 && !(-32768..=32767).contains(&v) {
                return Err(format!("pc-relative reference out of range for '{}'", sym));
            }
            write_field(&mut core.secs[p.sec].data, field_off as usize, p.size, v);
            continue;
        }
        // relocation against builder symbol if present, else section symbol + label offset
        let (rsym, radd): (usize, i64) = if let Some(b) = builder {
            let _ = b;
            let idx = final_idx[sym];
            let a = if p.data_pc { p.add }
                    else if p.pc_start { p.add + p.pos as i64 }
                    else if is_pc_end { p.add - suffix }
                    else if is_rip_pc { p.add - suffix }
                    else { p.add };
            (idx, a)
        } else if let Some((lsec, loff)) = label {
            let a = if p.data_pc { loff as i64 + p.add }
                    else if p.pc_start { loff as i64 + p.add + p.pos as i64 }
                    else if is_pc_end { loff as i64 + p.add - suffix }
                    else if is_rip_pc { loff as i64 + p.add - suffix }
                    else { loff as i64 + p.add };
            (sec_sym_idx[lsec], a)
        } else {
            return Err(format!("undefined symbol '{}'", sym));
        };
        relocs.push(ObjReloc { section: p.sec, offset: field_off, ty: reloc_ty(p.kind, is64), sym: rsym, addend: radd });
    }

    // ---- build ObjectFile + AssemblyInfo ----
    let mut sections: Vec<ObjSection> = Vec::new();
    for s in &core.secs {
        if s.ty == SHT_NOBITS {
            sections.push(ObjSection { name: s.name.clone(), ty: s.ty, flags: s.flags, align: s.align,
                                       data: vec![0u8; s.data.len()], entsize: s.entsize, link: 0, info: 0 });
        } else {
            sections.push(ObjSection::progbits(&s.name, s.flags, s.align, s.data.clone()));
            sections.last_mut().unwrap().entsize = s.entsize;
        }
    }
    let mut info = AssemblyInfo::default();
    for (i, s) in core.secs.iter().enumerate() {
        info.sections.push(SectionInfo { name: s.name.clone(), index: i, size: s.data.len() as u64 });
    }
    for b in &builders {
        if b.bind == STB_LOCAL { continue; }
        match b.shndx {
            Shndx::Index(si) => info.symbols.push(SymbolInfo { name: b.name.clone(), section: core.secs[si].name.clone(),
                                                              offset: b.value, size: b.size, is_func: b.ty == STT_FUNC }),
            Shndx::Common => info.symbols.push(SymbolInfo { name: b.name.clone(), section: "COMMON".to_string(),
                                                            offset: b.value, size: b.size, is_func: b.ty == STT_FUNC }),
            _ => {}
        }
    }
    let mut rows = core.rows.clone();
    rows.sort_by_key(|r| (core.sec_map.get(&r.0).copied().unwrap_or(usize::MAX), r.1));
    rows.dedup();
    info.line_rows = rows;
    Ok((ObjectFile { sections, symbols, relocs }, info))
}

pub fn assemble_to_object(prog: &AsmProgram, arch: Arch) -> Result<(ObjectFile, AssemblyInfo), String> {
    assemble_core(prog, arch, HashSet::new())
}

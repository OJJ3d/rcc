//! Static linker producing Linux ELF executables (ET_EXEC) and shared objects (ET_DYN).
//! Std-only, from scratch. Inputs are parsed with elf::parse_elf / elf::parse_ar.
//!
//! Semantics implemented:
//! - Objects in order; archives rescanned to a fixpoint (whole-archive passes,
//!   in archive order, pulling members that define a currently-undefined
//!   strong symbol, or a strong definition of a common symbol).
//! - Strong def > weak def > common > shared-lib def > weak undef (0).
//!   Multiple strong definitions are an error. Commons merge (max size/align)
//!   and are allocated in .bss (TLS commons in .tbss).
//! - Layout: ET_EXEC static at 0x400000 with RX load starting on the first
//!   page after the headers; ET_DYN (shared/pie) and dynamic ET_EXEC start
//!   with an R load covering the ELF/program headers. Load groups are
//!   RX / R / RW (page aligned); trailing NOBITS in a group is memsz only.
//!   PT_TLS covers .tdata/.tbss; PT_GNU_STACK is RW; PT_INTERP and
//!   PT_DYNAMIC are emitted for dynamic outputs.
//! - Relocations x86-64 and i386 per /usr/include/elf.h (verified by reading
//!   the header in WSL): i386 GOTOFF=9, GOTPC=10, JMP_SLOT=7, IRELATIVE=42,
//!   TLS_TPOFF32=37 (negated), 32PLT=11. GOT/PLT generation, COPY relocs for
//!   shared-lib data in non-PIE executables, GLOB_DAT/JUMP_SLOT/RELATIVE/
//!   TPOFF64/DTPMOD64/DTPOFF64 dynamic relocs, SysV .hash, DT_NEEDED from
//!   opts.needed plus shared-lib SONAMEs. TLS LE/IE basic; GD/LD via GOT
//!   pairs (dynamic relocs, or static module-1 fill); TLSDESC dynamic only.
//! - IFUNC: references become IPLT stubs / GOT slots fed by IRELATIVE
//!   relocs (.rela.iplt + __rela_iplt_start/end for static glibc objects).
//! - -gc-sections: basic mark/sweep from entry (exec) or exported globals
//!   (dynamic outputs) plus .init*/.fini*/array roots, following relocs.
//! - strip: omit .symtab/.strtab.
//! Deviations are listed in the function comments where they occur.

use std::collections::{HashMap, HashSet};

use crate::elf::{
    ElfFile, ElfSymbol, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHN_ABS, SHN_COMMON, STB_GLOBAL,
    STB_LOCAL, STB_WEAK, STT_SECTION,
};

mod input;
mod allocate;
mod scan;
mod layout;
mod resolve;
mod apply;
mod output;



const STT_TLS: u8 = 6;

const ET_DYN: u16 = 3;
const ET_EXEC: u16 = 2;
const EM_386: u16 = 3;
const EM_X86_64: u16 = 62;
const EM_AARCH64: u16 = 183;
const EM_RISCV: u16 = 243;

const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_RELA: u32 = 4;
const SHT_NOBITS: u32 = 8;
const SHT_REL: u32 = 9;
const SHT_DYNSYM: u32 = 11;
const SHT_INIT_ARRAY: u32 = 14;
const SHT_FINI_ARRAY: u32 = 15;
const SHT_PREINIT_ARRAY: u32 = 16;

const SHF_TLS: u64 = 0x400;
const SHF_GROUP: u64 = 0x200;

const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const PT_PHDR: u32 = 6;
const PT_TLS_: u32 = 7;
const PT_GNU_STACK: u32 = 0x6474_e551;

const STT_NOTYPE: u8 = 0;
const STT_OBJECT: u8 = 1;
const STT_FUNC: u8 = 2;
const STT_GNU_IFUNC: u8 = 10;

fn align_up(x: u64, a: u64) -> u64 {
    if a <= 1 {
        x
    } else {
        ((x + a - 1) / a) * a
    }
}
fn rd16(b: &[u8], o: usize) -> u64 {
    u16::from_le_bytes([b[o], b[o + 1]]) as u64
}
fn rd32(b: &[u8], o: usize) -> u64 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]]) as u64
}
fn rd64(b: &[u8], o: usize) -> u64 {
    let mut a = [0u8; 8];
    a.copy_from_slice(&b[o..o + 8]);
    u64::from_le_bytes(a)
}
fn cstr(b: &[u8], off: usize) -> String {
    if off >= b.len() {
        return String::new();
    }
    let end = b[off..]
        .iter()
        .position(|&c| c == 0)
        .map(|p| off + p)
        .unwrap_or(b.len());
    String::from_utf8_lossy(&b[off..end]).into_owned()
}
fn elf_hash(name: &str) -> u32 {
    let mut h: u32 = 0;
    for &c in name.as_bytes() {
        h = (h << 4).wrapping_add(c as u32);
        let g = h & 0xf000_0000;
        if g != 0 {
            h ^= g >> 24;
        }
        h &= !g;
    }
    h
}

#[derive(Clone, Debug)]
pub struct LinkOpts {
    pub entry: String,
    pub shared: bool,
    pub pie: bool,
    pub strip: bool,
    pub gc_sections: bool,
    pub image_base: Option<u64>,
    /// DT_NEEDED entries in order (sonames/paths as given on command line) and the
    /// corresponding shared-object byte inputs are passed via `shared_libs`.
    pub needed: Vec<String>,
    /// Directories for DT_RPATH (joined with ':'), from -rpath/-Wl,-rpath.
    pub rpath: Vec<String>,
}

impl Default for LinkOpts {
    fn default() -> Self {
        Self { entry: "_start".to_string(), shared: false, pie: false, strip: false, gc_sections: false, image_base: None, needed: Vec::new(), rpath: Vec::new() }
    }
}

pub fn link(
    objects: &[Vec<u8>],
    archives: &[Vec<u8>],
    shared_libs: &[Vec<u8>],
    opts: &LinkOpts,
) -> Result<Vec<u8>, String> {
    let mut lk = Linker::new(objects, archives, shared_libs, opts)?;
    lk.run()
}

// ---------- internal types ----------

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum SymId {
    Global(String),
    Local(usize, usize),
    LocalCommon(usize, usize),
    Section(usize, usize),
    Abs(u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum GotKind {
    Normal,
    TlsIe,
    GdMod,
    GdOff,
    LdMod,
    LdOff,
    DescFirst,
    DescSecond,
}

#[derive(Clone, Debug)]
struct GotEntry {
    id: SymId,
    kind: GotKind,
    addend: i64,
}

#[derive(Clone, Debug)]
struct PltEntry {
    id: SymId,
    ifunc: bool,
}

#[derive(Clone, Debug)]
enum DynLoc {
    Field(usize, usize, u64),
    Got(usize),
    PltSlot(usize),
    PltField(usize, u64),
    Plt0Field(u64),
    Copy(usize),
}

#[derive(Clone, Debug)]
enum SymExpr {
    Zero,
    Dyn(String),
    Id(SymId),
}

#[derive(Clone, Debug)]
enum AddExpr {
    Const(i64),
    IdPlus(SymId, i64),
    TlsOff(SymId, i64),
    SlotAddr(usize),
    GotPltPlus(u64),
}

#[derive(Clone, Debug)]
struct DynPlan {
    loc: DynLoc,
    ty: u32,
    sym: SymExpr,
    addend: AddExpr,
    jmp: bool,
}

#[derive(Clone, Debug)]
struct IpltPlan {
    loc: DynLoc,
    target: SymId,
    addend: i64,
}

#[derive(Clone, Debug)]
struct CopyAlloc {
    size: u64,
    align: u64,
    off: u64,
}

#[derive(Clone, Debug)]
struct CommonAlloc {
    size: u64,
    off: u64,
    is_tls: bool,
}

#[derive(Clone, Debug)]
enum GKind {
    Def { oid: usize, symi: usize },
    Common { size: u64, align: u64, oid: usize, symi: usize, bind: u8 },
    Shared { lib: usize, sym: ElfSymbol },
    Undef { bind: u8, ty: u8, other: u8, size: u64 },
    Synth,
}

#[derive(Clone, Debug)]
enum DynSrc {
    External(ElfSymbol),
    Defined { oid: usize, symi: usize },
    Common { name: String },
    Undef { bind: u8, ty: u8, other: u8, size: u64 },
}

#[derive(Clone, Debug)]
struct DynSymEntry {
    name: String,
    src: DynSrc,
    /// (version name, soname) for verneed emission, when the definition
    /// in the shared library carries a default version.
    version: Option<(String, String)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Group {
    Rx,
    R,
    Rw,
    None,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SecKind {
    Input,
    Merged,
    Interp,
    Hash,
    Dynsym,
    Dynstr,
    Versym,
    Verneed,
    RelaDyn,
    RelaPlt,
    RelaIplt,
    Dynamic,
    GotPlt,
    Got,
    Plt,
    Bss,
    Tbss,
    Symtab,
    Strtab,
    Shstrtab,
}

#[derive(Clone, Debug)]
struct OutSec {
    name: String,
    ty: u32,
    flags: u64,
    align: u64,
    entsize: u64,
    data: Vec<u8>,
    group: Group,
    rank: i32,
    kind: SecKind,
    is_tls: bool,
    link: usize,
    info: u32,
    addr: u64,
    offset: u64,
}

#[derive(Clone, Debug)]
struct SegDesc {
    ty: u32,
    flags: u32,
    offset: u64,
    vaddr: u64,
    filesz: u64,
    memsz: u64,
    align: u64,
}

#[derive(Clone, Debug)]
struct DynRelocOut {
    offset: u64,
    ty: u32,
    sym: u32,
    addend: i64,
    jmp: bool,
}

#[derive(Clone, Debug, Default)]
struct Resolved {
    addr: u64,
    tls_off: Option<u64>,
    size: u64,
    ty: u8,
    defined: bool,
}

#[derive(Clone, Debug, Default)]
struct SymClass {
    external_dyn: bool,
    copy: bool,
    ifunc_local: bool,
    defined: bool,
    weak_undef: bool,
    tls: bool,
    ty: u8,
    size: u64,
}

struct InObj {
    ef: ElfFile,
    bias: usize,
}

struct SharedLib {
    ef: ElfFile,
    soname: Option<String>,
    defs: HashMap<String, ElfSymbol>,
    /// name -> default version name (only for symbols whose dynsym entry
    /// carries a non-hidden version).
    versions: HashMap<String, String>,
}

/// Parse .gnu.version_d/.gnu.version of a shared library: map symbol name
/// to its default version (Some(Some(ver))), or hidden-only (Some(None)).
fn shared_symbol_versions(ef: &ElfFile) -> HashMap<String, Option<String>> {
    let mut out: HashMap<String, Option<String>> = HashMap::new();
    let rd16 = |d: &[u8], o: usize| -> u16 {
        if o + 2 <= d.len() { u16::from_le_bytes([d[o], d[o + 1]]) } else { 0 }
    };
    let rd32 = |d: &[u8], o: usize| -> u32 {
        if o + 4 <= d.len() { u32::from_le_bytes([d[o], d[o + 1], d[o + 2], d[o + 3]]) } else { 0 }
    };
    let cstr = |tab: &[u8], off: u32| -> String {
        let o = off as usize;
        if o >= tab.len() { return String::new(); }
        let end = tab[o..].iter().position(|b| *b == 0).map(|p| o + p).unwrap_or(tab.len());
        String::from_utf8_lossy(&tab[o..end]).into_owned()
    };
    // verdef: ndx -> name
    let mut vernames: HashMap<u16, String> = HashMap::new();
    if let Some(vd) = ef.sections.iter().find(|s| s.ty == 0x6ffffffd) {
        if let Some(strsec) = ef.sections.get(vd.link as usize) {
            let tab = &strsec.data;
            let mut off = 0usize;
            loop {
                if off + 20 > vd.data.len() { break; }
                let ndx = rd16(&vd.data, off + 4);
                let aux = rd32(&vd.data, off + 12) as usize;
                if aux > 0 && off + aux + 4 <= vd.data.len() {
                    let noff = rd32(&vd.data, off + aux);
                    vernames.insert(ndx, cstr(tab, noff));
                }
                let next = rd32(&vd.data, off + 16) as usize;
                if next == 0 { break; }
                off += next;
            }
        }
    }
    // dynsym + versym
    let dynsec = ef.sections.iter().position(|s| s.ty == 11);
    if let Some(di) = dynsec {
        let ds = &ef.sections[di];
        if let Some(strsec) = ef.sections.get(ds.link as usize) {
            let vs = ef.sections.iter().find(|s| s.ty == 0x6fffffff && s.link as usize == di);
            let entsz = if ef.is64 { 24 } else { 16 };
            if entsz > 0 {
                for (i, ch) in ds.data.chunks_exact(entsz).enumerate() {
                    let noff = rd32(ch, 0);
                    if noff == 0 { continue; }
                    let name = cstr(&strsec.data, noff);
                    if name.is_empty() { continue; }
                    let vraw = vs.map(|s| rd16(&s.data, i * 2)).unwrap_or(1);
                    let idx = vraw & 0x7fff;
                    let hidden = vraw & 0x8000 != 0;
                    if idx >= 2 {
                        if hidden {
                            out.entry(name).or_insert(None);
                        } else if let Some(vn) = vernames.get(&idx) {
                            out.insert(name, Some(vn.clone()));
                        }
                    }
                }
            }
        }
    }
    out
}

#[derive(Default)]
struct StrTab {
    data: Vec<u8>,
    map: HashMap<String, u32>,
}
impl StrTab {
    fn new() -> Self {
        Self { data: vec![0], map: HashMap::new() }
    }
    fn add(&mut self, s: &str) -> u32 {
        if s.is_empty() {
            return 0;
        }
        if let Some(&o) = self.map.get(s) {
            return o;
        }
        let o = self.data.len() as u32;
        self.data.extend_from_slice(s.as_bytes());
        self.data.push(0);
        self.map.insert(s.to_string(), o);
        o
    }
    fn get(&self, s: &str) -> u32 {
        if s.is_empty() {
            0
        } else {
            *self.map.get(s).unwrap_or(&0)
        }
    }
}

fn file_bias(ef: &ElfFile) -> usize {
    if ef.sections.is_empty() {
        return 0;
    }
    let s0 = &ef.sections[0];
    if s0.ty == 0 && s0.name.is_empty() && s0.addr == 0 && s0.data.is_empty() {
        return 0;
    }
    // NULL section omitted from the vec. If the vec is a full section
    // listing (contains symtab/strtab/rela sections), indices are raw file
    // indices and need -1. If it is a real-sections-only listing with
    // remapped indices, use indices as-is.
    let full = ef.sections.iter().any(|s| {
        matches!(s.ty, SHT_SYMTAB | SHT_STRTAB | SHT_RELA | SHT_REL | SHT_DYNSYM)
            || s.name.starts_with(".rela")
            || s.name.starts_with(".rel.")
    });
    if full { 1 } else { 0 }
}

fn map_sec(bias: usize, len: usize, raw: usize) -> Option<usize> {
    if raw >= bias {
        let v = raw - bias;
        if v < len {
            return Some(v);
        }
    }
    if raw < len {
        return Some(raw);
    }
    None
}
fn map_link(ef: &ElfFile, bias: usize, raw: u32) -> usize {
    map_sec(bias, ef.sections.len(), raw as usize).unwrap_or(usize::MAX)
}

fn is_array_stem(name: &str) -> Option<&'static str> {
    // .init/.fini hold function fragments (crti prologue, crtbegin body,
    // crtn epilogue) that must be concatenated with no inter-chunk padding
    // beyond each chunk's own alignment. Only the exact names: kernel-style
    // .init.text/.init.data/.init.rodata are ordinary orphan sections and
    // must not be folded into .init (that interleaves user functions
    // between the crt fragments and breaks _init/_fini).
    if name == ".init" {
        return Some(".init");
    }
    if name == ".fini" {
        return Some(".fini");
    }
    for stem in [".init_array", ".preinit_array", ".fini_array"] {
        if name == stem || name.starts_with(&format!("{}.", stem)) {
            return Some(match stem {
                ".init_array" => ".init_array",
                ".preinit_array" => ".preinit_array",
                _ => ".fini_array",
            });
        }
    }
    if name == ".ctors" || name.starts_with(".ctors.") {
        return Some(".ctors");
    }
    if name == ".dtors" || name.starts_with(".dtors.") {
        return Some(".dtors");
    }
    None
}

fn is_keep_name(name: &str) -> bool {
    for stem in [".init_array", ".preinit_array", ".fini_array", ".ctors", ".dtors", ".init", ".fini"] {
        if name == stem || name.starts_with(&format!("{}.", stem)) {
            return true;
        }
    }
    name.starts_with(".note")
}

const SYNTH_NAMES: &[&str] = &[
    "_GLOBAL_OFFSET_TABLE_",
    "__bss_start",
    "_edata",
    "edata",
    "_end",
    "__end__",
    "__data_start",
    "_etext",
    "etext",
    "__etext",
    "__rela_iplt_start",
    "__rela_iplt_end",
    "__rel_iplt_start",
    "__rel_iplt_end",
    "__init_array_start",
    "__init_array_end",
    "__preinit_array_start",
    "__preinit_array_end",
    "__fini_array_start",
    "__fini_array_end",
    "__ehdr_start",
];

fn is_synth_candidate(name: &str, objs: &[InObj]) -> bool {
    if SYNTH_NAMES.contains(&name) {
        return true;
    }
    for pfx in ["__start_", "__stop_"] {
        if let Some(sec) = name.strip_prefix(pfx) {
            if !sec.is_empty()
                && objs
                    .iter()
                    .any(|o| o.ef.sections.iter().any(|s| s.name == sec))
            {
                return true;
            }
        }
    }
    false
}

struct Linker {
    entry: String,
    shared_out: bool,
    strip: bool,
    gc_sections: bool,
    needed_opt: Vec<String>,
    is64: bool,
    machine: u16,
    objs: Vec<InObj>,
    shared: Vec<SharedLib>,
    globals: HashMap<String, GKind>,
    gorder: Vec<String>,
    multi_errors: Vec<String>,
    kept: HashSet<(usize, usize)>,
    out_secs: Vec<OutSec>,
    sec_map: HashMap<(usize, usize), (usize, u64)>,
    got_entries: Vec<GotEntry>,
    got_map: HashMap<(SymId, GotKind, i64), usize>,
    gd_map: HashMap<(SymId, bool), usize>,
    desc_map: HashMap<SymId, usize>,
    plt_entries: Vec<PltEntry>,
    plt_map: HashMap<SymId, usize>,
    copies: Vec<CopyAlloc>,
    copy_map: HashMap<String, usize>,
    dyn_plans: Vec<DynPlan>,
    iplt_plans: Vec<IpltPlan>,
    dynsyms: Vec<DynSymEntry>,
    dyn_map: HashMap<String, usize>,
    verneed_bytes: Vec<u8>,
    versym_vals: Vec<u16>,
    verneed_count: usize,
    dynstr: StrTab,
    global_common: HashMap<String, CommonAlloc>,
    local_common: HashMap<(usize, usize), CommonAlloc>,
    synth_values: HashMap<String, u64>,
    need_got_base: bool,
    got_table_ref: bool,
    exec_stack: bool,
    scan_errors: Vec<String>,
    dynamic_out: bool,
    et_dyn: bool,
    bias_out: u64,
    header_size: u64,
    phnum: u64,
    loads: Vec<SegDesc>,
    tls_total: u64,
    tls_start: Option<u64>,
    dyn_relocs: Vec<DynRelocOut>,
    iplt_relocs: Vec<(u64, i64)>,
    text_rel: bool,
    needed_names: Vec<String>,
    needed_offsets: Vec<u32>,
    rpath: Vec<String>,
    rpath_off: Option<u32>,
}



fn build_globals_map(objs: &[InObj], shared: &[SharedLib]) -> (HashMap<String, GKind>, Vec<String>, Vec<String>) {
    let mut map: HashMap<String, GKind> = HashMap::new();
    let mut order: Vec<String> = Vec::new();
    let mut errors: Vec<String> = Vec::new();
    let mut note = |map: &mut HashMap<String, GKind>, order: &mut Vec<String>, name: &str| {
        if !map.contains_key(name) {
            order.push(name.to_string());
        }
    };
    let _ = &mut note;
    for (oid, o) in objs.iter().enumerate() {
        for (symi, s) in o.ef.symbols.iter().enumerate() {
            if s.name.is_empty() || s.bind() == STB_LOCAL {
                continue;
            }
            let name = s.name.clone();
            if !map.contains_key(&name) {
                order.push(name.clone());
            }
            let is_common = s.shndx == SHN_COMMON;
            let is_undef = s.shndx == 0;
            if is_undef {
                let entry = map.entry(name.clone()).or_insert(GKind::Undef { bind: s.bind(), ty: s.ty(), other: s.other, size: s.size });
                if let GKind::Undef { bind, .. } = entry {
                    if *bind == STB_WEAK && s.bind() == STB_GLOBAL {
                        *bind = STB_GLOBAL;
                    }
                }
                continue;
            }
            if is_common {
                let al = if s.value == 0 { 1 } else { s.value };
                match map.get(&name) {
                    Some(GKind::Def { .. }) => {}
                    Some(GKind::Common { size, align, .. }) => {
                        let (os, oa) = (*size, *align);
                        map.insert(name.clone(), GKind::Common { size: os.max(s.size), align: oa.max(al), oid, symi, bind: s.bind() });
                    }
                    _ => {
                        map.insert(name.clone(), GKind::Common { size: s.size, align: al, oid, symi, bind: s.bind() });
                    }
                }
                continue;
            }
            // Definition (Index or Abs).
            let strong = s.bind() == STB_GLOBAL || s.bind() >= 10;
            match map.get(&name).cloned() {
                Some(GKind::Def { oid: poid, symi: psymi }) => {
                    let pstrong = {
                        let ps = &objs[poid].ef.symbols[psymi];
                        ps.bind() == STB_GLOBAL || ps.bind() >= 10
                    };
                    if strong && pstrong {
                        if !errors.iter().any(|e| e.contains(&format!("`{}`", name))) {
                            errors.push(format!("multiple definition of `{}`", name));
                        }
                    } else if strong && !pstrong {
                        map.insert(name.clone(), GKind::Def { oid, symi });
                    }
                    // weak after strong: ignore; weak after weak: keep first.
                }
                Some(GKind::Common { .. }) => {
                    map.insert(name.clone(), GKind::Def { oid, symi });
                }
                _ => {
                    map.insert(name.clone(), GKind::Def { oid, symi });
                }
            }
        }
    }
    // Shared-lib definitions fill only names with no local definition.
    for (li, lib) in shared.iter().enumerate() {
        // Deterministic-ish order: lib defs iteration order is hash order;
        // collect and sort by name for stable gorder appends.
        let mut names: Vec<String> = lib.defs.keys().cloned().collect();
        names.sort();
        for name in names {
            let sym = lib.defs[&name].clone();
            match map.get(&name) {
                None | Some(GKind::Undef { .. }) => {
                    if !map.contains_key(&name) {
                        order.push(name.clone());
                    }
                    map.insert(name.clone(), GKind::Shared { lib: li, sym });
                }
                _ => {}
            }
        }
    }
    (map, order, errors)
}

fn augment_dynsym(ef: &mut ElfFile, bias: usize) {
    let has_def = ef.symbols.iter().any(|s| !s.name.is_empty() && s.bind() != STB_LOCAL && s.shndx != 0);
    if has_def {
        return;
    }
    let di = match ef.sections.iter().position(|s| s.ty == SHT_DYNSYM) {
        Some(i) => i,
        None => return,
    };
    let dynstr_sec = {
        let link_raw = ef.sections[di].link;
        let li = map_link(ef, bias, link_raw);
        if li != usize::MAX && li < ef.sections.len() {
            ef.sections[li].data.clone()
        } else if let Some(s) = ef.sections.iter().find(|x| x.name == ".dynstr") {
            s.data.clone()
        } else {
            Vec::new()
        }
    };
    let data = ef.sections[di].data.clone();
    let entsize = ef.sections[di].entsize as usize;
    let esz = if entsize != 0 { entsize } else if ef.is64 { 24 } else { 16 };
    if esz == 0 {
        return;
    }
    let mut off = 0usize;
    while off + esz <= data.len() {
        let (noff, info, other, shndx, value, size) = if ef.is64 {
            (
                rd32(&data, off) as usize,
                data[off + 4],
                data[off + 5],
                rd16(&data, off + 6) as u16,
                rd64(&data, off + 8),
                rd64(&data, off + 16),
            )
        } else {
            (
                rd32(&data, off) as usize,
                data[off + 12],
                data[off + 13],
                rd16(&data, off + 14) as u16,
                rd32(&data, off + 4),
                rd32(&data, off + 8),
            )
        };
        let name = cstr(&dynstr_sec, noff);
        ef.symbols.push(ElfSymbol { name, info, other, shndx, value, size });
        off += esz;
    }
}

pub(crate) fn extract_soname(ef: &ElfFile, bias: usize) -> Option<String> {
    let dynsec = ef.sections.iter().find(|s| s.name == ".dynamic")?;
    let strdata: Vec<u8> = {
        let li = map_link(ef, bias, dynsec.link);
        if li != usize::MAX && li < ef.sections.len() && !ef.sections[li].data.is_empty() {
            ef.sections[li].data.clone()
        } else if let Some(s) = ef.sections.iter().find(|x| x.name == ".dynstr") {
            s.data.clone()
        } else {
            return None;
        }
    };
    let data = &dynsec.data;
    let esz = if ef.is64 { 16 } else { 8 };
    if esz == 0 {
        return None;
    }
    let mut off = 0usize;
    while off + esz <= data.len() {
        let (tag, val) = if ef.is64 {
            (rd64(data, off) as i64, rd64(data, off + 8))
        } else {
            (rd32(data, off) as u32 as i32 as i64, rd32(data, off + 4))
        };
        if tag == 14 {
            let s = cstr(&strdata, val as usize);
            if !s.is_empty() {
                return Some(s);
            }
        }
        if tag == 0 {
            break;
        }
        off += esz;
    }
    None
}

#[cfg(test)]
mod tests;

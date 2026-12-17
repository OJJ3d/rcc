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
}

impl Default for LinkOpts {
    fn default() -> Self {
        Self { entry: "_start".to_string(), shared: false, pie: false, strip: false, gc_sections: false, image_base: None, needed: Vec::new() }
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

pub fn referenced_undefined(objects: &[ElfFile]) -> Vec<String> {
    let mut defined: HashSet<String> = HashSet::new();
    let mut out: Vec<String> = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();
    for ef in objects {
        for s in &ef.symbols {
            if !s.name.is_empty() && s.bind() != STB_LOCAL && s.shndx != 0 {
                defined.insert(s.name.clone());
            }
        }
    }
    for ef in objects {
        for s in &ef.symbols {
            if !s.name.is_empty()
                && s.bind() == STB_GLOBAL
                && s.shndx == 0
                && !defined.contains(&s.name)
                && seen.insert(s.name.clone())
            {
                out.push(s.name.clone());
            }
        }
    }
    out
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
    name: String,
    size: u64,
    align: u64,
    off: u64,
}

#[derive(Clone, Debug)]
struct CommonAlloc {
    size: u64,
    align: u64,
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
    bias: usize,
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
    pie: bool,
    strip: bool,
    gc_sections: bool,
    image_base: Option<u64>,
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
}

impl Linker {
    fn new(objects: &[Vec<u8>], archives: &[Vec<u8>], shared_libs: &[Vec<u8>], opts: &LinkOpts) -> Result<Self, String> {
        // Parse shared libraries first (arch may come from them).
        let mut shared: Vec<SharedLib> = Vec::new();
        for (i, b) in shared_libs.iter().enumerate() {
            let mut ef = crate::elf::parse_elf(b).map_err(|e| format!("shared library {}: {}", i, e))?;
            let bias = file_bias(&ef);
            // Augment with manually parsed .dynsym if the parser gave no
            // defined globals (e.g. stripped system libraries).
            augment_dynsym(&mut ef, bias);
            let soname = extract_soname(&ef, bias);
            let all_versions = shared_symbol_versions(&ef);
            let versions: HashMap<String, String> = all_versions.iter()
                .filter_map(|(n, v)| v.as_ref().map(|vv| (n.clone(), vv.clone())))
                .collect();
            let mut defs: HashMap<String, ElfSymbol> = HashMap::new();
            for s in &ef.symbols {
                if !s.name.is_empty() && s.bind() != STB_LOCAL && s.shndx != 0 {
                    // Compat-only (@) versions must not satisfy unversioned refs.
                    if matches!(all_versions.get(&s.name), Some(None)) { continue; }
                    defs.entry(s.name.clone()).or_insert_with(|| s.clone());
                }
            }
            shared.push(SharedLib { ef, bias, soname, defs, versions });
        }

        let mut objs: Vec<InObj> = Vec::new();
        let mut pending_shared: Vec<Vec<u8>> = Vec::new();
        for (i, b) in objects.iter().enumerate() {
            let ef = crate::elf::parse_elf(b).map_err(|e| format!("object {}: {}", i, e))?;
            if ef.ty == ET_DYN {
                pending_shared.push(b.clone());
                continue;
            }
            if ef.ty != 1 {
                return Err(format!("object {}: unsupported ELF type {} (expected ET_REL)", i, ef.ty));
            }
            let bias = file_bias(&ef);
            objs.push(InObj { ef, bias });
        }
        for b in &pending_shared {
            let mut ef = crate::elf::parse_elf(b).map_err(|e| format!("shared library: {}", e))?;
            let bias = file_bias(&ef);
            augment_dynsym(&mut ef, bias);
            let soname = extract_soname(&ef, bias);
            let all_versions = shared_symbol_versions(&ef);
            let versions: HashMap<String, String> = all_versions.iter()
                .filter_map(|(n, v)| v.as_ref().map(|vv| (n.clone(), vv.clone())))
                .collect();
            let mut defs: HashMap<String, ElfSymbol> = HashMap::new();
            for s in &ef.symbols {
                if !s.name.is_empty() && s.bind() != STB_LOCAL && s.shndx != 0 {
                    // Compat-only (@) versions must not satisfy unversioned refs.
                    if matches!(all_versions.get(&s.name), Some(None)) { continue; }
                    defs.entry(s.name.clone()).or_insert_with(|| s.clone());
                }
            }
            shared.push(SharedLib { ef, bias, soname, defs, versions });
        }

        if objs.is_empty() && shared_libs.is_empty() && pending_shared.is_empty() && archives.is_empty() {
            return Err("no input objects".to_string());
        }

        // Architecture from first regular object, else first pulled/shared input.
        let (is64, machine) = if let Some(o) = objs.first() {
            (o.ef.is64, o.ef.machine)
        } else if let Some(s) = shared.first() {
            (s.ef.is64, s.ef.machine)
        } else {
            (true, EM_X86_64)
        };
        if machine != EM_X86_64 && machine != EM_386 && machine != EM_AARCH64 && machine != EM_RISCV {
            return Err(format!("unsupported machine {} (expected x86-64, i386, aarch64, or riscv64)", machine));
        }
        if matches!(machine, EM_AARCH64 | EM_RISCV) && !is64 {
            return Err(format!("machine {} requires 64-bit ELF", machine));
        }
        for o in &objs {
            if o.ef.is64 != is64 || o.ef.machine != machine {
                return Err(format!("input architecture mismatch: object is {}-bit/machine {}, expected {}-bit/machine {}", if o.ef.is64 { 64 } else { 32 }, o.ef.machine, if is64 { 64 } else { 32 }, machine));
            }
        }
        for s in &shared {
            if s.ef.is64 != is64 || s.ef.machine != machine {
                return Err(format!("shared library architecture mismatch: {}-bit/machine {}, expected {}-bit/machine {}", if s.ef.is64 { 64 } else { 32 }, s.ef.machine, if is64 { 64 } else { 32 }, machine));
            }
        }

        let et_dyn = opts.shared || opts.pie;
        let dynamic_out = opts.shared || opts.pie || !shared.is_empty() || !opts.needed.is_empty();
        let bias_out = if et_dyn {
            opts.image_base.unwrap_or(0)
        } else {
            opts.image_base.unwrap_or(0x400000)
        };

        // Parse archives.
        let mut arch_members: Vec<Vec<(usize, ElfFile)>> = Vec::new();
        for (ai, ab) in archives.iter().enumerate() {
            let members = crate::elf::parse_ar(ab).map_err(|e| format!("archive {}: {}", ai, e))?;
            let mut v: Vec<(usize, ElfFile)> = Vec::new();
            for (mi, m) in members.iter().enumerate() {
                let name = m.name.trim_end_matches('/');
                if name == "/" || name == "//" || name.is_empty() {
                    continue;
                }
                if let Ok(ef) = crate::elf::parse_elf(&m.data) {
                    if ef.ty == 1 && ef.is64 == is64 && ef.machine == machine {
                        v.push((mi, ef));
                    }
                }
            }
            arch_members.push(v);
        }

        let mut lk = Linker {
            entry: opts.entry.clone(),
            shared_out: opts.shared,
            pie: opts.pie,
            strip: opts.strip,
            gc_sections: opts.gc_sections,
            image_base: opts.image_base,
            needed_opt: opts.needed.clone(),
            is64,
            machine,
            objs,
            shared,
            globals: HashMap::new(),
            gorder: Vec::new(),
            multi_errors: Vec::new(),
            kept: HashSet::new(),
            out_secs: Vec::new(),
            sec_map: HashMap::new(),
            got_entries: Vec::new(),
            got_map: HashMap::new(),
            gd_map: HashMap::new(),
            desc_map: HashMap::new(),
            plt_entries: Vec::new(),
            plt_map: HashMap::new(),
            copies: Vec::new(),
            copy_map: HashMap::new(),
            dyn_plans: Vec::new(),
            iplt_plans: Vec::new(),
            dynsyms: Vec::new(),
            verneed_bytes: Vec::new(),
            versym_vals: Vec::new(),
            verneed_count: 0,
            dyn_map: HashMap::new(),
            dynstr: StrTab::new(),
            global_common: HashMap::new(),
            local_common: HashMap::new(),
            synth_values: HashMap::new(),
            need_got_base: false,
            got_table_ref: false,
            scan_errors: Vec::new(),
            dynamic_out,
            et_dyn,
            bias_out,
            header_size: 0,
            phnum: 0,
            loads: Vec::new(),
            tls_total: 0,
            tls_start: None,
            dyn_relocs: Vec::new(),
            iplt_relocs: Vec::new(),
            text_rel: false,
            needed_names: Vec::new(),
            needed_offsets: Vec::new(),
        };
        lk.pull_archives(&arch_members);
        if lk.objs.is_empty() {
            return Err("no input objects".to_string());
        }
        Ok(lk)
    }

    fn run(&mut self) -> Result<Vec<u8>, String> {
        self.build_globals();
        if !self.multi_errors.is_empty() {
            let mut v: Vec<String> = self.multi_errors.iter().take(20).cloned().collect();
            if self.multi_errors.len() > 20 {
                v.push(format!("... and {} more", self.multi_errors.len() - 20));
            }
            return Err(v.join("\n"));
        }
        self.apply_synths();
        self.check_undefined()?;
        self.compute_kept();
        self.build_out_secs();
        self.preregister_exports();
        self.scan_relocs();
        if !self.scan_errors.is_empty() {
            let mut v: Vec<String> = self.scan_errors.iter().take(20).cloned().collect();
            if self.scan_errors.len() > 20 {
                v.push(format!("... and {} more errors", self.scan_errors.len() - 20));
            }
            return Err(v.join("\n"));
        }
        self.create_synthetics();
        self.layout();
        self.post_layout_synths();
        self.apply_relocs()?;
        self.build_dynamic_sections()?;
        self.finish()
    }

    // ----- archives -----

    fn pull_archives(&mut self, arch_members: &[Vec<(usize, ElfFile)>]) {
        if arch_members.iter().all(|a| a.is_empty()) {
            return;
        }
        let mut pulled: HashSet<(usize, usize)> = HashSet::new();
        loop {
            let mut progress = false;
            for (ai, members) in arch_members.iter().enumerate() {
                for (mi, mem) in members.iter() {
                    if pulled.contains(&(ai, *mi)) {
                        continue;
                    }
                    // Current undefined / common sets over included objects.
                    let (want_strong, want_any) = self.current_wants();
                    let mut take = false;
                    for s in &mem.symbols {
                        if s.name.is_empty() || s.bind() == STB_LOCAL || s.shndx == 0 {
                            continue;
                        }
                        if want_strong.contains(&s.name) {
                            take = true;
                            break;
                        }
                        if want_any.contains(&s.name) && s.bind() == STB_GLOBAL && s.shndx != SHN_COMMON {
                            take = true;
                            break;
                        }
                    }
                    if take {
                        pulled.insert((ai, *mi));
                        let bias = file_bias(mem);
                        self.objs.push(InObj { ef: mem.clone(), bias });
                        progress = true;
                    }
                }
            }
            if !progress {
                break;
            }
        }
    }

    fn current_wants(&self) -> (HashSet<String>, HashSet<String>) {
        let mut defined: HashSet<String> = HashSet::new();
        for s in &self.shared {
            for n in s.defs.keys() {
                defined.insert(n.clone());
            }
        }
        let mut strong: HashSet<String> = HashSet::new();
        let mut any: HashSet<String> = HashSet::new();
        let mut commons: HashSet<String> = HashSet::new();
        for o in &self.objs {
            for s in &o.ef.symbols {
                if s.name.is_empty() || s.bind() == STB_LOCAL {
                    continue;
                }
                if s.shndx == SHN_COMMON {
                    commons.insert(s.name.clone());
                } else if s.shndx != 0 {
                    defined.insert(s.name.clone());
                }
            }
        }
        for o in &self.objs {
            for s in &o.ef.symbols {
                if s.name.is_empty() || s.shndx != 0 || defined.contains(&s.name) {
                    continue;
                }
                if s.bind() == STB_GLOBAL {
                    strong.insert(s.name.clone());
                }
            }
        }
        for c in &commons {
            if !defined.contains(c) {
                any.insert(c.clone());
            }
        }
        for s in strong.iter() {
            any.insert(s.clone());
        }
        if !self.shared_out && !defined.contains(&self.entry) {
            strong.insert(self.entry.clone());
            any.insert(self.entry.clone());
        }
        (strong, any)
    }

    // ----- global resolution -----

    fn build_globals(&mut self) {
        let (g, order, errs) = build_globals_map(&self.objs, &self.shared);
        self.globals = g;
        self.gorder = order;
        self.multi_errors = errs;
    }

    fn apply_synths(&mut self) {
        let names: Vec<String> = self.gorder.clone();
        for name in names {
            let is_undef = matches!(self.globals.get(&name), Some(GKind::Undef { .. }));
            if is_undef && is_synth_candidate(&name, &self.objs) {
                self.globals.insert(name.clone(), GKind::Synth);
            }
        }
        if self.globals.contains_key("_GLOBAL_OFFSET_TABLE_") {
            self.got_table_ref = true;
        }
    }

    fn check_undefined(&self) -> Result<(), String> {
        let mut undef: Vec<String> = Vec::new();
        for name in &self.gorder {
            if let Some(GKind::Undef { bind, .. }) = self.globals.get(name) {
                if *bind == STB_GLOBAL {
                    undef.push(name.clone());
                }
            }
        }
        if !self.shared_out {
            // Entry must resolve.
            let entry_ok = match self.globals.get(&self.entry) {
                Some(GKind::Def { .. }) | Some(GKind::Common { .. }) | Some(GKind::Synth) => true,
                _ => false,
            };
            if !entry_ok {
                if undef.is_empty() {
                    return Err(format!("cannot find entry symbol `{}`", self.entry));
                }
                let mut msg = format!("cannot find entry symbol `{}`; undefined symbol(s): {}", self.entry, undef.iter().take(20).cloned().collect::<Vec<_>>().join(", "));
                if undef.len() > 20 {
                    msg.push_str(&format!(" (and {} more)", undef.len() - 20));
                }
                return Err(msg);
            }
        }
        if !self.shared_out && !undef.is_empty() {
            let mut v: Vec<String> = undef.iter().take(20).cloned().collect();
            let mut msg = format!("undefined symbol(s): {}", v.join(", "));
            if undef.len() > 20 {
                msg.push_str(&format!(" (and {} more)", undef.len() - 20));
            }
            let _ = &mut v;
            return Err(msg);
        }
        Ok(())
    }

    // ----- symbol helpers -----

    fn sym(&self, oid: usize, symi: usize) -> Option<&ElfSymbol> {
        self.objs.get(oid).and_then(|o| o.ef.symbols.get(symi))
    }

    fn def_sec_vec(&self, oid: usize, symi: usize) -> Option<usize> {
        let o = self.objs.get(oid)?;
        let s = o.ef.symbols.get(symi)?;
        if s.shndx == SHN_ABS || s.shndx == 0 || s.shndx == SHN_COMMON {
            return None;
        }
        map_sec(o.bias, o.ef.sections.len(), s.shndx as usize)
    }

    fn sec_of(&self, oid: usize, vec_idx: usize) -> Option<&crate::elf::ElfSection> {
        self.objs.get(oid).and_then(|o| o.ef.sections.get(vec_idx))
    }

    fn global_def_id(name: &str) -> SymId {
        SymId::Global(name.to_string())
    }

    fn derive_sym_id(&self, oid: usize, symi: usize) -> SymId {
        let s = match self.sym(oid, symi) {
            Some(s) => s,
            None => return SymId::Abs(0),
        };
        if s.bind() == STB_LOCAL {
            if s.ty() == STT_SECTION {
                let o = &self.objs[oid];
                let sec = map_sec(o.bias, o.ef.sections.len(), s.shndx as usize).unwrap_or(0);
                return SymId::Section(oid, sec);
            }
            if s.shndx == SHN_COMMON {
                return SymId::LocalCommon(oid, symi);
            }
            if s.shndx == SHN_ABS {
                return SymId::Abs(s.value);
            }
            if s.shndx == 0 {
                return SymId::Abs(0);
            }
            return SymId::Local(oid, symi);
        }
        if s.name.is_empty() {
            SymId::Abs(s.value)
        } else {
            SymId::Global(s.name.clone())
        }
    }

    fn class_of(&self, id: &SymId) -> SymClass {
        let mut c = SymClass::default();
        match id {
            SymId::Abs(_) => {
                c.defined = true;
                c.ty = STT_NOTYPE;
            }
            SymId::Section(oid, sec) => {
                c.defined = true;
                c.ty = STT_SECTION;
                if let Some(s) = self.sec_of(*oid, *sec) {
                    c.tls = s.flags & SHF_TLS != 0;
                }
            }
            SymId::Local(oid, symi) => {
                c.defined = true;
                if let Some(s) = self.sym(*oid, *symi) {
                    c.ty = s.ty();
                    c.size = s.size;
                    c.tls = s.ty() == STT_TLS;
                    if s.ty() == STT_GNU_IFUNC {
                        c.ifunc_local = true;
                    }
                }
            }
            SymId::LocalCommon(oid, symi) => {
                c.defined = true;
                if let Some(s) = self.sym(*oid, *symi) {
                    c.ty = s.ty();
                    c.size = s.size;
                    c.tls = s.ty() == STT_TLS;
                }
            }
            SymId::Global(name) => {
                if self.copy_map.contains_key(name) {
                    c.copy = true;
                }
                match self.globals.get(name) {
                    Some(GKind::Def { oid, symi }) => {
                        c.defined = true;
                        if let Some(s) = self.sym(*oid, *symi) {
                            c.ty = s.ty();
                            c.size = s.size;
                            c.tls = s.ty() == STT_TLS;
                            if s.ty() == STT_GNU_IFUNC {
                                c.ifunc_local = true;
                            }
                        }
                    }
                    Some(GKind::Common { oid, symi, size, .. }) => {
                        c.defined = true;
                        c.size = *size;
                        c.ty = self.sym(*oid, *symi).map(|s| s.ty()).unwrap_or(STT_OBJECT);
                        c.tls = c.ty == STT_TLS;
                    }
                    Some(GKind::Shared { sym, .. }) => {
                        c.external_dyn = true;
                        c.ty = sym.ty();
                        c.size = sym.size;
                        c.tls = sym.ty() == STT_TLS;
                    }
                    Some(GKind::Undef { bind, ty, size, .. }) => {
                        c.ty = *ty;
                        c.size = *size;
                        c.tls = *ty == STT_TLS;
                        if *bind == STB_WEAK {
                            c.weak_undef = true;
                            if self.dynamic_out {
                                c.external_dyn = true;
                            }
                        } else {
                            c.weak_undef = false;
                            if self.dynamic_out {
                                c.external_dyn = true;
                            }
                        }
                    }
                    Some(GKind::Synth) => {
                        c.defined = true;
                    }
                    None => {
                        c.weak_undef = true;
                    }
                }
            }
        }
        c
    }

    fn is_preemptible(&self, id: &SymId) -> bool {
        if let SymId::Global(name) = id {
            match self.globals.get(name) {
                Some(GKind::Def { oid, symi }) => match self.sym(*oid, *symi) {
                    Some(s) => (s.bind() == STB_GLOBAL || s.bind() == STB_WEAK) && (s.other & 3) == 0,
                    None => false,
                },
                Some(GKind::Common { oid, symi, .. }) => match self.sym(*oid, *symi) {
                    Some(s) => (s.bind() == STB_GLOBAL || s.bind() == STB_WEAK) && (s.other & 3) == 0,
                    None => false,
                },
                _ => false,
            }
        } else {
            false
        }
    }

    fn exported_dyn(&self, id: &SymId) -> bool {
        if let SymId::Global(name) = id {
            if !self.dyn_map.contains_key(name) {
                return false;
            }
            matches!(
                self.globals.get(name),
                Some(GKind::Def { .. }) | Some(GKind::Common { .. })
            )
        } else {
            false
        }
    }

    // ----- GC -----

    fn candidate_secs(&self, oid: usize) -> Vec<usize> {
        let o = &self.objs[oid];
        let mut v = Vec::new();
        for (i, s) in o.ef.sections.iter().enumerate() {
            if s.flags & SHF_ALLOC != 0 && s.ty != 0 {
                v.push(i);
            }
        }
        v
    }

    fn compute_kept(&mut self) {
        let mut all: HashSet<(usize, usize)> = HashSet::new();
        for oid in 0..self.objs.len() {
            for sec in self.candidate_secs(oid) {
                all.insert((oid, sec));
            }
        }
        if !self.gc_sections {
            self.kept = all;
            return;
        }
        let mut roots: HashSet<(usize, usize)> = HashSet::new();
        // Name roots.
        for oid in 0..self.objs.len() {
            for sec in self.candidate_secs(oid) {
                if let Some(s) = self.sec_of(oid, sec) {
                    if is_keep_name(&s.name) {
                        roots.insert((oid, sec));
                    }
                }
            }
        }
        if self.dynamic_out {
            // Exported globals are roots.
            for name in &self.gorder {
                if let Some(GKind::Def { oid, symi }) = self.globals.get(name) {
                    if let Some(sec) = self.def_sec_vec(*oid, *symi) {
                        roots.insert((*oid, sec));
                    }
                }
            }
        } else if let Some(GKind::Def { oid, symi }) = self.globals.get(&self.entry).cloned() {
            if let Some(sec) = self.def_sec_vec(oid, symi) {
                roots.insert((oid, sec));
            }
        }
        if roots.is_empty() {
            self.kept = all;
            return;
        }
        let mut marked: HashSet<(usize, usize)> = roots.clone();
        let mut work: Vec<(usize, usize)> = roots.into_iter().collect();
        while let Some((oid, sec)) = work.pop() {
            let relocs: Vec<usize> = {
                let o = &self.objs[oid];
                o.ef
                    .relocs
                    .iter()
                    .enumerate()
                    .filter(|(_, r)| map_sec(o.bias, o.ef.sections.len(), r.section) == Some(sec))
                    .map(|(i, _)| i)
                    .collect()
            };
            for ri in relocs {
                let (target_oid, target_sec) = {
                    let o = &self.objs[oid];
                    let r = &o.ef.relocs[ri];
                    let s = match o.ef.symbols.get(r.sym) {
                        Some(s) => s,
                        None => continue,
                    };
                    if s.bind() == STB_LOCAL {
                        if s.ty() == STT_SECTION {
                            match map_sec(o.bias, o.ef.sections.len(), s.shndx as usize) {
                                Some(ts) => (oid, ts),
                                None => continue,
                            }
                        } else if s.shndx != 0 && s.shndx != SHN_ABS && s.shndx != SHN_COMMON {
                            match map_sec(o.bias, o.ef.sections.len(), s.shndx as usize) {
                                Some(ts) => (oid, ts),
                                None => continue,
                            }
                        } else {
                            continue;
                        }
                    } else if s.name.is_empty() {
                        continue;
                    } else {
                        match self.globals.get(&s.name) {
                            Some(GKind::Def { oid: doid, symi: dsymi }) => {
                                match self.def_sec_vec(*doid, *dsymi) {
                                    Some(ts) => (*doid, ts),
                                    None => continue,
                                }
                            }
                            _ => continue,
                        }
                    }
                };
                let key = (target_oid, target_sec);
                if all.contains(&key) && marked.insert(key) {
                    work.push(key);
                }
            }
        }
        self.kept = marked;
    }

    // ----- output sections from inputs -----

    fn build_out_secs(&mut self) {
        let word = if self.is64 { 8 } else { 4 } as u64;
        let mut merged_idx: HashMap<&'static str, usize> = HashMap::new();
        for oid in 0..self.objs.len() {
            for sec in self.candidate_secs(oid) {
                if !self.kept.contains(&(oid, sec)) {
                    continue;
                }
                let (name, ty, flags, align, entsize, data, is_tls) = {
                    let s = self.sec_of(oid, sec).unwrap();
                    (
                        s.name.clone(),
                        s.ty,
                        s.flags & !SHF_GROUP,
                        if s.align == 0 { 1 } else { s.align },
                        s.entsize,
                        s.data.clone(),
                        s.flags & SHF_TLS != 0,
                    )
                };
                if let Some(stem) = is_array_stem(&name) {
                    let out_idx = *merged_idx.entry(stem).or_insert_with(|| {
                        let ty = match stem {
                            ".init_array" => SHT_INIT_ARRAY,
                            ".preinit_array" => SHT_PREINIT_ARRAY,
                            ".fini_array" => SHT_FINI_ARRAY,
                            _ => ty,
                        };
                        let (mflags, mgroup) = if stem == ".init" || stem == ".fini" {
                            (SHF_ALLOC | SHF_EXECINSTR, Group::Rx)
                        } else {
                            (SHF_ALLOC | SHF_WRITE, Group::Rw)
                        };
                        self.out_secs.push(OutSec {
                            name: stem.to_string(),
                            ty,
                            flags: mflags,
                            align: 1,
                            entsize: if matches!(ty, SHT_INIT_ARRAY | SHT_FINI_ARRAY | SHT_PREINIT_ARRAY) { word } else { entsize },
                            data: Vec::new(),
                            group: mgroup,
                            rank: 0,
                            kind: SecKind::Merged,
                            is_tls: false,
                            link: 0,
                            info: 0,
                            addr: 0,
                            offset: 0,
                        });
                        self.out_secs.len() - 1
                    });
                    let out = &mut self.out_secs[out_idx];
                    if align > out.align {
                        out.align = align;
                    }
                    let cur = out.data.len() as u64;
                    let chunk_align = if stem == ".init" || stem == ".fini" { 1 } else { align };
                    let chunk = align_up(cur, chunk_align);
                    out.data.resize(chunk as usize, 0);
                    out.data.extend_from_slice(&data);
                    self.sec_map.insert((oid, sec), (out_idx, chunk));
                    continue;
                }
                let group = if is_tls {
                    Group::Rw
                } else if flags & SHF_EXECINSTR != 0 {
                    Group::Rx
                } else if flags & SHF_WRITE != 0 {
                    Group::Rw
                } else {
                    Group::R
                };
                let out_idx = self.out_secs.len();
                self.out_secs.push(OutSec {
                    name,
                    ty,
                    flags,
                    align,
                    entsize,
                    data,
                    group,
                    rank: 0,
                    kind: SecKind::Input,
                    is_tls,
                    link: 0,
                    info: 0,
                    addr: 0,
                    offset: 0,
                });
                self.sec_map.insert((oid, sec), (out_idx, 0));
            }
        }
    }

    // ----- dynsym registration -----

    fn register_dyn(&mut self, name: &str) -> usize {
        if let Some(&i) = self.dyn_map.get(name) {
            return i;
        }
        let src = match self.globals.get(name) {
            Some(GKind::Def { oid, symi }) => DynSrc::Defined { oid: *oid, symi: *symi },
            Some(GKind::Common { .. }) => DynSrc::Common { name: name.to_string() },
            Some(GKind::Shared { sym, .. }) => DynSrc::External(sym.clone()),
            Some(GKind::Undef { bind, ty, other, size }) => DynSrc::Undef {
                bind: *bind,
                ty: *ty,
                other: *other,
                size: *size,
            },
            _ => DynSrc::Undef { bind: STB_GLOBAL, ty: STT_NOTYPE, other: 0, size: 0 },
        };
        self.dynstr.add(name);
        let version = match self.globals.get(name) {
            Some(GKind::Shared { lib, .. }) => {
                let li = *lib;
                self.shared.get(li).and_then(|sl| {
                    sl.versions.get(name).and_then(|ver| {
                        sl.soname.as_ref().map(|so| (ver.clone(), so.clone()))
                    })
                })
            }
            _ => None,
        };
        let idx = self.dynsyms.len() + 1; // +1 for null entry
        self.dynsyms.push(DynSymEntry { name: name.to_string(), src, version });
        self.dyn_map.insert(name.to_string(), idx);
        idx
    }

    fn preregister_exports(&mut self) {
        if !self.dynamic_out {
            return;
        }
        let names = self.gorder.clone();
        for name in names {
            let export = match self.globals.get(&name) {
                Some(GKind::Def { oid, symi }) => {
                    let s = self.sym(*oid, *symi).cloned();
                    match s {
                        Some(s) => {
                            let vis = s.other & 3;
                            vis == 0 || vis == 3
                        }
                        None => false,
                    }
                }
                Some(GKind::Common { oid, symi, .. }) => {
                    let s = self.sym(*oid, *symi).cloned();
                    match s {
                        Some(s) => {
                            let vis = s.other & 3;
                            vis == 0 || vis == 3
                        }
                        None => false,
                    }
                }
                _ => false,
            };
            if export {
                self.register_dyn(&name);
            }
        }
    }

    // ----- GOT/PLT/copy allocation + plans -----

    fn push_dyn(&mut self, loc: DynLoc, ty: u32, sym: SymExpr, addend: AddExpr, jmp: bool) {
        self.dyn_plans.push(DynPlan { loc, ty, sym, addend, jmp });
    }

    fn dyn_types(&self) -> (u32, u32, u32, u32, u32, u32) {
        // (glob_dat, jump_slot, relative, copy, irelative, tpoff_dyn)
        if self.is64 {
            (6, 7, 8, 5, 37, 18)
        } else {
            (6, 7, 8, 5, 42, 37)
        }
    }
    fn dtp_types(&self) -> (u32, u32) {
        if self.is64 { (16, 17) } else { (35, 36) }
    }

    fn plan_got_entry(&mut self, idx: usize) {
        let (entry_id, kind, addend) = {
            let e = &self.got_entries[idx];
            (e.id.clone(), e.kind, e.addend)
        };
        let cls = self.class_of(&entry_id);
        let (glob_dat, _, relative, _, irelative, tpoff_dyn) = self.dyn_types();
        let (dtpmod, dtpoff) = self.dtp_types();
        let loc = DynLoc::Got(idx);
        if cls.copy && kind == GotKind::Normal {
            return;
        }
        match kind {
            GotKind::Normal => {
                if cls.ifunc_local {
                    if self.dynamic_out {
                        self.push_dyn(loc, irelative, SymExpr::Zero, AddExpr::IdPlus(entry_id.clone(), addend), false);
                    } else {
                        self.iplt_plans.push(IpltPlan { loc, target: entry_id.clone(), addend });
                    }
                } else if cls.external_dyn {
                    if let SymId::Global(n) = &entry_id {
                        let n = n.clone();
                        self.register_dyn(&n);
                        self.push_dyn(loc, glob_dat, SymExpr::Dyn(n), AddExpr::Const(0), false);
                    }
                } else if self.shared_out && cls.defined && self.is_preemptible(&entry_id) {
                    // Defined default-visibility global in a shared lib is
                    // preemptible: the loader must resolve through the
                    // global scope (e.g. an executable's COPY of the symbol).
                    if let SymId::Global(n) = &entry_id {
                        let n = n.clone();
                        self.register_dyn(&n);
                        self.push_dyn(loc, glob_dat, SymExpr::Dyn(n), AddExpr::Const(0), false);
                    }
                } else if self.et_dyn && cls.defined {
                    self.push_dyn(loc, relative, SymExpr::Zero, AddExpr::IdPlus(entry_id.clone(), addend), false);
                }
            }
            GotKind::TlsIe => {
                if cls.external_dyn {
                    if let SymId::Global(n) = &entry_id {
                        let n = n.clone();
                        self.register_dyn(&n);
                        self.push_dyn(loc, tpoff_dyn, SymExpr::Dyn(n), AddExpr::Const(addend), false);
                    }
                } else if self.shared_out && cls.defined {
                    let add = if self.exported_dyn(&entry_id) {
                        AddExpr::Const(addend)
                    } else {
                        AddExpr::TlsOff(entry_id.clone(), addend)
                    };
                    self.push_dyn(loc, tpoff_dyn, SymExpr::Id(entry_id.clone()), add, false);
                }
            }
            GotKind::GdMod => {
                if self.et_dyn {
                    let sym = if cls.external_dyn {
                        if let SymId::Global(n) = &entry_id {
                            SymExpr::Dyn(n.clone())
                        } else {
                            SymExpr::Zero
                        }
                    } else {
                        SymExpr::Zero
                    };
                    if cls.external_dyn {
                        if let SymId::Global(n) = &entry_id {
                            let n = n.clone();
                            self.register_dyn(&n);
                        }
                    }
                    self.push_dyn(loc, dtpmod, sym, AddExpr::Const(0), false);
                }
            }
            GotKind::GdOff => {
                if self.et_dyn {
                    let (sym, add) = if cls.external_dyn {
                        if let SymId::Global(n) = &entry_id {
                            let n = n.clone();
                            self.register_dyn(&n);
                            (SymExpr::Dyn(n), AddExpr::Const(addend))
                        } else {
                            (SymExpr::Zero, AddExpr::Const(addend))
                        }
                    } else if self.exported_dyn(&entry_id) {
                        (SymExpr::Id(entry_id.clone()), AddExpr::Const(addend))
                    } else {
                        (SymExpr::Id(entry_id.clone()), AddExpr::TlsOff(entry_id.clone(), addend))
                    };
                    self.push_dyn(loc, dtpoff, sym, add, false);
                }
            }
            GotKind::LdMod => {
                if self.et_dyn {
                    self.push_dyn(loc, dtpmod, SymExpr::Zero, AddExpr::Const(0), false);
                }
            }
            GotKind::LdOff => {
                if self.et_dyn {
                    self.push_dyn(loc, dtpoff, SymExpr::Zero, AddExpr::Const(0), false);
                }
            }
            GotKind::DescFirst => {
                if self.et_dyn {
                    let desc_ty = if self.is64 { 36 } else { 41 };
                    let (sym, add) = if cls.external_dyn {
                        if let SymId::Global(n) = &entry_id {
                            let n = n.clone();
                            self.register_dyn(&n);
                            (SymExpr::Dyn(n), AddExpr::Const(addend))
                        } else {
                            (SymExpr::Zero, AddExpr::Const(addend))
                        }
                    } else if self.exported_dyn(&entry_id) {
                        (SymExpr::Id(entry_id.clone()), AddExpr::Const(addend))
                    } else {
                        (SymExpr::Id(entry_id.clone()), AddExpr::TlsOff(entry_id.clone(), addend))
                    };
                    self.push_dyn(loc, desc_ty, sym, add, false);
                }
            }
            GotKind::DescSecond => {}
        }
    }

    fn norm_got_addend(&self, id: &SymId, raw: i64) -> i64 {
        // GOT-reloc addends carry the -4 PC-relative instruction bias on
        // x86-64 (the addend belongs to the field displacement formula, not
        // to the symbol value). Named symbols therefore contribute 0 to the
        // GOT entry content / dynamic-reloc addend; section symbols store
        // symoff-4, so +4 recovers the section offset. i386 GOT relocs have
        // no PC bias (GOT32/GD-push forms), so section addends pass through.
        if matches!(id, SymId::Section(..)) {
            if self.is64 {
                raw + 4
            } else {
                raw
            }
        } else {
            0
        }
    }

    fn alloc_got(&mut self, id: SymId, kind: GotKind, addend: i64) -> usize {
        let key_add = self.norm_got_addend(&id, addend);
        let stored_add = key_add;
        let key = (id.clone(), kind, key_add);
        if let Some(&i) = self.got_map.get(&key) {
            return i;
        }
        let idx = self.got_entries.len();
        self.got_entries.push(GotEntry { id, kind, addend: stored_add });
        self.got_map.insert(key, idx);
        self.plan_got_entry(idx);
        idx
    }

    fn alloc_gd_pair(&mut self, ld: bool, id: SymId, addend: i64) -> usize {
        let key = (id.clone(), ld);
        if let Some(&i) = self.gd_map.get(&key) {
            return i;
        }
        let first = self.got_entries.len();
        self.gd_map.insert(key, first);
        let (m, o) = if ld {
            (GotKind::LdMod, GotKind::LdOff)
        } else {
            (GotKind::GdMod, GotKind::GdOff)
        };
        self.alloc_got(id.clone(), m, 0);
        self.alloc_got(id, o, addend);
        first
    }

    fn alloc_desc_pair(&mut self, id: SymId, addend: i64) -> usize {
        if let Some(&i) = self.desc_map.get(&id) {
            return i;
        }
        let first = self.got_entries.len();
        self.desc_map.insert(id.clone(), first);
        self.alloc_got(id.clone(), GotKind::DescFirst, addend);
        self.alloc_got(id, GotKind::DescSecond, 0);
        first
    }

    fn alloc_plt(&mut self, id: SymId) -> usize {
        if let Some(&i) = self.plt_map.get(&id) {
            return i;
        }
        let cls = self.class_of(&id);
        let idx = self.plt_entries.len();
        self.plt_entries.push(PltEntry { id: id.clone(), ifunc: cls.ifunc_local });
        self.plt_map.insert(id.clone(), idx);
        let (_, jump_slot, relative, _, irelative, _) = self.dyn_types();
        if cls.ifunc_local {
            if self.dynamic_out {
                self.push_dyn(DynLoc::PltSlot(idx), irelative, SymExpr::Zero, AddExpr::IdPlus(id.clone(), 0), false);
            } else {
                self.iplt_plans.push(IpltPlan { loc: DynLoc::PltSlot(idx), target: id.clone(), addend: 0 });
            }
        } else if let SymId::Global(n) = &id {
            let n = n.clone();
            self.register_dyn(&n);
            self.push_dyn(DynLoc::PltSlot(idx), jump_slot, SymExpr::Dyn(n), AddExpr::Const(0), true);
        }
        if self.et_dyn && !self.is64 {
            self.push_dyn(
                DynLoc::PltField(idx, 2),
                relative,
                SymExpr::Zero,
                AddExpr::SlotAddr(idx),
                false,
            );
        }
        idx
    }

    fn alloc_copy(&mut self, name: &str) -> usize {
        if let Some(&i) = self.copy_map.get(name) {
            return i;
        }
        let (size, ty) = match self.globals.get(name) {
            Some(GKind::Shared { sym, .. }) => (sym.size, sym.ty()),
            _ => (0, STT_OBJECT),
        };
        let _ = ty;
        let size = if size == 0 { 8 } else { size };
        let align: u64 = if size >= 32 {
            32
        } else if size >= 16 {
            16
        } else if size >= 8 {
            8
        } else if size >= 4 {
            4
        } else if size >= 2 {
            2
        } else {
            1
        };
        let idx = self.copies.len();
        self.copies.push(CopyAlloc { name: name.to_string(), size, align, off: 0 });
        self.copy_map.insert(name.to_string(), idx);
        self.register_dyn(name);
        // GNU ld emits alias dynsyms for COPY slots (e.g. environ and
        // __environ share one slot) and points the COPY reloc at the
        // GLOBAL alias; a reloc against the weak alias alone resolves
        // to the exe's own defined entry and copies zeros.
        let mut reloc_name = name.to_string();
        if let Some(GKind::Shared { lib, sym }) = self.globals.get(name).cloned() {
            let mut aliases: Vec<(String, u8)> = Vec::new();
            if let Some(shared_lib) = self.shared.get(lib) {
                for (aname, s2) in &shared_lib.defs {
                    if aname != name && s2.value == sym.value && sym.value != 0 && !aname.is_empty() {
                        if matches!(self.globals.get(aname), Some(GKind::Shared { .. })) {
                            aliases.push((aname.clone(), s2.info >> 4));
                        }
                    }
                }
            }
            for (an, _bind) in &aliases {
                if !self.copy_map.contains_key(an) {
                    self.copy_map.insert(an.clone(), idx);
                }
                self.register_dyn(an);
            }
            if let Some((gname, _)) = aliases.iter().find(|(_, bind)| *bind == STB_GLOBAL) {
                reloc_name = gname.clone();
            }
        }
        let (_, _, _, copy_ty, _, _) = self.dyn_types();
        self.push_dyn(DynLoc::Copy(idx), copy_ty, SymExpr::Dyn(reloc_name), AddExpr::Const(0), false);
        idx
    }

    fn scan_error(&mut self, msg: String) {
        self.scan_errors.push(msg);
    }

    fn reloc_items(&self) -> Vec<(usize, usize, u64, u32, usize, i64)> {
        // (oid, target sec vec, offset, ty, symi, addend)
        // For REL relocations the parser reports addend 0; the real addend
        // lives in the target field. Extract it (sign-extended, width by type).
        fn field_addend(data: &[u8], off: u64, width: usize) -> i64 {
            let o = off as usize;
            if o + width > data.len() || width == 0 {
                return 0;
            }
            let mut v: u64 = 0;
            for i in 0..width {
                v |= (data[o + i] as u64) << (8 * i);
            }
            match width {
                1 => (v as u8 as i8) as i64,
                2 => (v as u16 as i16) as i64,
                4 => (v as u32 as i32) as i64,
                _ => v as i64,
            }
        }
        let mut v = Vec::new();
        for oid in 0..self.objs.len() {
            let o = &self.objs[oid];
            for r in &o.ef.relocs {
                if let Some(sec) = map_sec(o.bias, o.ef.sections.len(), r.section) {
                    if self.sec_map.contains_key(&(oid, sec)) {
                        let eff_a = if r.rela {
                            r.addend
                        } else {
                            let width = if o.ef.is64 {
                                match r.ty {
                                    1 | 24 => 8,
                                    12 | 13 => 2,
                                    14 | 15 => 1,
                                    _ => 4,
                                }
                            } else {
                                match r.ty {
                                    20 | 21 => 2,
                                    22 | 23 => 1,
                                    _ => 4,
                                }
                            };
                            field_addend(&o.ef.sections[sec].data, r.offset, width)
                        };
                        v.push((oid, sec, r.offset, r.ty, r.sym, eff_a));
                    }
                }
            }
        }
        v
    }

    fn scan_relocs(&mut self) {
        let items = self.reloc_items();
        // Pre-pass: COPY allocations (non-PIE dynamic exec, data symbols).
        if self.dynamic_out && !self.et_dyn {
            for itm in &items {
                let (oid, sec, _off, ty, symi, _a) = *itm;
                let _ = sec;
                let id = self.derive_sym_id(oid, symi);
                if let SymId::Global(name) = &id {
                    let is_absdata = if self.is64 {
                        matches!(ty, 1 | 10 | 11 | 2)
                    } else {
                        matches!(ty, 1 | 2)
                    };
                    if !is_absdata {
                        continue;
                    }
                    if let Some(GKind::Shared { sym, .. }) = self.globals.get(name).cloned() {
                        if sym.ty() != STT_FUNC && sym.ty() != STT_GNU_IFUNC {
                            let n = name.clone();
                            self.alloc_copy(&n);
                        }
                    }
                }
            }
        }

        for itm in &items {
            let (oid, sec, off, ty, symi, addend) = *itm;
            let id = self.derive_sym_id(oid, symi);
            let cls = self.class_of(&id);
            if !self.is64 {
                if matches!(ty, 3 | 43 | 9 | 10 | 15 | 16 | 18 | 19 | 24 | 28 | 33 | 39) {
                    self.need_got_base = true;
                }
            } else if self.machine == EM_X86_64 && matches!(ty, 25 | 26 | 29) {
                self.need_got_base = true;
            }
            if let SymId::Global(n) = &id {
                if n == "_GLOBAL_OFFSET_TABLE_" {
                    self.got_table_ref = true;
                    self.need_got_base = true;
                }
            }
            if self.dynamic_out {
                if let SymId::Global(n) = &id {
                    let n = n.clone();
                    let ext = matches!(self.globals.get(&n), Some(GKind::Shared { .. }) | Some(GKind::Undef { .. }));
                    if ext {
                        self.register_dyn(&n);
                    }
                }
            }
            let field_writable = {
                let (_, _) = (oid, sec);
                match self.sec_map.get(&(oid, sec)) {
                    Some(&(oi, _)) => self.out_secs[oi].flags & SHF_WRITE != 0,
                    None => false,
                }
            };
            if self.machine == EM_AARCH64 {
                self.scan_aarch64(oid, sec, off, ty, symi, addend, &id, &cls, field_writable);
            } else if self.machine == EM_RISCV {
                self.scan_riscv64(oid, sec, off, ty, symi, addend, &id, &cls, field_writable);
            } else if self.is64 {
                self.scan_x64(oid, sec, off, ty, symi, addend, &id, &cls, field_writable);
            } else {
                self.scan_i386(oid, sec, off, ty, symi, addend, &id, &cls, field_writable);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_aarch64(&mut self, oid: usize, sec: usize, off: u64, ty: u32, symi: usize, _a: i64, _id: &SymId, _cls: &SymClass, _field_writable: bool) {
        if self.dynamic_out {
            self.scan_error("dynamic linking for AArch64 is not implemented yet".to_string());
            return;
        }
        match ty {
            0 | 257..=272 | 273..=280 | 282..=286 | 299 => {}
            _ => self.scan_error_ctx(ty, oid, sec, symi),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_riscv64(&mut self, oid: usize, sec: usize, off: u64, ty: u32, symi: usize, _a: i64, _id: &SymId, _cls: &SymClass, _field_writable: bool) {
        if self.dynamic_out {
            self.scan_error("dynamic linking for RISC-V is not implemented yet".to_string());
            return;
        }
        match ty {
            0 | 1 | 2 | 16..=19 | 23..=28 | 33..=40 | 51 | 57 => {}
            _ => self.scan_error_ctx(ty, oid, sec, symi),
        }
    }

    fn abs_scan(&mut self, _oid: usize, _sec: usize, _off: u64, ty: u32, a: i64, id: &SymId, cls: &SymClass, field_writable: bool, loc: DynLoc) {
        if cls.copy {
            return;
        }
        if cls.external_dyn {
            if self.et_dyn {
                if ty == 1 {
                    if let SymId::Global(n) = id {
                        let n = n.clone();
                        self.register_dyn(&n);
                        self.push_dyn(loc.clone(), 1, SymExpr::Dyn(n), AddExpr::Const(a), false);
                    }
                } else {
                    self.scan_error(format!("unsupported absolute relocation type {} against dynamic symbol", ty));
                }
            } else if self.dynamic_out {
                // Non-PIE dynamic exec: COPY for data (pre-allocated), PLT addr
                // for funcs -- except R_X86_64_64 against a function (e.g.
                // function-pointer initializers), which GNU ld emits as a
                // dynamic R_X86_64_64 so ld.so fills in the libc address.
                if (cls.ty == STT_FUNC || cls.ty == STT_GNU_IFUNC) && ty == 1 {
                    if let SymId::Global(n) = id {
                        let n = n.clone();
                        self.register_dyn(&n);
                        self.push_dyn(loc.clone(), 1, SymExpr::Dyn(n), AddExpr::Const(a), false);
                    }
                } else if cls.ty == STT_FUNC || cls.ty == STT_GNU_IFUNC {
                    self.alloc_plt(id.clone());
                } else if let SymId::Global(n) = id {
                    let n = n.clone();
                    self.alloc_copy(&n);
                }
            }
            return;
        }
        if cls.ifunc_local {
            if self.dynamic_out {
                if field_writable {
                    let (_, _, _, _, irelative, _) = self.dyn_types();
                    self.push_dyn(loc.clone(), irelative, SymExpr::Zero, AddExpr::IdPlus(id.clone(), a), false);
                }
            } else if field_writable {
                self.iplt_plans.push(IpltPlan { loc: loc.clone(), target: id.clone(), addend: a });
            }
            return;
        }
        if self.shared_out && cls.defined && ty == 1 && self.is_preemptible(id) {
            if let SymId::Global(n) = id {
                let n = n.clone();
                self.register_dyn(&n);
                self.push_dyn(loc, 1, SymExpr::Dyn(n), AddExpr::Const(a), false);
            }
            return;
        }
        if self.et_dyn && cls.defined && ty == 1 {
            self.push_dyn(loc, 8, SymExpr::Zero, AddExpr::IdPlus(id.clone(), a), false);
        }
    }

    fn plt_scan(&mut self, id: &SymId, cls: &SymClass) {
        if cls.ifunc_local {
            self.alloc_plt(id.clone());
        } else if cls.external_dyn && !cls.copy {
            self.alloc_plt(id.clone());
        } else if cls.weak_undef && self.dynamic_out {
            self.alloc_plt(id.clone());
        }
    }

    fn irelative_scan(&mut self, oid: usize, sec: usize, off: u64, a: i64, id: &SymId, cls: &SymClass) {
        if cls.external_dyn && !cls.copy {
            self.scan_error("IRELATIVE relocation against external symbol is unsupported".to_string());
            return;
        }
        let loc = DynLoc::Field(oid, sec, off);
        if self.dynamic_out {
            let (_, _, _, _, irelative, _) = self.dyn_types();
            self.push_dyn(loc, irelative, SymExpr::Zero, AddExpr::IdPlus(id.clone(), a), false);
        } else {
            self.iplt_plans.push(IpltPlan { loc, target: id.clone(), addend: a });
        }
    }

    fn scan_error_ctx(&mut self, ty: u32, oid: usize, sec: usize, symi: usize) {
        let sname = self.sym(oid, symi).map(|s| s.name.clone()).unwrap_or_default();
        let secname = self.sec_of(oid, sec).map(|s| s.name.clone()).unwrap_or_default();
        self.scan_error(format!("unsupported relocation type {} against symbol `{}` in section `{}`", ty, sname, secname));
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_x64(&mut self, oid: usize, sec: usize, off: u64, ty: u32, symi: usize, a: i64, id: &SymId, cls: &SymClass, field_writable: bool) {
        match ty {
            0 | 35 => {}
            1 | 10 | 11 | 24 => {
                self.abs_scan(oid, sec, off, ty, a, id, cls, field_writable, DynLoc::Field(oid, sec, off));
            }
            2 => {
                if cls.external_dyn && !cls.copy {
                    if cls.ty == STT_FUNC || cls.ty == STT_GNU_IFUNC {
                        self.alloc_plt(id.clone());
                    } else if self.et_dyn {
                        self.scan_error_ctx(ty, oid, sec, symi);
                    }
                }
            }
            4 => self.plt_scan(id, cls),
            3 | 27 | 28 => {
                self.alloc_got(id.clone(), GotKind::Normal, a);
            }
            9 | 41 | 42 => {
                self.alloc_got(id.clone(), GotKind::Normal, a);
            }
            30 => self.plt_scan(id, cls),
            25 | 26 | 29 => {}
            22 => {
                self.alloc_got(id.clone(), GotKind::TlsIe, a);
            }
            19 => {
                self.alloc_gd_pair(false, id.clone(), a);
            }
            20 => {
                self.alloc_gd_pair(true, id.clone(), a);
            }
            21 | 23 => {}
            16 | 17 | 18 => {
                if self.et_dyn {
                    let sym = if cls.external_dyn {
                        if let SymId::Global(n) = id {
                            SymExpr::Dyn(n.clone())
                        } else {
                            SymExpr::Zero
                        }
                    } else if self.exported_dyn(id) {
                        SymExpr::Id(id.clone())
                    } else if ty == 16 {
                        SymExpr::Zero
                    } else {
                        SymExpr::Id(id.clone())
                    };
                    let add = if ty == 16 {
                        AddExpr::Const(0)
                    } else if cls.external_dyn || self.exported_dyn(id) {
                        AddExpr::Const(a)
                    } else {
                        AddExpr::TlsOff(id.clone(), a)
                    };
                    let _ = sym;
                    let sym2 = if cls.external_dyn {
                        if let SymId::Global(n) = id {
                            let n = n.clone();
                            self.register_dyn(&n);
                            SymExpr::Dyn(n)
                        } else {
                            SymExpr::Zero
                        }
                    } else if self.exported_dyn(id) {
                        SymExpr::Id(id.clone())
                    } else if ty == 16 {
                        SymExpr::Zero
                    } else {
                        SymExpr::Id(id.clone())
                    };
                    self.push_dyn(DynLoc::Field(oid, sec, off), ty, sym2, add, false);
                }
            }
            32 | 33 => {}
            34 => {
                self.alloc_desc_pair(id.clone(), a);
            }
            36 => {
                if self.et_dyn {
                    let sym = if cls.external_dyn {
                        SymExpr::Id(id.clone())
                    } else {
                        SymExpr::Id(id.clone())
                    };
                    let add = if cls.external_dyn || self.exported_dyn(id) {
                        AddExpr::Const(a)
                    } else {
                        AddExpr::TlsOff(id.clone(), a)
                    };
                    self.push_dyn(DynLoc::Field(oid, sec, off), 36, sym, add, false);
                } else {
                    self.scan_error("TLS descriptor relocation in static executable is unsupported".to_string());
                }
            }
            37 => self.irelative_scan(oid, sec, off, a, id, cls),
            38 => {
                self.abs_scan(oid, sec, off, 1, a, id, cls, field_writable, DynLoc::Field(oid, sec, off));
            }
            12 | 13 | 14 | 15 => {}
            _ => self.scan_error_ctx(ty, oid, sec, symi),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_i386(&mut self, oid: usize, sec: usize, off: u64, ty: u32, symi: usize, a: i64, id: &SymId, cls: &SymClass, field_writable: bool) {
        match ty {
            0 | 25 | 26 | 27 | 29 | 30 | 31 | 40 => {}
            1 => {
                self.abs_scan(oid, sec, off, ty, a, id, cls, field_writable, DynLoc::Field(oid, sec, off));
            }
            2 => {
                if cls.external_dyn && !cls.copy {
                    if cls.ty == STT_FUNC || cls.ty == STT_GNU_IFUNC {
                        self.alloc_plt(id.clone());
                    } else if self.et_dyn {
                        self.scan_error_ctx(ty, oid, sec, symi);
                    }
                }
            }
            3 | 43 => {
                self.alloc_got(id.clone(), GotKind::Normal, a);
            }
            4 | 11 => self.plt_scan(id, cls),
            9 | 10 => {}
            14 | 17 | 32 | 34 => {}
            15 | 16 | 33 => {
                self.alloc_got(id.clone(), GotKind::TlsIe, a);
            }
            18 | 24 => {
                self.alloc_gd_pair(false, id.clone(), a);
            }
            19 | 28 => {
                self.alloc_gd_pair(true, id.clone(), a);
            }
            35 | 36 | 37 => {
                if self.et_dyn {
                    let sym = if cls.external_dyn {
                        if let SymId::Global(n) = id {
                            let n = n.clone();
                            self.register_dyn(&n);
                            SymExpr::Dyn(n)
                        } else {
                            SymExpr::Zero
                        }
                    } else if ty == 35 {
                        SymExpr::Zero
                    } else {
                        SymExpr::Id(id.clone())
                    };
                    let add = if ty == 35 {
                        AddExpr::Const(0)
                    } else if cls.external_dyn || self.exported_dyn(id) {
                        AddExpr::Const(a)
                    } else {
                        AddExpr::TlsOff(id.clone(), a)
                    };
                    self.push_dyn(DynLoc::Field(oid, sec, off), ty, sym, add, false);
                }
            }
            38 => {}
            39 => {
                self.alloc_desc_pair(id.clone(), a);
            }
            41 => {
                if self.et_dyn {
                    self.scan_error_ctx(ty, oid, sec, symi);
                } else {
                    self.scan_error("TLS descriptor relocation in static executable is unsupported".to_string());
                }
            }
            42 => self.irelative_scan(oid, sec, off, a, id, cls),
            20 | 21 | 22 | 23 => {}
            _ => self.scan_error_ctx(ty, oid, sec, symi),
        }
    }

    // ----- commons / synthetics -----

    fn plan_commons(&mut self) {
        // Global commons in gorder.
        let mut cursor_bss: u64 = 0;
        let mut cursor_tbss: u64 = 0;
        for c in self.copies.iter_mut() {
            cursor_bss = align_up(cursor_bss, c.align.max(1));
            c.off = cursor_bss;
            cursor_bss += c.size;
        }
        let names = self.gorder.clone();
        for name in &names {
            if let Some(GKind::Common { size, align, bind: _, .. }) = self.globals.get(name).cloned() {
                let (ty, _) = match self.globals.get(name) {
                    Some(GKind::Common { oid, symi, .. }) => {
                        let s = self.sym(*oid, *symi);
                        (s.map(|x| x.ty()).unwrap_or(STT_OBJECT), 0)
                    }
                    _ => (STT_OBJECT, 0),
                };
                let is_tls = ty == STT_TLS;
                let al = if align == 0 { 1 } else { align };
                let off = if is_tls {
                    cursor_tbss = align_up(cursor_tbss, al);
                    let o = cursor_tbss;
                    cursor_tbss += size;
                    o
                } else {
                    cursor_bss = align_up(cursor_bss, al);
                    let o = cursor_bss;
                    cursor_bss += size;
                    o
                };
                self.global_common.insert(
                    name.clone(),
                    CommonAlloc { size, align: al, off, is_tls },
                );
            }
        }
        // Local commons.
        for oid in 0..self.objs.len() {
            for symi in 0..self.objs[oid].ef.symbols.len() {
                let s = self.objs[oid].ef.symbols[symi].clone();
                if s.bind() == STB_LOCAL && s.shndx == SHN_COMMON {
                    let al = if s.value == 0 { 1 } else { s.value };
                    let is_tls = s.ty() == STT_TLS;
                    let off = if is_tls {
                        cursor_tbss = align_up(cursor_tbss, al);
                        let o = cursor_tbss;
                        cursor_tbss += s.size;
                        o
                    } else {
                        cursor_bss = align_up(cursor_bss, al);
                        let o = cursor_bss;
                        cursor_bss += s.size;
                        o
                    };
                    self.local_common.insert(
                        (oid, symi),
                        CommonAlloc { size: s.size, align: al, off, is_tls },
                    );
                }
            }
        }
        let _ = (cursor_bss, cursor_tbss);
    }

    fn common_bss_size(&self) -> u64 {
        let mut end = 0u64;
        for c in &self.copies {
            end = end.max(c.off + c.size);
        }
        for c in self.global_common.values() {
            if !c.is_tls {
                end = end.max(c.off + c.size);
            }
        }
        for c in self.local_common.values() {
            if !c.is_tls {
                end = end.max(c.off + c.size);
            }
        }
        end
    }
    fn common_tbss_size(&self) -> u64 {
        let mut end = 0u64;
        for c in self.global_common.values() {
            if c.is_tls {
                end = end.max(c.off + c.size);
            }
        }
        for c in self.local_common.values() {
            if c.is_tls {
                end = end.max(c.off + c.size);
            }
        }
        end
    }

    fn tag_plan(&self) -> (bool, bool, bool) {
        // (has dyn rel, has plt rel, textrel)
        let has_dyn = self.dyn_plans.iter().any(|p| !p.jmp);
        let has_plt = self.dyn_plans.iter().any(|p| p.jmp);
        let textrel = self.plan_textrel();
        (has_dyn, has_plt, textrel)
    }
    fn plan_textrel(&self) -> bool {
        for p in &self.dyn_plans {
            match &p.loc {
                DynLoc::PltField(..) | DynLoc::Plt0Field(_) => return true,
                DynLoc::Field(oid, sec, _) => {
                    if let Some(&(oi, _)) = self.sec_map.get(&(*oid, *sec)) {
                        if self.out_secs[oi].group == Group::Rx {
                            return true;
                        }
                    }
                }
                _ => {}
            }
        }
        false
    }

    fn dynamic_tag_count(&self) -> usize {
        let (has_dyn, has_plt, textrel) = self.tag_plan();
        let mut n = 0usize;
        n += self.needed_names.len();
        n += 6; // HASH STRTAB SYMTAB STRSZ SYMENT + NULL
        // init/fini/array tags: presence by section name.
        for nm in [".init", ".fini"] {
            if self.out_secs.iter().any(|s| s.name == nm) {
                n += 1;
            }
        }
        for nm in [".init_array", ".fini_array", ".preinit_array"] {
            if self.out_secs.iter().any(|s| s.name == nm) {
                n += 1 + 1;
            }
        }
        if has_dyn {
            n += 3;
        }
        if has_plt {
            n += 3;
        }
        if !self.plt_entries.is_empty() || self.got_table_ref || self.need_got_base {
            n += 1; // DT_PLTGOT (section created in create_synthetics)
        }
        if textrel {
            n += 1;
        }
        if self.et_dyn && !self.shared_out {
            n += 1; // DT_DEBUG
        }
        if self.verneed_count > 0 {
            n += 3; // DT_VERSYM/VERNEED/VERNEEDNUM
        }
        n
    }

    fn create_synthetics(&mut self) {
        let word = if self.is64 { 8u64 } else { 4u64 };
        self.plan_commons();
        // Needed names.
        let mut needed: Vec<String> = Vec::new();
        for n in &self.needed_opt {
            if !needed.contains(n) {
                needed.push(n.clone());
            }
        }
        if self.dynamic_out {
            for s in &self.shared {
                if let Some(sn) = &s.soname {
                    if !needed.contains(sn) {
                        needed.push(sn.clone());
                    }
                }
            }
        }
        self.needed_names = needed;
        let mut offs = Vec::new();
        for n in &self.needed_names.clone() {
            let o = self.dynstr.add(n);
            offs.push(o);
        }
        self.needed_offsets = offs;

        let need_gotplt = !self.plt_entries.is_empty() || self.got_table_ref || self.need_got_base;
        // i386 absolute PLT0 fields need RELATIVE relocs.
        if need_gotplt && self.et_dyn && !self.is64 {
            let (_, _, relative, _, _, _) = self.dyn_types();
            self.push_dyn(DynLoc::Plt0Field(2), relative, SymExpr::Zero, AddExpr::GotPltPlus(4), false);
            self.push_dyn(DynLoc::Plt0Field(10), relative, SymExpr::Zero, AddExpr::GotPltPlus(8), false);
        }

        let mut push = |lk: &mut Linker, name: &str, ty: u32, flags: u64, align: u64, entsize: u64, size: u64, group: Group, rank: i32, kind: SecKind, is_tls: bool| {
            lk.out_secs.push(OutSec {
                name: name.to_string(),
                ty,
                flags,
                align: align.max(1),
                entsize,
                data: vec![0u8; size as usize],
                group,
                rank,
                kind,
                is_tls,
                link: 0,
                info: 0,
                addr: 0,
                offset: 0,
            });
            lk.out_secs.len() - 1
        };

        if self.dynamic_out && !self.shared_out {
            let interp = if self.is64 {
                "/lib64/ld-linux-x86-64.so.2\0"
            } else {
                "/lib/ld-linux.so.2\0"
            };
            let idx = push(
                self,
                ".interp",
                1,
                SHF_ALLOC,
                1,
                0,
                interp.len() as u64,
                Group::R,
                0,
                SecKind::Interp,
                false,
            );
            self.out_secs[idx].data = interp.as_bytes().to_vec();
        }

        if self.dynamic_out {
            let dyn_count = (self.dynsyms.len() + 1) as u64;
            let nbucket = dyn_count.max(1);
            let hash_size = (2 + nbucket + dyn_count) * 4;
            push(self, ".hash", 5, SHF_ALLOC, 8, 4, hash_size, Group::R, 1, SecKind::Hash, false);
            push(self, ".dynsym", SHT_DYNSYM, SHF_ALLOC, 8, if self.is64 { 24 } else { 16 }, dyn_count * if self.is64 { 24 } else { 16 }, Group::R, 2, SecKind::Dynsym, false);
            self.compute_versions();
            let ds = self.dynstr.data.len() as u64;
            push(self, ".dynstr", SHT_STRTAB, SHF_ALLOC, 1, 0, ds, Group::R, 3, SecKind::Dynstr, false);
            if self.verneed_count > 0 {
                push(self, ".gnu.version", 0x6fffffff, SHF_ALLOC, 2, 2, dyn_count * 2, Group::R, 3, SecKind::Versym, false);
                push(self, ".gnu.version_r", 0x6ffffffe, SHF_ALLOC, 8, 0, self.verneed_bytes.len() as u64, Group::R, 4, SecKind::Verneed, false);
            }
            let rela_entsize = if self.is64 { 24 } else { 8 };
            let ndyn = self.dyn_plans.iter().filter(|p| !p.jmp).count() as u64;
            let nplt = self.dyn_plans.iter().filter(|p| p.jmp).count() as u64;
            if self.is64 {
                push(self, ".rela.dyn", SHT_RELA, SHF_ALLOC, 8, 24, ndyn * 24, Group::R, 4, SecKind::RelaDyn, false);
                push(self, ".rela.plt", SHT_RELA, SHF_ALLOC, 8, 24, nplt * 24, Group::R, 5, SecKind::RelaPlt, false);
            } else {
                push(self, ".rel.dyn", SHT_REL, SHF_ALLOC, 4, 8, ndyn * 8, Group::R, 4, SecKind::RelaDyn, false);
                push(self, ".rel.plt", SHT_REL, SHF_ALLOC, 4, 8, nplt * 8, Group::R, 5, SecKind::RelaPlt, false);
            }
            let _ = rela_entsize;
            let tag_size = self.dynamic_tag_count() as u64 * (if self.is64 { 16 } else { 8 });
            push(self, ".dynamic", 6, SHF_ALLOC | SHF_WRITE, 8, if self.is64 { 16 } else { 8 }, tag_size, Group::Rw, 20, SecKind::Dynamic, false);
        }

        if !self.plt_entries.is_empty() || need_gotplt {
            push(self, ".plt", 1, SHF_ALLOC | SHF_EXECINSTR, 16, 0, 16 * (self.plt_entries.len() as u64 + 1), Group::Rx, 10, SecKind::Plt, false);
            push(self, ".got.plt", 1, SHF_ALLOC | SHF_WRITE, word, word, word * (3 + self.plt_entries.len() as u64), Group::Rw, 21, SecKind::GotPlt, false);
        }
        if !self.got_entries.is_empty() {
            push(self, ".got", 1, SHF_ALLOC | SHF_WRITE, word, word, word * self.got_entries.len() as u64, Group::Rw, 22, SecKind::Got, false);
        }
        if !self.dynamic_out && !self.iplt_plans.is_empty() {
            if self.is64 {
                push(self, ".rela.iplt", SHT_RELA, SHF_ALLOC, 8, 24, self.iplt_plans.len() as u64 * 24, Group::R, 11, SecKind::RelaIplt, false);
            } else {
                push(self, ".rel.iplt", SHT_REL, SHF_ALLOC, 4, 8, self.iplt_plans.len() as u64 * 8, Group::R, 11, SecKind::RelaIplt, false);
            }
        }
        let bss_size = self.common_bss_size();
        if bss_size > 0 {
            push(self, ".bss", SHT_NOBITS, SHF_ALLOC | SHF_WRITE, 32, 0, bss_size, Group::Rw, 30, SecKind::Bss, false);
        }
        let tbss_size = self.common_tbss_size();
        if tbss_size > 0 {
            push(self, ".tbss", SHT_NOBITS, SHF_ALLOC | SHF_WRITE | SHF_TLS, 32, 0, tbss_size, Group::Rw, 0, SecKind::Tbss, true);
        }
    }

    fn kind_index(&self, kind: SecKind) -> Option<usize> {
        self.out_secs.iter().position(|s| s.kind == kind)
    }
    fn name_index(&self, name: &str) -> Option<usize> {
        self.out_secs.iter().position(|s| s.name == name)
    }

    // ----- layout -----

    fn group_secs(&self, g: Group) -> Vec<usize> {
        let mut v: Vec<usize> = self
            .out_secs
            .iter()
            .enumerate()
            .filter(|(_, s)| s.group == g)
            .map(|(i, _)| i)
            .collect();
        if g == Group::Rw {
            // TLS sections (inputs + synthetic .tbss) contiguous at the
            // position of the first TLS input section.
            let tls: Vec<usize> = v
                .iter()
                .cloned()
                .filter(|&i| self.out_secs[i].is_tls)
                .collect();
            let non_tls: Vec<usize> = v
                .iter()
                .cloned()
                .filter(|&i| !self.out_secs[i].is_tls)
                .collect();
            // Input TLS position: count non-tls input secs created before first tls input.
            let mut first_tls_creation = usize::MAX;
            for &i in &tls {
                if self.out_secs[i].kind == SecKind::Input || self.out_secs[i].kind == SecKind::Tbss {
                    first_tls_creation = first_tls_creation.min(i);
                }
            }
            let mut pos = 0usize;
            for (k, &i) in non_tls.iter().enumerate() {
                if i < first_tls_creation {
                    pos = k + 1;
                }
            }
            let mut ordered: Vec<usize> = Vec::new();
            ordered.extend_from_slice(&non_tls[..pos]);
            ordered.extend_from_slice(&tls);
            ordered.extend_from_slice(&non_tls[pos..]);
            // Sort non-tls segments by rank while keeping tls block in place:
            // simpler: sort whole list by (rank, index) except tls block handling
            // above already separates; apply rank sort to non-tls parts only.
            let head: Vec<usize> = ordered[..pos].to_vec();
            let tail: Vec<usize> = ordered[pos + tls.len()..].to_vec();
            let mut hs = head.clone();
            hs.sort_by_key(|&i| (self.out_secs[i].rank, i));
            let mut ts = tail.clone();
            ts.sort_by_key(|&i| (self.out_secs[i].rank, i));
            let mut out = hs;
            out.extend_from_slice(&tls);
            out.extend_from_slice(&ts);
            return out;
        }
        v.sort_by_key(|&i| (self.out_secs[i].rank, i));
        v
    }

    fn compute_phnum(&self) -> u64 {
        let mut n: u64 = 0;
        if self.dynamic_out && !self.shared_out {
            n += 1; // PT_INTERP
        }
        let include_headers = self.dynamic_out;
        let groups = [Group::Rx, Group::R, Group::Rw];
        for g in groups {
            let any = self.out_secs.iter().any(|s| s.group == g);
            if any {
                n += 1;
            }
        }
        if include_headers && !self.out_secs.iter().any(|s| s.group == Group::R) {
            n += 1; // header-only R load
        }
        if self.dynamic_out {
            n += 1; // PT_DYNAMIC
        }
        if self.out_secs.iter().any(|s| s.is_tls) {
            n += 1; // PT_TLS
        }
        n += 1; // PT_GNU_STACK
        n
    }

    fn layout(&mut self) {
        let ehsize: u64 = if self.is64 { 64 } else { 52 };
        let phentsize: u64 = if self.is64 { 56 } else { 32 };
        self.phnum = self.compute_phnum();
        self.header_size = ehsize + self.phnum * phentsize;
        let include_headers = self.dynamic_out;
        let seq: Vec<Group> = if include_headers {
            vec![Group::R, Group::Rx, Group::Rw]
        } else {
            vec![Group::Rx, Group::R, Group::Rw]
        };
        let mut file_off: u64 = self.header_size;
        self.loads.clear();
        for (gi, g) in seq.iter().enumerate() {
            let secs = self.group_secs(*g);
            if secs.is_empty() {
                if include_headers && gi == 0 {
                    self.loads.push(SegDesc {
                        ty: PT_LOAD,
                        flags: 4,
                        offset: 0,
                        vaddr: self.bias_out,
                        filesz: self.header_size,
                        memsz: self.header_size,
                        align: 0x1000,
                    });
                }
                continue;
            }
            let first_group = include_headers && gi == 0;
            if first_group {
                file_off = self.header_size;
            } else {
                file_off = align_up(file_off, 0x1000);
            }
            let seg_offset = if first_group { 0 } else { file_off };
            let seg_vaddr = self.bias_out + seg_offset;
            let mut max_file_end = seg_offset;
            let mut max_end = seg_offset;
            if first_group {
                max_file_end = max_file_end.max(self.header_size);
                max_end = max_end.max(self.header_size);
            }
            for &si in &secs {
                let al = self.out_secs[si].align.max(1);
                file_off = align_up(file_off, al);
                let sz = self.out_secs[si].data.len() as u64;
                self.out_secs[si].offset = file_off;
                self.out_secs[si].addr = self.bias_out + file_off;
                file_off += sz;
                if self.out_secs[si].ty != SHT_NOBITS {
                    max_file_end = max_file_end.max(file_off);
                }
                max_end = max_end.max(file_off);
            }
            let flags = match g {
                Group::Rx => 5,
                Group::R => 4,
                Group::Rw => 6,
                Group::None => 4,
            };
            self.loads.push(SegDesc {
                ty: PT_LOAD,
                flags,
                offset: seg_offset,
                vaddr: seg_vaddr,
                filesz: max_file_end - seg_offset,
                memsz: max_end - seg_offset,
                align: 0x1000,
            });
        }
        // TLS info.
        let tls_secs = self.group_secs(Group::Rw);
        let tls_list: Vec<usize> = tls_secs
            .into_iter()
            .filter(|&i| self.out_secs[i].is_tls)
            .collect();
        if let Some(&first) = tls_list.first() {
            self.tls_start = Some(self.out_secs[first].addr);
            let last = *tls_list.last().unwrap();
            self.tls_total = self.out_secs[last].addr + self.out_secs[last].data.len() as u64
                - self.out_secs[first].addr;
        }
    }

    fn tls_off_of_outsec(&self, out_idx: usize, chunk: u64) -> u64 {
        match self.tls_start {
            Some(start) => self.out_secs[out_idx].addr + chunk - start,
            None => 0,
        }
    }

    fn post_layout_synths(&mut self) {
        let mut m: HashMap<String, u64> = HashMap::new();
        let gotplt_addr = self.kind_index(SecKind::GotPlt).map(|i| self.out_secs[i].addr);
        let got_addr = self.kind_index(SecKind::Got).map(|i| self.out_secs[i].addr);
        let got_base = gotplt_addr.or(got_addr).unwrap_or(0);
        m.insert("_GLOBAL_OFFSET_TABLE_".to_string(), got_base);
        m.insert("__ehdr_start".to_string(), self.bias_out);

        // RW load bounds.
        let rw_secs = self.group_secs(Group::Rw);
        let rw_start = rw_secs.first().map(|&i| self.out_secs[i].addr).unwrap_or(0);
        let rw_end = rw_secs
            .last()
            .map(|&i| self.out_secs[i].addr + self.out_secs[i].data.len() as u64)
            .unwrap_or(0);
        let mut first_bss: Option<u64> = None;
        let mut last_data_end: u64 = rw_start;
        for &i in &rw_secs {
            let s = &self.out_secs[i];
            if s.ty == SHT_NOBITS && first_bss.is_none() {
                first_bss = Some(s.addr);
            }
            if s.ty != SHT_NOBITS {
                last_data_end = s.addr + s.data.len() as u64;
            }
        }
        m.insert("__bss_start".to_string(), first_bss.unwrap_or(rw_end));
        m.insert("_edata".to_string(), last_data_end);
        m.insert("edata".to_string(), last_data_end);
        m.insert("_end".to_string(), rw_end);
        m.insert("__end__".to_string(), rw_end);
        m.insert("__data_start".to_string(), rw_start);

        let rx_secs = self.group_secs(Group::Rx);
        let rx_end = rx_secs
            .last()
            .map(|&i| self.out_secs[i].addr + self.out_secs[i].data.len() as u64)
            .unwrap_or(0);
        m.insert("_etext".to_string(), rx_end);
        m.insert("etext".to_string(), rx_end);
        m.insert("__etext".to_string(), rx_end);

        let iplt = self.kind_index(SecKind::RelaIplt);
        let (is, ie) = match iplt {
            Some(i) => (
                self.out_secs[i].addr,
                self.out_secs[i].addr + self.out_secs[i].data.len() as u64,
            ),
            None => (0, 0),
        };
        m.insert("__rela_iplt_start".to_string(), is);
        m.insert("__rela_iplt_end".to_string(), ie);
        m.insert("__rel_iplt_start".to_string(), is);
        m.insert("__rel_iplt_end".to_string(), ie);

        for (stem, base) in [
            (".init_array", "__init_array"),
            (".preinit_array", "__preinit_array"),
            (".fini_array", "__fini_array"),
        ] {
            let (s, e) = match self.name_index(stem) {
                Some(i) => (
                    self.out_secs[i].addr,
                    self.out_secs[i].addr + self.out_secs[i].data.len() as u64,
                ),
                None => (rw_start, rw_start),
            };
            m.insert(format!("{}_start", base), s);
            m.insert(format!("{}_end", base), e);
        }

        // __start_X / __stop_X for referenced names.
        let names: Vec<String> = self.gorder.clone();
        for name in &names {
            for (pfx, is_start) in [("__start_", true), ("__stop_", false)] {
                if let Some(secname) = name.strip_prefix(pfx) {
                    let mut start: Option<u64> = None;
                    let mut end: u64 = 0;
                    for s in &self.out_secs {
                        if s.name == secname {
                            if start.is_none() || s.addr < start.unwrap() {
                                start = Some(s.addr);
                            }
                            end = end.max(s.addr + s.data.len() as u64);
                        }
                    }
                    let v = if is_start {
                        start.unwrap_or(0)
                    } else {
                        end
                    };
                    m.insert(name.clone(), v);
                }
            }
        }
        self.synth_values = m;
    }

    fn resolve_id(&self, id: &SymId) -> Resolved {
        let mut r = Resolved::default();
        match id {
            SymId::Abs(v) => {
                r.addr = *v;
                r.defined = true;
                r
            }
            SymId::Section(oid, sec) => {
                if let Some(&(oi, chunk)) = self.sec_map.get(&(*oid, *sec)) {
                    r.addr = self.out_secs[oi].addr + chunk;
                    if self.out_secs[oi].is_tls {
                        r.tls_off = Some(self.tls_off_of_outsec(oi, chunk));
                    }
                }
                r.defined = true;
                r.ty = STT_SECTION;
                r
            }
            SymId::Local(oid, symi) => {
                r.defined = true;
                if let Some(s) = self.sym(*oid, *symi) {
                    r.ty = s.ty();
                    r.size = s.size;
                    if s.shndx == SHN_ABS {
                        r.addr = s.value;
                    } else if let Some(sec) = self.def_sec_vec(*oid, *symi) {
                        if let Some(&(oi, chunk)) = self.sec_map.get(&(*oid, sec)) {
                            let base = self.out_secs[oi].addr + chunk;
                            if self.out_secs[oi].is_tls {
                                r.tls_off = Some(self.tls_off_of_outsec(oi, chunk) + s.value);
                                r.addr = base + s.value;
                            } else {
                                r.addr = base + s.value;
                            }
                        }
                    }
                }
                r
            }
            SymId::LocalCommon(oid, symi) => {
                r.defined = true;
                if let Some(s) = self.sym(*oid, *symi) {
                    r.ty = s.ty();
                    r.size = s.size;
                }
                if let Some(c) = self.local_common.get(&(*oid, *symi)) {
                    r.size = c.size;
                    if c.is_tls {
                        if let Some(ti) = self.kind_index(SecKind::Tbss) {
                            r.addr = self.out_secs[ti].addr + c.off;
                            r.tls_off = Some(self.tls_off_of_outsec(ti, c.off));
                        }
                    } else if let Some(bi) = self.kind_index(SecKind::Bss) {
                        r.addr = self.out_secs[bi].addr + c.off;
                    }
                }
                r
            }
            SymId::Global(name) => match self.globals.get(name) {
                Some(GKind::Def { oid, symi }) => {
                    let lid = SymId::Local(*oid, *symi);
                    let mut rr = self.resolve_id(&lid);
                    rr.defined = true;
                    rr
                }
                Some(GKind::Common { oid, symi, .. }) => {
                    r.defined = true;
                    if let Some(s) = self.sym(*oid, *symi) {
                        r.ty = s.ty();
                    }
                    if let Some(c) = self.global_common.get(name) {
                        r.size = c.size;
                        if c.is_tls {
                            if let Some(ti) = self.kind_index(SecKind::Tbss) {
                                r.addr = self.out_secs[ti].addr + c.off;
                                r.tls_off = Some(self.tls_off_of_outsec(ti, c.off));
                            }
                        } else if let Some(bi) = self.kind_index(SecKind::Bss) {
                            r.addr = self.out_secs[bi].addr + c.off;
                        }
                    } else if let Some(GKind::Common { size, .. }) = self.globals.get(name) {
                        r.size = *size;
                    }
                    r
                }
                Some(GKind::Shared { sym, .. }) => {
                    r.ty = sym.ty();
                    r.size = sym.size;
                    // COPY-relocated data symbol: address is our .bss copy.
                    if let Some(&i) = self.copy_map.get(name) {
                        r.defined = true;
                        if let Some(bi) = self.kind_index(SecKind::Bss) {
                            r.addr = self.out_secs[bi].addr + self.copies[i].off;
                        }
                    }
                    r
                }
                Some(GKind::Undef { ty, size, .. }) => {
                    r.ty = *ty;
                    r.size = *size;
                    r
                }
                Some(GKind::Synth) => {
                    r.defined = true;
                    r.addr = *self.synth_values.get(name).unwrap_or(&0);
                    r
                }
                None => r,
            },
        }
    }

    fn got_addr(&self) -> u64 {
        self.kind_index(SecKind::Got).map(|i| self.out_secs[i].addr).unwrap_or(0)
    }
    fn gotplt_addr(&self) -> u64 {
        self.kind_index(SecKind::GotPlt).map(|i| self.out_secs[i].addr).unwrap_or(0)
    }
    fn got_base(&self) -> u64 {
        if self.kind_index(SecKind::GotPlt).is_some() {
            self.gotplt_addr()
        } else {
            self.got_addr()
        }
    }
    fn plt_addr(&self) -> u64 {
        self.kind_index(SecKind::Plt).map(|i| self.out_secs[i].addr).unwrap_or(0)
    }

    fn loc_addr(&self, loc: &DynLoc) -> u64 {
        let word = if self.is64 { 8 } else { 4 };
        match loc {
            DynLoc::Field(oid, sec, off) => match self.sec_map.get(&(*oid, *sec)) {
                Some(&(oi, chunk)) => self.out_secs[oi].addr + chunk + *off,
                None => 0,
            },
            DynLoc::Got(i) => self.got_addr() + (*i as u64) * word,
            DynLoc::PltSlot(i) => self.gotplt_addr() + (3 + *i as u64) * word,
            DynLoc::PltField(i, off) => self.plt_addr() + 16 * ((*i as u64) + 1) + *off,
            DynLoc::Plt0Field(off) => self.plt_addr() + *off,
            DynLoc::Copy(i) => {
                let bi = self.kind_index(SecKind::Bss).unwrap_or(usize::MAX);
                if bi == usize::MAX {
                    0
                } else {
                    self.out_secs[bi].addr + self.copies[*i].off
                }
            }
        }
    }

    fn eval_sym(&self, s: &SymExpr) -> u32 {
        match s {
            SymExpr::Zero => 0,
            SymExpr::Dyn(n) => *self.dyn_map.get(n).unwrap_or(&0) as u32,
            SymExpr::Id(id) => {
                if let SymId::Global(n) = id {
                    *self.dyn_map.get(n).unwrap_or(&0) as u32
                } else {
                    0
                }
            }
        }
    }

    fn eval_add(&self, a: &AddExpr) -> i64 {
        match a {
            AddExpr::Const(v) => *v,
            AddExpr::IdPlus(id, v) => (self.resolve_id(id).addr as i64).wrapping_add(*v),
            AddExpr::TlsOff(id, v) => {
                let t = self.resolve_id(id).tls_off.unwrap_or(0) as i64;
                t.wrapping_add(*v)
            }
            AddExpr::SlotAddr(i) => {
                let word = if self.is64 { 8 } else { 4 };
                (self.gotplt_addr() + (3 + *i as u64) * word) as i64
            }
            AddExpr::GotPltPlus(o) => (self.gotplt_addr() + *o) as i64,
        }
    }

    fn got_entry_addr(&self, id: &SymId, kind: GotKind, addend: i64) -> Option<u64> {
        let key_add = self.norm_got_addend(id, addend);
        self.got_map.get(&(id.clone(), kind, key_add)).map(|&i| self.loc_addr(&DynLoc::Got(i)))
    }

    fn write_field(&mut self, out_idx: usize, pos: u64, bytes: &[u8]) -> Result<(), String> {
        let start = pos as usize;
        let end = start + bytes.len();
        if end > self.out_secs[out_idx].data.len() {
            return Err(format!("relocation out of range in section `{}`", self.out_secs[out_idx].name));
        }
        self.out_secs[out_idx].data[start..end].copy_from_slice(bytes);
        Ok(())
    }
    fn read_u32_at(&self, out_idx: usize, pos: u64) -> Result<u32, String> {
        let d = &self.out_secs[out_idx].data;
        let o = pos as usize;
        if o + 4 > d.len() {
            return Err(format!("relocation out of range in section `{}`", self.out_secs[out_idx].name));
        }
        Ok(u32::from_le_bytes([d[o], d[o + 1], d[o + 2], d[o + 3]]))
    }
    fn w_at(&mut self, out_idx: usize, pos: u64, val: u64, size: usize) -> Result<(), String> {
        let mut b = vec![0u8; size];
        b.copy_from_slice(&val.to_le_bytes()[..size]);
        self.write_field(out_idx, pos, &b)
    }

    fn err_trunc(&self, ty: u32, oid: usize, symi: usize) -> String {
        let n = self.sym(oid, symi).map(|s| s.name.clone()).unwrap_or_default();
        format!("relocation truncated to fit: type {} against symbol `{}`", ty, n)
    }

    fn apply_relocs(&mut self) -> Result<(), String> {
        let items = self.reloc_items();
        // RISC-V PCREL_LO12 relocations reference a local label at the paired
        // AUIPC (PCREL_HI20), so pre-resolve each HI20 site's target address.
        let mut riscv_pcrel_hi: HashMap<u64, u64> = HashMap::new();
        if self.machine == EM_RISCV {
            for itm in &items {
                let (oid, sec, off, ty, symi, a) = *itm;
                if ty == 23 {
                    let id = self.derive_sym_id(oid, symi);
                    let (out_idx, chunk) = self.sec_map[&(oid, sec)];
                    let pos = chunk + off;
                    let p = self.out_secs[out_idx].addr + pos;
                    let r = self.resolve_id(&id);
                    let target = (r.addr as i128 + a as i128) as u64;
                    riscv_pcrel_hi.insert(p, target);
                }
            }
        }
        for itm in &items {
            let (oid, sec, off, ty, symi, a) = *itm;
            let id = self.derive_sym_id(oid, symi);
            let cls = self.class_of(&id);
            let (out_idx, chunk) = self.sec_map[&(oid, sec)];
            let pos = chunk + off;
            let p = self.out_secs[out_idx].addr + pos;
            let r = self.resolve_id(&id);
            if self.machine == EM_AARCH64 {
                self.apply_aarch64(oid, sec, off, ty, symi, a, &id, &cls, out_idx, pos, p, &r)?;
            } else if self.machine == EM_RISCV {
                self.apply_riscv64(oid, sec, off, ty, symi, a, &id, &cls, out_idx, pos, p, &r, &riscv_pcrel_hi)?;
            } else if self.is64 {
                self.apply_x64(oid, sec, off, ty, symi, a, &id, &cls, out_idx, pos, p, &r)?;
            } else {
                self.apply_i386(oid, sec, off, ty, symi, a, &id, &cls, out_idx, pos, p, &r)?;
            }
        }
        self.patch_got()?;
        self.patch_plt()?;
        // Convert plans.
        let plans = self.dyn_plans.clone();
        let mut dyn_relocs: Vec<DynRelocOut> = Vec::new();
        let mut text_rel = false;
        for plan in &plans {
            let offset = self.loc_addr(&plan.loc);
            let sym = self.eval_sym(&plan.sym);
            let addend = self.eval_add(&plan.addend);
            match &plan.loc {
                DynLoc::PltField(..) | DynLoc::Plt0Field(_) => text_rel = true,
                DynLoc::Field(foid, fsec, _) => {
                    if let Some(&(oi, _)) = self.sec_map.get(&(*foid, *fsec)) {
                        if self.out_secs[oi].group == Group::Rx {
                            text_rel = true;
                        }
                    }
                }
                _ => {}
            }
            dyn_relocs.push(DynRelocOut { offset, ty: plan.ty, sym, addend, jmp: plan.jmp });
        }
        self.dyn_relocs = dyn_relocs;
        self.text_rel = text_rel;
        let iplans = self.iplt_plans.clone();
        let mut iplt: Vec<(u64, i64)> = Vec::new();
        for pl in &iplans {
            let offv = self.loc_addr(&pl.loc);
            let target = self.resolve_id(&pl.target).addr;
            iplt.push((offv, (target as i64).wrapping_add(pl.addend)));
        }
        self.iplt_relocs = iplt;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_aarch64(&mut self, oid: usize, sec: usize, off: u64, ty: u32, symi: usize, a: i64, _id: &SymId, _cls: &SymClass, out_idx: usize, pos: u64, p: u64, r: &Resolved) -> Result<(), String> {
        let _ = (off, sec);
        let s = r.addr as i128;
        let aa = a as i128;
        let pp = p as i128;
        let target = s + aa;
        let trunc = |lk: &Self| lk.err_trunc(ty, oid, symi);
        match ty {
            0 => Ok(()),
            257 => self.w_at(out_idx, pos, target as u64, 8),
            258 => {
                if target < i32::MIN as i128 || target > u32::MAX as i128 {
                    return Err(trunc(self));
                }
                self.w_at(out_idx, pos, target as u64, 4)
            }
            259 => {
                if target < i16::MIN as i128 || target > u16::MAX as i128 {
                    return Err(trunc(self));
                }
                self.w_at(out_idx, pos, target as u64, 2)
            }
            260 => self.w_at(out_idx, pos, (target - pp) as u64, 8),
            261 => {
                let v = target - pp;
                if v < i32::MIN as i128 || v > u32::MAX as i128 {
                    return Err(trunc(self));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            262 => {
                let v = target - pp;
                if v < i16::MIN as i128 || v > u16::MAX as i128 {
                    return Err(trunc(self));
                }
                self.w_at(out_idx, pos, v as u64, 2)
            }
            263..=269 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let shift = match ty {
                    263 | 264 => 0,
                    265 | 266 => 16,
                    267 | 268 => 32,
                    _ => 48,
                };
                if !matches!(ty, 264 | 266 | 268 | 269) && target >= 0 && target >= (1i128 << (shift + 16)) {
                    return Err(trunc(self));
                }
                let imm = ((target >> shift) & 0xffff) as u32;
                let w = (insn & !(0xffffu32 << 5)) | (imm << 5);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            273 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                if v % 4 != 0 || v < -(1i128 << 20) || v >= (1i128 << 20) {
                    return Err(trunc(self));
                }
                let imm = (((v >> 2) as i64) as u32) & 0x7ffff;
                let w = (insn & !(0x7ffffu32 << 5)) | (imm << 5);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            274 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                if v < -(1i128 << 20) || v >= (1i128 << 20) {
                    return Err(trunc(self));
                }
                let imm = ((v as i64) as u32) & 0x1fffff;
                let w = (insn & !0x60ff_ffe0u32) | ((imm & 3) << 29) | (((imm >> 2) & 0x7ffff) << 5);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            275 | 276 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let pages = ((target & !0xfff_i128) - (pp & !0xfff_i128)) >> 12;
                if pages < -(1i128 << 20) || pages >= (1i128 << 20) {
                    return Err(trunc(self));
                }
                let imm = ((pages as i64) as u32) & 0x1fffff;
                let w = (insn & !0x60ff_ffe0u32) | ((imm & 3) << 29) | (((imm >> 2) & 0x7ffff) << 5);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            277 | 278 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let imm12 = (target as u64 & 0xfff) as u32;
                let w = (insn & !(0xfffu32 << 10)) | (imm12 << 10);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            284 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let imm12 = ((target as u64 >> 1) & 0xfff) as u32;
                let w = (insn & !(0xfffu32 << 10)) | (imm12 << 10);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            285 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let imm12 = ((target as u64 >> 2) & 0xfff) as u32;
                let w = (insn & !(0xfffu32 << 10)) | (imm12 << 10);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            286 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let imm12 = ((target as u64 >> 3) & 0xfff) as u32;
                let w = (insn & !(0xfffu32 << 10)) | (imm12 << 10);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            299 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let imm12 = ((target as u64 >> 4) & 0xfff) as u32;
                let w = (insn & !(0xfffu32 << 10)) | (imm12 << 10);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            279 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                if v % 4 != 0 || v < -(1i128 << 15) || v >= (1i128 << 15) {
                    return Err(trunc(self));
                }
                let imm = (((v >> 2) as i64) as u32) & 0x3fff;
                let w = (insn & !(0x3fffu32 << 5)) | (imm << 5);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            280 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                if v % 4 != 0 || v < -(1i128 << 20) || v >= (1i128 << 20) {
                    return Err(trunc(self));
                }
                let imm = (((v >> 2) as i64) as u32) & 0x7ffff;
                let w = (insn & !(0x7ffffu32 << 5)) | (imm << 5);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            282 | 283 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                if v % 4 != 0 || v < -(1i128 << 27) || v >= (1i128 << 27) {
                    return Err(trunc(self));
                }
                let imm26 = (((v >> 2) as i64) as u32) & 0x3ffffff;
                let w = (insn & 0xfc00_0000) | imm26;
                self.w_at(out_idx, pos, w as u64, 4)
            }
            _ => Err(format!(
                "unsupported AArch64 relocation type {} against symbol `{}`",
                ty,
                self.sym(oid, symi).map(|x| x.name.clone()).unwrap_or_default()
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_riscv64(&mut self, oid: usize, sec: usize, off: u64, ty: u32, symi: usize, a: i64, _id: &SymId, _cls: &SymClass, out_idx: usize, pos: u64, p: u64, r: &Resolved, pcrel_hi: &HashMap<u64, u64>) -> Result<(), String> {
        let _ = (off, sec);
        let s = r.addr as i128;
        let aa = a as i128;
        let pp = p as i128;
        let target = s + aa;
        let trunc = |lk: &Self| lk.err_trunc(ty, oid, symi);
        match ty {
            0 | 51 => Ok(()),
            1 => {
                if target < i32::MIN as i128 || target > u32::MAX as i128 {
                    return Err(trunc(self));
                }
                self.w_at(out_idx, pos, target as u64, 4)
            }
            2 => self.w_at(out_idx, pos, target as u64, 8),
            16 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                if v % 2 != 0 || v < -4096 || v > 4094 {
                    return Err(trunc(self));
                }
                let imm = v as i64;
                let w = (insn & !0xfe00_0f80u32)
                    | ((((imm >> 12) & 1) as u32) << 31)
                    | ((((imm >> 5) & 0x3f) as u32) << 25)
                    | ((((imm >> 1) & 0xf) as u32) << 8)
                    | ((((imm >> 11) & 1) as u32) << 7);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            17 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                if v % 2 != 0 || v < -(1i128 << 20) || v >= (1i128 << 20) {
                    return Err(trunc(self));
                }
                let imm = v as i64;
                let w = (insn & 0xfff)
                    | ((((imm >> 20) & 1) as u32) << 31)
                    | ((((imm >> 1) & 0x3ff) as u32) << 21)
                    | ((((imm >> 11) & 1) as u32) << 20)
                    | ((((imm >> 12) & 0xff) as u32) << 12);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            18 | 19 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let insn2 = self.read_u32_at(out_idx, pos + 4)?;
                let v = target - pp;
                let hi = (v + 0x800) >> 12;
                if hi < -(1i128 << 19) || hi >= (1i128 << 19) {
                    return Err(trunc(self));
                }
                let lo = v - (hi << 12);
                let w1 = (insn & 0xfff) | ((((hi as i64) as u32) & 0xfffff) << 12);
                let w2 = (insn2 & 0xfffff) | ((((lo as i64) as u32) & 0xfff) << 20);
                self.w_at(out_idx, pos, w1 as u64, 4)?;
                self.w_at(out_idx, pos + 4, w2 as u64, 4)
            }
            23 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                let hi = (v + 0x800) >> 12;
                if hi < -(1i128 << 19) || hi >= (1i128 << 19) {
                    return Err(trunc(self));
                }
                let w = (insn & 0xfff) | ((((hi as i64) as u32) & 0xfffff) << 12);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            24 | 25 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let sym_addr = r.addr;
                let target_hi = match pcrel_hi.get(&sym_addr) {
                    Some(&t) => t,
                    None => {
                        return Err(format!(
                            "unpaired RISC-V R_RISCV_PCREL_LO12 relocation against `{}`",
                            self.sym(oid, symi).map(|x| x.name.clone()).unwrap_or_default()
                        ))
                    }
                };
                let delta = target_hi as i128 - sym_addr as i128;
                let hi = (delta + 0x800) >> 12;
                let lo = (delta - (hi << 12)) as i64;
                if lo < -2048 || lo > 2047 {
                    return Err(trunc(self));
                }
                let lo_u = (lo as u32) & 0xfff;
                let w = if ty == 24 {
                    (insn & 0xfffff) | (lo_u << 20)
                } else {
                    (insn & !0xfe00_0f80u32)
                        | ((((lo_u >> 5) & 0x7f) as u32) << 25)
                        | (((lo_u & 0x1f) as u32) << 7)
                };
                self.w_at(out_idx, pos, w as u64, 4)
            }
            26 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let hi = (target + 0x800) >> 12;
                if hi < -(1i128 << 19) || hi >= (1i128 << 19) {
                    return Err(trunc(self));
                }
                let w = (insn & 0xfff) | ((((hi as i64) as u32) & 0xfffff) << 12);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            27 | 28 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let lo = (target as u64 & 0xfff) as u32;
                let w = if ty == 27 {
                    (insn & 0xfffff) | (lo << 20)
                } else {
                    (insn & !0xfe00_0f80u32)
                        | ((((lo >> 5) & 0x7f) as u32) << 25)
                        | (((lo & 0x1f) as u32) << 7)
                };
                self.w_at(out_idx, pos, w as u64, 4)
            }
            33..=40 => {
                let width = match ty {
                    33 | 37 => 1usize,
                    34 | 38 => 2,
                    35 | 39 => 4,
                    _ => 8,
                };
                let o = pos as usize;
                if o + width > self.out_secs[out_idx].data.len() {
                    return Err(format!("relocation out of range in section `{}`", self.out_secs[out_idx].name));
                }
                let mut cur: u64 = 0;
                for i in 0..width {
                    cur |= (self.out_secs[out_idx].data[o + i] as u64) << (8 * i);
                }
                let v = if ty <= 36 {
                    cur.wrapping_add(target as u64)
                } else {
                    cur.wrapping_sub(target as u64)
                };
                self.w_at(out_idx, pos, v, width)
            }
            57 => {
                let v = target - pp;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(trunc(self));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            _ => Err(format!(
                "unsupported RISC-V relocation type {} against symbol `{}`",
                ty,
                self.sym(oid, symi).map(|x| x.name.clone()).unwrap_or_default()
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_x64(&mut self, oid: usize, sec: usize, off: u64, ty: u32, symi: usize, a: i64, id: &SymId, cls: &SymClass, out_idx: usize, pos: u64, p: u64, r: &Resolved) -> Result<(), String> {
        let _ = (off, sec);
        let s = r.addr as i128;
        let aa = a as i128;
        let pp = p as i128;
        let tls_off = r.tls_off.unwrap_or(0) as i128;
        let tls_total = self.tls_total as i128;
        let got_base = self.got_base() as i128;
        let is_section = matches!(id, SymId::Section(..));
        let plt_of = |lk: &Self| -> Option<u64> {
            lk.plt_map.get(id).map(|&i| lk.plt_addr() + 16 * (i as u64 + 1))
        };
        match ty {
            0 | 35 => Ok(()),
            1 | 38 => {
                let v: i128 = if cls.external_dyn && !cls.copy && self.et_dyn {
                    aa
                } else {
                    s + aa
                };
                self.w_at(out_idx, pos, v as u64, 8)
            }
            2 => {
                let v: i128 = if cls.external_dyn && !cls.copy && cls.ty == STT_FUNC || (cls.external_dyn && !cls.copy && cls.ty == STT_GNU_IFUNC) {
                    match plt_of(self) {
                        Some(pl) => pl as i128 + aa - pp,
                        None => s + aa - pp,
                    }
                } else {
                    s + aa - pp
                };
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            3 => {
                let e = self.got_entry_addr(id, GotKind::Normal, a).unwrap_or(0) as i128;
                self.w_at(out_idx, pos, (e + aa) as u64, 4)
            }
            4 => {
                let v: i128 = match plt_of(self) {
                    Some(pl) => pl as i128 + aa - pp,
                    None => s + aa - pp,
                };
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            9 | 41 | 42 => {
                let e = self.got_entry_addr(id, GotKind::Normal, a).unwrap_or(0) as i128;
                let v = if is_section { e - pp } else { e + aa - pp };
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            10 => {
                let base = if cls.external_dyn && !cls.copy && !self.et_dyn && (cls.ty == STT_FUNC || cls.ty == STT_GNU_IFUNC) {
                    plt_of(self).map(|pl| pl as i128).unwrap_or(s)
                } else { s };
                let v = base + aa;
                if v < 0 || v > u32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            11 => {
                let base = if cls.external_dyn && !cls.copy && !self.et_dyn && (cls.ty == STT_FUNC || cls.ty == STT_GNU_IFUNC) {
                    plt_of(self).map(|pl| pl as i128).unwrap_or(s)
                } else { s };
                let v = base + aa;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            12 => self.w_at(out_idx, pos, (s + aa) as u64, 2),
            13 => self.w_at(out_idx, pos, (s + aa - pp) as u64, 2),
            14 => self.w_at(out_idx, pos, (s + aa) as u64, 1),
            15 => self.w_at(out_idx, pos, (s + aa - pp) as u64, 1),
            16 => {
                let v: i128 = if self.et_dyn { 0 } else { 1 };
                self.w_at(out_idx, pos, v as u64, 8)
            }
            17 => {
                let v: i128 = if self.et_dyn { 0 } else { tls_off + aa };
                self.w_at(out_idx, pos, v as u64, 8)
            }
            18 => {
                let v: i128 = if self.et_dyn { 0 } else { tls_off - tls_total + aa };
                self.w_at(out_idx, pos, v as u64, 8)
            }
            19 => {
                let first = self.gd_map.get(&(id.clone(), false)).cloned().unwrap_or(0);
                let e = self.loc_addr(&DynLoc::Got(first)) as i128;
                let v = e + aa - pp;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            20 => {
                let first = self.gd_map.get(&(id.clone(), true)).cloned().unwrap_or(0);
                let e = self.loc_addr(&DynLoc::Got(first)) as i128;
                let v = e + aa - pp;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            21 => self.w_at(out_idx, pos, (tls_off + aa) as u64, 4),
            22 => {
                let e = self.got_entry_addr(id, GotKind::TlsIe, a).unwrap_or(0) as i128;
                let v = if is_section { e - pp } else { e + aa - pp };
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            23 => {
                let v = tls_off - tls_total + aa;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            24 => self.w_at(out_idx, pos, (s + aa - pp) as u64, 8),
            25 => self.w_at(out_idx, pos, (s + aa - got_base) as u64, 8),
            26 => {
                let v = got_base + aa - pp;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            27 => {
                let e = self.got_entry_addr(id, GotKind::Normal, a).unwrap_or(0) as i128;
                let v = if is_section { e } else { e + aa };
                self.w_at(out_idx, pos, v as u64, 8)
            }
            28 => {
                let e = self.got_entry_addr(id, GotKind::Normal, a).unwrap_or(0) as i128;
                let v = if is_section { e - pp } else { e + aa - pp };
                self.w_at(out_idx, pos, v as u64, 8)
            }
            29 => self.w_at(out_idx, pos, (got_base + aa - pp) as u64, 8),
            30 => {
                let slot = match self.plt_map.get(id) {
                    Some(&i) => self.gotplt_addr() + (3 + i as u64) * 8,
                    None => 0,
                } as i128;
                self.w_at(out_idx, pos, (slot + aa) as u64, 8)
            }
            32 => self.w_at(out_idx, pos, (r.size as i128 + aa) as u64, 4),
            33 => self.w_at(out_idx, pos, (r.size as i128 + aa) as u64, 8),
            34 => {
                let first = self.desc_map.get(id).cloned().unwrap_or(0);
                let e = self.loc_addr(&DynLoc::Got(first)) as i128;
                let v = e + aa - pp;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            36 => {
                if self.et_dyn {
                    self.w_at(out_idx, pos, 0, 8)?;
                    self.w_at(out_idx, pos + 8, 0, 8)
                } else {
                    Err("TLS descriptor relocation in static executable is unsupported".to_string())
                }
            }
            37 => self.w_at(out_idx, pos, (s + aa) as u64, 8),
            _ => Err(format!("unsupported relocation type {} against symbol `{}`", ty, self.sym(oid, symi).map(|x| x.name.clone()).unwrap_or_default())),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_i386(&mut self, oid: usize, sec: usize, off: u64, ty: u32, symi: usize, a: i64, id: &SymId, cls: &SymClass, out_idx: usize, pos: u64, p: u64, r: &Resolved) -> Result<(), String> {
        let _ = (off, sec);
        let s = r.addr as i128;
        let aa = a as i128;
        let pp = p as i128;
        let tls_off = r.tls_off.unwrap_or(0) as i128;
        let tls_total = self.tls_total as i128;
        let got_base = self.got_base() as i128;
        let is_section = matches!(id, SymId::Section(..));
        let plt_of = |lk: &Self| -> Option<u64> { lk.plt_map.get(id).map(|&i| lk.plt_addr() + 16 * (i as u64 + 1)) };
        let chk32 = |v: i128, lk: &Self| -> Result<(), String> {
            if v < i32::MIN as i128 || v > u32::MAX as i128 {
                Err(lk.err_trunc(ty, oid, symi))
            } else {
                Ok(())
            }
        };
        match ty {
            0 | 25 | 26 | 27 | 29 | 30 | 31 | 40 => Ok(()),
            1 => {
                let v: i128 = if cls.external_dyn && !cls.copy && self.et_dyn {
                    aa
                } else {
                    s + aa
                };
                chk32(v, self)?;
                self.w_at(out_idx, pos, v as u64, 4)
            }
            2 => {
                let v: i128 = match plt_of(self) {
                    Some(pl) if cls.external_dyn && !cls.copy => pl as i128 + aa - pp,
                    _ => s + aa - pp,
                };
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            3 | 43 => {
                let e = self.got_entry_addr(id, GotKind::Normal, a).unwrap_or(0) as i128;
                let v = if is_section { e - got_base } else { e - got_base + aa };
                self.w_at(out_idx, pos, v as u64, 4)
            }
            4 => {
                let v: i128 = match plt_of(self) {
                    Some(pl) => pl as i128 + aa - pp,
                    None => s + aa - pp,
                };
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            9 => self.w_at(out_idx, pos, (s + aa - got_base) as u64, 4),
            10 => {
                let v = got_base + aa - pp;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            11 => {
                let v: i128 = match plt_of(self) {
                    Some(pl) => pl as i128 + aa,
                    None => s + aa,
                };
                self.w_at(out_idx, pos, v as u64, 4)
            }
            14 => self.w_at(out_idx, pos, (tls_off - tls_total + aa) as u64, 4),
            15 | 33 => {
                let e = self.got_entry_addr(id, GotKind::TlsIe, a).unwrap_or(0) as i128;
                let v = if is_section { e - pp } else { e + aa - pp };
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            16 => {
                let e = self.got_entry_addr(id, GotKind::TlsIe, a).unwrap_or(0) as i128;
                let v = if is_section { e - got_base } else { e - got_base + aa };
                self.w_at(out_idx, pos, v as u64, 4)
            }
            17 => self.w_at(out_idx, pos, (tls_off - tls_total + aa) as u64, 4),
            18 | 24 => {
                let first = self.gd_map.get(&(id.clone(), false)).cloned().unwrap_or(0);
                let e = self.loc_addr(&DynLoc::Got(first)) as i128;
                self.w_at(out_idx, pos, (e - got_base + aa) as u64, 4)
            }
            19 | 28 => {
                let first = self.gd_map.get(&(id.clone(), true)).cloned().unwrap_or(0);
                let e = self.loc_addr(&DynLoc::Got(first)) as i128;
                self.w_at(out_idx, pos, (e - got_base + aa) as u64, 4)
            }
            20 => self.w_at(out_idx, pos, (s + aa) as u64, 2),
            21 => self.w_at(out_idx, pos, (s + aa - pp) as u64, 2),
            22 => self.w_at(out_idx, pos, (s + aa) as u64, 1),
            23 => self.w_at(out_idx, pos, (s + aa - pp) as u64, 1),
            32 => self.w_at(out_idx, pos, (tls_off + aa) as u64, 4),
            34 => self.w_at(out_idx, pos, (tls_total - tls_off - aa) as u64, 4),
            35 => {
                let v: i128 = if self.et_dyn { 0 } else { 1 };
                self.w_at(out_idx, pos, v as u64, 4)
            }
            36 => {
                let v: i128 = if self.et_dyn {
                    if cls.external_dyn || self.exported_dyn(id) {
                        aa
                    } else {
                        tls_off + aa
                    }
                } else {
                    tls_off + aa
                };
                self.w_at(out_idx, pos, v as u64, 4)
            }
            37 => {
                let v: i128 = if self.et_dyn {
                    if cls.external_dyn || self.exported_dyn(id) {
                        aa
                    } else {
                        tls_off + aa
                    }
                } else {
                    tls_total - tls_off - aa
                };
                self.w_at(out_idx, pos, v as u64, 4)
            }
            38 => self.w_at(out_idx, pos, (r.size as i128 + aa) as u64, 4),
            39 => {
                let first = self.desc_map.get(id).cloned().unwrap_or(0);
                let e = self.loc_addr(&DynLoc::Got(first)) as i128;
                self.w_at(out_idx, pos, (e - got_base + aa) as u64, 4)
            }
            41 => {
                if self.et_dyn {
                    self.w_at(out_idx, pos, 0, 4)?;
                    self.w_at(out_idx, pos + 4, 0, 4)
                } else {
                    Err("TLS descriptor relocation in static executable is unsupported".to_string())
                }
            }
            42 => self.w_at(out_idx, pos, (s + aa) as u64, 4),
            _ => Err(format!("unsupported relocation type {} against symbol `{}`", ty, self.sym(oid, symi).map(|x| x.name.clone()).unwrap_or_default())),
        }
    }

    fn patch_got(&mut self) -> Result<(), String> {
        let got_idx = match self.kind_index(SecKind::Got) {
            Some(i) => i,
            None => return Ok(()),
        };
        let word = if self.is64 { 8 } else { 4 };
        let entries = self.got_entries.clone();
        for (i, e) in entries.iter().enumerate() {
            let cls = self.class_of(&e.id);
            let r = self.resolve_id(&e.id);
            let tls_off = r.tls_off.unwrap_or(0) as i128;
            let content: i128 = match e.kind {
                GotKind::Normal => {
                    if cls.external_dyn && !cls.copy {
                        0
                    } else if cls.ifunc_local {
                        if self.is64 && self.dynamic_out {
                            0
                        } else {
                            r.addr as i128 + e.addend as i128
                        }
                    } else {
                        r.addr as i128 + e.addend as i128
                    }
                }
                GotKind::TlsIe => {
                    if cls.external_dyn {
                        e.addend as i128
                    } else if self.shared_out {
                        if self.exported_dyn(&e.id) {
                            e.addend as i128
                        } else {
                            tls_off + e.addend as i128
                        }
                    } else {
                        tls_off - self.tls_total as i128 + e.addend as i128
                    }
                }
                GotKind::GdMod | GotKind::LdMod => {
                    if self.et_dyn {
                        0
                    } else {
                        1
                    }
                }
                GotKind::GdOff => {
                    if self.et_dyn {
                        if !self.is64 {
                            if cls.external_dyn || self.exported_dyn(&e.id) {
                                e.addend as i128
                            } else {
                                tls_off + e.addend as i128
                            }
                        } else {
                            0
                        }
                    } else {
                        tls_off + e.addend as i128
                    }
                }
                GotKind::LdOff | GotKind::DescFirst | GotKind::DescSecond => 0,
            };
            self.w_at(got_idx, (i as u64) * word, content as u64, word as usize)?;
        }
        Ok(())
    }

    fn patch_plt(&mut self) -> Result<(), String> {
        // GOT.PL T slots for ifunc (static / i386 implicit addend).
        if let Some(gp) = self.kind_index(SecKind::GotPlt) {
            let word = if self.is64 { 8 } else { 4 };
            // GOT[0] holds the .dynamic address in the file (GNU ld does this).
            if self.dynamic_out {
                let daddr = self.sec_addr(SecKind::Dynamic);
                self.w_at(gp, 0, daddr, word as usize)?;
            }
            if !self.is64 && self.dynamic_out {
                // i386: GOT[1] initially points at PLT0's push instruction.
                let plt0_push = self.plt_addr() + 6;
                self.w_at(gp, word, plt0_push, word as usize)?;
            }
            let entries = self.plt_entries.clone();
            let plt_base = self.plt_addr();
            for (i, e) in entries.iter().enumerate() {
                let mut content: u64 = 0;
                if e.ifunc && (!self.dynamic_out || !self.is64) {
                    content = self.resolve_id(&e.id).addr;
                } else if self.dynamic_out {
                    // Lazy JUMP_SLOT: file content points at this stub's
                    // push-index instruction (stub+6); the loader adds the
                    // load base. First call lands there, pushes the index,
                    // and jumps to PLT0.
                    content = plt_base + 16 * (i as u64 + 1) + 6;
                }
                self.w_at(gp, (3 + i as u64) * word, content, word as usize)?;
            }
        }
        let plt_idx = match self.kind_index(SecKind::Plt) {
            Some(i) => i,
            None => return Ok(()),
        };
        let plt_addr = self.plt_addr();
        let gotplt = self.gotplt_addr();
        if self.is64 {
            // PLT0: push GOT[1]; jmp *GOT[2]; nop
            let mut b = vec![0u8; 16];
            b[0] = 0xff;
            b[1] = 0x35;
            let d1 = (gotplt + 8).wrapping_sub(plt_addr + 6) as u32;
            b[2..6].copy_from_slice(&d1.to_le_bytes());
            b[6] = 0xff;
            b[7] = 0x25;
            let d2 = (gotplt + 16).wrapping_sub(plt_addr + 12) as u32;
            b[8..12].copy_from_slice(&d2.to_le_bytes());
            b[12] = 0x66;
            b[13] = 0x90;
            b[14] = 0x66;
            b[15] = 0x90;
            self.write_field(plt_idx, 0, &b)?;
            let n = self.plt_entries.len();
            for i in 0..n {
                let stub = plt_addr + 16 * (i as u64 + 1);
                let slot = gotplt + (3 + i as u64) * 8;
                let mut s = vec![0u8; 16];
                s[0] = 0xff;
                s[1] = 0x25;
                let d = slot.wrapping_sub(stub + 6) as u32;
                s[2..6].copy_from_slice(&d.to_le_bytes());
                s[6] = 0x68;
                s[7..11].copy_from_slice(&(i as u32).to_le_bytes());
                s[11] = 0xe9;
                let rel = (plt_addr as i128 - (stub as i128 + 16)) as u32;
                s[12..16].copy_from_slice(&rel.to_le_bytes());
                self.write_field(plt_idx, 16 * (i as u64 + 1), &s)?;
            }
        } else {
            // PLT0: jmp *GOT[1]; push $0; jmp *GOT[2]
            let mut b = vec![0u8; 16];
            b[0] = 0xff;
            b[1] = 0x25;
            b[2..6].copy_from_slice(&((gotplt + 4) as u32).to_le_bytes());
            b[6] = 0x6a;
            b[7] = 0x00;
            b[8] = 0xff;
            b[9] = 0x25;
            b[10..14].copy_from_slice(&((gotplt + 8) as u32).to_le_bytes());
            b[14] = 0x90;
            b[15] = 0x90;
            self.write_field(plt_idx, 0, &b)?;
            let n = self.plt_entries.len();
            for i in 0..n {
                let stub = plt_addr + 16 * (i as u64 + 1);
                let slot = gotplt + (3 + i as u64) * 4;
                let mut s = vec![0u8; 16];
                s[0] = 0xff;
                s[1] = 0x25;
                s[2..6].copy_from_slice(&(slot as u32).to_le_bytes());
                s[6] = 0x68;
                s[7..11].copy_from_slice(&(i as u32).to_le_bytes());
                s[11] = 0xe9;
                let rel = (plt_addr as i128 - (stub as i128 + 16)) as u32;
                s[12..16].copy_from_slice(&rel.to_le_bytes());
                self.write_field(plt_idx, 16 * (i as u64 + 1), &s)?;
            }
        }
        Ok(())
    }

    // ----- dynamic sections -----

    fn sec_addr(&self, kind: SecKind) -> u64 {
        self.kind_index(kind).map(|i| self.out_secs[i].addr).unwrap_or(0)
    }
    fn sec_size(&self, kind: SecKind) -> u64 {
        self.kind_index(kind).map(|i| self.out_secs[i].data.len() as u64).unwrap_or(0)
    }

    fn set_sec_data(&mut self, kind: SecKind, data: Vec<u8>) -> Result<(), String> {
        if let Some(i) = self.kind_index(kind) {
            if data.len() != self.out_secs[i].data.len() {
                return Err(format!("internal size mismatch for section {}", self.out_secs[i].name));
            }
            self.out_secs[i].data = data;
        }
        Ok(())
    }

    /// Build .gnu.version/.gnu.version_r contents from per-symbol version
    /// info captured at registration. No-op when nothing is versioned.
    fn compute_versions(&mut self) {
        let mut versym: Vec<u16> = vec![0];
        // (soname, vername) -> vna_other (global index starting at 2)
        let mut index_of: HashMap<(String, String), u16> = HashMap::new();
        let mut libs_order: Vec<String> = Vec::new();
        let mut per_lib: Vec<(String, Vec<(u16, String)>)> = Vec::new();
        let mut next_other: u16 = 2;
        for e in &self.dynsyms {
            match &e.version {
                Some((ver, soname)) => {
                    let key = (soname.clone(), ver.clone());
                    let other = *index_of.entry(key.clone()).or_insert_with(|| {
                        let o = next_other;
                        next_other += 1;
                        o
                    });
                    if !libs_order.contains(soname) {
                        libs_order.push(soname.clone());
                        per_lib.push((soname.clone(), Vec::new()));
                    }
                    let entry = per_lib.iter_mut().find(|(s, _)| s == soname).unwrap();
                    if !entry.1.iter().any(|(o, _)| *o == other) {
                        entry.1.push((other, ver.clone()));
                    }
                    versym.push(other);
                }
                None => versym.push(1),
            }
        }
        if per_lib.is_empty() {
            self.versym_vals = Vec::new();
            self.verneed_bytes = Vec::new();
            self.verneed_count = 0;
            return;
        }
        let mut bytes: Vec<u8> = Vec::new();
        let nlibs = per_lib.len();
        for (li, (soname, vers)) in per_lib.iter().enumerate() {
            let file_off = self.dynstr.add(soname);
            let vn_next: u32 = if li + 1 < nlibs { 16 + 16 * vers.len() as u32 } else { 0 };
            bytes.extend_from_slice(&1u16.to_le_bytes()); // vn_version
            bytes.extend_from_slice(&(vers.len() as u16).to_le_bytes()); // vn_cnt
            bytes.extend_from_slice(&file_off.to_le_bytes());
            bytes.extend_from_slice(&16u32.to_le_bytes()); // vn_aux
            bytes.extend_from_slice(&vn_next.to_le_bytes());
            for (ai, (other, ver)) in vers.iter().enumerate() {
                let name_off = self.dynstr.add(ver);
                bytes.extend_from_slice(&elf_hash(ver).to_le_bytes());
                bytes.extend_from_slice(&0u16.to_le_bytes()); // vna_flags
                bytes.extend_from_slice(&other.to_le_bytes());
                bytes.extend_from_slice(&name_off.to_le_bytes());
                let anext: u32 = if ai + 1 < vers.len() { 16 } else { 0 };
                bytes.extend_from_slice(&anext.to_le_bytes());
            }
        }
        self.versym_vals = versym;
        self.verneed_bytes = bytes;
        self.verneed_count = nlibs;
    }

    fn build_dynsym_bytes(&self) -> Vec<u8> {
        let mut out: Vec<u8> = Vec::new();
        let put = |out: &mut Vec<u8>, name_off: u32, info: u8, other: u8, shndx: u16, value: u64, size: u64, is64: bool| {
            if is64 {
                out.extend_from_slice(&name_off.to_le_bytes());
                out.push(info);
                out.push(other);
                out.extend_from_slice(&shndx.to_le_bytes());
                out.extend_from_slice(&value.to_le_bytes());
                out.extend_from_slice(&size.to_le_bytes());
            } else {
                out.extend_from_slice(&name_off.to_le_bytes());
                out.extend_from_slice(&(value as u32).to_le_bytes());
                out.extend_from_slice(&(size as u32).to_le_bytes());
                out.push(info);
                out.push(other);
                out.extend_from_slice(&shndx.to_le_bytes());
            }
        };
        put(&mut out, 0, 0, 0, 0, 0, 0, self.is64);
        for e in &self.dynsyms {
            let noff = self.dynstr.get(&e.name);
            match &e.src {
                DynSrc::External(sym) => {
                    // COPY-relocated symbols are DEFINED dynsym entries at
                    // the copy slot (GNU ld does this; an UND entry makes
                    // ld.so skip/zero the copy for weak symbols).
                    if let Some(&ci) = self.copy_map.get(&e.name) {
                        if let Some(bi) = self.kind_index(SecKind::Bss) {
                            let value = self.out_secs[bi].addr + self.copies[ci].off;
                            put(&mut out, noff, sym.info, sym.other, (bi + 1) as u16, value, sym.size, self.is64);
                        } else {
                            put(&mut out, noff, sym.info, sym.other, 0, 0, sym.size, self.is64);
                        }
                    } else {
                        put(&mut out, noff, sym.info, sym.other, 0, 0, sym.size, self.is64);
                    }
                }
                DynSrc::Undef { bind, ty, other, size } => {
                    put(&mut out, noff, (*bind << 4) | (*ty & 0xf), *other, 0, 0, *size, self.is64);
                }
                DynSrc::Defined { oid, symi } => {
                    let s = self.sym(*oid, *symi).cloned().unwrap_or(ElfSymbol { name: String::new(), info: 0, other: 0, shndx: 0, value: 0, size: 0 });
                    if s.shndx == SHN_ABS {
                        put(&mut out, noff, s.info, s.other, SHN_ABS, s.value, s.size, self.is64);
                    } else if let Some(sec) = self.def_sec_vec(*oid, *symi) {
                        if let Some(&(oi, chunk)) = self.sec_map.get(&(*oid, sec)) {
                            let (value, shndx) = if self.out_secs[oi].is_tls {
                                (self.tls_off_of_outsec(oi, chunk) + s.value, (oi + 1) as u16)
                            } else {
                                (self.out_secs[oi].addr + chunk + s.value, (oi + 1) as u16)
                            };
                            put(&mut out, noff, s.info, s.other, shndx, value, s.size, self.is64);
                        } else {
                            put(&mut out, noff, s.info, s.other, 0, 0, s.size, self.is64);
                        }
                    } else {
                        put(&mut out, noff, s.info, s.other, SHN_ABS, s.value, s.size, self.is64);
                    }
                }
                DynSrc::Common { name } => {
                    let (bind, ty, other, size) = match self.globals.get(name) {
                        Some(GKind::Common { oid, symi, bind, .. }) => {
                            let s = self.sym(*oid, *symi);
                            let ty = s.map(|x| x.ty()).unwrap_or(STT_OBJECT);
                            let other = s.map(|x| x.other).unwrap_or(0);
                            let sz = self.global_common.get(name).map(|c| c.size).unwrap_or(0);
                            (*bind, ty, other, sz)
                        }
                        _ => (STB_GLOBAL, STT_OBJECT, 0, 0),
                    };
                    let (value, shndx) = match self.global_common.get(name) {
                        Some(c) if c.is_tls => {
                            if let Some(ti) = self.kind_index(SecKind::Tbss) {
                                (self.tls_off_of_outsec(ti, c.off), (ti + 1) as u16)
                            } else {
                                (c.off, SHN_ABS)
                            }
                        }
                        Some(c) => {
                            if let Some(bi) = self.kind_index(SecKind::Bss) {
                                (self.out_secs[bi].addr + c.off, (bi + 1) as u16)
                            } else {
                                (c.off, SHN_ABS)
                            }
                        }
                        None => (0, 0),
                    };
                    put(&mut out, noff, (bind << 4) | (ty & 0xf), other, shndx, value, size, self.is64);
                }
            }
        }
        out
    }

    fn build_dynamic_sections(&mut self) -> Result<(), String> {
        if !self.dynamic_out {
            if !self.iplt_relocs.is_empty() {
                let mut data: Vec<u8> = Vec::new();
                if self.is64 {
                    let mut v: Vec<(u64, i64)> = self.iplt_relocs.clone();
                    v.sort_by_key(|x| x.0);
                    for (off, add) in v {
                        data.extend_from_slice(&off.to_le_bytes());
                        data.extend_from_slice(&((37u64).to_le_bytes()));
                        data.extend_from_slice(&add.to_le_bytes());
                    }
                } else {
                    let mut v: Vec<(u64, i64)> = self.iplt_relocs.clone();
                    v.sort_by_key(|x| x.0);
                    for (off, _) in v {
                        data.extend_from_slice(&(off as u32).to_le_bytes());
                        data.extend_from_slice(&((42u32).to_le_bytes()));
                    }
                }
                self.set_sec_data(SecKind::RelaIplt, data)?;
            }
            return Ok(());
        }
        // dynsym
        let ds = self.build_dynsym_bytes();
        self.set_sec_data(SecKind::Dynsym, ds)?;
        // dynstr (already sized; copy builder data)
        let dstr = self.dynstr.data.clone();
        self.set_sec_data(SecKind::Dynstr, dstr)?;
        if self.verneed_count > 0 {
            let mut vdata: Vec<u8> = Vec::new();
            for v in &self.versym_vals { vdata.extend_from_slice(&v.to_le_bytes()); }
            self.set_sec_data(SecKind::Versym, vdata)?;
            let vb = self.verneed_bytes.clone();
            self.set_sec_data(SecKind::Verneed, vb)?;
        }
        // hash
        {
            let count = self.dynsyms.len() + 1;
            let nbucket = count.max(1) as u32;
            let mut buckets = vec![0u32; nbucket as usize];
            let mut chains = vec![0u32; count];
            for (i, e) in self.dynsyms.iter().enumerate() {
                let idx = (i + 1) as u32;
                let b = (elf_hash(&e.name) % nbucket) as usize;
                chains[idx as usize] = buckets[b];
                buckets[b] = idx;
            }
            let mut data: Vec<u8> = Vec::new();
            data.extend_from_slice(&nbucket.to_le_bytes());
            data.extend_from_slice(&(count as u32).to_le_bytes());
            for b in &buckets {
                data.extend_from_slice(&b.to_le_bytes());
            }
            for c in &chains {
                data.extend_from_slice(&c.to_le_bytes());
            }
            self.set_sec_data(SecKind::Hash, data)?;
        }
        // relocations
        {
            let mut dyn_data: Vec<u8> = Vec::new();
            let mut plt_data: Vec<u8> = Vec::new();
            let mut put = |data: &mut Vec<u8>, r: &DynRelocOut, is64: bool| {
                if is64 {
                    data.extend_from_slice(&r.offset.to_le_bytes());
                    let info = ((r.sym as u64) << 32) | (r.ty as u64);
                    data.extend_from_slice(&info.to_le_bytes());
                    data.extend_from_slice(&r.addend.to_le_bytes());
                } else {
                    data.extend_from_slice(&(r.offset as u32).to_le_bytes());
                    let info = ((r.sym as u32) << 8) | (r.ty & 0xff);
                    data.extend_from_slice(&info.to_le_bytes());
                }
            };
            for r in &self.dyn_relocs {
                if r.jmp {
                    put(&mut plt_data, r, self.is64);
                } else {
                    put(&mut dyn_data, r, self.is64);
                }
            }
            self.set_sec_data(SecKind::RelaDyn, dyn_data)?;
            self.set_sec_data(SecKind::RelaPlt, plt_data)?;
        }
        // dynamic tags
        {
            let tags = self.build_dynamic_tags();
            let mut data: Vec<u8> = Vec::new();
            for (t, v) in &tags {
                if self.is64 {
                    data.extend_from_slice(&t.to_le_bytes());
                    data.extend_from_slice(&v.to_le_bytes());
                } else {
                    data.extend_from_slice(&(*t as i32).to_le_bytes());
                    data.extend_from_slice(&(*v as u32).to_le_bytes());
                }
            }
            if data.len() != self.sec_size(SecKind::Dynamic) as usize {
                return Err(format!("internal dynamic section size mismatch: built {} allocated {}", data.len(), self.sec_size(SecKind::Dynamic)));
            }
            self.set_sec_data(SecKind::Dynamic, data)?;
        }
        Ok(())
    }

    fn build_dynamic_tags(&self) -> Vec<(i64, u64)> {
        let mut tags: Vec<(i64, u64)> = Vec::new();
        for &off in &self.needed_offsets {
            tags.push((1, off as u64));
        }
        tags.push((4, self.sec_addr(SecKind::Hash)));
        tags.push((5, self.sec_addr(SecKind::Dynstr)));
        tags.push((6, self.sec_addr(SecKind::Dynsym)));
        tags.push((10, self.sec_size(SecKind::Dynstr)));
        tags.push((11, if self.is64 { 24 } else { 16 }));
        if self.verneed_count > 0 {
            tags.push((0x6ffffff0, self.sec_addr(SecKind::Versym)));
            tags.push((0x6ffffffe, self.sec_addr(SecKind::Verneed)));
            tags.push((0x6fffffff, self.verneed_count as u64));
        }
        if self.et_dyn && !self.shared_out {
            // PIE main program: ld.so expects a DT_DEBUG slot (filled at runtime).
            tags.push((21, 0));
        }
        if let Some(i) = self.name_index(".init") {
            tags.push((12, self.out_secs[i].addr));
        }
        if let Some(i) = self.name_index(".fini") {
            tags.push((13, self.out_secs[i].addr));
        }
        if let Some(i) = self.name_index(".init_array") {
            tags.push((25, self.out_secs[i].addr));
            tags.push((27, self.out_secs[i].data.len() as u64));
        }
        if let Some(i) = self.name_index(".fini_array") {
            tags.push((26, self.out_secs[i].addr));
            tags.push((28, self.out_secs[i].data.len() as u64));
        }
        if let Some(i) = self.name_index(".preinit_array") {
            tags.push((32, self.out_secs[i].addr));
            tags.push((33, self.out_secs[i].data.len() as u64));
        }
        let has_dyn = self.dyn_relocs.iter().any(|r| !r.jmp);
        let has_plt = self.dyn_relocs.iter().any(|r| r.jmp);
        if has_dyn {
            if self.is64 {
                tags.push((7, self.sec_addr(SecKind::RelaDyn)));
                tags.push((8, self.sec_size(SecKind::RelaDyn)));
                tags.push((9, 24));
            } else {
                tags.push((17, self.sec_addr(SecKind::RelaDyn)));
                tags.push((18, self.sec_size(SecKind::RelaDyn)));
                tags.push((19, 8));
            }
        }
        if has_plt {
            tags.push((23, self.sec_addr(SecKind::RelaPlt)));
            tags.push((2, self.sec_size(SecKind::RelaPlt)));
            tags.push((20, 7));
        }
        if self.kind_index(SecKind::GotPlt).is_some() {
            tags.push((3, self.sec_addr(SecKind::GotPlt)));
        }
        if self.text_rel {
            tags.push((22, 0));
        }
        tags.push((0, 0));
        tags
    }

    fn finish(&mut self) -> Result<Vec<u8>, String> {
        // Append symtab/strtab/shstrtab out sections.
        let symtab_idx;
        let strtab_idx;
        let shstrtab_idx;
        if !self.strip {
            symtab_idx = self.out_secs.len();
            self.out_secs.push(OutSec { name: ".symtab".to_string(), ty: SHT_SYMTAB, flags: 0, align: 8, entsize: if self.is64 { 24 } else { 16 }, data: Vec::new(), group: Group::None, rank: 0, kind: SecKind::Symtab, is_tls: false, link: 0, info: 0, addr: 0, offset: 0 });
            strtab_idx = self.out_secs.len();
            self.out_secs.push(OutSec { name: ".strtab".to_string(), ty: SHT_STRTAB, flags: 0, align: 1, entsize: 0, data: Vec::new(), group: Group::None, rank: 0, kind: SecKind::Strtab, is_tls: false, link: 0, info: 0, addr: 0, offset: 0 });
        } else {
            symtab_idx = usize::MAX;
            strtab_idx = usize::MAX;
        }
        shstrtab_idx = self.out_secs.len();
        self.out_secs.push(OutSec { name: ".shstrtab".to_string(), ty: SHT_STRTAB, flags: 0, align: 1, entsize: 0, data: Vec::new(), group: Group::None, rank: 0, kind: SecKind::Shstrtab, is_tls: false, link: 0, info: 0, addr: 0, offset: 0 });

        // Link/info fixups (indices are out_secs position + 1 for NULL).
        let idx1 = |pos: Option<usize>| -> usize { pos.map(|p| p + 1).unwrap_or(0) };
        let dynsym_i = self.kind_index(SecKind::Dynsym);
        let dynstr_i = self.kind_index(SecKind::Dynstr);
        let hash_i = self.kind_index(SecKind::Hash);
        let rela_dyn_i = self.kind_index(SecKind::RelaDyn);
        let rela_plt_i = self.kind_index(SecKind::RelaPlt);
        let rela_iplt_i = self.kind_index(SecKind::RelaIplt);
        let dyn_i = self.kind_index(SecKind::Dynamic);
        if let Some(i) = dynsym_i {
            self.out_secs[i].link = idx1(dynstr_i);
            self.out_secs[i].info = 1;
        }
        if let Some(i) = hash_i {
            self.out_secs[i].link = idx1(dynsym_i);
        }
        if let Some(i) = rela_dyn_i {
            self.out_secs[i].link = idx1(dynsym_i);
        }
        if let Some(i) = rela_plt_i {
            self.out_secs[i].link = idx1(dynsym_i);
        }
        if let Some(i) = rela_iplt_i {
            self.out_secs[i].link = if symtab_idx != usize::MAX { symtab_idx + 1 } else { 0 };
        }
        if let Some(i) = dyn_i {
            self.out_secs[i].link = idx1(dynstr_i);
        }
        if let Some(i) = self.kind_index(SecKind::Versym) {
            self.out_secs[i].link = idx1(dynsym_i);
        }
        if let Some(i) = self.kind_index(SecKind::Verneed) {
            self.out_secs[i].link = idx1(dynstr_i);
            self.out_secs[i].info = self.verneed_count as u32;
        }
        if symtab_idx != usize::MAX {
            self.out_secs[symtab_idx].link = strtab_idx + 1;
        }

        if !self.strip {
            let (data, strdata, locals) = self.build_symtab(symtab_idx);
            self.out_secs[symtab_idx].data = data;
            self.out_secs[symtab_idx].info = locals as u32;
            self.out_secs[strtab_idx].data = strdata;
        }

        // shstrtab
        let mut shstr = StrTab::new();
        let mut name_offs: Vec<u32> = Vec::new();
        for s in &self.out_secs {
            name_offs.push(shstr.add(&s.name));
        }
        self.out_secs[shstrtab_idx].data = shstr.data.clone();

        // Entry.
        let entry_val: u64 = if self.shared_out {
            0
        } else {
            let id = SymId::Global(self.entry.clone());
            self.resolve_id(&id).addr
        };
        let etype: u16 = if self.et_dyn { ET_DYN } else { ET_EXEC };

        // Non-alloc file offsets.
        let mut cursor: u64 = self.header_size;
        for s in &self.out_secs {
            if s.group != Group::None && s.ty != SHT_NOBITS {
                cursor = cursor.max(s.offset + s.data.len() as u64);
            }
        }
        cursor = align_up(cursor, 8);
        let mut sym_str_offsets: Vec<u64> = vec![0; self.out_secs.len()];
        for i in 0..self.out_secs.len() {
            if self.out_secs[i].group == Group::None {
                let al = align_up(cursor, self.out_secs[i].align.max(1));
                sym_str_offsets[i] = al;
                cursor = al + self.out_secs[i].data.len() as u64;
            }
        }
        let shentsize: u64 = if self.is64 { 64 } else { 40 };
        let shoff = align_up(cursor, 8);
        let shnum = self.out_secs.len() as u64 + 1;
        let total = shoff + shnum * shentsize;
        let mut file = vec![0u8; total as usize];

        // Phdrs.
        let mut phdrs: Vec<SegDesc> = Vec::new();
        if self.dynamic_out && !self.shared_out {
            if let Some(i) = self.kind_index(SecKind::Interp) {
                let s = &self.out_secs[i];
                phdrs.push(SegDesc { ty: PT_INTERP, flags: 4, offset: s.offset, vaddr: s.addr, filesz: s.data.len() as u64, memsz: s.data.len() as u64, align: 1 });
            }
        }
        for l in &self.loads.clone() {
            phdrs.push(l.clone());
        }
        if self.dynamic_out {
            if let Some(i) = self.kind_index(SecKind::Dynamic) {
                let s = &self.out_secs[i];
                phdrs.push(SegDesc { ty: PT_DYNAMIC, flags: 6, offset: s.offset, vaddr: s.addr, filesz: s.data.len() as u64, memsz: s.data.len() as u64, align: if self.is64 { 8 } else { 4 } });
            }
        }
        // PT_TLS
        {
            let rw = self.group_secs(Group::Rw);
            let tls_list: Vec<usize> = rw.into_iter().filter(|&i| self.out_secs[i].is_tls).collect();
            if let Some(&first) = tls_list.first() {
                let start_off = self.out_secs[first].offset;
                let start_addr = self.out_secs[first].addr;
                let mut file_end = start_off;
                let mut mem_end = start_off;
                let mut max_align: u64 = 1;
                for &i in &tls_list {
                    let s = &self.out_secs[i];
                    max_align = max_align.max(s.align);
                    if s.ty != SHT_NOBITS {
                        file_end = file_end.max(s.offset + s.data.len() as u64);
                    }
                    mem_end = mem_end.max(s.offset + s.data.len() as u64);
                }
                phdrs.push(SegDesc { ty: PT_TLS_, flags: 4, offset: start_off, vaddr: start_addr, filesz: file_end - start_off, memsz: mem_end - start_off, align: max_align });
            }
        }
        phdrs.push(SegDesc { ty: PT_GNU_STACK, flags: 6, offset: 0, vaddr: 0, filesz: 0, memsz: 0, align: 0x10 });
        if phdrs.len() as u64 != self.phnum {
            return Err(format!("internal phdr count mismatch: built {} computed {}", phdrs.len(), self.phnum));
        }

        let ehsize: u64 = if self.is64 { 64 } else { 52 };
        let phentsize: u64 = if self.is64 { 56 } else { 32 };
        let phoff = ehsize;
        // ELF header.
        {
            let mut e: Vec<u8> = Vec::new();
            e.extend_from_slice(&[0x7f, b'E', b'L', b'F']);
            e.push(if self.is64 { 2 } else { 1 });
            e.push(1);
            e.push(1);
            e.push(0);
            e.extend_from_slice(&[0u8; 8]);
            e.extend_from_slice(&etype.to_le_bytes());
            e.extend_from_slice(&self.machine.to_le_bytes());
            e.extend_from_slice(&1u32.to_le_bytes());
            if self.is64 {
                e.extend_from_slice(&entry_val.to_le_bytes());
                e.extend_from_slice(&phoff.to_le_bytes());
                e.extend_from_slice(&shoff.to_le_bytes());
                e.extend_from_slice(&0u32.to_le_bytes());
                e.extend_from_slice(&(ehsize as u16).to_le_bytes());
                e.extend_from_slice(&(phentsize as u16).to_le_bytes());
                e.extend_from_slice(&((phdrs.len() as u16) & 0xffff).to_le_bytes());
                e.extend_from_slice(&(shentsize as u16).to_le_bytes());
                e.extend_from_slice(&(shnum as u16).to_le_bytes());
                e.extend_from_slice(&((shstrtab_idx as u64 + 1) as u16).to_le_bytes());
            } else {
                e.extend_from_slice(&(entry_val as u32).to_le_bytes());
                e.extend_from_slice(&(phoff as u32).to_le_bytes());
                e.extend_from_slice(&(shoff as u32).to_le_bytes());
                e.extend_from_slice(&0u32.to_le_bytes());
                e.extend_from_slice(&(ehsize as u16).to_le_bytes());
                e.extend_from_slice(&(phentsize as u16).to_le_bytes());
                e.extend_from_slice(&((phdrs.len() as u16) & 0xffff).to_le_bytes());
                e.extend_from_slice(&(shentsize as u16).to_le_bytes());
                e.extend_from_slice(&(shnum as u16).to_le_bytes());
                e.extend_from_slice(&((shstrtab_idx as u64 + 1) as u16).to_le_bytes());
            }
            file[..e.len()].copy_from_slice(&e);
        }
        // Phdrs.
        for (i, p) in phdrs.iter().enumerate() {
            let base = (phoff as usize) + i * (phentsize as usize);
            let mut b: Vec<u8> = Vec::new();
            if self.is64 {
                b.extend_from_slice(&p.ty.to_le_bytes());
                b.extend_from_slice(&p.flags.to_le_bytes());
                b.extend_from_slice(&p.offset.to_le_bytes());
                b.extend_from_slice(&p.vaddr.to_le_bytes());
                b.extend_from_slice(&p.vaddr.to_le_bytes());
                b.extend_from_slice(&p.filesz.to_le_bytes());
                b.extend_from_slice(&p.memsz.to_le_bytes());
                b.extend_from_slice(&p.align.to_le_bytes());
            } else {
                b.extend_from_slice(&p.ty.to_le_bytes());
                b.extend_from_slice(&(p.offset as u32).to_le_bytes());
                b.extend_from_slice(&(p.vaddr as u32).to_le_bytes());
                b.extend_from_slice(&(p.vaddr as u32).to_le_bytes());
                b.extend_from_slice(&(p.filesz as u32).to_le_bytes());
                b.extend_from_slice(&(p.memsz as u32).to_le_bytes());
                b.extend_from_slice(&p.flags.to_le_bytes());
                b.extend_from_slice(&(p.align as u32).to_le_bytes());
            }
            file[base..base + b.len()].copy_from_slice(&b);
        }
        // Section data.
        for (i, s) in self.out_secs.iter().enumerate() {
            if s.ty == SHT_NOBITS {
                continue;
            }
            let off = if s.group == Group::None {
                sym_str_offsets[i] as usize
            } else {
                s.offset as usize
            };
            if off + s.data.len() <= file.len() {
                file[off..off + s.data.len()].copy_from_slice(&s.data);
            }
        }
        // Section headers.
        for i in 0..self.out_secs.len() {
            let s = self.out_secs[i].clone();
            let base = (shoff as usize) + (i + 1) * (shentsize as usize);
            let (off, addr) = if s.group == Group::None {
                (sym_str_offsets[i], 0u64)
            } else {
                (s.offset, s.addr)
            };
            let mut b: Vec<u8> = Vec::new();
            if self.is64 {
                b.extend_from_slice(&name_offs[i].to_le_bytes());
                b.extend_from_slice(&s.ty.to_le_bytes());
                b.extend_from_slice(&s.flags.to_le_bytes());
                b.extend_from_slice(&addr.to_le_bytes());
                b.extend_from_slice(&off.to_le_bytes());
                b.extend_from_slice(&(s.data.len() as u64).to_le_bytes());
                b.extend_from_slice(&(s.link as u32).to_le_bytes());
                b.extend_from_slice(&s.info.to_le_bytes());
                b.extend_from_slice(&s.align.to_le_bytes());
                b.extend_from_slice(&s.entsize.to_le_bytes());
            } else {
                b.extend_from_slice(&name_offs[i].to_le_bytes());
                b.extend_from_slice(&s.ty.to_le_bytes());
                b.extend_from_slice(&(s.flags as u32).to_le_bytes());
                b.extend_from_slice(&(addr as u32).to_le_bytes());
                b.extend_from_slice(&(off as u32).to_le_bytes());
                b.extend_from_slice(&(s.data.len() as u32).to_le_bytes());
                b.extend_from_slice(&(s.link as u32).to_le_bytes());
                b.extend_from_slice(&s.info.to_le_bytes());
                b.extend_from_slice(&(s.align as u32).to_le_bytes());
                b.extend_from_slice(&(s.entsize as u32).to_le_bytes());
            }
            file[base..base + b.len()].copy_from_slice(&b);
        }
        Ok(file)
    }

    fn build_symtab(&self, _symtab_idx: usize) -> (Vec<u8>, Vec<u8>, usize) {
        let mut strtab = StrTab::new();
        #[derive(Clone)]
        struct OSym {
            name: String,
            info: u8,
            other: u8,
            shndx: u16,
            value: u64,
            size: u64,
        }
        let mut locals: Vec<OSym> = Vec::new();
        locals.push(OSym { name: String::new(), info: 0, other: 0, shndx: 0, value: 0, size: 0 });
        // Section symbols.
        for (i, s) in self.out_secs.iter().enumerate() {
            if matches!(s.kind, SecKind::Symtab | SecKind::Strtab | SecKind::Shstrtab) {
                continue;
            }
            let v = if s.group == Group::None { 0 } else { s.addr };
            locals.push(OSym { name: String::new(), info: STT_SECTION, other: 0, shndx: (i + 1) as u16, value: v, size: 0 });
        }
        let n_section_syms = locals.len();
        let _ = n_section_syms;
        // Named locals.
        for oid in 0..self.objs.len() {
            for symi in 0..self.objs[oid].ef.symbols.len() {
                let s = &self.objs[oid].ef.symbols[symi];
                if s.bind() != STB_LOCAL || s.name.is_empty() {
                    continue;
                }
                if s.ty() == STT_SECTION || s.ty() == 4 {
                    continue;
                }
                if s.shndx == SHN_ABS {
                    locals.push(OSym { name: s.name.clone(), info: s.info, other: s.other, shndx: SHN_ABS, value: s.value, size: s.size });
                } else if s.shndx == SHN_COMMON {
                    if let Some(c) = self.local_common.get(&(oid, symi)) {
                        let (value, shndx) = if c.is_tls {
                            match self.kind_index(SecKind::Tbss) {
                                Some(ti) => (self.tls_off_of_outsec(ti, c.off), (ti + 1) as u16),
                                None => (c.off, SHN_ABS),
                            }
                        } else {
                            match self.kind_index(SecKind::Bss) {
                                Some(bi) => (self.out_secs[bi].addr + c.off, (bi + 1) as u16),
                                None => (c.off, SHN_ABS),
                            }
                        };
                        locals.push(OSym { name: s.name.clone(), info: s.info, other: s.other, shndx, value, size: c.size });
                    }
                } else if s.shndx != 0 {
                    if let Some(sec) = self.def_sec_vec(oid, symi) {
                        if let Some(&(oi, chunk)) = self.sec_map.get(&(oid, sec)) {
                            let value = if self.out_secs[oi].is_tls {
                                self.tls_off_of_outsec(oi, chunk) + s.value
                            } else {
                                self.out_secs[oi].addr + chunk + s.value
                            };
                            locals.push(OSym { name: s.name.clone(), info: s.info, other: s.other, shndx: (oi + 1) as u16, value, size: s.size });
                        }
                    }
                }
            }
        }
        let nlocals = locals.len();
        let mut syms: Vec<OSym> = locals;
        // Globals.
        for name in &self.gorder {
            match self.globals.get(name) {
                Some(GKind::Def { oid, symi }) => {
                    let s = match self.sym(*oid, *symi) {
                        Some(s) => s.clone(),
                        None => continue,
                    };
                    if s.shndx == SHN_ABS {
                        syms.push(OSym { name: name.clone(), info: s.info, other: s.other, shndx: SHN_ABS, value: s.value, size: s.size });
                    } else if let Some(sec) = self.def_sec_vec(*oid, *symi) {
                        if let Some(&(oi, chunk)) = self.sec_map.get(&(*oid, sec)) {
                            let value = if self.out_secs[oi].is_tls {
                                self.tls_off_of_outsec(oi, chunk) + s.value
                            } else {
                                self.out_secs[oi].addr + chunk + s.value
                            };
                            syms.push(OSym { name: name.clone(), info: s.info, other: s.other, shndx: (oi + 1) as u16, value, size: s.size });
                        }
                    }
                }
                Some(GKind::Common { oid, symi, .. }) => {
                    let s = self.sym(*oid, *symi).cloned();
                    let (info, other) = s.as_ref().map(|x| (x.info, x.other)).unwrap_or(((STB_GLOBAL << 4) | STT_OBJECT, 0));
                    if let Some(c) = self.global_common.get(name) {
                        let (value, shndx) = if c.is_tls {
                            match self.kind_index(SecKind::Tbss) {
                                Some(ti) => (self.tls_off_of_outsec(ti, c.off), (ti + 1) as u16),
                                None => (c.off, SHN_ABS),
                            }
                        } else {
                            match self.kind_index(SecKind::Bss) {
                                Some(bi) => (self.out_secs[bi].addr + c.off, (bi + 1) as u16),
                                None => (c.off, SHN_ABS),
                            }
                        };
                        syms.push(OSym { name: name.clone(), info, other, shndx, value, size: c.size });
                    }
                    let _ = info;
                }
                Some(GKind::Shared { sym, .. }) => {
                    if self.dynamic_out {
                        syms.push(OSym { name: name.clone(), info: sym.info, other: sym.other, shndx: 0, value: 0, size: sym.size });
                    }
                }
                Some(GKind::Undef { bind, ty, other, size }) => {
                    if *bind == STB_WEAK || self.shared_out {
                        syms.push(OSym { name: name.clone(), info: (*bind << 4) | (*ty & 0xf), other: *other, shndx: 0, value: 0, size: *size });
                    }
                }
                Some(GKind::Synth) => {
                    let v = *self.synth_values.get(name).unwrap_or(&0);
                    syms.push(OSym { name: name.clone(), info: (STB_GLOBAL << 4) | STT_NOTYPE, other: 0, shndx: SHN_ABS, value: v, size: 0 });
                }
                None => {}
            }
        }
        let mut data: Vec<u8> = Vec::new();
        for s in &syms {
            let noff = strtab.add(&s.name);
            if self.is64 {
                data.extend_from_slice(&noff.to_le_bytes());
                data.push(s.info);
                data.push(s.other);
                data.extend_from_slice(&s.shndx.to_le_bytes());
                data.extend_from_slice(&s.value.to_le_bytes());
                data.extend_from_slice(&s.size.to_le_bytes());
            } else {
                data.extend_from_slice(&noff.to_le_bytes());
                data.extend_from_slice(&(s.value as u32).to_le_bytes());
                data.extend_from_slice(&(s.size as u32).to_le_bytes());
                data.push(s.info);
                data.push(s.other);
                data.extend_from_slice(&s.shndx.to_le_bytes());
            }
        }
        (data, strtab.data, nlocals)
    }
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

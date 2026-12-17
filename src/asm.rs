//! Structured assembly program, x86/x86-64 assembler (incl. GNU text subset), and -S rendering.
//! Owner: asm agent.
//! Design: codegen emits AsmProgram items. `assemble` encodes Instructions with fixed-size
//! choices (near jmp/jcc/call always rel32; movabs for 64-bit immediates to regs when value
//! does not fit imm32 sign-extended trick - encoder decides deterministically from operands
//! alone, NO label-dependent sizing except jumps which are forced rel32) so a single pass
//! with forward fixups works. Labels defined in same section resolve locally; references to
//! labels in other sections/functions become symbol relocations if a symbol exists, else
//! section+addend relocations against the section symbol (for local labels .L* referenced
//! across sections, emit section reloc).
//! assemble_text: parses GNU AT&T assembly (subset below) -> AsmProgram -> assemble bytes.
//! Directives: .text/.data/.bss/.section/.globl/.global/.weak/.type/.size/.align/.p2align/
//! .balign/.byte/.short/.word/.long/.int/.quad/.xword/.space/.zero/.comm/.ascii/.asciz/.string/
//! .fill/.rept/.endr (rept with counter exprs incl. constant folding of simple arithmetic),
//! .macro/.endm (parameter substitution \n and \@), .if/.ifdef/.ifndef/.else/.endif,
//! .equiv/.set (constant symbols), .local, .hidden/.protected/.internal (accept, map visibility
//! ignored), .previous, .pushsection/.popsection, .ident (ignore), .file/.loc (record line info
//! for DWARF when assembling .S with -g), .cfi_* (accept and ignore), .warning/.error.
//! Instructions text parsing: mnemonic with prefixes (lock, rep, repz, repnz, bnd ignore),
//! size suffixes b/w/l/q, operands: regs (%rax,%eax,%ax,%al,%ah,%xmm0,%st(0),%rip), immediates
//! ($expr incl. symbols and char consts), memory disp(base,index,scale) incl. symbolic
//! displacements foo(%rip), foo@GOTPCREL(%rip), foo@PLT, foo@GOT(%reg) on i386, absolute
//! symbols, labels (named and numeric 1b/1f with local label scopes), expressions in
//! displacements/immediates: constant arithmetic + - * / << >> | & ~ () and symbol +/- const.
//! Encoder must cover at minimum the instruction set codegen emits (see codegen spec) PLUS
//! common kernel inline-asm instructions: movabs, movbe, cmpxchg, xadd, bts/btr/btc/bt,
//! setcc, cmovcc, pushf/popf/pushfq/popfq, mfence/sfence/lfence, pause, cpuid, rdtsc/rdtscp,
//! swapgs, wrmsr/rdmsr, in/out (all widths/imm forms), cli/sti/hlt/int3/ud2/syscall/sysenter,
//! lzcnt/tzcnt/popcnt, crc32 (f2 prefix forms - basic), fxsave/fxrstor (0f ae /0,/1), movnti,
//! movntq/movaps/movups/movdqa etc SSE moves, cvt*, ucomis/comis, rep movs/stos/lods/scas/cmps
//! (string ops with size suffixes), xchg, bswap, rol/ror/rcl/rcr/shld/shrd, imul forms,
//! div/idiv/mul, cdqo/cqo/cdqe/movslq, neg/not/inc/dec, leave/enter, nop (+ multi-byte nop
//! hint encodings 0f 1f), movmskps/pd, pmovmskb, ptest (66 0f 38 17), movq xmm<->reg, pinsr/
//! pextr minimal, endbr64 (f3 0f 1e fa) emitted for .note.gnu.property? accept and encode.
//! Unknown mnemonic => Err("unsupported instruction '<mn>'") - driver surfaces it; kernel
//! build iteration adds encodings as needed. NEVER silently emit nops for unknown ops.
//! i686 mode: same encoder with operand-size/address defaults flipped (32-bit), REX absent,
//! char/short forms, segment:fs: quad forms via %fs: prefixes in operand parse (accept prefix
//! and encode 64/65 prefix for fs/gs on memory operands).

use crate::elf::{ObjectFile, ObjReloc, ObjSection, ObjSymbol, Shndx, SHT_NOBITS, SHT_PROGBITS, STB_GLOBAL, STB_LOCAL, STB_WEAK, STT_FUNC, STT_NOTYPE, STT_OBJECT, STT_SECTION};
use crate::target::Arch;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Reg {
    RAX, RBX, RCX, RDX, RSI, RDI, RBP, RSP,
    R8, R9, R10, R11, R12, R13, R14, R15,
    RIP,
    XMM0, XMM1, XMM2, XMM3, XMM4, XMM5, XMM6, XMM7,
    XMM8, XMM9, XMM10, XMM11, XMM12, XMM13, XMM14, XMM15,
    YMM0, YMM1, YMM2, YMM3, YMM4, YMM5, YMM6, YMM7,
    YMM8, YMM9, YMM10, YMM11, YMM12, YMM13, YMM14, YMM15,
    ST0, ST1, ST2, ST3, ST4, ST5, ST6, ST7,
    SEGES, SEGCS, SEGSS, SEGDS, SEGFS, SEGGS,
    CR0, CR1, CR2, CR3, CR4, CR5, CR6, CR7, CR8,
    DR0, DR1, DR2, DR3, DR4, DR5, DR6, DR7,
}

impl Reg {
    pub fn num(&self) -> u32 {
        match self {
            Reg::RAX => 0, Reg::RCX => 1, Reg::RDX => 2, Reg::RBX => 3,
            Reg::RSP => 4, Reg::RBP => 5, Reg::RSI => 6, Reg::RDI => 7,
            Reg::R8 => 8, Reg::R9 => 9, Reg::R10 => 10, Reg::R11 => 11,
            Reg::R12 => 12, Reg::R13 => 13, Reg::R14 => 14, Reg::R15 => 15,
            Reg::RIP => 5,
            Reg::XMM0 => 0, Reg::XMM1 => 1, Reg::XMM2 => 2, Reg::XMM3 => 3,
            Reg::XMM4 => 4, Reg::XMM5 => 5, Reg::XMM6 => 6, Reg::XMM7 => 7,
            Reg::XMM8 => 8, Reg::XMM9 => 9, Reg::XMM10 => 10, Reg::XMM11 => 11,
            Reg::XMM12 => 12, Reg::XMM13 => 13, Reg::XMM14 => 14, Reg::XMM15 => 15,
            Reg::YMM0 => 0, Reg::YMM1 => 1, Reg::YMM2 => 2, Reg::YMM3 => 3,
            Reg::YMM4 => 4, Reg::YMM5 => 5, Reg::YMM6 => 6, Reg::YMM7 => 7,
            Reg::YMM8 => 8, Reg::YMM9 => 9, Reg::YMM10 => 10, Reg::YMM11 => 11,
            Reg::YMM12 => 12, Reg::YMM13 => 13, Reg::YMM14 => 14, Reg::YMM15 => 15,
            Reg::ST0 => 0, Reg::ST1 => 1, Reg::ST2 => 2, Reg::ST3 => 3,
            Reg::ST4 => 4, Reg::ST5 => 5, Reg::ST6 => 6, Reg::ST7 => 7,
            Reg::SEGFS => 4, Reg::SEGGS => 5, Reg::SEGES => 0, Reg::SEGCS => 1, Reg::SEGSS => 2, Reg::SEGDS => 3,
            Reg::CR0 => 0, Reg::CR1 => 1, Reg::CR2 => 2, Reg::CR3 => 3, Reg::CR4 => 4,
            Reg::CR5 => 5, Reg::CR6 => 6, Reg::CR7 => 7, Reg::CR8 => 8,
            Reg::DR0 => 0, Reg::DR1 => 1, Reg::DR2 => 2, Reg::DR3 => 3,
            Reg::DR4 => 4, Reg::DR5 => 5, Reg::DR6 => 6, Reg::DR7 => 7,
        }
    }
    pub fn is_cr(&self) -> bool {
        matches!(self, Reg::CR0 | Reg::CR1 | Reg::CR2 | Reg::CR3 | Reg::CR4 | Reg::CR5 | Reg::CR6 | Reg::CR7 | Reg::CR8)
    }
    pub fn is_dr(&self) -> bool {
        matches!(self, Reg::DR0 | Reg::DR1 | Reg::DR2 | Reg::DR3 | Reg::DR4 | Reg::DR5 | Reg::DR6 | Reg::DR7)
    }
    pub fn seg_code(&self) -> Option<u32> {
        match self {
            Reg::SEGES => Some(0), Reg::SEGCS => Some(1), Reg::SEGSS => Some(2),
            Reg::SEGDS => Some(3), Reg::SEGFS => Some(4), Reg::SEGGS => Some(5),
            _ => None,
        }
    }
    pub fn is_xmm(&self) -> bool {
        matches!(self, Reg::XMM0 | Reg::XMM1 | Reg::XMM2 | Reg::XMM3 | Reg::XMM4 | Reg::XMM5 | Reg::XMM6 | Reg::XMM7
            | Reg::XMM8 | Reg::XMM9 | Reg::XMM10 | Reg::XMM11 | Reg::XMM12 | Reg::XMM13 | Reg::XMM14 | Reg::XMM15)
    }
    pub fn is_ymm(&self) -> bool {
        matches!(self, Reg::YMM0 | Reg::YMM1 | Reg::YMM2 | Reg::YMM3 | Reg::YMM4 | Reg::YMM5 | Reg::YMM6 | Reg::YMM7
            | Reg::YMM8 | Reg::YMM9 | Reg::YMM10 | Reg::YMM11 | Reg::YMM12 | Reg::YMM13 | Reg::YMM14 | Reg::YMM15)
    }
    pub fn is_vec(&self) -> bool { self.is_xmm() || self.is_ymm() }
    pub fn is_st(&self) -> bool {
        matches!(self, Reg::ST0 | Reg::ST1 | Reg::ST2 | Reg::ST3 | Reg::ST4 | Reg::ST5 | Reg::ST6 | Reg::ST7)
    }
    pub fn name(&self, size: u8) -> String {
        match self {
            Reg::RAX => match size { 1 => "%al", 2 => "%ax", 4 => "%eax", _ => "%rax" }.to_string(),
            Reg::RBX => match size { 1 => "%bl", 2 => "%bx", 4 => "%ebx", _ => "%rbx" }.to_string(),
            Reg::RCX => match size { 1 => "%cl", 2 => "%cx", 4 => "%ecx", _ => "%rcx" }.to_string(),
            Reg::RDX => match size { 1 => "%dl", 2 => "%dx", 4 => "%edx", _ => "%rdx" }.to_string(),
            Reg::RSI => match size { 1 => "%sil", 2 => "%si", 4 => "%esi", _ => "%rsi" }.to_string(),
            Reg::RDI => match size { 1 => "%dil", 2 => "%di", 4 => "%edi", _ => "%rdi" }.to_string(),
            Reg::RBP => match size { 1 => "%bpl", 2 => "%bp", 4 => "%ebp", _ => "%rbp" }.to_string(),
            Reg::RSP => match size { 1 => "%spl", 2 => "%sp", 4 => "%esp", _ => "%rsp" }.to_string(),
            Reg::R8 => match size { 1 => "%r8b", 2 => "%r8w", 4 => "%r8d", _ => "%r8" }.to_string(),
            Reg::R9 => match size { 1 => "%r9b", 2 => "%r9w", 4 => "%r9d", _ => "%r9" }.to_string(),
            Reg::R10 => match size { 1 => "%r10b", 2 => "%r10w", 4 => "%r10d", _ => "%r10" }.to_string(),
            Reg::R11 => match size { 1 => "%r11b", 2 => "%r11w", 4 => "%r11d", _ => "%r11" }.to_string(),
            Reg::R12 => match size { 1 => "%r12b", 2 => "%r12w", 4 => "%r12d", _ => "%r12" }.to_string(),
            Reg::R13 => match size { 1 => "%r13b", 2 => "%r13w", 4 => "%r13d", _ => "%r13" }.to_string(),
            Reg::R14 => match size { 1 => "%r14b", 2 => "%r14w", 4 => "%r14d", _ => "%r14" }.to_string(),
            Reg::R15 => match size { 1 => "%r15b", 2 => "%r15w", 4 => "%r15d", _ => "%r15" }.to_string(),
            Reg::RIP => "%rip".to_string(),
            Reg::XMM0 | Reg::XMM1 | Reg::XMM2 | Reg::XMM3 | Reg::XMM4 | Reg::XMM5 | Reg::XMM6 | Reg::XMM7
            | Reg::XMM8 | Reg::XMM9 | Reg::XMM10 | Reg::XMM11 | Reg::XMM12 | Reg::XMM13 | Reg::XMM14 | Reg::XMM15 => format!("%xmm{}", self.num()),
            Reg::YMM0 | Reg::YMM1 | Reg::YMM2 | Reg::YMM3 | Reg::YMM4 | Reg::YMM5 | Reg::YMM6 | Reg::YMM7
            | Reg::YMM8 | Reg::YMM9 | Reg::YMM10 | Reg::YMM11 | Reg::YMM12 | Reg::YMM13 | Reg::YMM14 | Reg::YMM15 => format!("%ymm{}", self.num()),
            Reg::ST0 | Reg::ST1 | Reg::ST2 | Reg::ST3 | Reg::ST4 | Reg::ST5 | Reg::ST6 | Reg::ST7 => format!("%st({})", self.num()),
            Reg::SEGES => "%es".to_string(), Reg::SEGCS => "%cs".to_string(), Reg::SEGSS => "%ss".to_string(),
            Reg::SEGDS => "%ds".to_string(), Reg::SEGFS => "%fs".to_string(), Reg::SEGGS => "%gs".to_string(),
            Reg::CR0 | Reg::CR1 | Reg::CR2 | Reg::CR3 | Reg::CR4 | Reg::CR5 | Reg::CR6 | Reg::CR7 | Reg::CR8 => format!("%cr{}", self.num()),
            Reg::DR0 | Reg::DR1 | Reg::DR2 | Reg::DR3 | Reg::DR4 | Reg::DR5 | Reg::DR6 | Reg::DR7 => format!("%dr{}", self.num()),
        }
    }
    pub fn from_name(s: &str) -> Option<Reg> {
        let s = s.strip_prefix('%').unwrap_or(s);
        Some(match s.to_lowercase().as_str() {
            "rax" | "eax" | "ax" | "al" | "ah" => Reg::RAX,
            "rbx" | "ebx" | "bx" | "bl" | "bh" => Reg::RBX,
            "rcx" | "ecx" | "cx" | "cl" | "ch" => Reg::RCX,
            "rdx" | "edx" | "dx" | "dl" | "dh" => Reg::RDX,
            "rsi" | "esi" | "si" | "sil" => Reg::RSI,
            "rdi" | "edi" | "di" | "dil" => Reg::RDI,
            "rbp" | "ebp" | "bp" | "bpl" => Reg::RBP,
            "rsp" | "esp" | "sp" | "spl" => Reg::RSP,
            "r8" | "r8d" | "r8w" | "r8b" => Reg::R8,
            "r9" | "r9d" | "r9w" | "r9b" => Reg::R9,
            "r10" | "r10d" | "r10w" | "r10b" => Reg::R10,
            "r11" | "r11d" | "r11w" | "r11b" => Reg::R11,
            "r12" | "r12d" | "r12w" | "r12b" => Reg::R12,
            "r13" | "r13d" | "r13w" | "r13b" => Reg::R13,
            "r14" | "r14d" | "r14w" | "r14b" => Reg::R14,
            "r15" | "r15d" | "r15w" | "r15b" => Reg::R15,
            "rip" | "eip" => Reg::RIP,
            "es" => Reg::SEGES, "cs" => Reg::SEGCS, "ss" => Reg::SEGSS,
            "ds" => Reg::SEGDS, "fs" => Reg::SEGFS, "gs" => Reg::SEGGS,
            "cr0" => Reg::CR0, "cr1" => Reg::CR1, "cr2" => Reg::CR2, "cr3" => Reg::CR3,
            "cr4" => Reg::CR4, "cr5" => Reg::CR5, "cr6" => Reg::CR6, "cr7" => Reg::CR7, "cr8" => Reg::CR8,
            "dr0" | "db0" => Reg::DR0, "dr1" | "db1" => Reg::DR1, "dr2" | "db2" => Reg::DR2, "dr3" | "db3" => Reg::DR3,
            "dr4" | "db4" => Reg::DR4, "dr5" | "db5" => Reg::DR5, "dr6" | "db6" => Reg::DR6, "dr7" | "db7" => Reg::DR7,
            x if x.starts_with("xmm") => {
                let n: u32 = x[3..].parse().ok()?;
                if n > 15 { return None; }
                [Reg::XMM0, Reg::XMM1, Reg::XMM2, Reg::XMM3, Reg::XMM4, Reg::XMM5, Reg::XMM6, Reg::XMM7,
                 Reg::XMM8, Reg::XMM9, Reg::XMM10, Reg::XMM11, Reg::XMM12, Reg::XMM13, Reg::XMM14, Reg::XMM15][n as usize]
            }
            x if x.starts_with("ymm") => {
                let n: u32 = x[3..].parse().ok()?;
                if n > 15 { return None; }
                [Reg::YMM0, Reg::YMM1, Reg::YMM2, Reg::YMM3, Reg::YMM4, Reg::YMM5, Reg::YMM6, Reg::YMM7,
                 Reg::YMM8, Reg::YMM9, Reg::YMM10, Reg::YMM11, Reg::YMM12, Reg::YMM13, Reg::YMM14, Reg::YMM15][n as usize]
            }
            "st" => Reg::ST0,
            x if x.starts_with("st(") && x.ends_with(')') => {
                let n: u32 = x[3..x.len() - 1].parse().ok()?;
                [Reg::ST0, Reg::ST1, Reg::ST2, Reg::ST3, Reg::ST4, Reg::ST5, Reg::ST6, Reg::ST7][n as usize]
            }
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelocHint { None, PcRel, GotPcRel, Plt, Gotoff }

#[derive(Clone, Debug, PartialEq)]
pub struct Mem {
    pub base: Option<Reg>,
    pub index: Option<Reg>,
    pub scale: u32,
    pub disp: i64,
    pub sym: Option<(String, i64)>,
    pub hint: RelocHint,
    pub seg: u8,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Operand {
    Reg(Reg),
    Imm(i64),
    ImmSym(String, i64, RelocHint),
    Mem(Mem),
    Sym(String, i64, RelocHint),
    Label(String),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Insn {
    pub op: String,
    pub prefixes: Vec<String>,
    pub size: u8,
    pub args: Vec<Operand>,
    pub line: u32,
    pub file: u32,
}

impl Insn {
    pub fn new(op: &str, args: Vec<Operand>) -> Self {
        Self { op: op.to_string(), prefixes: Vec::new(), size: 0, args, line: 0, file: 0 }
    }
    pub fn sized(op: &str, size: u8, args: Vec<Operand>) -> Self {
        Self { op: op.to_string(), prefixes: Vec::new(), size, args, line: 0, file: 0 }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelocKind { Abs64, Abs32, Abs16, Abs8, Pc32, Pc64, Pc16 }

#[derive(Clone, Debug, PartialEq)]
pub enum AsmItem {
    Section { name: String, flags: u64, entsize: u64 },
    Label(String),
    Instr(Insn),
    Bytes(Vec<u8>),
    Space(usize),
    DataReloc { kind: RelocKind, sym: String, addend: i64 },
    /// Data directive whose expression needs assembly-time label values
    /// (evaluated by the core after layout, e.g. alternative-patch sizes
    /// computed from numeric labels defined in other asm statements).
    DataExpr { size: u8, expr: String },
    /// .skip whose size expression needs assembly-time label values
    /// (alternative-instruction padding computed from cross-section labels).
    DataSkip { expr: String, fill: u8 },
    RawText(String),
    SwitchLine { file: u32, line: u32 },
    Align(usize),
    SymbolSize { name: String, size: i64 },
}

#[derive(Clone, Debug, PartialEq)]
pub struct AsmSymbol {
    pub name: String,
    pub section: Option<String>,
    pub bind: u8,
    pub ty: u8,
    pub weak: bool,
    pub size: u64,
    pub common_align: Option<u64>,
    pub alias: Option<String>,
    pub hidden: bool,
    /// Absolute symbol assigned by `name = expr` / `.set name, const`
    /// (GAS emits SHN_ABS symbols, e.g. piggy.S's z_input_len).
    pub abs: Option<u64>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct AsmProgram {
    pub items: Vec<AsmItem>,
    pub symbols: Vec<AsmSymbol>,
    pub machine: u16,
    pub is64: bool,
    pub pic: bool,
}

#[derive(Clone, Debug)]
pub struct SectionInfo { pub name: String, pub index: usize, pub size: u64, pub align: u64 }

#[derive(Clone, Debug)]
pub struct SymbolInfo { pub name: String, pub section: String, pub offset: u64, pub size: u64, pub is_func: bool }

#[derive(Clone, Debug, Default)]
pub struct AssemblyInfo {
    pub sections: Vec<SectionInfo>,
    pub symbols: Vec<SymbolInfo>,
    pub line_rows: Vec<(String, u64, u32, u32)>,
}

// NOTE: the RSP arm above intentionally wrote "%esp" via replace to avoid
// a transcription slip; it evaluates to "%esp".

pub fn assemble(prog: &AsmProgram, arch: Arch) -> Result<Vec<u8>, String> {
    let (obj, _info) = assemble_to_object(prog, arch)?;
    Ok(crate::elf::write_object(&obj, prog.machine, prog.is64))
}

// ============================ core assembler ============================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FixKind { Abs64, Abs32, Abs32S, Abs16, Abs8, Pc32, Pc64, Pc16, Pc8, GotPcRel, Plt32, Gotoff, Got32 }

fn reloc_ty(kind: FixKind, is64: bool) -> u32 {
    if is64 {
        match kind {
            FixKind::Abs64 => 1, FixKind::Pc32 => 2, FixKind::Got32 => 3, FixKind::Plt32 => 4,
            FixKind::GotPcRel => 9, FixKind::Abs32 => 10, FixKind::Abs32S => 11,
            FixKind::Abs16 => 12, FixKind::Pc16 => 13, FixKind::Abs8 => 14, FixKind::Pc8 => 15,
            FixKind::Pc64 => 24, FixKind::Gotoff => 25,
        }
    } else {
        match kind {
            FixKind::Abs64 => 1, FixKind::Abs32 | FixKind::Abs32S => 1, FixKind::Pc32 => 2,
            FixKind::Got32 | FixKind::GotPcRel => 3, FixKind::Plt32 => 4, FixKind::Gotoff => 9,
            FixKind::Abs16 => 20, FixKind::Pc16 => 21, FixKind::Abs8 => 22, FixKind::Pc8 => 23,
            FixKind::Pc64 => 1,
        }
    }
}

#[derive(Clone, Debug)]
struct Pending {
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

struct SecBuild {
    name: String,
    flags: u64,
    entsize: u64,
    ty: u32,
    align: u64,
    data: Vec<u8>,
    explicit_flags: bool,
}

fn infer_flags(name: &str) -> u64 {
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

fn infer_nobits(name: &str) -> bool {
    name == ".bss" || name.starts_with(".bss.") || name.starts_with(".tbss") || name.ends_with(".bss") || name == ".tbss"
}

const SYMDIFF_SEP: char = '\x1f';

struct Core {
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
    fn new(is64: bool, nobits_over: HashSet<String>) -> Self {
        Core { secs: Vec::new(), sec_map: HashMap::new(), labels: HashMap::new(), label_order: Vec::new(), deferred: Vec::new(),
               cur: None, pendings: Vec::new(), sizes: Vec::new(), rows: Vec::new(), cur_file: 0, cur_line: 0,
               skip_sizes: HashMap::new(), is64, addr16: false, pic: false, nobits_over }
    }
    fn ctx(&self) -> Ctx { Ctx { is64: self.is64, addr16: self.addr16, pic: self.pic } }
    fn get_sec(&mut self, name: &str, flags: u64, entsize: u64) -> usize {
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
    fn ensure_cur(&mut self) -> usize {
        match self.cur {
            Some(i) => i,
            None => { let i = self.get_sec(".text", 0, 0); self.cur = Some(i); i }
        }
    }
    fn cur_off(&self) -> u64 {
        match self.cur { Some(i) => self.secs[i].data.len() as u64, None => 0 }
    }
    fn record_row(&mut self, sec: usize, off: u64, file: u32, line: u32) {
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
    fn prescan(&self, items: &[AsmItem]) -> Result<HashMap<usize, i64>, String> {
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

    fn process(&mut self, items: &[AsmItem]) -> Result<(), String> {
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
                    let (bytes, mut pends) = encode_insn(insn, self.ctx())?;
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
struct SymB {
    name: String,
    bind: u8,
    ty: u8,
    other: u8,
    shndx: Shndx,
    value: u64,
    size: u64,
    ord: usize,
}

fn write_field(data: &mut [u8], off: usize, size: u8, val: i64) {
    let v = val as u64;
    for i in 0..size as usize {
        if off + i < data.len() { data[off + i] = ((v >> (8 * i)) & 0xff) as u8; }
    }
}

fn short_branch_target(insn: &Insn) -> Option<String> {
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
fn relax_short_branches(items: &mut Vec<AsmItem>, is64: bool, addr16: bool, pic: bool) -> Result<(), String> {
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

fn assemble_core(prog: &AsmProgram, arch: Arch, nobits_over: HashSet<String>) -> Result<(ObjectFile, AssemblyInfo), String> {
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
    // discover undefined symbols referenced by fixups, in encounter order
    for p in &core.pendings {
        let sym = &p.sym;
        if sym == "." || sym.contains(SYMDIFF_SEP) { continue; }
        if by_name.contains_key(sym) || labels_snapshot.contains_key(sym) { continue; }
        by_name.insert(sym.clone(), builders.len());
        builders.push(SymB { name: sym.clone(), bind: STB_GLOBAL, ty: STT_NOTYPE, other: 0,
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
    let mut emit_builder = |b: &SymB, symbols: &mut Vec<ObjSymbol>, final_idx: &mut HashMap<String, usize>| {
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
                    else if p.kind == FixKind::GotPcRel && is64 { p.add - suffix }
                    else { p.add };
            (idx, a)
        } else if let Some((lsec, loff)) = label {
            let a = if p.data_pc { loff as i64 + p.add }
                    else if p.pc_start { loff as i64 + p.add + p.pos as i64 }
                    else if is_pc_end { loff as i64 + p.add - suffix }
                    else if p.kind == FixKind::GotPcRel && is64 { loff as i64 + p.add - suffix }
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
        info.sections.push(SectionInfo { name: s.name.clone(), index: i, size: s.data.len() as u64, align: s.align });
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

pub fn assemble_text(text: &str, arch: Arch, file_name: &str) -> Result<Vec<u8>, String> {
    let (prog, nobits) = parse_text_program(text, arch, file_name, None, None)?;
    let (obj, _info) = assemble_core(&prog, arch, nobits)?;
    let (machine, is64) = if arch == Arch::X86_64 { (62u16, true) } else { (3u16, false) };
    Ok(crate::elf::write_object(&obj, machine, is64))
}

pub fn parse_raw_text(text: &str, arch: Arch, scope: u32, init_section: &str) -> Result<Vec<AsmItem>, String> {
    let (prog, _nobits) = parse_text_program(text, arch, "", Some(scope), Some(init_section))?;
    Ok(prog.items)
}
// ============================ encoder ============================

#[derive(Clone, Debug)]
struct PPart { pos: usize, size: u8, kind: FixKind, sym: String, add: i64, pc_start: bool }

fn mkpp(pos: usize, size: u8, kind: FixKind, sym: String, add: i64) -> PPart {
    PPart { pos, size, kind, sym, add, pc_start: false }
}

#[derive(Clone, Copy)]
struct Ctx { is64: bool, addr16: bool, pic: bool }

#[derive(Clone, Debug)]
struct Norm {
    full: String,          // lowercased mnemonic as written (prefix words removed)
    prefixes: Vec<String>,
    base: String,          // size-suffix-stripped form
    suffix: Option<u8>,
    code16: bool,          // .code16 directive: explicit 16-bit code
    code16gcc: bool,       // .code16gcc directive: 16-bit code for 32-bit C output
    addr16: bool,          // .code16/.code16gcc: default address size 16
    code32: bool,          // .code32 section in a 64-bit object
    code64: bool,          // .code64 section in a 16/32-bit object
    short_jump: bool,      // internal marker: encode jmp/jcc with rel8 form
    hw16: bool,            // instruction executes with a 16-bit code-segment default
    gcc16: bool,           // 16-bit mode with 32-bit C ABI defaults (call/ret)
}

fn cc_code(s: &str) -> Option<u8> {
    Some(match s {
        "o" => 0, "no" => 1, "b" | "c" | "nae" => 2, "ae" | "nb" | "nc" => 3,
        "e" | "z" => 4, "ne" | "nz" => 5, "be" | "na" => 6, "a" | "nbe" => 7,
        "s" => 8, "ns" => 9, "p" | "pe" => 10, "np" | "po" => 11,
        "l" | "nge" => 12, "ge" | "nl" => 13, "le" | "ng" => 14, "g" | "nle" => 15,
        _ => return None,
    })
}

fn suffix_size(c: char) -> Option<u8> {
    match c { 'b' => Some(1), 'w' => Some(2), 'l' => Some(4), 'q' => Some(8), _ => None }
}

const NO_STRIP: &[&str] = &[
    "sbb", "movabs", "cmpxchg", "xchg", "xadd", "movbe", "imul", "mul", "div", "idiv",
    "pushf", "popf", "cbw", "cwd", "cdqe", "pushfq", "popfq", "pushfd", "popfd",
    "movsb", "movsw", "movsl", "movsq", "lodsb", "lodsw", "lodsl", "lodsq",
    "stosb", "stosw", "stosl", "stosq", "cmpsb", "cmpsw", "cmpsl", "cmpsq",
    "scasb", "scasw", "scasl", "scasq", "insb", "insw", "insl", "insq",
    "outsb", "outsw", "outsl", "outsq", "xlatb", "movsxd", "sal", "bswap",
    "pinsrb", "pextrb", "movslq",
];

fn normalize(insn: &Insn) -> Norm {
    let raw = insn.op.trim().to_lowercase();
    let mut prefixes: Vec<String> = insn.prefixes.iter().map(|p| p.trim().trim_end_matches(':').to_lowercase()).collect();
    let mut words: Vec<&str> = raw.split_whitespace().collect();
    if words.is_empty() { words.push(""); }
    // strip prefix words from op text itself
    loop {
        if words.len() <= 1 { break; }
        let w0 = words[0];
        if is_prefix_word(w0) { prefixes.push(w0.to_string()); words.remove(0); }
        else if let Some(dot) = w0.find('.') {
            if is_prefix_word(&w0[..dot]) {
                prefixes.push(w0[..dot].to_string());
                let rest = w0[dot + 1..].to_string();
                words[0] = Box::leak(rest.into_boxed_str());
            } else { break; }
        } else { break; }
    }
    let full = words.join(" ");
    let full = full.split_whitespace().next().unwrap_or("").to_string();
    let mut base = full.clone();
    let mut suffix: Option<u8> = None;
    let no_strip = NO_STRIP.contains(&full.as_str()) || KNOWN_BASES.contains(&full.as_str()) || is_cc_mnemonic(&full);
    if !no_strip {
        if let Some(last) = full.chars().last() {
            if let Some(sz) = suffix_size(last) {
                if full.len() > 2 {
                    let stem = &full[..full.len() - 1];
                    // don't strip conditionals / sse endings here; dispatch tries full first
                    base = stem.to_string();
                    suffix = Some(sz);
                }
            }
        }
    }
    // Code-size mode tags pushed by the text parser (".code16" etc.).
    let code16 = prefixes.iter().any(|p| p == "__code16");
    let code16gcc = prefixes.iter().any(|p| p == "__code16gcc");
    let code32 = prefixes.iter().any(|p| p == "__code32");
    let code64 = prefixes.iter().any(|p| p == "__code64");
    let short_jump = prefixes.iter().any(|p| p == "__rcc_short");
    prefixes.retain(|p| !matches!(p.as_str(), "__code16" | "__code16gcc" | "__code32" | "__code64" | "__rcc_short"));
    Norm { full, prefixes, base, suffix, code16, code16gcc, addr16: code16 || code16gcc,
           code32, code64, short_jump, hw16: false, gcc16: false }
}

fn is_prefix_word(w: &str) -> bool {
    matches!(w, "lock" | "rep" | "repz" | "repe" | "repnz" | "repne" | "bnd" | "notrack")
}

impl Norm {
    fn has_prefix(&self, p: &str) -> bool { self.prefixes.iter().any(|x| x == p) }
    fn eff_size(&self, insn: &Insn, is64: bool) -> u8 {
        if insn.size != 0 { insn.size } else if let Some(s) = self.suffix { s } else if is64 { 8 } else { 4 }
    }
}

// hi-byte register markers inserted by the text parser: "hi<argidx>:<code 4..7>"
fn hi_code(insn: &Insn, argidx: usize) -> Option<u32> {
    let key = format!("hi{}:", argidx);
    for p in &insn.prefixes {
        if let Some(rest) = p.strip_prefix(&key) {
            if let Ok(c) = rest.trim().parse::<u32>() { return Some(c); }
        }
    }
    None
}

fn reg_code(insn: &Insn, argidx: usize, r: Reg) -> (u32, bool) {
    if let Some(c) = hi_code(insn, argidx) { return (c, false); }
    (r.num() & 7, r.num() > 7)
}

fn op_reg(op: &Operand) -> Option<Reg> {
    if let Operand::Reg(r) = op { Some(*r) } else { None }
}

fn to_mem(op: &Operand) -> Option<Mem> {
    match op {
        Operand::Mem(m) => Some(m.clone()),
        Operand::Sym(name, add, hint) => Some(Mem { base: None, index: None, scale: 0, disp: *add,
            sym: Some((name.clone(), 0)), hint: *hint, seg: 0 }),
        Operand::Label(name) => Some(Mem { base: None, index: None, scale: 0, disp: 0,
            sym: Some((name.clone(), 0)), hint: RelocHint::None, seg: 0 }),
        _ => None,
    }
}

fn is_memlike(op: &Operand) -> bool {
    matches!(op, Operand::Mem(_) | Operand::Sym(..) | Operand::Label(_))
}

#[derive(Clone, Debug)]
struct RmPlan {
    modrm_head: u8, // mod + rm bits (reg field zero)
    sib: Option<u8>,
    disp: Vec<u8>,
    fix: Option<(FixKind, String, i64, u8)>,
    ext_b: bool,
    ext_x: bool,
    seg: u8,
    addr67: bool,
}

fn w16(v: i16, n: usize) -> Vec<u8> { v.to_le_bytes()[..n].to_vec() }

fn plan_rm16(m: &Mem) -> Option<RmPlan> {
    if !(m.scale == 0 || m.scale == 1) { return None; }
    let bn = m.base.map(|b| b.num());
    let inx = m.index.map(|b| b.num());
    let ok = |n: u32| matches!(n, 3 | 5 | 6 | 7);
    if bn.map_or(false, |n| !ok(n)) || inx.map_or(false, |n| !ok(n)) { return None; }
    if bn.is_none() && inx.is_none() {
        if let Some((name, add)) = &m.sym {
            return Some(RmPlan { modrm_head: 6, sib: None, disp: vec![0u8; 2],
                                 fix: Some((FixKind::Abs16, name.clone(), *add + m.disp, 2)),
                                 ext_b: false, ext_x: false, seg: m.seg, addr67: false });
        }
        if (-32768..=32767).contains(&m.disp) {
            return Some(RmPlan { modrm_head: 6, sib: None, disp: w16(m.disp as i16, 2), fix: None,
                                 ext_b: false, ext_x: false, seg: m.seg, addr67: false });
        }
        return None;
    }
    if m.sym.is_some() { return None; }
    let rm: u8 = match (bn, inx) {
        (Some(3), Some(6)) => 0, (Some(3), Some(7)) => 1,
        (Some(5), Some(6)) => 2, (Some(5), Some(7)) => 3,
        (None, Some(6)) => 4, (None, Some(7)) => 5,
        (Some(5), None) => 6, (Some(3), None) => 7,
        (Some(6), None) => 4, (Some(7), None) => 5,
        _ => return None,
    };
    let (modbits, disp): (u8, Vec<u8>) = if m.disp == 0 && rm != 6 {
        (0x00, Vec::new())
    } else if (-128..=127).contains(&m.disp) {
        (0x40, vec![m.disp as u8])
    } else if (-32768..=32767).contains(&m.disp) {
        (0x80, w16(m.disp as i16, 2))
    } else { return None; };
    Some(RmPlan { modrm_head: modbits | rm, sib: None, disp, fix: None,
                   ext_b: false, ext_x: false, seg: m.seg, addr67: false })
}

fn plan_rm(insn: &Insn, argidx: usize, op: &Operand, ctx: Ctx) -> Result<RmPlan, String> {
    if let Operand::Reg(r) = op {
        let (code, ext) = reg_code(insn, argidx, *r);
        return Ok(RmPlan { modrm_head: 0xC0 | ((code & 7) as u8), sib: None, disp: Vec::new(), fix: None,
                           ext_b: ext, ext_x: false, seg: 0, addr67: false });
    }
    let m = to_mem(op).ok_or_else(|| format!("unsupported instruction '{}': bad rm operand", insn.op))?;
    let seg = m.seg;
    if let Some(b) = m.base { if b == Reg::RIP && !ctx.is64 { return Err("rip-relative addressing not available in i686 mode".to_string()); } }
    let rip_rel = ctx.is64 && m.base == Some(Reg::RIP);
    if rip_rel && m.index.is_some() { return Err("rip-relative addressing cannot have an index register".to_string()); }
    let mut addr67 = false;
    if ctx.addr16 && !rip_rel {
        if let Some(p) = plan_rm16(&m) { return Ok(p); }
        addr67 = true;
    }
    let base_none = m.base.is_none();
    let scale_bits: u8 = match m.scale { 0 | 1 => 0, 2 => 1, 4 => 2, 8 => 3,
        s => return Err(format!("invalid scale {}", s)) };
    // choose mod / disp size
    #[allow(clippy::type_complexity)]
    let (modbits, disp, fix): (u8, Vec<u8>, Option<(FixKind, String, i64, u8)>) = if rip_rel {
        if let Some((name, add)) = &m.sym {
            let kind = match m.hint {
                RelocHint::GotPcRel => FixKind::GotPcRel,
                RelocHint::Gotoff => FixKind::Gotoff,
                RelocHint::Plt => FixKind::Plt32,
                _ => FixKind::Pc32,
            };
            (0x00, vec![0u8; 4], Some((kind, name.clone(), *add, 4)))
        } else {
            (0x00, (m.disp as i32).to_le_bytes().to_vec(), None)
        }
    } else if base_none && m.index.is_none() {
        // absolute 32-bit displacement
        if let Some((name, add)) = &m.sym {
            let kind = match m.hint {
                RelocHint::PcRel => FixKind::Pc32,
                RelocHint::GotPcRel => if ctx.is64 { FixKind::GotPcRel } else { FixKind::Got32 },
                RelocHint::Gotoff => FixKind::Gotoff,
                RelocHint::Plt => FixKind::Plt32,
                RelocHint::None => FixKind::Abs32S,
            };
            (0x00, vec![0u8; 4], Some((kind, name.clone(), *add, 4)))
        } else {
            (0x00, (m.disp as i32).to_le_bytes().to_vec(), None)
        }
    } else if base_none {
        // index only, no base: mod=0, SIB base=5, disp32 always
        if let Some((name, add)) = &m.sym {
            let kind = if m.hint == RelocHint::Gotoff { FixKind::Gotoff }
                       else if m.hint == RelocHint::GotPcRel && !ctx.is64 { FixKind::Got32 }
                       else { FixKind::Abs32S };
            (0x00, vec![0u8; 4], Some((kind, name.clone(), *add, 4)))
        } else {
            (0x00, (m.disp as i32).to_le_bytes().to_vec(), None)
        }
    } else if let Some((name, add)) = &m.sym {
        let kind = match m.hint {
            RelocHint::PcRel => FixKind::Pc32,
            RelocHint::GotPcRel => if ctx.is64 { FixKind::Abs32S } else { FixKind::Got32 },
            RelocHint::Gotoff => FixKind::Gotoff,
            RelocHint::Plt => FixKind::Plt32,
            RelocHint::None => FixKind::Abs32S,
        };
        (0x80, vec![0u8; 4], Some((kind, name.clone(), *add, 4)))
    } else {
        let basenum = m.base.unwrap().num() & 7;
        if m.disp == 0 && basenum != 5 { (0x00, Vec::new(), None) }
        else if (-128..=127).contains(&m.disp) { (0x40, vec![m.disp as u8], None) }
        else { (0x80, (m.disp as i32).to_le_bytes().to_vec(), None) }
    };
    let mut ext_b = false;
    let mut ext_x = false;
    let sib_needed;
    let rm_bits: u8;
    if rip_rel {
        sib_needed = false; rm_bits = 5;
    } else if base_none && m.index.is_none() && !rip_rel {
        if ctx.is64 {
            // SIB with no base: rm=4, scale=0, index=4 (none), base=5
            let plan_sib = 0x25u8;
            return Ok(RmPlan { modrm_head: modbits | 4, sib: Some(plan_sib), disp, fix,
                               ext_b: false, ext_x: false, seg, addr67: false });
        } else {
            sib_needed = false; rm_bits = 5;
        }
    } else {
        let basenum = m.base.map(|b| b.num()).unwrap_or(5);
        ext_b = basenum > 7;
        sib_needed = m.index.is_some() || (basenum & 7) == 4;
        rm_bits = if sib_needed { 4 } else { (basenum & 7) as u8 };
    }
    let mut sib = None;
    if sib_needed && !rip_rel {
        let idx_code: u8 = match m.index {
            None => 4,
            Some(r) => {
                let (c, e) = reg_code(insn, argidx, r);
                ext_x = e;
                if c == 4 && !e { return Err("rsp cannot be used as index register".to_string()); }
                (c & 7) as u8
            }
        };
        let base_code: u8 = match m.base { None => 5, Some(b) => (b.num() & 7) as u8 };
        sib = Some((scale_bits << 6) | (idx_code << 3) | base_code);
    }
    Ok(RmPlan { modrm_head: modbits | rm_bits, sib, disp, fix, ext_b, ext_x, seg, addr67 })
}

fn emit_rm(out: &mut Vec<u8>, pparts: &mut Vec<PPart>, plan: &RmPlan, reg_field: u32) {
    out.push(plan.modrm_head | ((reg_field & 7) as u8) << 3);
    if let Some(s) = plan.sib { out.push(s); }
    if let Some((kind, name, add, fsz)) = &plan.fix {
        let pos = out.len();
        pparts.push(mkpp(pos, *fsz, *kind, name.clone(), *add));
    }
    out.extend_from_slice(&plan.disp);
}

fn rm_seg(insn: &Insn, idx: usize) -> u8 {
    match insn.args.get(idx) { Some(op) => to_mem(op).map(|m| m.seg).unwrap_or(0), None => 0 }
}

fn op16_for(norm: &Norm, sz: u8) -> bool {
    // In a 16-bit code segment the hardware default operand size is 16,
    // so 32-bit operands need a 0x66 prefix. In 32/64-bit modes the 0x66
    // prefix instead selects a 16-bit operand.
    if norm.hw16 { sz == 4 } else { sz == 2 }
}

fn stack_op_size(insn: &Insn, norm: &Norm, ctx: Ctx) -> u8 {
    if insn.size != 0 { insn.size }
    else if let Some(sz) = norm.suffix { sz }
    else if ctx.is64 { 8 }
    else if norm.hw16 { 2 }
    else { 4 }
}

fn emit_start(out: &mut Vec<u8>, norm: &Norm, seg: u8, mandatory: Option<u8>, op16: bool,
              w: bool, reg_ext: bool, plan: Option<&RmPlan>, force_rex: bool, ctx: Ctx) {
    if norm.has_prefix("lock") { out.push(0xF0); }
    if (norm.has_prefix("repnz") || norm.has_prefix("repne")) && mandatory != Some(0xF2) { out.push(0xF2); }
    else if norm.has_prefix("bnd") && mandatory != Some(0xF2) { out.push(0xF2); }
    if norm.has_prefix("rep") || norm.has_prefix("repz") || norm.has_prefix("repe") {
        if mandatory != Some(0xF3) { out.push(0xF3); }
    }
    if seg != 0 { out.push(seg); }
    if op16 || mandatory == Some(0x66) { out.push(0x66); }
    if mandatory == Some(0xF2) || mandatory == Some(0xF3) { out.push(mandatory.unwrap()); }
    if ctx.is64 {
        let (b, x) = plan.map(|p| (p.ext_b, p.ext_x)).unwrap_or((false, false));
        if w || reg_ext || b || x || force_rex {
            out.push(0x40 | ((w as u8) << 3) | ((reg_ext as u8) << 2) | ((x as u8) << 1) | (b as u8));
        }
    }
}

fn byte_force_rex(insn: &Insn, size: u8) -> bool {
    if size != 1 { return false; }
    for (i, op) in insn.args.iter().enumerate() {
        if let Operand::Reg(r) = op {
            if !r.is_vec() && !r.is_st() && hi_code(insn, i).is_none() {
                let c = r.num() & 7;
                if (4..=7).contains(&c) || r.num() > 7 { return true; }
            }
        }
        if let Operand::Mem(m) = op {
            for br in [m.base, m.index].iter().flatten() {
                if br.num() > 7 { return true; }
            }
        }
    }
    false
}

fn imm_bytes(out: &mut Vec<u8>, pparts: &mut Vec<PPart>, op: &Operand, field_size: u8,
             abs_kind: FixKind, pc_kind: FixKind) -> Result<(), String> {
    match op {
        Operand::Imm(v) => {
            let uv = *v as u64;
            for i in 0..field_size { out.push(((uv >> (8 * i)) & 0xff) as u8); }
            Ok(())
        }
        Operand::ImmSym(name, add, hint) => {
            let kind = match hint {
                RelocHint::PcRel => pc_kind,
                RelocHint::GotPcRel => FixKind::GotPcRel,
                RelocHint::Gotoff => FixKind::Gotoff,
                RelocHint::Plt => FixKind::Plt32,
                RelocHint::None => abs_kind,
            };
            let pos = out.len();
            let mut p = mkpp(pos, field_size, kind, name.clone(), *add);
            if *hint == RelocHint::PcRel { p.pc_start = true; }
            pparts.push(p);
            out.extend_from_slice(&vec![0u8; field_size as usize]);
            Ok(())
        }
        _ => Err("expected immediate operand".to_string()),
    }
}

fn const_imm(op: &Operand) -> Option<i64> {
    if let Operand::Imm(v) = op { Some(*v) } else { None }
}

fn fits_i8(v: i64) -> bool { (-128..=127).contains(&v) }
fn fits_i32(v: i64) -> bool { v >= i32::MIN as i64 && v <= i32::MAX as i64 }

fn alu_idx(base: &str) -> Option<u8> {
    Some(match base { "add" => 0, "or" => 1, "adc" => 2, "sbb" => 3, "and" => 4, "sub" => 5, "xor" => 6, "cmp" => 7, _ => return None })
}

fn shift_digit(base: &str) -> Option<u8> {
    Some(match base { "rol" => 0, "ror" => 1, "rcl" => 2, "rcr" => 3, "shl" | "sal" => 4, "shr" => 5, "sar" => 7, _ => return None })
}

fn emit_rm_op(out: &mut Vec<u8>, pp: &mut Vec<PPart>, insn: &Insn, norm: &Norm, ctx: Ctx,
              mandatory: Option<u8>, sz: u8, reg_field_op: Option<(usize, Reg)>, rm_op_idx: usize,
              opcode: &[u8], digit: Option<u32>) -> Result<(), String> {
    emit_rm_op_force(out, pp, insn, norm, ctx, mandatory, sz, reg_field_op, rm_op_idx,
                     opcode, digit, false)
}

fn emit_rm_op_force(out: &mut Vec<u8>, pp: &mut Vec<PPart>, insn: &Insn, norm: &Norm, ctx: Ctx,
              mandatory: Option<u8>, sz: u8, reg_field_op: Option<(usize, Reg)>, rm_op_idx: usize,
              opcode: &[u8], digit: Option<u32>, force_rex: bool) -> Result<(), String> {
    let plan = plan_rm(insn, rm_op_idx, &insn.args[rm_op_idx], ctx)?;
    let (reg_field, reg_ext) = match (reg_field_op, digit) {
        (Some((ai, r)), _) => { let (c, e) = reg_code(insn, ai, r); (c, e) }
        (_, Some(d)) => (d, false),
        _ => (0, false),
    };
    let w = ctx.is64 && sz == 8;
    let force = force_rex || byte_force_rex(insn, sz);
    let seg_eff = if plan.addr67 && plan.seg == 0 { 0x67 } else { plan.seg };
    if plan.addr67 && plan.seg != 0 { out.push(0x67); }
    emit_start(out, norm, seg_eff, mandatory, op16_for(norm, sz), w, reg_ext, Some(&plan), force, ctx);
    out.extend_from_slice(opcode);
    emit_rm(out, pp, &plan, reg_field);
    Ok(())
}

fn try_string_ops(insn: &Insn, norm: &Norm, ctx: Ctx) -> Option<Result<(Vec<u8>, Vec<PPart>), String>> {
    let full = norm.full.as_str();
    let (stem, sz_from_name): (&str, Option<u8>) = if full.len() > 1 {
        let last = full.chars().last().unwrap();
        match suffix_size(last) {
            Some(sz) if ["movs", "lods", "stos", "cmps", "scas", "ins", "outs"].contains(&&full[..full.len() - 1]) => {
                (&full[..full.len() - 1], Some(sz))
            }
            _ => (full, None),
        }
    } else { (full, None) };
    let pair: Option<(u8, u8)> = match stem {
        "movs" => Some((0xA4, 0xA5)), "cmps" => Some((0xA6, 0xA7)), "stos" => Some((0xAA, 0xAB)),
        "lods" => Some((0xAC, 0xAD)), "scas" => Some((0xAE, 0xAF)),
        "ins" => Some((0x6C, 0x6D)), "outs" => Some((0x6E, 0x6F)),
        _ => None,
    };
    let mut out: Vec<u8> = Vec::new(); let mut pp: Vec<PPart> = Vec::new();
    if full == "xlat" || full == "xlatb" {
        emit_start(&mut out, norm, 0, None, false, false, false, None, false, ctx);
        out.push(0xD7);
        return Some(Ok((out, pp)));
    }
    let (bop, wop) = pair?;
    // ins/outs string forms are only the explicit insb/insl/... spellings, not inb/inl (io)
    if (stem == "ins" || stem == "outs") && sz_from_name.is_none() && !full.ends_with("sb") && !["insb", "insw", "insl", "insq", "outsb", "outsw", "outsl", "outsq"].contains(&full) {
        // "ins"/"outs" bare also fine as string ops; io forms are "in"/"out" handled elsewhere
    }
    let sz = sz_from_name.unwrap_or_else(|| if insn.size != 0 { insn.size } else { norm.eff_size(insn, ctx.is64) });
    emit_start(&mut out, norm, 0, None, op16_for(norm, sz), ctx.is64 && sz == 8, false, None, false, ctx);
    out.push(if sz == 1 { bop } else { wop });
    Some(Ok((out, pp)))
}

fn branch_target(op: &Operand) -> Option<(String, i64, RelocHint)> {
    match op {
        Operand::Label(n) => Some((n.clone(), 0, RelocHint::None)),
        Operand::Sym(n, a, h) => Some((n.clone(), *a, *h)),
        Operand::ImmSym(n, a, h) => Some((n.clone(), *a, *h)),
        _ => None,
    }
}

fn try_cc_ops(insn: &Insn, norm: &Norm, ctx: Ctx) -> Option<Result<(Vec<u8>, Vec<PPart>), String>> {
    // returns Some only when mnemonic is jcc/setcc/cmovcc form
    let candidates: Vec<String> = {
        let mut v = vec![norm.full.clone()];
        if norm.base != norm.full { v.push(norm.base.clone()); }
        v
    };
    for cand in &candidates {
        let (kind, cc): (&str, u8) = if let Some(rest) = cand.strip_prefix("set") {
            match cc_code(rest) { Some(c) => ("set", c), None => continue }
        } else if let Some(rest) = cand.strip_prefix("cmov") {
            match cc_code(rest) { Some(c) => ("cmov", c), None => continue }
        } else if cand.starts_with('j') && cand.len() >= 2 && cand != "jmp" {
            match cc_code(&cand[1..]) { Some(c) => ("j", c), None => continue }
        } else { continue };
        let mut out: Vec<u8> = Vec::new(); let mut pp: Vec<PPart> = Vec::new();
        let sz = norm.eff_size(insn, ctx.is64);
        let r: Result<(), String> = (|| {
            match kind {
                "j" => {
                    if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", norm.full)); }
                    let explicit = if insn.size != 0 { Some(insn.size) } else { norm.suffix };
                    let br_sz: u8 = match explicit {
                        Some(2) => 2, Some(4) => 4,
                        _ => if norm.hw16 { 2 } else { 4 },
                    };
                    if let Some((name, add, hint)) = branch_target(&insn.args[0]) {
                        if norm.short_jump && hint == RelocHint::None {
                            emit_start(&mut out, norm, 0, None, false, false, false, None, false, ctx);
                            out.push(0x70 + cc);
                            let pos = out.len();
                            pp.push(mkpp(pos, 1, FixKind::Pc8, name, add));
                            out.push(0);
                        } else {
                            emit_start(&mut out, norm, 0, None, op16_for(norm, br_sz), false, false, None, false, ctx);
                            out.extend_from_slice(&[0x0F, 0x80 + cc]);
                            let pos = out.len();
                            if br_sz == 2 {
                                pp.push(mkpp(pos, 2, FixKind::Pc16, name, add));
                                out.extend_from_slice(&[0, 0]);
                            } else {
                                let k = if hint == RelocHint::Plt { FixKind::Plt32 } else { FixKind::Pc32 };
                                pp.push(mkpp(pos, 4, k, name, add));
                                out.extend_from_slice(&[0, 0, 0, 0]);
                            }
                        }
                    } else if let Some(v) = const_imm(&insn.args[0]) {
                        emit_start(&mut out, norm, 0, None, op16_for(norm, br_sz), false, false, None, false, ctx);
                        out.extend_from_slice(&[0x0F, 0x80 + cc]);
                        if br_sz == 2 { out.extend_from_slice(&(v as i16).to_le_bytes()); }
                        else { out.extend_from_slice(&(v as i32).to_le_bytes()); }
                    } else { return Err(format!("unsupported instruction '{}': bad operands", norm.full)); }
                }
                "set" => {
                    if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", norm.full)); }
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 1, None, 0, &[0x0F, 0x90 + cc], None)?;
                }
                _ => { // cmov: AT&T [src, dst]
                    if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", norm.full)); }
                    let dst = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", norm.full))?;
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dst)), 0, &[0x0F, 0x40 + cc], None)?;
                }
            }
            Ok(())
        })();
        return Some(match r { Ok(()) => Ok((out, pp)), Err(e) => Err(e) });
    }
    None
}

fn try_exact(insn: &Insn, norm: &Norm, ctx: Ctx) -> Option<Result<(Vec<u8>, Vec<PPart>), String>> {
    let full = norm.full.as_str();
    let mut out: Vec<u8> = Vec::new(); let mut pp: Vec<PPart> = Vec::new();
    let fixed: Option<&[u8]> = match full {
        "pause" => Some(&[0xF3, 0x90]),
        "endbr64" => Some(&[0xF3, 0x0F, 0x1E, 0xFA]),
        "endbr32" => Some(&[0xF3, 0x0F, 0x1E, 0xFB]),
        "mfence" => Some(&[0x0F, 0xAE, 0xF0]),
        "sfence" => Some(&[0x0F, 0xAE, 0xF8]),
        "lfence" => Some(&[0x0F, 0xAE, 0xE8]),
        "cld" => Some(&[0xFC]),
        "std" => Some(&[0xFD]),
        "clc" => Some(&[0xF8]),
        "stc" => Some(&[0xF9]),
        "cmc" => Some(&[0xF5]),
        "clac" => Some(&[0x0F, 0x01, 0xCA]),
        "stac" => Some(&[0x0F, 0x01, 0xCB]),
        "swapgs" => Some(&[0x0F, 0x01, 0xF8]),
        "rdtscp" => Some(&[0x0F, 0x01, 0xF9]),
        "monitor" => Some(&[0x0F, 0x01, 0xC8]),
        "mwait" => Some(&[0x0F, 0x01, 0xC9]),
        "vmcall" => Some(&[0x0F, 0x01, 0xC1]),
        "vmmcall" => Some(&[0x0F, 0x01, 0xD9]),
        "xgetbv" => Some(&[0x0F, 0x01, 0xD0]),
        "xsetbv" => Some(&[0x0F, 0x01, 0xD1]),
        "rdtsc" => Some(&[0x0F, 0x31]),
        "rdpmc" => Some(&[0x0F, 0x33]),
        "wbinvd" => Some(&[0x0F, 0x09]), "invd" => Some(&[0x0F, 0x08]),
        "cpuid" => Some(&[0x0F, 0xA2]),
        "wrmsr" => Some(&[0x0F, 0x30]),
        "rdmsr" => Some(&[0x0F, 0x32]),
        "syscall" => Some(&[0x0F, 0x05]),
        "sysenter" => Some(&[0x0F, 0x34]),
        "ud2" => Some(&[0x0F, 0x0B]),
        "cli" => Some(&[0xFA]), "sti" => Some(&[0xFB]), "hlt" => Some(&[0xF4]),
        "int3" => Some(&[0xCC]), "int1" => Some(&[0xF1]), "into" => Some(&[0xCE]),
        "fwait" => Some(&[0x9B]),
        "emms" => Some(&[0x0F, 0x77]),
        _ => None,
    };
    if let Some(b) = fixed {
        if norm.has_prefix("lock") { out.push(0xF0); }
        out.extend_from_slice(b);
        return Some(Ok((out, pp)));
    }
    let r: Result<(), String> = (|| {
        match full {
            "nop" => {
                if insn.args.is_empty() { out.push(0x90); }
                else if insn.args.len() == 1 && is_memlike(&insn.args[0]) || (insn.args.len() == 1 && op_reg(&insn.args[0]).is_some()) {
                    let sz = norm.eff_size(insn, ctx.is64);
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[0x0F, 0x1F], Some(0))?;
                } else if insn.args.len() == 1 && op_reg(&insn.args[0]).is_some() {
                    let sz = norm.eff_size(insn, ctx.is64);
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[0x0F, 0x1F], Some(0))?;
                } else { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            }
            "leave" => {
                let explicit = if insn.size != 0 { Some(insn.size) } else { norm.suffix };
                let lsz: u8 = match explicit {
                    Some(2) => 2, Some(4) => 4, Some(8) => 8,
                    _ => if norm.hw16 && !norm.gcc16 { 2 } else { 4 },
                };
                emit_start(&mut out, norm, 0, None, op16_for(norm, lsz), ctx.is64 && lsz == 8, false, None, false, ctx);
                out.push(0xC9);
            }
            "cbw" | "cbtw" | "cwde" | "cwtl" | "cwd" | "cwtd" | "cdq" | "cltd" => {
                let (opb, sz) = match full {
                    "cbw" | "cbtw" => (0x98u8, 2u8),
                    "cwde" | "cwtl" => (0x98, 4),
                    "cwd" | "cwtd" => (0x99, 2),
                    _ => (0x99, 4),
                };
                emit_start(&mut out, norm, 0, None, op16_for(norm, sz), false, false, None, false, ctx);
                out.push(opb);
            }
            "cdqe" | "cltq" => { emit_start(&mut out, norm, 0, None, false, ctx.is64, false, None, false, ctx); out.push(0x98); }
            "cqo" | "cqto" => { emit_start(&mut out, norm, 0, None, false, ctx.is64, false, None, false, ctx); out.push(0x99); }
            "pushf" | "pushfq" | "pushfd" | "pushfw" => {
                let sz = if full == "pushfq" { 8 } else { stack_op_size(insn, norm, ctx) };
                emit_start(&mut out, norm, 0, None, op16_for(norm, sz), ctx.is64 && sz == 8, false, None, false, ctx);
                out.push(0x9C);
            }
            "popf" | "popfq" | "popfd" | "popfw" => {
                let sz = if full == "popfq" { 8 } else { stack_op_size(insn, norm, ctx) };
                emit_start(&mut out, norm, 0, None, op16_for(norm, sz), ctx.is64 && sz == 8, false, None, false, ctx);
                out.push(0x9D);
            }
            "iret" | "iretq" | "iretd" => {
                // The text parser folds a trailing q suffix into insn.size,
                // leaving the mnemonic as "iret"; honor that size so iretq
                // gets REX.W (48 CF) rather than encoding a 32-bit iret.
                let w = ctx.is64 && (full == "iretq" || norm.suffix == Some(8) || insn.size == 8);
                emit_start(&mut out, norm, 0, None, false, w, false, None, false, ctx); out.push(0xCF);
            }
            "sysret" | "sysretq" | "sysretl" | "sysexit" | "sysexitq" | "sysexitl" => {
                let opb: u8 = if full.starts_with("sysret") { 0x07 } else { 0x35 };
                let w = ctx.is64 && (full.ends_with('q') || norm.suffix == Some(8) || insn.size == 8);
                emit_start(&mut out, norm, 0, None, false, w, false, None, false, ctx);
                out.extend_from_slice(&[0x0F, opb]);
            }
            "ud1" | "ud0" => {
                if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
                let opb: u8 = if full == "ud1" { 0xB9 } else { 0xFF };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, norm.eff_size(insn, ctx.is64), None, 0, &[0x0F, opb], Some(0))?;
            }
            _ => return Ok(()),
        }
        Ok(())
    })();
    match r {
        Ok(()) if !out.is_empty() => Some(Ok((out, pp))),
        Ok(()) => None,
        Err(e) => Some(Err(e)),
    }
}
/// Like emit_start, but the extension bit belongs to an opcode-embedded
/// register (REX.B) rather than the ModRM.reg field (REX.R). Used by the
/// mov-immediate opcodes B8+rd/B0+rb.
fn emit_start_b(out: &mut Vec<u8>, norm: &Norm, mandatory: Option<u8>, op16: bool,
                 w: bool, ext_b: bool, force_rex: bool, ctx: Ctx) {
    if norm.has_prefix("lock") { out.push(0xF0); }
    if (norm.has_prefix("repnz") || norm.has_prefix("repne")) && mandatory != Some(0xF2) { out.push(0xF2); }
    else if norm.has_prefix("bnd") && mandatory != Some(0xF2) { out.push(0xF2); }
    if norm.has_prefix("rep") || norm.has_prefix("repz") || norm.has_prefix("repe") {
        if mandatory != Some(0xF3) { out.push(0xF3); }
    }
    if op16 || mandatory == Some(0x66) { out.push(0x66); }
    if mandatory == Some(0xF2) || mandatory == Some(0xF3) { out.push(mandatory.unwrap()); }
    if ctx.is64 && (w || ext_b || force_rex) {
        out.push(0x40 | ((w as u8) << 3) | (ext_b as u8));
    }
}

fn mov_imm(insn: &Insn, norm: &Norm, ctx: Ctx, out: &mut Vec<u8>, pp: &mut Vec<PPart>, sz: u8) -> Result<(), String> {
    let src = &insn.args[0]; let dst = &insn.args[1];
    if let Some(r) = op_reg(dst) {
        // Only general-purpose registers have B8+/B0+ immediate mov forms.
        // Rejecting other register classes here prevents e.g. %fs (code 4)
        // from being silently encoded as %sp.
        let gp = matches!(r,
            Reg::RAX | Reg::RBX | Reg::RCX | Reg::RDX | Reg::RSI | Reg::RDI | Reg::RBP | Reg::RSP
            | Reg::R8 | Reg::R9 | Reg::R10 | Reg::R11 | Reg::R12 | Reg::R13 | Reg::R14 | Reg::R15);
        if !gp { return Err(format!("unsupported instruction '{}': immediate to non-GP register", norm.full)); }
        let (code, ext) = reg_code(insn, 1, r);
        match src {
            Operand::Imm(v) => {
                if sz == 8 && !fits_i32(*v) {
                    emit_start_b(out, norm, None, false, true, ext, false, ctx);
                    out.push(0xB8 | (code & 7) as u8);
                    out.extend_from_slice(&v.to_le_bytes());
                } else if sz == 8 {
                    emit_rm_op(out, pp, insn, norm, ctx, None, sz, None, 1, &[0xC7], Some(0))?;
                    out.extend_from_slice(&(*v as i32).to_le_bytes());
                } else if sz == 4 {
                    emit_start_b(out, norm, None, op16_for(norm, sz), false, ext, byte_force_rex(insn, sz), ctx);
                    out.push(0xB8 | (code & 7) as u8);
                    out.extend_from_slice(&(*v as i32).to_le_bytes());
                } else if sz == 2 {
                    emit_start_b(out, norm, None, op16_for(norm, sz), false, ext, false, ctx);
                    out.push(0xB8 | (code & 7) as u8);
                    out.extend_from_slice(&(*v as i16).to_le_bytes());
                } else {
                    emit_start_b(out, norm, None, false, false, ext, byte_force_rex(insn, sz), ctx);
                    out.push(0xB0 | (code & 7) as u8);
                    out.push(*v as u8);
                }
            }
            Operand::ImmSym(_, _, hint) => {
                if sz == 8 && *hint == RelocHint::None {
                    emit_start_b(out, norm, None, false, true, ext, false, ctx);
                    out.push(0xB8 | (code & 7) as u8);
                    imm_bytes(out, pp, src, 8, FixKind::Abs64, FixKind::Pc32)?;
                } else if sz == 8 {
                    emit_rm_op(out, pp, insn, norm, ctx, None, sz, None, 1, &[0xC7], Some(0))?;
                    imm_bytes(out, pp, src, 4, FixKind::Abs32S, FixKind::Pc32)?;
                } else if sz == 4 {
                    emit_start_b(out, norm, None, op16_for(norm, sz), false, ext, byte_force_rex(insn, sz), ctx);
                    out.push(0xB8 | (code & 7) as u8);
                    imm_bytes(out, pp, src, 4, FixKind::Abs32, FixKind::Pc32)?;
                } else if sz == 2 {
                    emit_start_b(out, norm, None, op16_for(norm, sz), false, ext, false, ctx);
                    out.push(0xB8 | (code & 7) as u8);
                    imm_bytes(out, pp, src, 2, FixKind::Abs16, FixKind::Pc16)?;
                } else {
                    emit_start_b(out, norm, None, false, false, ext, byte_force_rex(insn, sz), ctx);
                    out.push(0xB0 | (code & 7) as u8);
                    imm_bytes(out, pp, src, 1, FixKind::Abs8, FixKind::Pc8)?;
                }
            }
            _ => return Err(format!("unsupported instruction '{}': bad operands", norm.full)),
        }
        return Ok(());
    }
    if is_memlike(dst) {
        let opb: u8 = if sz == 1 { 0xC6 } else { 0xC7 };
        emit_rm_op(out, pp, insn, norm, ctx, None, sz, None, 1, &[opb], Some(0))?;
        let (fsz, ak, pk): (u8, FixKind, FixKind) = match sz {
            1 => (1, FixKind::Abs8, FixKind::Pc8),
            2 => (2, FixKind::Abs16, FixKind::Pc16),
            _ => (4, FixKind::Abs32S, FixKind::Pc32),
        };
        imm_bytes(out, pp, src, fsz, ak, pk)?;
        return Ok(());
    }
    Err(format!("unsupported instruction '{}': bad operands", norm.full))
}

fn swapped_insn(insn: &Insn) -> Insn {
    let mut c = insn.clone();
    c.args = vec![insn.args[1].clone(), insn.args[0].clone()];
    for p in c.prefixes.iter_mut() {
        if let Some(rest) = p.strip_prefix("hi0:") { *p = format!("hi1:{}", rest); }
        else if let Some(rest) = p.strip_prefix("hi1:") { *p = format!("hi0:{}", rest); }
    }
    c
}

fn enc_binary(insn: &Insn, norm: &Norm, ctx: Ctx, out: &mut Vec<u8>, pp: &mut Vec<PPart>) -> Result<(), String> {
    // Tolerate Intel-order [dst, imm] (AT&T immediates are always the source operand):
    // a reg/mem first operand with an immediate second can only mean that.
    if insn.args.len() == 2
        && matches!(insn.args[1], Operand::Imm(_) | Operand::ImmSym(..))
        && (op_reg(&insn.args[0]).is_some() || is_memlike(&insn.args[0])) {
        let sw = swapped_insn(insn);
        return enc_binary(&sw, norm, ctx, out, pp);
    }
    let base = norm.base.as_str();
    let is_mov = base == "mov";
    let is_test = base == "test";
    let alu = alu_idx(base);
    if !is_mov && !is_test && alu.is_none() { return Err(format!("unsupported instruction '{}'", norm.full)); }
    if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", norm.full)); }
    let sz = norm.eff_size(insn, ctx.is64);
    let src = &insn.args[0]; let dst = &insn.args[1];
    // immediate source
    if matches!(src, Operand::Imm(_) | Operand::ImmSym(..)) {
        if is_mov { return mov_imm(insn, norm, ctx, out, pp, sz); }
        if is_test {
            let opb: u8 = if sz == 1 { 0xF6 } else { 0xF7 };
            emit_rm_op(out, pp, insn, norm, ctx, None, sz, None, 1, &[opb], Some(0))?;
            let (fsz, ak, pk) = match sz { 1 => (1u8, FixKind::Abs8, FixKind::Pc8), 2 => (2, FixKind::Abs16, FixKind::Pc16), _ => (4, FixKind::Abs32S, FixKind::Pc32) };
            return imm_bytes(out, pp, src, fsz, ak, pk);
        }
        let idx = alu.unwrap();
        let (opcode, fsz): (u8, u8) = if sz == 1 { (0x80, 1) }
            else if let Some(v) = const_imm(src) {
                if fits_i8(v) { (0x83, 1) } else if sz == 2 { (0x81, 2) } else { (0x81, 4) }
            } else if sz == 2 { (0x81, 2) } else { (0x81, 4) };
        emit_rm_op(out, pp, insn, norm, ctx, None, sz, None, 1, &[opcode], Some(idx as u32))?;
        let (ak, pk) = match fsz { 1 => (FixKind::Abs8, FixKind::Pc8), 2 => (FixKind::Abs16, FixKind::Pc16), _ => (FixKind::Abs32S, FixKind::Pc32) };
        return imm_bytes(out, pp, src, fsz, ak, pk);
    }
    // Control/debug register mov: 0F 20/22 (CR), 0F 21/23 (DR).
    if is_mov {
        if let Some(cr) = op_reg(src).filter(|r| r.is_cr()) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((0, cr)), 1, &[0x0F, 0x20], None);
        }
        if let Some(dr) = op_reg(dst).filter(|r| r.is_cr()) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((1, dr)), 0, &[0x0F, 0x22], None);
        }
        if let Some(dr) = op_reg(src).filter(|r| r.is_dr()) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((0, dr)), 1, &[0x0F, 0x21], None);
        }
        if let Some(dr) = op_reg(dst).filter(|r| r.is_dr()) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((1, dr)), 0, &[0x0F, 0x23], None);
        }
    }
    // Segment-register mov: 8C (to reg/mem from seg) / 8E (to seg from reg/mem).
    if is_mov {
        if let Some(sr) = op_reg(src).filter(|r| r.seg_code().is_some()) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((0, sr)), 1, &[0x8C], None);
        }
        if let Some(dr) = op_reg(dst).filter(|r| r.seg_code().is_some()) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((1, dr)), 0, &[0x8E], None);
        }
    }
    // reg/mem forms. AT&T: [src, dst]
    let base_op: u8 = if is_mov { 0x88 } else if is_test { 0x84 } else { alu.unwrap() << 3 };
    let dir_op = base_op + if sz == 1 { 0 } else { 1 };       // reg=src, rm=dst
    let dir_op_r = base_op + if sz == 1 { 2 } else { 3 };     // reg=dst, rm=src
    if let Some(sr) = op_reg(src) {
        if op_reg(dst).is_some() || is_memlike(dst) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((0, sr)), 1, &[dir_op], None);
        }
    }
    if is_memlike(src) {
        if let Some(dr) = op_reg(dst) {
            return emit_rm_op(out, pp, insn, norm, ctx, None, sz, Some((1, dr)), 0, &[dir_op_r], None);
        }
    }
    Err(format!("unsupported instruction '{}': bad operands", norm.full))
}

fn enc_core_gp(insn: &Insn, norm: &Norm, ctx: Ctx) -> Option<Result<(Vec<u8>, Vec<PPart>), String>> {
    let base = norm.base.as_str();
    let full = norm.full.as_str();
    let mut out: Vec<u8> = Vec::new(); let mut pp: Vec<PPart> = Vec::new();
    macro_rules! done { ($r:expr) => { return Some(match $r { Ok(()) => Ok((out, pp)), Err(e) => Err(e) }) } }
    // binary ALU / mov / test
    if ["mov", "test"].contains(&base) || alu_idx(base).is_some() {
        // mov with xmm operands belongs to SSE path
        let has_xmm = insn.args.iter().any(|a| matches!(a, Operand::Reg(r) if r.is_xmm()));
        if !(base == "mov" && has_xmm) {
            done!(enc_binary(insn, norm, ctx, &mut out, &mut pp));
        }
    }
    let sz = norm.eff_size(insn, ctx.is64);
    match base {
        "push" => done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let psz = stack_op_size(insn, norm, ctx);
            let op16 = op16_for(norm, psz);
            match &insn.args[0] {
                Operand::Reg(r) if r.seg_code().is_some() => {
                    let (seg_opcodes, opcode): (&[u8], u8) = match r {
                        Reg::SEGES => (&[], 0x06),
                        Reg::SEGCS => (&[], 0x0E),
                        Reg::SEGSS => (&[], 0x16),
                        Reg::SEGDS => (&[], 0x1E),
                        Reg::SEGFS => (&[0x0F], 0xA0),
                        Reg::SEGGS => (&[0x0F], 0xA8),
                        _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
                    };
                    emit_start(&mut out, norm, 0, None, op16, false, false, None, false, ctx);
                    out.extend_from_slice(seg_opcodes);
                    out.push(opcode);
                }
                Operand::Reg(r) => {
                    let (c, e) = reg_code(insn, 0, *r);
                    emit_start_b(&mut out, norm, None, op16, false, e, false, ctx);
                    out.push(0x50 | (c & 7) as u8);
                }
                Operand::Imm(v) => {
                    emit_start(&mut out, norm, 0, None, op16, false, false, None, false, ctx);
                    if fits_i8(*v) { out.push(0x6A); out.push(*v as u8); }
                    else {
                        out.push(0x68);
                        if psz == 2 { out.extend_from_slice(&(*v as i16).to_le_bytes()); }
                        else { out.extend_from_slice(&(*v as i32).to_le_bytes()); }
                    }
                }
                Operand::ImmSym(name, add, hint) => {
                    if ctx.pic && ctx.is64 && !matches!(hint, RelocHint::GotPcRel | RelocHint::Plt) {
                        // PIC: push $sym needs R_X86_64_32S, rejected by ld
                        // in ET_DYN (vdso iret_to_self's `pushq $1f`).
                        // Materialize via lea sym(%rip),%rax; push %rax
                        // (clobbers rax; the kernel's label-push templates
                        // use it as a scratch at that point).
                        emit_start(&mut out, norm, 0, None, false, true, false, None, false, ctx);
                        out.extend_from_slice(&[0x8D, 0x05]);
                        let pos = out.len();
                        pp.push(mkpp(pos, 4, FixKind::Pc32, name.clone(), *add));
                        out.extend_from_slice(&[0, 0, 0, 0]);
                        out.push(0x50);
                    } else {
                        emit_start(&mut out, norm, 0, None, op16, false, false, None, false, ctx);
                        out.push(0x68);
                        if psz == 2 {
                            imm_bytes(&mut out, &mut pp, &insn.args[0], 2, FixKind::Abs16, FixKind::Pc16)?;
                        } else {
                            imm_bytes(&mut out, &mut pp, &insn.args[0], 4, FixKind::Abs32S, FixKind::Pc32)?;
                        }
                    }
                }
                op if is_memlike(op) => {
                    let rsz = if ctx.is64 { 4 } else { psz };
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, rsz, None, 0, &[0xFF], Some(6))?;
                }
                _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
            }
            Ok(())
        })()),
        "pop" => done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let psz = stack_op_size(insn, norm, ctx);
            let op16 = op16_for(norm, psz);
            match &insn.args[0] {
                Operand::Reg(r) if r.seg_code().is_some() => {
                    let (seg_opcodes, opcode): (&[u8], u8) = match r {
                        Reg::SEGES => (&[], 0x07),
                        Reg::SEGSS => (&[], 0x17),
                        Reg::SEGDS => (&[], 0x1F),
                        Reg::SEGFS => (&[0x0F], 0xA1),
                        Reg::SEGGS => (&[0x0F], 0xA9),
                        _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
                    };
                    emit_start(&mut out, norm, 0, None, op16, false, false, None, false, ctx);
                    out.extend_from_slice(seg_opcodes);
                    out.push(opcode);
                }
                Operand::Reg(r) => {
                    let (c, e) = reg_code(insn, 0, *r);
                    emit_start_b(&mut out, norm, None, op16, false, e, false, ctx);
                    out.push(0x58 | (c & 7) as u8);
                }
                op if is_memlike(op) => {
                    let rsz = if ctx.is64 { 4 } else { psz };
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, rsz, None, 0, &[0x8F], Some(0))?;
                }
                _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
            }
            Ok(())
        })()),
        "call" | "jmp" => done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let is_call = base == "call";
            let explicit = if insn.size != 0 { Some(insn.size) } else { norm.suffix };
            let br_sz: u8 = if is_call {
                match explicit {
                    Some(2) => 2, Some(4) => 4,
                    _ => if norm.hw16 { if norm.gcc16 { 4 } else { 2 } } else { 4 },
                }
            } else {
                match explicit {
                    Some(2) => 2, Some(4) => 4,
                    _ => if norm.hw16 { 2 } else { 4 },
                }
            };
            if let Some((name, add, hint)) = branch_target(&insn.args[0]) {
                if !is_call && norm.short_jump && hint == RelocHint::None {
                    emit_start(&mut out, norm, 0, None, false, false, false, None, false, ctx);
                    out.push(0xEB);
                    let pos = out.len();
                    pp.push(mkpp(pos, 1, FixKind::Pc8, name, add));
                    out.push(0);
                } else {
                    emit_start(&mut out, norm, 0, None, op16_for(norm, br_sz), false, false, None, false, ctx);
                    out.push(if is_call { 0xE8 } else { 0xE9 });
                    let pos = out.len();
                    if br_sz == 2 {
                        pp.push(mkpp(pos, 2, FixKind::Pc16, name, add));
                        out.extend_from_slice(&[0, 0]);
                    } else {
                        let k = if hint == RelocHint::Plt { FixKind::Plt32 } else { FixKind::Pc32 };
                        pp.push(mkpp(pos, 4, k, name, add));
                        out.extend_from_slice(&[0, 0, 0, 0]);
                    }
                }
            } else if let Some(v) = const_imm(&insn.args[0]) {
                emit_start(&mut out, norm, 0, None, op16_for(norm, br_sz), false, false, None, false, ctx);
                out.push(if is_call { 0xE8 } else { 0xE9 });
                if br_sz == 2 { out.extend_from_slice(&(v as i16).to_le_bytes()); }
                else { out.extend_from_slice(&(v as i32).to_le_bytes()); }
            } else if op_reg(&insn.args[0]).is_some() || matches!(insn.args[0], Operand::Mem(_)) {
                let digit = if is_call { 2 } else { 4 };
                let csz: u8 = if norm.hw16 { explicit.unwrap_or(4) } else { 4 };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, csz, None, 0, &[0xFF], Some(digit))?;
            } else if is_memlike(&insn.args[0]) {
                // Sym operand reaches branch_target above; Mem handled above. Label handled above.
                return Err(format!("unsupported instruction '{}': bad operands", full));
            } else { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            Ok(())
        })()),
        "ret" => done!((|| {
            let explicit = if insn.size != 0 { Some(insn.size) } else { norm.suffix };
            let ret_sz: u8 = match explicit {
                Some(2) => 2, Some(4) => 4,
                _ => if norm.hw16 && !norm.gcc16 { 2 } else { 4 },
            };
            let op16 = op16_for(norm, ret_sz);
            if insn.args.is_empty() {
                emit_start(&mut out, norm, 0, None, op16, false, false, None, false, ctx);
                out.push(0xC3);
            } else if insn.args.len() == 1 {
                emit_start(&mut out, norm, 0, None, op16, false, false, None, false, ctx);
                out.push(0xC2);
                imm_bytes(&mut out, &mut pp, &insn.args[0], 2, FixKind::Abs16, FixKind::Pc16)?;
            } else { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            Ok(())
        })()),
        "lret" => done!((|| {
            let szl: u8 = match full { "lretw" => 2, "lretl" => 4, "lretq" => 8, _ => norm.eff_size(insn, ctx.is64) };
            let w = ctx.is64 && szl == 8;
            emit_start(&mut out, norm, 0, None, op16_for(norm, szl), w, false, None, false, ctx);
            if insn.args.is_empty() {
                out.push(0xCB);
            } else if insn.args.len() == 1 {
                out.push(0xCA);
                imm_bytes(&mut out, &mut pp, &insn.args[0], 2, FixKind::Abs16, FixKind::Pc16)?;
            } else { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            Ok(())
        })()),
        "ljmp" | "lcall" => done!((|| {
            let is_call = base == "lcall";
            let szl: u8 = match full { "ljmpw" | "lcallw" => 2, "ljmpq" | "lcallq" => 8, _ => 4 };
            if insn.args.len() == 2 {
                // EA ptr: offset (szl bytes) then segment (2 bytes)
                let w = ctx.is64 && szl == 8;
                emit_start(&mut out, norm, 0, None, op16_for(norm, szl), w, false, None, false, ctx);
                out.push(0xEA);
                imm_bytes(&mut out, &mut pp, &insn.args[1], szl, FixKind::Abs32S, FixKind::Pc32)?;
                imm_bytes(&mut out, &mut pp, &insn.args[0], 2, FixKind::Abs16, FixKind::Pc16)?;
            } else if insn.args.len() == 1 && (op_reg(&insn.args[0]).is_some() || is_memlike(&insn.args[0])) {
                let digit = if is_call { 3 } else { 5 };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, szl, None, 0, &[0xFF], Some(digit))?;
            } else { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            Ok(())
        })()),
        "pusha" | "popa" | "pushad" | "popad" => done!((|| {
            if !insn.args.is_empty() { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let (opb, szl): (u8, u8) = match full {
                "pushaw" => (0x60, 2), "popaw" => (0x61, 2),
                "pushal" | "pushad" => (0x60, 4), "popal" | "popad" => (0x61, 4),
                _ if base == "pusha" => (0x60, norm.eff_size(insn, ctx.is64)),
                _ => (0x61, norm.eff_size(insn, ctx.is64)),
            };
            emit_start(&mut out, norm, 0, None, op16_for(norm, szl), false, false, None, false, ctx);
            out.push(opb);
            Ok(())
        })()),
        "loop" | "loope" | "loopz" | "loopne" | "loopnz" | "jcxz" | "jecxz" | "jrcxz" => done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let opb: u8 = match base { "loop" => 0xE2, "loope" | "loopz" => 0xE1, "loopne" | "loopnz" => 0xE0, _ => 0xE3 };
            if full == "jecxz" { out.push(0x67); }
            emit_start(&mut out, norm, 0, None, false, false, false, None, false, ctx);
            out.push(opb);
            if let Some((name, add, hint)) = branch_target(&insn.args[0]) {
                let _ = hint;
                let pos = out.len();
                pp.push(mkpp(pos, 1, FixKind::Pc8, name, add));
                out.push(0);
            } else if let Some(v) = const_imm(&insn.args[0]) { out.push(v as u8); }
            else { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            Ok(())
        })()),
        "enter" => done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            emit_start(&mut out, norm, 0, None, false, false, false, None, false, ctx);
            out.push(0xC8);
            imm_bytes(&mut out, &mut pp, &insn.args[0], 2, FixKind::Abs16, FixKind::Pc16)?;
            imm_bytes(&mut out, &mut pp, &insn.args[1], 1, FixKind::Abs8, FixKind::Pc8)?;
            Ok(())
        })()),
        "int" => done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            emit_start(&mut out, norm, 0, None, false, false, false, None, false, ctx);
            out.push(0xCD);
            imm_bytes(&mut out, &mut pp, &insn.args[0], 1, FixKind::Abs8, FixKind::Pc8)?;
            Ok(())
        })()),
        "lea" => done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            // AT&T: [mem, dstReg]; tolerate Intel [dstReg, mem]
            let (si, di) = if op_reg(&insn.args[0]).is_some() && is_memlike(&insn.args[1]) && op_reg(&insn.args[1]).is_none() { (1, 0) } else { (0, 1) };
            let dst = op_reg(&insn.args[di]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            if !is_memlike(&insn.args[si]) { return Err(format!("unsupported instruction '{}': lea source must be memory", full)); }
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((di, dst)), si, &[0x8D], None)?;
            Ok(())
        })()),
        "inc" | "dec" => done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let digit = if base == "inc" { 0 } else { 1 };
            let opb: u8 = if sz == 1 { 0xFE } else { 0xFF };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[opb], Some(digit))?;
            Ok(())
        })()),
        "neg" | "not" | "mul" | "div" | "idiv" => done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let digit: u32 = match base { "not" => 2, "neg" => 3, "mul" => 4, "div" => 6, _ => 7 };
            let opb: u8 = if sz == 1 { 0xF6 } else { 0xF7 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[opb], Some(digit))?;
            Ok(())
        })()),
        _ => {}
    }
    // ---- movabs ----
    if base == "movabs" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let dreg = op_reg(&insn.args[1]);
            let sreg = op_reg(&insn.args[0]);
            if sreg.is_some() && matches!(insn.args[1], Operand::Imm(_) | Operand::ImmSym(..)) && dreg.is_none() {
                // Intel-order [dst, imm] tolerance
                let r = sreg.unwrap();
                let (code, ext) = reg_code(insn, 0, r);
                emit_start_b(&mut out, norm, None, false, true, ext, false, ctx);
                out.push(0xB8 | (code & 7) as u8);
                match &insn.args[1] {
                    Operand::Imm(v) => out.extend_from_slice(&v.to_le_bytes()),
                    _ => { imm_bytes(&mut out, &mut pp, &insn.args[1], 8, FixKind::Abs64, FixKind::Pc32)?; }
                }
                return Ok(());
            }
            if dreg.is_some() && matches!(insn.args[0], Operand::Imm(_) | Operand::ImmSym(..)) {
                let r = dreg.unwrap();
                let (code, ext) = reg_code(insn, 1, r);
                emit_start_b(&mut out, norm, None, false, true, ext, false, ctx);
                out.push(0xB8 | (code & 7) as u8);
                match &insn.args[0] {
                    Operand::Imm(v) => out.extend_from_slice(&v.to_le_bytes()),
                    _ => { imm_bytes(&mut out, &mut pp, &insn.args[0], 8, FixKind::Abs64, FixKind::Pc32)?; }
                }
                return Ok(());
            }
            // memory forms behave as movq
            if let Some(sr) = sreg {
                if is_memlike(&insn.args[1]) {
                    return emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 8, Some((0, sr)), 1, &[0x89], None);
                }
            }
            if let Some(dr) = dreg {
                if is_memlike(&insn.args[0]) {
                    return emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 8, Some((1, dr)), 0, &[0x8B], None);
                }
            }
            Err(format!("unsupported instruction '{}': bad operands", full))
        })());
    }
    // ---- movzx / movsx / movsxd ----
    let mzx: Option<(bool, Option<u8>, Option<u8>)> = {
        let f = full;
        if f == "movsxd" || f == "movslq" { Some((true, Some(4), None)) }
        else if base == "movsx" {
            // Parser emits movsxb/movsxw for AT&T movsbl/movsbq/movswl/
            // movswq; normalize strips the trailing source-size letter.
            Some((true, norm.suffix, None))
        } else if f.len() == 6 && (f.starts_with("movz") || f.starts_with("movs")) {
            let b1 = f.as_bytes()[4] as char; let b2 = f.as_bytes()[5] as char;
            let src = match b1 { 'b' => Some(1), 'w' => Some(2), _ => None };
            let dst = suffix_size(b2);
            match src { Some(s) => Some((f.as_bytes()[3] == b's', Some(s), dst)), None => None }
        } else if base == "movz" || base == "movs" {
            // normalize() stripped the src-size letter: movzwl -> base
            // "movz" suffix 2; movzbl -> "movz" suffix 1.
            Some((base == "movs", norm.suffix, None))
        } else if f == "movzx" { Some((false, None, None)) }
        else if f == "movsx" { Some((true, None, None)) }
        else { None }
    };
    if let Some((sign, src_sz_opt, dst_sz_opt)) = mzx {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let dst = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            let src_sz = src_sz_opt.unwrap_or(if insn.size == 2 && is_memlike(&insn.args[0]) { 2 } else { 1 });
            let dsz = dst_sz_opt.unwrap_or(sz);
            let opcode: &[u8] = if sign && src_sz == 4 { &[0x63] }
                else if sign && src_sz == 1 { &[0x0F, 0xBE] }
                else if sign { &[0x0F, 0xBF] }
                else if src_sz == 1 { &[0x0F, 0xB6] }
                else { &[0x0F, 0xB7] };
            // A 1-byte register source needs REX to distinguish spl/bpl/sil/dil
            // from ah/ch/dh/bh; the byte-size heuristic sees only the destination size.
            let src_force_rex = src_sz == 1 && match &insn.args[0] {
                Operand::Reg(r) if hi_code(insn, 0).is_none() => {
                    let c = r.num() & 7;
                    (4..=7).contains(&c) || r.num() > 7
                }
                _ => false,
            };
            emit_rm_op_force(&mut out, &mut pp, insn, norm, ctx, None, dsz, Some((1, dst)), 0, opcode, None, src_force_rex)?;
            Ok(())
        })());
    }
    // ---- shifts ----
    if let Some(digit) = shift_digit(base) {
        done!((|| {
            if insn.args.is_empty() || insn.args.len() > 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            // determine (count_idx, dst_idx); AT&T is [count, dst], tolerate reversed imm form
            let (ci, di) = if insn.args.len() == 1 { (usize::MAX, 0) }
                else if matches!(insn.args[0], Operand::Imm(_) | Operand::ImmSym(..)) { (0, 1) }
                else if matches!(insn.args[1], Operand::Imm(_) | Operand::ImmSym(..)) { (1, 0) }
                else if op_reg(&insn.args[0]) == Some(Reg::RCX) { (0, 1) }
                else if op_reg(&insn.args[1]) == Some(Reg::RCX) { (1, 0) }
                else { (0, 1) };
            let (opcode, is_imm): (u8, bool) = if ci == usize::MAX { (if sz == 1 { 0xD0 } else { 0xD1 }, false) }
                else {
                    match &insn.args[ci] {
                        Operand::Imm(v) if *v == 1 => (if sz == 1 { 0xD0 } else { 0xD1 }, false),
                        Operand::Imm(_) | Operand::ImmSym(..) => (if sz == 1 { 0xC0 } else { 0xC1 }, true),
                        Operand::Reg(Reg::RCX) => (if sz == 1 { 0xD2 } else { 0xD3 }, false),
                        Operand::Reg(r) if r.num() == 1 => (if sz == 1 { 0xD2 } else { 0xD3 }, false),
                        _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
                    }
                };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, di, &[opcode], Some(digit as u32))?;
            if is_imm { imm_bytes(&mut out, &mut pp, &insn.args[ci], 1, FixKind::Abs8, FixKind::Pc8)?; }
            Ok(())
        })());
    }
    if base == "shld" || base == "shrd" {
        done!((|| {
            let is_shld = base == "shld";
            if insn.args.len() == 2 {
                // [src, dst] by CL
                let src = op_reg(&insn.args[0]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
                let opb: &[u8] = if is_shld { &[0x0F, 0xA5] } else { &[0x0F, 0xAD] };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((0, src)), 1, opb, None)?;
                return Ok(());
            }
            if insn.args.len() != 3 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let src = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            match &insn.args[0] {
                Operand::Reg(r) if r.num() == 1 => {
                    let opb: &[u8] = if is_shld { &[0x0F, 0xA5] } else { &[0x0F, 0xAD] };
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, src)), 2, opb, None)?;
                }
                Operand::Imm(_) | Operand::ImmSym(..) => {
                    let opb: &[u8] = if is_shld { &[0x0F, 0xA4] } else { &[0x0F, 0xAC] };
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, src)), 2, opb, None)?;
                    imm_bytes(&mut out, &mut pp, &insn.args[0], 1, FixKind::Abs8, FixKind::Pc8)?;
                }
                _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
            }
            Ok(())
        })());
    }
    // ---- bt family ----
    if ["bt", "bts", "btr", "btc"].contains(&base) {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let (si, di) = if matches!(insn.args[1], Operand::Imm(_) | Operand::ImmSym(..)) && !matches!(insn.args[0], Operand::Imm(_) | Operand::ImmSym(..)) { (1, 0) } else { (0, 1) };
            match &insn.args[si] {
                Operand::Reg(sr) => {
                    let opb: u8 = match base { "bt" => 0xA3, "bts" => 0xAB, "btr" => 0xB3, _ => 0xBB };
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((si, *sr)), di, &[0x0F, opb], None)?;
                }
                Operand::Imm(_) | Operand::ImmSym(..) => {
                    let digit: u32 = match base { "bt" => 4, "bts" => 5, "btr" => 6, _ => 7 };
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, di, &[0x0F, 0xBA], Some(digit))?;
                    imm_bytes(&mut out, &mut pp, &insn.args[si], 1, FixKind::Abs8, FixKind::Pc8)?;
                }
                _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
            }
            Ok(())
        })());
    }
    // ---- imul ----
    if base == "imul" {
        done!((|| {
            if insn.args.len() == 1 {
                let opb: u8 = if sz == 1 { 0xF6 } else { 0xF7 };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[opb], Some(5))?;
                return Ok(());
            }
            if insn.args.len() == 2 {
                // AT&T [src, dstReg]; tolerate [dstReg, imm]
                if matches!(insn.args[1], Operand::Imm(_) | Operand::ImmSym(..)) && op_reg(&insn.args[0]).is_some() {
                    let dst = op_reg(&insn.args[0]).unwrap();
                    let use8 = matches!(&insn.args[1], Operand::Imm(v) if fits_i8(*v));
                    let opb: u8 = if use8 { 0x6B } else { 0x69 };
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((0, dst)), 0, &[opb], None)?;
                    if use8 { imm_bytes(&mut out, &mut pp, &insn.args[1], 1, FixKind::Abs8, FixKind::Pc8)?; }
                    else { imm_bytes(&mut out, &mut pp, &insn.args[1], if sz == 2 { 2 } else { 4 }, FixKind::Abs32S, FixKind::Pc32)?; }
                    return Ok(());
                }
                let dst = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
                match &insn.args[0] {
                    Operand::Imm(v) => {
                        if fits_i8(*v) {
                            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dst)), 1, &[0x6B], None)?;
                            out.push(*v as u8);
                        } else {
                            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dst)), 1, &[0x69], None)?;
                            imm_bytes(&mut out, &mut pp, &insn.args[0], if sz == 2 { 2 } else { 4 }, FixKind::Abs32S, FixKind::Pc32)?;
                        }
                    }
                    Operand::ImmSym(..) => {
                        emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dst)), 1, &[0x69], None)?;
                        imm_bytes(&mut out, &mut pp, &insn.args[0], if sz == 2 { 2 } else { 4 }, FixKind::Abs32S, FixKind::Pc32)?;
                    }
                    op if op_reg(op).is_some() || is_memlike(op) => {
                        emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dst)), 0, &[0x0F, 0xAF], None)?;
                    }
                    _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
                }
                return Ok(());
            }
            if insn.args.len() == 3 {
                // [imm, srcRm, dstReg]
                let dst = op_reg(&insn.args[2]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
                let use8 = matches!(&insn.args[0], Operand::Imm(v) if fits_i8(*v));
                let opb: u8 = if use8 { 0x6B } else { 0x69 };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((2, dst)), 1, &[opb], None)?;
                if use8 { imm_bytes(&mut out, &mut pp, &insn.args[0], 1, FixKind::Abs8, FixKind::Pc8)?; }
                else { imm_bytes(&mut out, &mut pp, &insn.args[0], if sz == 2 { 2 } else { 4 }, FixKind::Abs32S, FixKind::Pc32)?; }
                return Ok(());
            }
            Err(format!("unsupported instruction '{}': bad operands", full))
        })());
    }
    // ---- xchg / bswap ----
    if base == "xchg" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let a = op_reg(&insn.args[0]); let b = op_reg(&insn.args[1]);
            if sz != 1 {
                if let (Some(aa), Some(bb)) = (a, b) {
                    if aa.num() == 0 || bb.num() == 0 {
                        let other = if aa.num() == 0 { bb } else { aa };
                        let oi = if aa.num() == 0 { 1 } else { 0 };
                        let (code, ext) = reg_code(insn, oi, other);
                        emit_start_b(&mut out, norm, None, op16_for(norm, sz), ctx.is64 && sz == 8, ext, false, ctx);
                        out.push(0x90 | (code & 7) as u8);
                        return Ok(());
                    }
                }
            }
            let (ri, di) = if a.is_some() { (0, 1) } else if b.is_some() { (1, 0) } else { return Err(format!("unsupported instruction '{}': bad operands", full)); };
            let sr = op_reg(&insn.args[ri]).unwrap();
            let opb: u8 = if sz == 1 { 0x86 } else { 0x87 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((ri, sr)), di, &[opb], None)?;
            Ok(())
        })());
    }
    if base == "bswap" {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let r = op_reg(&insn.args[0]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            let (code, ext) = reg_code(insn, 0, r);
            // Operand reg is in the opcode field: extension is REX.B.
            if op16_for(norm, sz) { out.push(0x66); }
            if ctx.is64 {
                let w = sz == 8;
                if w || ext { out.push(0x40 | ((w as u8) << 3) | (ext as u8)); }
            }
            out.extend_from_slice(&[0x0F, 0xC8 | code as u8]);
            Ok(())
        })());
    }
    // ---- rdrand/rdseed/rdpid: 0F C7 /6,/7 on register operand ----
    if base == "rdrand" || base == "rdseed" || base == "rdpid" {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let r = op_reg(&insn.args[0]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            let (code, ext) = reg_code(insn, 0, r);
            let field: u8 = if base == "rdrand" { 6 } else { 7 };
            // Hand-emit prefixes: the operand reg is the r/m field, so its
            // extension is REX.B (emit_start's reg_ext would be REX.R).
            if base == "rdpid" { out.push(0xF3); }
            if op16_for(norm, sz) && base != "rdpid" { out.push(0x66); }
            if ctx.is64 {
                let w = base != "rdpid" && sz == 8;
                if w || ext { out.push(0x40 | ((w as u8) << 3) | (ext as u8)); }
            }
            out.extend_from_slice(&[0x0F, 0xC7, 0xC0 | (field << 3) | code as u8]);
            Ok(())
        })());
    }
    // ---- cmpxchg8b/16b: 0F C7 /1 on memory operand ----
    if full == "cmpxchg8b" || full == "cmpxchg16b" || base == "cmpxchg8" || base == "cmpxchg16" {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let w16 = full.contains("16") || base.contains("16");
            let sz: u8 = if w16 && ctx.is64 { 8 } else { 4 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[0x0F, 0xC7], Some(1))?;
            Ok(())
        })());
    }
    // ---- cmpxchg / xadd / movbe / movnti / crc32 / popcnt family ----
    if ["cmpxchg", "xadd"].contains(&base) {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let sr = op_reg(&insn.args[0]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            let (b0, b1): (u8, u8) = if base == "cmpxchg" { (0xB0, 0xB1) } else { (0xC0, 0xC1) };
            let opb: u8 = if sz == 1 { b0 } else { b1 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((0, sr)), 1, &[0x0F, opb], None)?;
            Ok(())
        })());
    }
    if base == "movbe" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            if is_memlike(&insn.args[0]) && op_reg(&insn.args[1]).is_some() {
                let dr = op_reg(&insn.args[1]).unwrap();
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dr)), 0, &[0x0F, 0x38, 0xF0], None)?;
            } else if op_reg(&insn.args[0]).is_some() && is_memlike(&insn.args[1]) {
                let sr = op_reg(&insn.args[0]).unwrap();
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((0, sr)), 1, &[0x0F, 0x38, 0xF1], None)?;
            } else { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            Ok(())
        })());
    }
    if base == "movnti" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let sr = op_reg(&insn.args[0]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((0, sr)), 1, &[0x0F, 0xC3], None)?;
            Ok(())
        })());
    }
    if ["crc32", "popcnt", "lzcnt", "tzcnt"].contains(&base) || ((base == "bsr" || base == "bsf") && (norm.has_prefix("rep") || norm.has_prefix("repz"))) {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let dst = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            let (mand, opcode): (Option<u8>, &[u8]) = match base {
                "crc32" => (Some(0xF2), if sz == 1 { &[0x0F, 0x38, 0xF0][..] } else { &[0x0F, 0x38, 0xF1][..] }),
                "popcnt" => (Some(0xF3), &[0x0F, 0xB8][..]),
                "lzcnt" | "bsr" => (Some(0xF3), &[0x0F, 0xBD][..]),
                _ => (Some(0xF3), &[0x0F, 0xBC][..]),
            };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, sz, Some((1, dst)), 0, opcode, None)?;
            Ok(())
        })());
    }
    if base == "bsr" || base == "bsf" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let dst = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            let opb: u8 = if base == "bsr" { 0xBD } else { 0xBC };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dst)), 0, &[0x0F, opb], None)?;
            Ok(())
        })());
    }
    // ---- in / out ----
    if base == "in" || base == "out" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let is_in = base == "in";
            let port_op = if is_in { &insn.args[0] } else { &insn.args[1] };
            emit_start(&mut out, norm, 0, None, op16_for(norm, sz), false, false, None, false, ctx);
            match port_op {
                Operand::Imm(v) => {
                    out.push(match (is_in, sz == 1) { (true, true) => 0xE4, (true, false) => 0xE5, (false, true) => 0xE6, _ => 0xE7 });
                    out.push(*v as u8);
                }
                Operand::ImmSym(..) => {
                    out.push(match (is_in, sz == 1) { (true, true) => 0xE4, (true, false) => 0xE5, (false, true) => 0xE6, _ => 0xE7 });
                    imm_bytes(&mut out, &mut pp, port_op, 1, FixKind::Abs8, FixKind::Pc8)?;
                }
                Operand::Reg(Reg::RDX) => {
                    out.push(match (is_in, sz == 1) { (true, true) => 0xEC, (true, false) => 0xED, (false, true) => 0xEE, _ => 0xEF });
                }
                _ => return Err(format!("unsupported instruction '{}': bad operands", full)),
            }
            Ok(())
        })());
    }
    // ---- system groups ----
    if ["lgdt", "lidt", "sgdt", "sidt", "lmsw", "smsw", "invlpg"].contains(&base) {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let digit: u32 = match base { "sgdt" => 0, "sidt" => 1, "lgdt" => 2, "lidt" => 3, "smsw" => 4, "lmsw" => 6, _ => 7 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[0x0F, 0x01], Some(digit))?;
            Ok(())
        })());
    }
    if base == "verr" || base == "verw" {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let digit: u32 = if base == "verr" { 4 } else { 5 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[0x0F, 0x00], Some(digit))?;
            Ok(())
        })());
    }
    if base == "lar" || base == "lsl" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let dst = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            let opb: u8 = if base == "lar" { 0x02 } else { 0x03 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((1, dst)), 0, &[0x0F, opb], None)?;
            Ok(())
        })());
    }
    if ["fxsave", "fxsave64", "fxrstor", "fxrstor64", "xsave", "xsave64", "xrstor", "xsaveopt", "clflush", "clflushopt", "ldmxcsr", "stmxcsr"].contains(&full) {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let digit: u32 = match full {
                "fxsave" | "fxsave64" => 0, "fxrstor" | "fxrstor64" => 1,
                "ldmxcsr" => 2, "stmxcsr" => 3,
                "xsave" | "xsave64" => 4, "xrstor" => 5, "xsaveopt" => 6, _ => 7,
            };
            let mand = if full == "clflushopt" { Some(0x66) } else { None };
            let w = full.ends_with("64");
            // emit_rm_op derives W from sz==8; pass sz=8 when 64 form requested
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, if w { 8 } else { 4 }, None, 0, &[0x0F, 0xAE], Some(digit))?;
            Ok(())
        })());
    }
    if ["prefetchnta", "prefetcht0", "prefetcht1", "prefetcht2", "prefetchw"].contains(&full) {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            if full == "prefetchw" {
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 4, None, 0, &[0x0F, 0x0D], Some(1))?;
            } else {
                let digit: u32 = match full { "prefetchnta" => 0, "prefetcht0" => 1, "prefetcht1" => 2, _ => 3 };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 4, None, 0, &[0x0F, 0x18], Some(digit))?;
            }
            Ok(())
        })());
    }
    if ["rdfsbase", "rdgsbase", "wrfsbase", "wrgsbase"].contains(&base) {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            // Encodings verified against GNU as: reg field rdfs=0 rdgs=1 wrfs=2 wrgs=3.
            let digit: u32 = match base { "rdfsbase" => 0, "rdgsbase" => 1, "wrfsbase" => 2, _ => 3 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0xF3), sz, None, 0, &[0x0F, 0xAE], Some(digit))?;
            Ok(())
        })());
    }
    if base == "invpcid" {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let dr = op_reg(&insn.args[1]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), sz, Some((1, dr)), 0, &[0x0F, 0x38, 0x82], None)?;
            Ok(())
        })());
    }
    if ["sldt", "str", "lldt", "ltr", "verr", "verw"].contains(&base) {
        done!((|| {
            if insn.args.len() != 1 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let digit: u32 = match base { "sldt" => 0, "str" => 1, "lldt" => 2, "ltr" => 3, "verr" => 4, _ => 5 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, None, 0, &[0x0F, 0x00], Some(digit))?;
            Ok(())
        })());
    }
    if base == "arpl" && !ctx.is64 {
        done!((|| {
            if insn.args.len() != 2 { return Err(format!("unsupported instruction '{}': bad operands", full)); }
            let sr = op_reg(&insn.args[0]).ok_or_else(|| format!("unsupported instruction '{}': bad operands", full))?;
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, sz, Some((0, sr)), 1, &[0x63], None)?;
            Ok(())
        })());
    }

    None
}
fn emit_vex_rm(out: &mut Vec<u8>, pparts: &mut Vec<PPart>, norm: &Norm, plan: &RmPlan,
               reg_field: u32, reg_ext: bool, pp: u8, map: u8, w: bool, l: bool,
               vvvv: u32, opcode: u8) -> Result<(), String> {
    if norm.hw16 {
        return Err("VEX instructions are not available in 16-bit mode".to_string());
    }
    if plan.addr67 { out.push(0x67); }
    if plan.seg != 0 { out.push(plan.seg); }
    let inv = |b: bool| (!b) as u8;
    let vvvv_bits = ((!vvvv) & 0xF) as u8;
    if map == 1 && !w && !plan.ext_x && !plan.ext_b {
        out.push(0xC5);
        out.push((inv(reg_ext) << 7) | (vvvv_bits << 3) | ((l as u8) << 2) | (pp & 3));
    } else {
        out.push(0xC4);
        out.push((inv(reg_ext) << 7) | (inv(plan.ext_x) << 6) | (inv(plan.ext_b) << 5) | (map & 0x1F));
        out.push(((w as u8) << 7) | (vvvv_bits << 3) | ((l as u8) << 2) | (pp & 3));
    }
    out.push(opcode);
    emit_rm(out, pparts, plan, reg_field);
    Ok(())
}

fn try_vex(insn: &Insn, norm: &Norm, ctx: Ctx) -> Option<Result<(Vec<u8>, Vec<PPart>), String>> {
    let full = norm.full.as_str();
    // name -> (pp, map, load opcode, store opcode, scalar)
    let (pp, map, load, store, scalar): (u8, u8, u8, u8, bool) = match full {
        "vmovaps" => (0, 1, 0x28, 0x29, false),
        "vmovapd" => (1, 1, 0x28, 0x29, false),
        "vmovups" => (0, 1, 0x10, 0x11, false),
        "vmovupd" => (1, 1, 0x10, 0x11, false),
        "vmovdqa" => (1, 1, 0x6F, 0x7F, false),
        "vmovdqu" => (2, 1, 0x6F, 0x7F, false),
        "vmovss" => (2, 1, 0x10, 0x11, true),
        "vmovsd" => (3, 1, 0x10, 0x11, true),
        "vmovntps" => (0, 1, 0, 0x2B, false),
        "vmovntpd" => (1, 1, 0, 0x2B, false),
        "vmovntdq" => (1, 1, 0, 0xE7, false),
        "vmovntdqa" => (1, 2, 0x2A, 0, false),
        _ => return None,
    };
    let mut out: Vec<u8> = Vec::new();
    let mut pparts: Vec<PPart> = Vec::new();
    let err = || format!("unsupported instruction '{}': bad operands", full);
    let r: Result<(), String> = (|| {
        if insn.args.len() != 2 { return Err(err()); }
        if norm.has_prefix("lock") { out.push(0xF0); }
        let dst = &insn.args[1];
        let src = &insn.args[0];
        let dst_vec = op_reg(dst).filter(|r| r.is_vec());
        let src_vec = op_reg(src).filter(|r| r.is_vec());
        let dst_mem = is_memlike(dst) && op_reg(dst).is_none();
        let src_mem = is_memlike(src) && op_reg(src).is_none();
        if let Some(dr) = dst_vec {
            if load == 0 || !(src_vec.is_some() || src_mem) { return Err(err()); }
            if let Some(sr) = src_vec {
                if sr.is_ymm() != dr.is_ymm() { return Err(err()); }
            }
            let l = dr.is_ymm();
            if scalar && l { return Err(err()); }
            let (code, ext) = reg_code(insn, 1, dr);
            let plan = plan_rm(insn, 0, src, ctx)?;
            emit_vex_rm(&mut out, &mut pparts, norm, &plan, code, ext, pp, map, false, l, 0, load)?;
            return Ok(());
        }
        if dst_mem {
            let sr = src_vec.ok_or_else(err)?;
            if store == 0 { return Err(err()); }
            let l = sr.is_ymm();
            if scalar && l { return Err(err()); }
            let (code, ext) = reg_code(insn, 0, sr);
            let plan = plan_rm(insn, 1, dst, ctx)?;
            emit_vex_rm(&mut out, &mut pparts, norm, &plan, code, ext, pp, map, false, l, 0, store)?;
            return Ok(());
        }
        Err(err())
    })();
    Some(match r { Ok(()) => Ok((out, pparts)), Err(e) => Err(e) })
}

fn try_sse(insn: &Insn, norm: &Norm, ctx: Ctx) -> Option<Result<(Vec<u8>, Vec<PPart>), String>> {
    let full = norm.full.as_str();
    let has_xmm = insn.args.iter().any(|a| matches!(a, Operand::Reg(r) if r.is_xmm()));
    // movss/movsd encoded as plain mov with xmm operands and explicit size
    let base_owned: String = if full == "mov" && has_xmm {
        let has_gp = insn.args.iter().any(|a| matches!(a, Operand::Reg(r) if !r.is_xmm()));
        if has_gp {
            // GP<->xmm moves are movq/movd, never movsd/movss.
            if insn.size == 8 { "movq".to_string() } else { "movd".to_string() }
        } else if insn.size == 8 { "movsd".to_string() } else { "movss".to_string() }
    } else { full.to_string() };
    let base: &str = &base_owned;
    // moves: name -> (mandatory, load opcode(s), store opcode(s))
    let move_entry: Option<(Option<u8>, &[u8], &[u8])> = match base {
        "movss" => Some((Some(0xF3), &[0x0F, 0x10], &[0x0F, 0x11])),
        "movsd" => Some((Some(0xF2), &[0x0F, 0x10], &[0x0F, 0x11])),
        "movaps" => Some((None, &[0x0F, 0x10], &[0x0F, 0x11])),
        "movapd" => Some((Some(0x66), &[0x0F, 0x10], &[0x0F, 0x11])),
        "movups" => Some((None, &[0x0F, 0x10], &[0x0F, 0x11])),
        "movupd" => Some((Some(0x66), &[0x0F, 0x10], &[0x0F, 0x11])),
        "movdqa" => Some((Some(0x66), &[0x0F, 0x6F], &[0x0F, 0x7F])),
        "movdqu" => Some((Some(0xF3), &[0x0F, 0x6F], &[0x0F, 0x7F])),
        "movhps" => Some((None, &[0x0F, 0x16], &[0x0F, 0x17])),
        "movhpd" => Some((Some(0x66), &[0x0F, 0x16], &[0x0F, 0x17])),
        "movlps" => Some((None, &[0x0F, 0x12], &[0x0F, 0x13])),
        "movlpd" => Some((Some(0x66), &[0x0F, 0x12], &[0x0F, 0x13])),
        "movntps" => Some((None, &[0x0F, 0x2B], &[0x0F, 0x2B])),
        "movntpd" => Some((Some(0x66), &[0x0F, 0x2B], &[0x0F, 0x2B])),
        "movntdq" => Some((Some(0x66), &[0x0F, 0xE7], &[0x0F, 0xE7])),
        _ => None,
    };
    // cvt table: name -> (mandatory, opcode byte 2)
    let cvt_entry: Option<(Option<u8>, u8)> = match base {
        "cvtss2sd" => Some((Some(0xF3), 0x5A)), "cvtsd2ss" => Some((Some(0xF2), 0x5A)),
        "cvtps2pd" => Some((None, 0x5A)), "cvtpd2ps" => Some((Some(0x66), 0x5A)),
        "cvtss2si" => Some((Some(0xF3), 0x2D)), "cvtsd2si" => Some((Some(0xF2), 0x2D)),
        "cvtsi2ss" => Some((Some(0xF3), 0x2A)), "cvtsi2sd" => Some((Some(0xF2), 0x2A)),
        "cvttss2si" => Some((Some(0xF3), 0x2C)), "cvttsd2si" => Some((Some(0xF2), 0x2C)),
        "cvtdq2ps" => Some((None, 0x5B)), "cvttps2dq" => Some((Some(0xF3), 0x5B)),
        "cvtps2dq" => Some((Some(0x66), 0x5B)),
        "cvtpd2dq" => Some((Some(0x66), 0xE6)), "cvttpd2dq" => Some((Some(0xF3), 0xE6)),
        "cvtdq2pd" => Some((Some(0x66), 0xE6)),
        _ => None,
    };
    // SSE2 integer binary ops: name -> opcode byte (66 mandatory)
    let int_entry: Option<u8> = match base {
        "pand" => Some(0xDB), "pandn" => Some(0xDF), "por" => Some(0xEB), "pxor" => Some(0xEF),
        "paddb" => Some(0xFC), "paddw" => Some(0xFD), "paddd" => Some(0xFE), "paddq" => Some(0xD4),
        "psubb" => Some(0xF8), "psubw" => Some(0xF9), "psubd" => Some(0xFA), "psubq" => Some(0xFB),
        "pcmpeqb" => Some(0x74), "pcmpeqw" => Some(0x75), "pcmpeqd" => Some(0x76),
        "pcmpgtb" => Some(0x64), "pcmpgtw" => Some(0x65), "pcmpgtd" => Some(0x66),
        "pmulhw" => Some(0xE5), "pmullw" => Some(0xD5), "pmuludq" => Some(0xF4),
        "packsswb" => Some(0x63), "packssdw" => Some(0x6B), "packuswb" => Some(0x67),
        "punpcklbw" => Some(0x60), "punpcklwd" => Some(0x61), "punpckldq" => Some(0x62),
        "punpckhbw" => Some(0x68), "punpckhwd" => Some(0x69), "punpckhdq" => Some(0x6A),
        "psadbw" => Some(0xF6), "pavgb" => Some(0xE0), "pavgw" => Some(0xE3),
        "pmaxub" => Some(0xDE), "pminub" => Some(0xDA), "pmaxsw" => Some(0xEE), "pminsw" => Some(0xEA),
        "maskmovq" => Some(0xF7), "maskmovdqu" => Some(0xF7),
        _ => None,
    };
    // scalar/packed fp arithmetic by suffix
    let (fp_stem, fp_suf): (Option<&str>, Option<&str>) = {
        let sufs = ["ss", "sd", "ps", "pd"];
        let mut found: Option<(&str, &str)> = None;
        for sfx in sufs {
            if let Some(stem) = base.strip_suffix(sfx) {
                if ["add", "sub", "mul", "div", "min", "max", "and", "andn", "or", "xor", "sqrt", "rsqrt", "rcp"].contains(&stem) {
                    found = Some((stem, sfx)); break;
                }
            }
        }
        match found { Some((a, b)) => (Some(a), Some(b)), None => (None, None) }
    };
    let is_sse = move_entry.is_some() || cvt_entry.is_some() || int_entry.is_some() || fp_stem.is_some()
        || ["movq", "movd", "movmskps", "movmskpd", "pmovmskb", "ptest", "ucomiss", "ucomisd", "comiss", "comisd",
            "movlhps", "movhlps", "movddup", "movsldup", "movshdup", "shufps", "shufpd", "unpcklps", "unpckhps",
            "unpcklpd", "unpckhpd", "haddps", "hsubps", "haddpd", "hsubpd", "pshufd", "pshufhw", "pshuflw", "pshufw",
            "pinsrb", "pinsrw", "pinsrd", "pinsrq", "pextrb", "pextrw", "pextrd", "pextrq", "pmulld", "pmulhrsw",
            "movntdqa", "unpcklqdq", "unpckhqdq"].contains(&base)
        || (base.starts_with("cmp") && (base.ends_with("ps") || base.ends_with("pd") || base.ends_with("ss") || base.ends_with("sd")));
    if !is_sse { return None; }
    let mut out: Vec<u8> = Vec::new(); let mut pp: Vec<PPart> = Vec::new();
    let err = || format!("unsupported instruction '{}': bad operands", full);
    let r: Result<(), String> = (|| {
        if let Some((mand, load, store)) = move_entry {
            if insn.args.len() != 2 { return Err(err()); }
            let dst_is_mem = matches!(insn.args[1], Operand::Mem(_)) || is_memlike(&insn.args[1]) && op_reg(&insn.args[1]).is_none();
            let dst_xmm = op_reg(&insn.args[1]).map(|r| r.is_xmm()).unwrap_or(false);
            if dst_is_mem && !dst_xmm {
                let sr = op_reg(&insn.args[0]).ok_or_else(err)?;
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((0, sr)), 1, store, None)?;
            } else {
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, load, None)?;
            }
            return Ok(());
        }
        match base {
            "movq" | "movd" => {
                if insn.args.len() != 2 { return Err(err()); }
                let is_q = base == "movq";
                let dst_xmm = op_reg(&insn.args[1]).map(|r| r.is_xmm()).unwrap_or(false);
                let src_xmm = op_reg(&insn.args[0]).map(|r| r.is_xmm()).unwrap_or(false);
                if dst_xmm {
                    let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                    if is_q && is_memlike(&insn.args[0]) && op_reg(&insn.args[0]).is_none() {
                        emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0xF3), 4, Some((1, dr)), 0, &[0x0F, 0x7E], None)?;
                    } else {
                        emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), if is_q { 8 } else { 4 }, Some((1, dr)), 0, &[0x0F, 0x6E], None)?;
                    }
                } else if src_xmm {
                    let sr = op_reg(&insn.args[0]).ok_or_else(err)?;
                    let dst_is_mem = matches!(insn.args[1], Operand::Mem(_)) || is_memlike(&insn.args[1]) && op_reg(&insn.args[1]).is_none();
                    if dst_is_mem {
                        // movq/movd mem <- xmm: reg field = xmm source.
                        if is_q {
                            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), 8, Some((0, sr)), 1, &[0x0F, 0xD6], None)?;
                        } else {
                            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), 4, Some((0, sr)), 1, &[0x0F, 0x7E], None)?;
                        }
                    } else {
                        // movq/movd GP <- xmm: 0F 7E, reg field = GP dest, rm = xmm src
                        // (0F D6's r/m is an xmm register, trailing mm forms aside -
                        // encoding GP there silently moves xmm->xmm).
                        let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                        emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), if is_q { 8 } else { 4 }, Some((1, dr)), 0, &[0x0F, 0x7E], None)?;
                    }
                } else { return Err(err()); }
                return Ok(());
            }
            "movmskps" | "movmskpd" | "pmovmskb" => {
                if insn.args.len() != 2 { return Err(err()); }
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                let (mand, opb): (Option<u8>, &[u8]) = match base {
                    "movmskpd" => (Some(0x66), &[0x0F, 0x50][..]),
                    "pmovmskb" => (Some(0x66), &[0x0F, 0xD7][..]),
                    _ => (None, &[0x0F, 0x50][..]),
                };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, opb, None)?;
                return Ok(());
            }
            "ptest" | "pmulhrsw" | "pmulld" | "pshufb" => {
                if insn.args.len() != 2 { return Err(err()); }
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                let opcode: &[u8] = match base {
                    "ptest" => &[0x0F, 0x38, 0x17], "pmulhrsw" => &[0x0F, 0x38, 0x0B],
                    "pmulld" => &[0x0F, 0x38, 0x40], _ => &[0x0F, 0x38, 0x00],
                };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), 4, Some((1, dr)), 0, opcode, None)?;
                return Ok(());
            }
            "ucomiss" | "comiss" | "ucomisd" | "comisd" => {
                if insn.args.len() != 2 { return Err(err()); }
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                let is_d = base.ends_with('d');
                let opb: u8 = if base.starts_with("ucomi") { 0x2E } else { 0x2F };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, if is_d { Some(0x66) } else { None }, 4, Some((1, dr)), 0, &[0x0F, opb], None)?;
                return Ok(());
            }
            "movlhps" | "movhlps" => {
                if insn.args.len() != 2 { return Err(err()); }
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                let opb: u8 = if base == "movlhps" { 0x16 } else { 0x12 };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 4, Some((1, dr)), 0, &[0x0F, opb], None)?;
                return Ok(());
            }
            "movddup" | "movsldup" | "movshdup" | "movntdqa" => {
                if insn.args.len() != 2 { return Err(err()); }
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                let (mand, opb): (Option<u8>, &[u8]) = match base {
                    "movddup" => (Some(0xF2), &[0x0F, 0x12][..]),
                    "movsldup" => (Some(0xF3), &[0x0F, 0x12][..]),
                    "movshdup" => (Some(0xF3), &[0x0F, 0x16][..]),
                    _ => (Some(0x66), &[0x0F, 0x38, 0x2A][..]),
                };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, opb, None)?;
                return Ok(());
            }
            "pinsrb" | "pinsrw" | "pinsrd" | "pinsrq" => {
                if insn.args.len() != 3 { return Err(err()); }
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                let (opcode, is_q): (&[u8], bool) = match base {
                    "pinsrb" => (&[0x0F, 0x3A, 0x20][..], false),
                    "pinsrw" => (&[0x0F, 0xC4][..], false),
                    "pinsrq" => (&[0x0F, 0x3A, 0x22][..], true),
                    _ => (&[0x0F, 0x3A, 0x22][..], false),
                };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), if is_q { 8 } else { 4 }, Some((1, dr)), 0, opcode, None)?;
                imm_bytes(&mut out, &mut pp, &insn.args[2], 1, FixKind::Abs8, FixKind::Pc8)?;
                return Ok(());
            }
            "pextrb" | "pextrw" | "pextrd" | "pextrq" => {
                if insn.args.len() != 3 { return Err(err()); }
                let sr = op_reg(&insn.args[0]).ok_or_else(err)?;
                let (opcode, is_q): (&[u8], bool) = match base {
                    "pextrb" => (&[0x0F, 0x3A, 0x14][..], false),
                    "pextrw" => (&[0x0F, 0xC5][..], false),
                    "pextrq" => (&[0x0F, 0x3A, 0x16][..], true),
                    _ => (&[0x0F, 0x3A, 0x16][..], false),
                };
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, Some(0x66), if is_q { 8 } else { 4 }, Some((0, sr)), 1, opcode, None)?;
                imm_bytes(&mut out, &mut pp, &insn.args[2], 1, FixKind::Abs8, FixKind::Pc8)?;
                return Ok(());
            }
            "shufps" | "shufpd" | "pshufd" | "pshufhw" | "pshuflw" | "pshufw" => {
                let (mand, opb): (Option<u8>, u8) = match base {
                    "shufpd" => (Some(0x66), 0xC6), "pshufd" => (Some(0x66), 0x70),
                    "pshufhw" => (Some(0xF3), 0x70), "pshuflw" => (Some(0xF2), 0x70),
                    "pshufw" => (None, 0x70), _ => (None, 0xC6),
                };
                if insn.args.len() == 3 {
                    let dr = op_reg(&insn.args[2]).ok_or_else(err)?;
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((2, dr)), 1, &[0x0F, opb], None)?;
                    imm_bytes(&mut out, &mut pp, &insn.args[0], 1, FixKind::Abs8, FixKind::Pc8)?;
                } else if insn.args.len() == 2 {
                    let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                    emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, &[0x0F, opb], None)?;
                    out.push(0);
                } else { return Err(err()); }
                return Ok(());
            }
            _ => {}
        }
        if let Some((mand, opb)) = cvt_entry {
            if insn.args.len() != 2 { return Err(err()); }
            let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
            let sz = if base.ends_with("si") || base.starts_with("cvtsi2") { norm.eff_size(insn, ctx.is64) } else { 4 };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, sz, Some((1, dr)), 0, &[0x0F, opb], None)?;
            return Ok(());
        }
        if let Some(opb) = int_entry {
            if insn.args.len() != 2 { return Err(err()); }
            let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
            let mand = if base == "maskmovq" { None } else { Some(0x66) };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, &[0x0F, opb], None)?;
            return Ok(());
        }
        if let (Some(stem), Some(suf)) = (fp_stem, fp_suf) {
            if insn.args.len() != 2 { return Err(err()); }
            let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
            let opb: u8 = match stem {
                "add" => 0x58, "mul" => 0x59, "sub" => 0x5C, "min" => 0x5D, "div" => 0x5E,
                "max" => 0x5F, "and" => 0x54, "andn" => 0x55, "or" => 0x56, "xor" => 0x57,
                "sqrt" => 0x51, "rsqrt" => 0x52, _ => 0x53,
            };
            let mand: Option<u8> = match suf { "ss" => Some(0xF3), "sd" => Some(0xF2), "pd" => Some(0x66), _ => None };
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, &[0x0F, opb], None)?;
            return Ok(());
        }
        if base.starts_with("cmp") && (base.ends_with("ps") || base.ends_with("pd") || base.ends_with("ss") || base.ends_with("sd")) {
            let suf = &base[base.len() - 2..];
            let mand: Option<u8> = match suf { "ss" => Some(0xF3), "sd" => Some(0xF2), "pd" => Some(0x66), _ => None };
            // predicate from middle: cmpltps etc.
            let pred: u8 = {
                let mid = &base[3..base.len() - 2];
                match mid { "lt" => 1, "le" => 2, "un" => 3, "neq" | "ne" => 4, "nlt" => 5, "nle" => 6, "ord" => 7, _ => 0 }
            };
            if insn.args.len() == 3 {
                let dr = op_reg(&insn.args[2]).ok_or_else(err)?;
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((2, dr)), 1, &[0x0F, 0xC2], None)?;
                imm_bytes(&mut out, &mut pp, &insn.args[0], 1, FixKind::Abs8, FixKind::Pc8)?;
            } else if insn.args.len() == 2 {
                let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, &[0x0F, 0xC2], None)?;
                out.push(pred);
            } else { return Err(err()); }
            return Ok(());
        }
        if ["unpcklps", "unpckhps", "unpcklpd", "unpckhpd", "unpcklqdq", "unpckhqdq", "haddps", "hsubps", "haddpd", "hsubpd"].contains(&base) {
            if insn.args.len() != 2 { return Err(err()); }
            let dr = op_reg(&insn.args[1]).ok_or_else(err)?;
            let (mand, opb): (Option<u8>, u8) = match base {
                "unpcklps" => (None, 0x14), "unpckhps" => (None, 0x15),
                "unpcklpd" => (Some(0x66), 0x14), "unpckhpd" => (Some(0x66), 0x15),
                "unpcklqdq" => (Some(0x66), 0x62), "unpckhqdq" => (Some(0x66), 0x6D),
                "haddps" => (Some(0x66), 0x7C), "hsubps" => (Some(0xF2), 0x7C),
                "haddpd" => (Some(0x66), 0x7C), _ => (Some(0xF2), 0x7D),
            };
            let opcode = [0x0F, opb];
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, mand, 4, Some((1, dr)), 0, &opcode, None)?;
            return Ok(());
        }
        Err(format!("unsupported instruction '{}'", full))
    })();
    Some(match r { Ok(()) => Ok((out, pp)), Err(e) => Err(e) })
}

fn try_x87(insn: &Insn, norm: &Norm, ctx: Ctx) -> Option<Result<(Vec<u8>, Vec<PPart>), String>> {
    let full = norm.full.as_str();
    let base = norm.base.as_str();
    let fixed: Option<&[u8]> = match full {
        "fninit" | "finit" => Some(&[0xDB, 0xE3]),
        "fnclex" | "fclex" => Some(&[0xDB, 0xE2]),
        "fnstsw" => None,
        "fyl2x" => Some(&[0xD9, 0xE9]),
        "fld1" => Some(&[0xD9, 0xE8]),
        "fldl2e" => Some(&[0xD9, 0xEA]),
        "fchs" => Some(&[0xD9, 0xE0]),
        "fabs" => Some(&[0xD9, 0xE1]),
        "ftst" => Some(&[0xD9, 0xE4]),
        "fxam" => Some(&[0xD9, 0xE5]),
        "f2xm1" => Some(&[0xD9, 0xF0]),
        "fptan" => Some(&[0xD9, 0xF2]),
        "fpatan" => Some(&[0xD9, 0xF3]),
        "fsqrt" => Some(&[0xD9, 0xFA]),
        "fprem1" => Some(&[0xD9, 0xF5]),
        "fyl2xp1" => Some(&[0xD9, 0xF9]),
        "fscale" => Some(&[0xD9, 0xFD]),
        "fsin" => Some(&[0xD9, 0xFE]),
        "fcos" => Some(&[0xD9, 0xFF]),
        "frndint" => Some(&[0xD9, 0xFC]),
        "fxtract" => Some(&[0xD9, 0xF4]),
        "fprem" => Some(&[0xD9, 0xF8]),
        "fdecstp" => Some(&[0xD9, 0xF6]),
        "fincstp" => Some(&[0xD9, 0xF7]),
        _ => None,
    };
    if let Some(b) = fixed { return Some(Ok((b.to_vec(), Vec::new()))); }
    let is_fld_family = ["fld", "fst", "fstp", "fild", "fist", "fistp", "fadd", "fmul", "fcom", "fcomp", "fsub", "fsubr", "fdiv", "fdivr", "fucom", "fucomp", "fstsw"].contains(&base)
        || matches!(full, "fldt" | "fstpt" | "fldl" | "fstpl" | "flds" | "fstps" | "fildl" | "filds" | "fildq" | "fistpl" | "fistps" | "fistpq" | "fucomip" | "fnstcw" | "fldcw" | "fnstsw" | "fstsw" | "fnsave" | "fsave" | "frstor" | "fldenv" | "fnstenv");
    let has_st = insn.args.iter().any(|a| matches!(a, Operand::Reg(r) if r.is_st()));
    if !is_fld_family && !has_st { return None; }
    let mut out: Vec<u8> = Vec::new(); let mut pp: Vec<PPart> = Vec::new();
    let sz = norm.eff_size(insn, ctx.is64);
    let r: Result<(), String> = (|| {
        // st-register forms
        if insn.args.len() == 1 {
            if let Operand::Reg(rg) = &insn.args[0] {
                if rg.is_st() {
                    let i = rg.num() as u8;
                    match base {
                        "fld" => { out.extend_from_slice(&[0xD9, 0xC0 + i]); return Ok(()); }
                        "fxch" => { out.extend_from_slice(&[0xD9, 0xC8 + i]); return Ok(()); }
                        "fst" => { out.extend_from_slice(&[0xD9, 0xD0 + i]); return Ok(()); }
                        "fstp" => { out.extend_from_slice(&[0xD9, 0xD8 + i]); return Ok(()); }
                        "fucom" => { out.extend_from_slice(&[0xDA, 0xE8 + i]); return Ok(()); }
                        "fucomp" => { out.extend_from_slice(&[0xDA, 0xE9 + i]); return Ok(()); }
                        "fucomip" => { out.extend_from_slice(&[0xDF, 0xE8 + i]); return Ok(()); }
                        "fucomi" => { out.extend_from_slice(&[0xDB, 0xE8 + i]); return Ok(()); }
                        "fucompp" => { out.extend_from_slice(&[0xDF, 0xE9]); return Ok(()); }
                        "fadd" | "fmul" | "fcom" | "fcomp" | "fsub" | "fsubr" | "fdiv" | "fdivr" => {
                            let d: u8 = match base { "fadd" => 0, "fmul" => 1, "fcom" => 2, "fcomp" => 3, "fsub" => 4, "fsubr" => 5, "fdiv" => 6, _ => 7 };
                            out.extend_from_slice(&[0xD8, 0xC0 + (d << 3) + i]);
                            return Ok(());
                        }
                        "faddp" => { out.extend_from_slice(&[0xDE, 0xC0 + i]); return Ok(()); }
                        "fmulp" => { out.extend_from_slice(&[0xDE, 0xC8 + i]); return Ok(()); }
                        "fsubp" => { out.extend_from_slice(&[0xDE, 0xE0 + i]); return Ok(()); }
                        "fsubrp" => { out.extend_from_slice(&[0xDE, 0xE8 + i]); return Ok(()); }
                        "fdivp" => { out.extend_from_slice(&[0xDE, 0xF0 + i]); return Ok(()); }
                        "fdivrp" => { out.extend_from_slice(&[0xDE, 0xF8 + i]); return Ok(()); }
                        _ => {}
                    }
                }
            }
        }
        if full == "fnstsw" || full == "fstsw" {
            if insn.args.len() == 1 && op_reg(&insn.args[0]) == Some(Reg::RAX) { out.extend_from_slice(&[0xDF, 0xE0]); return Ok(()); }
            if insn.args.len() == 1 && is_memlike(&insn.args[0]) {
                emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 2, None, 0, &[0xDD], Some(7))?;
                return Ok(());
            }
            return Err(format!("unsupported instruction '{}': bad operands", full));
        }
        // two-operand st-register forms (`fsubp %st,%st(1)`)
        if insn.args.len() == 2 {
            if let (Operand::Reg(a), Operand::Reg(b)) = (&insn.args[0], &insn.args[1]) {
                if a.is_st() && b.is_st() {
                    let j = b.num() as u8;
                    match base {
                        "faddp" => { out.extend_from_slice(&[0xDE, 0xC0 + j]); return Ok(()); }
                        "fmulp" => { out.extend_from_slice(&[0xDE, 0xC8 + j]); return Ok(()); }
                        "fsubp" => { out.extend_from_slice(&[0xDE, 0xE0 + j]); return Ok(()); }
                        "fsubrp" => { out.extend_from_slice(&[0xDE, 0xE8 + j]); return Ok(()); }
                        "fdivp" => { out.extend_from_slice(&[0xDE, 0xF0 + j]); return Ok(()); }
                        "fdivrp" => { out.extend_from_slice(&[0xDE, 0xF8 + j]); return Ok(()); }
                        "fucomip" => { out.extend_from_slice(&[0xDF, 0xE8 + j]); return Ok(()); }
                        "fucom" => { out.extend_from_slice(&[0xDA, 0xE8 + j]); return Ok(()); }
                        "fucomp" => { out.extend_from_slice(&[0xDA, 0xE9 + j]); return Ok(()); }
                        "fxch" => { out.extend_from_slice(&[0xD9, 0xC8 + j]); return Ok(()); }
                        _ => {}
                    }
                    if b.num() == 0 {
                        let i = a.num() as u8;
                        match base {
                            "fadd" => { out.extend_from_slice(&[0xD8, 0xC0 + i]); return Ok(()); }
                            "fmul" => { out.extend_from_slice(&[0xD8, 0xC8 + i]); return Ok(()); }
                            "fsub" => { out.extend_from_slice(&[0xD8, 0xE0 + i]); return Ok(()); }
                            "fsubr" => { out.extend_from_slice(&[0xD8, 0xE8 + i]); return Ok(()); }
                            "fdiv" => { out.extend_from_slice(&[0xD8, 0xF0 + i]); return Ok(()); }
                            "fdivr" => { out.extend_from_slice(&[0xD8, 0xF8 + i]); return Ok(()); }
                            "fst" => { out.extend_from_slice(&[0xD9, 0xD0 + i]); return Ok(()); }
                            "fstp" => { out.extend_from_slice(&[0xD9, 0xD8 + i]); return Ok(()); }
                            "fld" => { out.extend_from_slice(&[0xD9, 0xC0 + i]); return Ok(()); }
                            _ => {}
                        }
                    }
                }
            }
        }
        // memory forms
        if insn.args.len() != 1 || op_reg(&insn.args[0]).is_some() {
            return Err(format!("unsupported instruction '{}': bad operands", full));
        }
        if full == "fsave" {
            out.push(0x9B);
            emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 4, None, 0, &[0xDD], Some(6))?;
            return Ok(());
        }
        let (opcode, digit): (u8, u32) = if full == "fldt" { (0xDB, 5) }
            else if full == "fstpt" { (0xDB, 7) }
            else if full == "fldcw" { (0xD9, 5) }
            else if full == "fnstcw" { (0xD9, 7) }
            else if full == "fnsave" { (0xDD, 6) }
            else if full == "frstor" { (0xDD, 4) }
            else if full == "fldenv" { (0xD9, 4) }
            else if full == "fnstenv" { (0xD9, 6) }

            else {
                match base {
                    "fld" => (if sz == 8 { 0xDD } else { 0xD9 }, 0),
                    "fst" => (if sz == 8 { 0xDD } else { 0xD9 }, 2),
                    "fstp" => (if sz == 8 { 0xDD } else { 0xD9 }, 3),
                    "fild" => (match sz { 2 => 0xDA, 8 => 0xDF, _ => 0xDB }, match sz { 8 => 5, _ => 0 }),
                    "fist" => (match sz { 2 => 0xDA, 8 => 0xDF, _ => 0xDB }, match sz { 8 => 3, _ => 2 }),
                    "fistp" => (match sz { 2 => 0xDA, 8 => 0xDF, _ => 0xDB }, match sz { 8 => 7, _ => 3 }),
                    "fadd" => (if sz == 8 { 0xDC } else { 0xD8 }, 0),
                    "fmul" => (if sz == 8 { 0xDC } else { 0xD8 }, 1),
                    "fcom" => (if sz == 8 { 0xDC } else { 0xD8 }, 2),
                    "fcomp" => (if sz == 8 { 0xDC } else { 0xD8 }, 3),
                    "fsub" => (if sz == 8 { 0xDC } else { 0xD8 }, 4),
                    "fsubr" => (if sz == 8 { 0xDC } else { 0xD8 }, 5),
                    "fdiv" => (if sz == 8 { 0xDC } else { 0xD8 }, 6),
                    "fdivr" => (if sz == 8 { 0xDC } else { 0xD8 }, 7),
                    _ => return Err(format!("unsupported instruction '{}'", full)),
                }
            };
        emit_rm_op(&mut out, &mut pp, insn, norm, ctx, None, 4, None, 0, &[opcode], Some(digit))?;
        Ok(())
    })();
    Some(match r { Ok(()) => Ok((out, pp)), Err(e) => Err(e) })
}

fn encode_insn(insn: &Insn, ctx_in: Ctx) -> Result<(Vec<u8>, Vec<PPart>), String> {
    let mut norm = normalize(insn);
    let mut ctx = ctx_in;
    if norm.code64 { ctx.is64 = true; ctx.addr16 = false; }
    else if norm.code16 || norm.addr16 || norm.code32 { ctx.is64 = false; }
    if norm.code32 { ctx.addr16 = false; }
    if norm.addr16 { ctx.addr16 = true; }
    // Structured instructions targeting X86_16 (the -m16 C ABI) carry no
    // .code16gcc prefix; treat them exactly like GCC's .code16gcc output.
    let hw16 = !ctx.is64 && !norm.code32 && !norm.code64 && (ctx.addr16 || norm.code16 || norm.code16gcc);
    norm.hw16 = hw16;
    norm.gcc16 = hw16 && (norm.code16gcc || (!norm.code16 && ctx.addr16));
    if let Some(r) = try_string_ops(insn, &norm, ctx) { return r; }
    if let Some(r) = try_cc_ops(insn, &norm, ctx) { return r; }
    if let Some(r) = try_exact(insn, &norm, ctx) { return r; }
    if let Some(r) = enc_core_gp(insn, &norm, ctx) { return r; }
    if let Some(r) = try_vex(insn, &norm, ctx) { return r; }
    if let Some(r) = try_sse(insn, &norm, ctx) { return r; }
    if let Some(r) = try_x87(insn, &norm, ctx) { return r; }
    Err(format!("unsupported instruction '{}'", norm.full))
}
// ============================ emit_asm_text ============================

fn hint_suffix(h: RelocHint) -> &'static str {
    match h { RelocHint::None => "", RelocHint::PcRel => "", RelocHint::GotPcRel => "@GOTPCREL",
              RelocHint::Plt => "@PLT", RelocHint::Gotoff => "@GOTOFF" }
}

fn sym_expr_text(name: &str, add: i64) -> String {
    let base = name.replace(SYMDIFF_SEP, "-");
    if add == 0 { base } else if add > 0 { format!("{}+{}", base, add) } else { format!("{}{}", base, add) }
}

fn render_reg(is64: bool, insn_size: u8, insn: &Insn, argidx: usize, r: Reg, forced_size: Option<u8>) -> String {
    if let Some(code) = hi_code(insn, argidx) {
        let sz = forced_size.unwrap_or(if insn_size != 0 { insn_size } else { 1 });
        if sz == 1 {
            return match code { 4 => "%ah", 5 => "%ch", 6 => "%dh", 7 => "%bh", _ => "%al" }.to_string();
        }
    }
    let sz = forced_size.unwrap_or(if insn_size != 0 { insn_size } else if is64 { 8 } else { 4 });
    r.name(sz)
}

fn render_operand(prog64: bool, insn: &Insn, idx: usize, op: &Operand) -> String {
    match op {
        Operand::Reg(r) => {
            if r.is_st() || r.is_vec() { return r.name(0); }
            if *r == Reg::RIP { return "%rip".to_string(); }
            let forced = if insn.op.to_lowercase().starts_with("set") { Some(1) } else { None };
            render_reg(prog64, insn.size, insn, idx, *r, forced)
        }
        Operand::Imm(v) => format!("${}", v),
        Operand::ImmSym(name, add, hint) => {
            let mut s = format!("${}{}", sym_expr_text(name, 0), hint_suffix(*hint));
            if *add > 0 { s.push_str(&format!("+{}", add)); } else if *add < 0 { s.push_str(&format!("{}", add)); }
            s
        }
        Operand::Sym(name, add, hint) => {
            let mut s = format!("{}{}", sym_expr_text(name, 0), hint_suffix(*hint));
            if *add > 0 { s.push_str(&format!("+{}", add)); } else if *add < 0 { s.push_str(&format!("{}", add)); }
            s
        }
        Operand::Label(name) => name.clone(),
        Operand::Mem(m) => {
            let mut s = String::new();
            match m.seg {
                0x64 => s.push_str("%fs:"),
                0x65 => s.push_str("%gs:"),
                0x2E => s.push_str("%cs:"),
                0x36 => s.push_str("%ss:"),
                0x3E => s.push_str("%ds:"),
                0x26 => s.push_str("%es:"),
                other if other != 0 => s.push_str(&format!("seg{}:", other)),
                _ => {}
            }
            if let Some((name, add)) = &m.sym {
                s.push_str(&sym_expr_text(name, 0));
                s.push_str(hint_suffix(m.hint));
                if *add > 0 { s.push_str(&format!("+{}", add)); } else if *add < 0 { s.push_str(&format!("{}", add)); }
            } else if m.disp != 0 || (m.base.is_none() && m.index.is_none()) {
                s.push_str(&format!("{}", m.disp));
            }
            if m.base.is_some() || m.index.is_some() {
                let asz: u8 = if prog64 { 8 } else { 4 };
                s.push('(');
                if let Some(b) = m.base { s.push_str(&b.name(asz)); }
                if m.index.is_some() {
                    s.push(',');
                    let ix = m.index.unwrap();
                    if ix == Reg::RIP { s.push_str("%rip"); } else { s.push_str(&ix.name(asz)); }
                    let sc = if m.scale == 0 { 1 } else { m.scale };
                    if sc != 1 { s.push_str(&format!(",{}", sc)); }
                }
                s.push(')');
            }
            if s.is_empty() { s.push_str("0"); }
            s
        }
    }
}

fn render_insn(prog64: bool, insn: &Insn) -> String {
    let mut parts: Vec<String> = Vec::new();
    let op_lower = insn.op.trim().to_lowercase();
    for p in &insn.prefixes {
        if p.starts_with("hi") && p.contains(':') { continue; }
        if p.starts_with("__code") { continue; }
        parts.push(p.clone());
    }
    let mut mn = op_lower.clone();
    // append size suffix where it carries information the parser cannot recover from regs
    let no_suffix = ["nop", "push", "pop", "call", "jmp", "ret", "leave", "enter", "int", "in", "out", "pushf", "popf"].contains(&op_lower.as_str())
        || op_lower.starts_with('j') || op_lower.starts_with("set") || op_lower.starts_with("cmov")
        // cvtsi2ss/sd take a GP operand whose size (REX.W) the suffix carries
        || (!matches!(op_lower.as_str(), "cvtsi2ss" | "cvtsi2sd")
            && (op_lower.ends_with("ss") || op_lower.ends_with("sd") || op_lower.ends_with("ps") || op_lower.ends_with("pd")));
    let already = {
        let last = op_lower.chars().last();
        matches!(last, Some('b') | Some('w') | Some('l') | Some('q'))
            && insn.size != 0
            && suffix_size(last.unwrap()) == Some(insn.size)
            && ["movabs", "cmpxchg", "xchg", "xadd", "sbb", "imul", "mul", "div", "idiv", "bswap", "movsxd"].contains(&op_lower.as_str()) == false
    };
    if insn.size != 0 && !no_suffix && !already {
        let sfx = match insn.size { 1 => "b", 2 => "w", 4 => "l", 8 => "q", _ => "" };
        if !sfx.is_empty() && !["sbb", "movbe", "cmpxchg", "xadd", "imul", "mul", "div", "idiv", "bswap", "movabs", "movsxd", "sbb"].contains(&op_lower.as_str()) {
            // avoid doubling when op already ends with the right suffix letter for these families
            let last = op_lower.chars().last().unwrap_or(' ');
            if suffix_size(last) != Some(insn.size) || ["movz", "movs"].iter().any(|p| op_lower.starts_with(p)) {
                mn.push_str(sfx);
            }
        }
    }
    parts.push(mn);
    let mut line = parts.join(" ");
    if !insn.args.is_empty() {
        let rendered: Vec<String> = insn.args.iter().enumerate().map(|(i, a)| render_operand(prog64, insn, i, a)).collect();
        line.push(' ');
        line.push_str(&rendered.join(", "));
    }
    // indirect branch marker: AT&T call/jmp through reg/mem takes '*' for GNU as
    if (op_lower == "call" || op_lower == "jmp")
        && matches!(insn.args.first(), Some(Operand::Reg(_)) | Some(Operand::Mem(_))) {
        if let Some(sp) = line.rfind(' ') { line.insert(sp + 1, '*'); }
    }
    line
}

pub fn emit_asm_text(prog: &AsmProgram) -> String {
    let mut out = String::new();
    let is64 = prog.is64;
    // symbols (directives only; definitions come from Label items)
    for s in &prog.symbols {
        if s.name.is_empty() { continue; }
        if s.weak || s.bind == STB_WEAK {
            out.push_str(&format!(".weak {}\n", s.name));
        } else if s.bind == STB_GLOBAL {
            out.push_str(&format!(".globl {}\n", s.name));
        } else if s.bind == STB_LOCAL && s.section.is_none() && !s.name.starts_with('.') {
            // local symbols are defined by their label; nothing needed
        }
        if s.hidden { out.push_str(&format!(".hidden {}\n", s.name)); }
        match s.ty {
            STT_FUNC => out.push_str(&format!(".type {},@function\n", s.name)),
            STT_OBJECT => out.push_str(&format!(".type {},@object\n", s.name)),
            t if t != 0 => out.push_str(&format!(".type {},%{}\n", s.name, t)),
            _ => {}
        }
        if let Some(target) = &s.alias {
            out.push_str(&format!(".set {},{}\n", s.name, target));
        }
        if let Some(al) = s.common_align {
            out.push_str(&format!(".comm {},{}, {}\n", s.name, s.size, if al == 0 { 8 } else { al }));
        } else if s.size > 0 {
            out.push_str(&format!(".size {},{}\n", s.name, s.size));
        }
    }
    for item in &prog.items {
        match item {
            AsmItem::Section { name, flags, entsize } => {
                if *flags != 0 {
                    let mut fl = String::new();
                    if flags & 0x1 != 0 { fl.push('w'); }
                    if flags & 0x2 != 0 { fl.push('a'); }
                    if flags & 0x4 != 0 { fl.push('x'); }
                    if flags & 0x10 != 0 { fl.push('M'); }
                    if flags & 0x20 != 0 { fl.push('S'); }
                    let tyname = if infer_nobits(name) { "@nobits" } else { "@progbits" };
                    if *entsize != 0 {
                        out.push_str(&format!(".section {},\"{}\",{}, {}\n", name, fl, tyname, entsize));
                    } else {
                        out.push_str(&format!(".section {},\"{}\",{}\n", name, fl, tyname));
                    }
                } else if *entsize != 0 {
                    out.push_str(&format!(".section {},\"\",@progbits, {}\n", name, entsize));
                } else {
                    out.push_str(&format!(".section {}\n", name));
                }
            }
            AsmItem::Label(name) => out.push_str(&format!("{}:\n", name)),
            AsmItem::Instr(insn) => out.push_str(&format!("{}\n", render_insn(is64, insn))),
            AsmItem::Bytes(b) => {
                if !b.is_empty() {
                    // Render text-like data as .ascii (Kbuild's offset extraction
                    // sed pattern matches .ascii lines, e.g. DEFINE() in asm offsets).
                    let text_like = b.iter().all(|&x| (0x20..0x7f).contains(&x) || x == b'\t' || x == b'\n' || x == b'\r');
                    if text_like {
                        let mut s = String::new();
                        for &x in b.iter() {
                            match x {
                                b'"' => s.push_str("\\\""),
                                b'\\' => s.push_str("\\\\"),
                                b'\n' => s.push_str("\\n"),
                                b'\t' => s.push_str("\\t"),
                                b'\r' => s.push_str("\\r"),
                                _ => s.push(x as char),
                            }
                        }
                        out.push_str(&format!(".ascii \"{}\"\n", s));
                    } else {
                        let parts: Vec<String> = b.iter().map(|x| format!("0x{:02x}", x)).collect();
                        out.push_str(&format!(".byte {}\n", parts.join(", ")));
                    }
                }
            }
            AsmItem::Space(n) => out.push_str(&format!(".space {}\n", n)),
            AsmItem::DataExpr { size, expr } => {
                let d = match size { 1 => ".byte", 2 => ".word", 8 => ".quad", _ => ".long" };
                out.push_str(&format!("{} {}\n", d, expr));
            }
            AsmItem::DataSkip { expr, fill } => {
                out.push_str(&format!(".skip {},0x{:x}\n", expr, fill));
            }
            AsmItem::DataReloc { kind, sym, addend } => {
                let sname = sym.replace(SYMDIFF_SEP, "-");
                let addpart = if *addend > 0 { format!("+{}", addend) } else if *addend < 0 { format!("{}", addend) } else { String::new() };
                match kind {
                    RelocKind::Abs8 => out.push_str(&format!(".byte {}{}\n", sname, addpart)),
                    RelocKind::Abs16 => out.push_str(&format!(".word {}{}\n", sname, addpart)),
                    RelocKind::Abs32 => out.push_str(&format!(".long {}{}\n", sname, addpart)),
                    RelocKind::Abs64 => out.push_str(&format!(".quad {}{}\n", sname, addpart)),
                    RelocKind::Pc32 => out.push_str(&format!(".long {}{} - .\n", sname, addpart)),
                    RelocKind::Pc64 => out.push_str(&format!(".quad {}{} - .\n", sname, addpart)),
                    RelocKind::Pc16 => out.push_str(&format!(".word {}{} - .\n", sname, addpart)),
                }
            }
            AsmItem::RawText(s) => { out.push_str(s); if !s.ends_with('\n') { out.push('\n'); } }
            AsmItem::SwitchLine { file, line } => out.push_str(&format!(".loc {}, {}\n", file, line)),
            AsmItem::Align(n) => out.push_str(&format!(".balign {}\n", n)),
            AsmItem::SymbolSize { name, size } => {
                if *size < 0 { out.push_str(&format!(".size {}, .-{}\n", name, name)); }
                else { out.push_str(&format!(".size {},{}\n", name, size)); }
            }
        }
    }
    out
}
// ============================ text: expressions ============================

#[derive(Clone, Debug, Default)]
struct Lin { k: i64, terms: Vec<(String, i64)> }

impl Lin {
    fn konst(v: i64) -> Self { Lin { k: v, terms: Vec::new() } }
    fn term(name: &str, c: i64) -> Self { Lin { k: 0, terms: vec![(name.to_string(), c)] } }
    fn is_const(&self) -> bool { self.terms.is_empty() }
    fn add_term(&mut self, name: &str, c: i64) {
        if c == 0 { return; }
        for t in self.terms.iter_mut() {
            if t.0 == name { t.1 += c; if t.1 == 0 { /* removed below */ } return; }
        }
        self.terms.push((name.to_string(), c));
    }
    fn add(&self, o: &Lin) -> Lin {
        let mut r = Lin { k: self.k + o.k, terms: self.terms.clone() };
        r.terms.retain(|t| t.1 != 0);
        for (n, c) in &o.terms { r.add_term(n, *c); }
        r.terms.retain(|t| t.1 != 0);
        r
    }
    fn neg(&self) -> Lin { Lin { k: -self.k, terms: self.terms.iter().map(|(n, c)| (n.clone(), -c)).collect() } }
    fn sub(&self, o: &Lin) -> Lin { self.add(&o.neg()) }
    fn scale(&self, m: i64) -> Lin {
        if m == 0 { return Lin::konst(0); }
        Lin { k: self.k * m, terms: self.terms.iter().map(|(n, c)| (n.clone(), c * m)).filter(|t| t.1 != 0).collect() }
    }
}

#[derive(Clone, Debug, PartialEq)]
enum Tok { Num(i64), Ident(String), Dot, Op(String) }

fn escape_value(chars: &[char], i: &mut usize) -> Result<u32, String> {
    // *i points just after backslash
    if *i >= chars.len() { return Err("bad escape at end of string".to_string()); }
    let c = chars[*i]; *i += 1;
    Ok(match c {
        'n' => 10, 't' => 9, 'r' => 13, '0'..='7' => {
            let mut v = c as u32 - '0' as u32;
            for _ in 0..2 {
                if *i < chars.len() && ('0'..='7').contains(&chars[*i]) { v = v * 8 + (chars[*i] as u32 - '0' as u32); *i += 1; } else { break; }
            }
            v
        }
        'x' => {
            let mut v: u32 = 0; let mut any = false;
            while *i < chars.len() && chars[*i].is_ascii_hexdigit() {
                v = v * 16 + chars[*i].to_digit(16).unwrap(); *i += 1; any = true;
            }
            if !any { return Err("bad \\x escape".to_string()); }
            v
        }
        'a' => 7, 'b' => 8, 'f' => 12, 'v' => 11, '\\' => 92, '"' => 34, '\'' => 39,
        other => other as u32,
    })
}

fn tokenize_expr(s: &str) -> Result<(Vec<Tok>, RelocHint), String> {
    let chars: Vec<char> = s.chars().collect();
    let mut toks: Vec<Tok> = Vec::new();
    let mut hint = RelocHint::None;
    let mut i = 0usize;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() { i += 1; continue; }
        if c == '\'' {
            i += 1;
            let mut v: i64 = 0; let mut any = false;
            loop {
                if i >= chars.len() { return Err(format!("unterminated character constant in '{}'", s)); }
                if chars[i] == '\'' { i += 1; break; }
                let cv: u32 = if chars[i] == '\\' { i += 1; escape_value(&chars, &mut i)? } else { let x = chars[i] as u32; i += 1; x };
                v = (v << 8) | cv as i64; any = true;
            }
            if !any { return Err(format!("empty character constant in '{}'", s)); }
            toks.push(Tok::Num(v));
            continue;
        }
        if c.is_ascii_digit() {
            let start = i;
            let mut v: i64 = 0;
            let mut is_hex = false;
            if c == '0' && i + 1 < chars.len() && (chars[i + 1] == 'x' || chars[i + 1] == 'X') {
                is_hex = true;
                i += 2;
                let hstart = i;
                while i < chars.len() && chars[i].is_ascii_hexdigit() { v = (v << 4) | chars[i].to_digit(16).unwrap() as i64; i += 1; }
                if i == hstart { return Err(format!("bad hex constant in '{}'", s)); }
            } else if c == '0' && i + 1 < chars.len() && (chars[i + 1] == 'b' || chars[i + 1] == 'B') {
                i += 2;
                let bstart = i;
                while i < chars.len() && (chars[i] == '0' || chars[i] == '1') { v = (v << 1) | (chars[i] as i64 - '0' as i64); i += 1; }
                if i == bstart { return Err(format!("bad binary constant in '{}'", s)); }
            } else {
                let dstart = i;
                while i < chars.len() && chars[i].is_ascii_digit() { i += 1; }
                let digs: String = chars[dstart..i].iter().collect();
                if digs.len() > 1 && digs.starts_with('0') && digs.chars().all(|d| ('0'..='7').contains(&d)) {
                    v = i64::from_str_radix(&digs, 8).map_err(|_| format!("bad constant in '{}'", s))?;
                } else {
                    v = digs.parse::<i64>().map_err(|_| format!("bad constant '{}' in '{}'", digs, s))?;
                }
            }
            let _ = start;
            if !is_hex && i < chars.len() && (chars[i] == 'b' || chars[i] == 'f') {
                let nxt = chars.get(i + 1);
                let boundary = match nxt { None => true, Some(n) => !(n.is_alphanumeric() || *n == '_' || *n == '.' || *n == '$') };
                if boundary {
                    return Err(format!("undefined numeric label near '{}'", s));
                }
            }
            toks.push(Tok::Num(v));
            continue;
        }
        if c == '.' && !(i + 1 < chars.len() && (chars[i + 1].is_alphabetic() || chars[i + 1] == '_' || chars[i + 1] == '$')) {
            toks.push(Tok::Dot);
            i += 1;
            continue;
        }
        if c.is_alphabetic() || c == '_' || c == '.' || c == '$' {
            let start = i;
            while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_' || chars[i] == '.' || chars[i] == '$') { i += 1; }
            let ident: String = chars[start..i].iter().collect();
            if ident == "." { toks.push(Tok::Dot); continue; }
            if i < chars.len() && chars[i] == '@' {
                // relocation modifier attached to identifier
                let mut j = i + 1;
                while j < chars.len() && (chars[j].is_alphanumeric() || chars[j] == '_') { j += 1; }
                if j > i + 1 {
                    let word: String = chars[i + 1..j].iter().collect::<String>().to_uppercase();
                    let h = match word.as_str() {
                        "GOTPCREL" | "GOTPCRELX" | "GOT" | "GOTTPOFF" | "TLSGD" | "TLSLD" | "TLSDESC" => RelocHint::GotPcRel,
                        "PLT" => RelocHint::Plt,
                        "GOTOFF" | "GOTTPOFF" => RelocHint::Gotoff,
                        _ => RelocHint::None,
                    };
                    if hint == RelocHint::None { hint = if word == "GOTOFF" { RelocHint::Gotoff } else { h }; }
                    if word == "GOTOFF" { hint = RelocHint::Gotoff; }
                    i = j;
                }
            }
            toks.push(Tok::Ident(ident));
            continue;
        }
        // operators
        let two: String = chars[i..].iter().take(2).collect();
        if ["<<", ">>", "<=", ">=", "==", "!=", "&&", "||"].contains(&two.as_str()) { toks.push(Tok::Op(two)); i += 2; continue; }
        if "+-*/%|&^~!()<>?:".contains(c) { toks.push(Tok::Op(c.to_string())); i += 1; continue; }
        return Err(format!("bad character '{}' in expression '{}'", c, s));
    }
    Ok((toks, hint))
}

struct ExprParser<'a> {
    toks: Vec<Tok>,
    pos: usize,
    consts: &'a HashMap<String, i64>,
    set_syms: &'a HashMap<String, (String, i64)>,
    dot_val: Option<i64>,
    src: String,
}

impl<'a> ExprParser<'a> {
    fn peek(&self) -> Option<&Tok> { self.toks.get(self.pos) }
    fn next(&mut self) -> Option<Tok> { let t = self.toks.get(self.pos).cloned(); if t.is_some() { self.pos += 1; } t }
    fn eat_op(&mut self, op: &str) -> bool {
        if let Some(Tok::Op(o)) = self.peek() { if o == op { self.pos += 1; return true; } }
        false
    }
    fn parse(&mut self) -> Result<Lin, String> {
        let v = self.parse_ternary()?;
        if self.pos != self.toks.len() { return Err(format!("trailing tokens in expression '{}'", self.src)); }
        Ok(v)
    }
    fn parse_ternary(&mut self) -> Result<Lin, String> {
        let c = self.parse_logor()?;
        if self.eat_op("?") {
            let a = self.parse_ternary()?;
            if !self.eat_op(":") { return Err(format!("expected ':' in expression '{}'", self.src)); }
            let b = self.parse_ternary()?;
            if !c.is_const() || !a.is_const() || !b.is_const() {
                return Err(format!("unsupported symbol expression '{}'", self.src));
            }
            return Ok(if c.k != 0 { a } else { b });
        }
        Ok(c)
    }
    fn parse_logor(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_logand()?;
        while self.eat_op("||") { let r = self.parse_logand()?; v = self.const_bin(v, r, "||")?; }
        Ok(v)
    }
    fn parse_logand(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_or()?;
        while self.eat_op("&&") { let r = self.parse_or()?; v = self.const_bin(v, r, "&&")?; }
        Ok(v)
    }
    fn parse_or(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_xor()?;
        while self.eat_op("|") { let r = self.parse_xor()?; v = self.const_bin(v, r, "|")?; }
        Ok(v)
    }
    fn parse_xor(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_and()?;
        while self.eat_op("^") { let r = self.parse_and()?; v = self.const_bin(v, r, "^")?; }
        Ok(v)
    }
    fn parse_and(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_eq()?;
        while self.eat_op("&") { let r = self.parse_eq()?; v = self.const_bin(v, r, "&")?; }
        Ok(v)
    }
    fn parse_eq(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_rel()?;
        loop {
            if self.eat_op("==") { let r = self.parse_rel()?; v = self.const_bin(v, r, "==")?; }
            else if self.eat_op("!=") { let r = self.parse_rel()?; v = self.const_bin(v, r, "!=")?; }
            else { break; }
        }
        Ok(v)
    }
    fn parse_rel(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_shift()?;
        loop {
            if self.eat_op("<=") { let r = self.parse_shift()?; v = self.const_bin(v, r, "<=")?; }
            else if self.eat_op(">=") { let r = self.parse_shift()?; v = self.const_bin(v, r, ">=")?; }
            else if self.eat_op("<") { let r = self.parse_shift()?; v = self.const_bin(v, r, "<")?; }
            else if self.eat_op(">") { let r = self.parse_shift()?; v = self.const_bin(v, r, ">")?; }
            else { break; }
        }
        Ok(v)
    }
    fn parse_shift(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_add()?;
        loop {
            if self.eat_op("<<") { let r = self.parse_add()?; v = self.const_bin(v, r, "<<")?; }
            else if self.eat_op(">>") { let r = self.parse_add()?; v = self.const_bin(v, r, ">>")?; }
            else { break; }
        }
        Ok(v)
    }
    fn parse_add(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_mul()?;
        loop {
            if self.eat_op("+") { let r = self.parse_mul()?; v = v.add(&r); }
            else if self.eat_op("-") { let r = self.parse_mul()?; v = v.sub(&r); }
            else { break; }
        }
        Ok(v)
    }
    fn parse_mul(&mut self) -> Result<Lin, String> {
        let mut v = self.parse_unary()?;
        loop {
            if self.eat_op("*") {
                let r = self.parse_unary()?;
                v = if v.is_const() { r.scale(v.k) } else if r.is_const() { v.scale(r.k) }
                    else { return Err(format!("nonlinear expression '{}'", self.src)); };
            } else if self.eat_op("/") {
                let r = self.parse_unary()?;
                v = self.const_bin(v, r, "/")?;
            } else if self.eat_op("%") {
                let r = self.parse_unary()?;
                v = self.const_bin(v, r, "%")?;
            } else { break; }
        }
        Ok(v)
    }
    fn const_bin(&self, a: Lin, b: Lin, op: &str) -> Result<Lin, String> {
        if !a.is_const() || !b.is_const() { return Err(format!("unsupported symbol expression '{}'", self.src)); }
        let (x, y) = (a.k, b.k);
        Ok(Lin::konst(match op {
            "|" => x | y, "^" => x ^ y, "&" => x & y,
            "&&" => (x != 0 && y != 0) as i64, "||" => (x != 0 || y != 0) as i64,
            // GAS comparison operators yield -1 for true, 0 for false (kernel
            // alt_max_short / OLDINSTR .skip padding rely on this).
            "==" => if x == y { -1 } else { 0 }, "!=" => if x != y { -1 } else { 0 },
            "<" => if x < y { -1 } else { 0 }, "<=" => if x <= y { -1 } else { 0 },
            ">" => if x > y { -1 } else { 0 }, ">=" => if x >= y { -1 } else { 0 },
            "<<" => { if !(0..64).contains(&y) { return Err(format!("bad shift in '{}'", self.src)); } x.wrapping_shl(y as u32) }
            ">>" => { if !(0..64).contains(&y) { return Err(format!("bad shift in '{}'", self.src)); } x.wrapping_shr(y as u32) }
            "/" => { if y == 0 { return Err("division by zero in expression".to_string()); } x / y }
            "%" => { if y == 0 { return Err("division by zero in expression".to_string()); } x % y }
            _ => unreachable!(),
        }))
    }
    fn parse_unary(&mut self) -> Result<Lin, String> {
        if self.eat_op("-") { return Ok(self.parse_unary()?.neg()); }
        if self.eat_op("+") { return self.parse_unary(); }
        if self.eat_op("~") {
            let v = self.parse_unary()?;
            if !v.is_const() { return Err(format!("unsupported '~' on symbol expression '{}'", self.src)); }
            return Ok(Lin::konst(!v.k));
        }
        if self.eat_op("!") {
            let v = self.parse_unary()?;
            if !v.is_const() { return Err(format!("unsupported '!' on symbol expression '{}'", self.src)); }
            return Ok(Lin::konst(if v.k == 0 { 1 } else { 0 }));
        }
        // Register name in expression position (`.if \base == %rsp`): GAS
        // compares register tokens by identity. Map each register to a
        // distinct magic constant so ==/!= evaluate correctly.
        if matches!(self.peek(), Some(Tok::Op(o)) if o == "%") {
            if let Some(Tok::Ident(nm)) = self.toks.get(self.pos + 1).cloned() {
                let cand = format!("%{}", nm);
                if Reg::from_name(&cand).is_some() {
                    self.pos += 2;
                    let mut h: i64 = 0x5eed;
                    for b in nm.bytes() { h = h.wrapping_mul(33).wrapping_add(b as i64); }
                    return Ok(Lin::konst(h));
                }
            }
        }
        self.parse_primary()
    }
    fn parse_primary(&mut self) -> Result<Lin, String> {
        match self.next() {
            Some(Tok::Num(v)) => Ok(Lin::konst(v)),
            Some(Tok::Dot) => Ok(match self.dot_val { Some(v) => Lin::konst(v), None => Lin::term(".", 1) }),
            Some(Tok::Ident(name)) => {
                if let Some(v) = self.consts.get(&name) { return Ok(Lin::konst(*v)); }
                if let Some((target, add)) = self.set_syms.get(&name) {
                    let mut l = Lin::term(target, 1); l.k = *add; return Ok(l);
                }
                Ok(Lin::term(&name, 1))
            }
            Some(Tok::Op(o)) if o == "(" => {
                let v = self.parse_ternary()?;
                if !self.eat_op(")") { return Err(format!("missing ')' in expression '{}'", self.src)); }
                Ok(v)
            }
            other => Err(format!("bad expression '{}' near {:?}", self.src, other)),
        }
    }
}

fn eval_expr(s: &str, consts: &HashMap<String, i64>, set_syms: &HashMap<String, (String, i64)>,
             dot_val: Option<i64>) -> Result<(Lin, RelocHint), String> {
    let t = s.trim();
    if t.is_empty() { return Err("empty expression".to_string()); }
    let (toks, hint) = tokenize_expr(t)?;
    let mut p = ExprParser { toks, pos: 0, consts, set_syms, dot_val, src: t.to_string() };
    Ok((p.parse()?, hint))
}

fn lin_to_imm(lin: &Lin, hint: RelocHint) -> Result<Operand, String> {
    if lin.terms.is_empty() { return Ok(Operand::Imm(lin.k)); }
    if lin.terms.len() == 1 {
        let (n, c) = &lin.terms[0];
        if *c == 1 {
            if n == "." { return Ok(Operand::ImmSym(".".to_string(), lin.k, RelocHint::PcRel)); }
            return Ok(Operand::ImmSym(n.clone(), lin.k, hint));
        }
        return Err("unsupported expression: negative symbol".to_string());
    }
    if lin.terms.len() == 2 {
        let pos = lin.terms.iter().find(|t| t.1 == 1);
        let neg = lin.terms.iter().find(|t| t.1 == -1);
        if let (Some((a, _)), Some((b, _))) = (pos, neg) {
            if b == "." { return Ok(Operand::ImmSym(a.clone(), lin.k, RelocHint::PcRel)); }
            if a == "." { return Err("unsupported expression: '. - symbol'".to_string()); }
            return Ok(Operand::ImmSym(format!("{}{}{}", a, SYMDIFF_SEP, b), lin.k, hint));
        }
    }
    Err("unsupported expression: multiple symbols".to_string())
}

enum ExprData { Const(i64), Abs(String, i64), Pc(String, i64) }

fn lin_to_data(lin: &Lin) -> Result<ExprData, String> {
    if lin.terms.is_empty() { return Ok(ExprData::Const(lin.k)); }
    if lin.terms.len() == 1 {
        let (n, c) = &lin.terms[0];
        if *c == 1 { return Ok(ExprData::Abs(n.clone(), lin.k)); }
        return Err("unsupported expression: negative symbol".to_string());
    }
    if lin.terms.len() == 2 {
        let pos = lin.terms.iter().find(|t| t.1 == 1);
        let neg = lin.terms.iter().find(|t| t.1 == -1);
        if let (Some((a, _)), Some((b, _))) = (pos, neg) {
            if b == "." { return Ok(ExprData::Pc(a.clone(), lin.k)); }
            if a == "." { return Err("unsupported expression: '. - symbol'".to_string()); }
            return Ok(ExprData::Abs(format!("{}{}{}", a, SYMDIFF_SEP, b), lin.k));
        }
    }
    Err("unsupported expression: multiple symbols".to_string())
}

// ============================ text: scanners ============================

fn strip_block_comments(text: &str) -> String {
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

fn strip_line_comment(line: &str) -> String {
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

fn split_top(s: &str, sep: char) -> Vec<String> {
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

fn parse_c_strings(s: &str) -> Result<Vec<Vec<u8>>, String> {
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

fn find_matching_paren(s: &str, open: usize) -> Option<usize> {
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

fn first_word(s: &str) -> &str {
    let t = s.trim_start();
    let end = t.find(|c: char| c.is_whitespace()).unwrap_or(t.len());
    &t[..end]
}

fn split_leading_labels(s: &str) -> (Vec<String>, String) {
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

struct MacroDef { params: Vec<String>, defaults: Vec<Option<String>>, body: Vec<String> }

struct Expander {
    macros: HashMap<String, MacroDef>,
    consts: HashMap<String, i64>,
    counter: u64,
}

fn split_macro_arg_tokens(s: &str) -> Vec<String> {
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

fn parse_macro_args(s: &str, params: &[String], defaults: &[Option<String>]) -> Vec<String> {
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

fn unquote_macro_arg(txt: &str) -> String {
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

fn subst_macro_line(line: &str, defname: &str, params: &[String], args: &[String], serial: u64) -> String {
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
    fn note_const(&mut self, stmt: &str) {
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

    fn expand(&mut self, stmts: &[String], depth: u32) -> Result<Vec<String>, String> {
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

fn rewrite_numeric_labels(stmts: &[String], raw_scope: Option<u32>) -> Vec<String> {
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

fn rename_dot_l(stmts: &[String], scope: u32) -> Vec<String> {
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
// ============================ text: main parser ============================

struct CondFrame { parent: bool, active: bool, taken: bool, else_seen: bool }

struct TextParser {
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

fn reg_size_from_token(tok: &str) -> Option<u8> {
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

const KNOWN_BASES: &[&str] = &[
    "mov", "add", "or", "adc", "sbb", "and", "sub", "xor", "cmp", "test", "inc", "dec", "neg", "not",
    "lea", "push", "pop", "call", "jmp", "ret", "enter", "leave", "int", "into", "iret", "imul", "mul",
    "div", "idiv", "shl", "shr", "sar", "rol", "ror", "rcl", "rcr", "shld", "shrd", "bt", "bts", "btr",
    "btc", "bswap", "xchg", "cmpxchg", "xadd", "movbe", "movabs", "movnti", "crc32", "popcnt", "lzcnt",
    "tzcnt", "bsr", "bsf", "in", "out", "loop", "loope", "loopz", "loopne", "loopnz", "jcxz", "jecxz",
    "jrcxz", "nop", "fxsave", "fxrstor", "xsave", "xrstor", "xsaveopt", "clflush", "lgdt", "lidt", "sgdt",
    "sidt", "lmsw", "smsw", "invlpg", "verr", "verw", "lar", "lsl", "arpl", "rdfsbase", "wrfsbase",
    "movzx", "movsx", "movs", "lods", "stos", "cmps", "scas", "ins", "outs", "xlat",
];

fn is_cc_mnemonic(w: &str) -> bool {
    if let Some(r) = w.strip_prefix("set") { if cc_code(r).is_some() { return true; } }
    if let Some(r) = w.strip_prefix("cmov") { if cc_code(r).is_some() { return true; } }
    if w.starts_with('j') && w.len() >= 2 && w != "jmp" && cc_code(&w[1..]).is_some() { return true; }
    false
}

fn parse_mnemonic_token(w: &str) -> (String, Option<u8>) {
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
        if (b1 == 'b' || b1 == 'w') {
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

fn lin_to_mem(lin: &Lin, hint: RelocHint, cur_off: u64) -> Result<(i64, Option<(String, i64)>, RelocHint), String> {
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

fn bare_reg(t: &str) -> Option<Reg> {
    let low = t.to_lowercase();
    if low.starts_with("xmm") || low.starts_with("st(")
        || ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15", "rip"].contains(&low.as_str()) {
        Reg::from_name(t)
    } else { None }
}

impl TextParser {
    fn new(is64: bool, file_name: &str, seed_consts: HashMap<String, i64>, init_section: &str) -> Self {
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
    fn cur_off(&self) -> u64 { self.sec_offsets.get(&self.cur_section).copied().unwrap_or(0) }
    fn active(&self) -> bool { self.conds.last().map(|c| c.active).unwrap_or(true) }
    fn sym_entry(&mut self, name: &str) -> usize {
        if let Some(&i) = self.sym_index.get(name) { return i; }
        let idx = self.prog.symbols.len();
        self.prog.symbols.push(AsmSymbol { name: name.to_string(), section: None, bind: STB_LOCAL, abs: None,
            ty: STT_NOTYPE, weak: false, size: 0, common_align: None, alias: None, hidden: false });
        self.sym_index.insert(name.to_string(), idx);
        idx
    }
    fn item_len(&self, item: &AsmItem) -> Result<usize, String> {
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
    fn emit(&mut self, item: AsmItem) -> Result<(), String> {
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
    fn goto_section(&mut self, name: &str, flags: u64, entsize: u64, nobits: bool) -> Result<(), String> {
        if nobits { self.nobits.insert(name.to_string()); }
        if name != self.cur_section {
            let old = self.cur_section.clone();
            self.prev_stack.push(old);
        }
        self.emit(AsmItem::Section { name: name.to_string(), flags, entsize })
    }
    fn eval_const(&self, expr: &str, dot_val: Option<i64>) -> Result<i64, String> {
        let (lin, _) = eval_expr(expr, &self.consts, &self.set_syms, dot_val)?;
        if lin.is_const() { Ok(lin.k) }
        else { Err(format!("expected constant expression '{}'", expr)) }
    }
    fn subst_consts_in_expr(&self, expr: &str) -> String {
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

    fn handle_set(&mut self, name: &str, expr: &str, dot_val: Option<i64>) -> Result<(), String> {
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
    fn file_id_for(&mut self, name: &str) -> u32 {
        if let Some(&id) = self.file_ids.get(name) { return id; }
        let id = self.next_file;
        self.next_file += 1;
        self.file_ids.insert(name.to_string(), id);
        id
    }
    fn parse_reg_component(&self, tok: &str) -> Result<Reg, String> {
        // Tolerate whitespace inside register tokens (e.g. "% rip" produced by
        // _ASM_RIP macro expansion in kernel asm templates).
        let t_owned: String = tok.chars().filter(|c| !c.is_whitespace()).collect();
        let t = t_owned.as_str();
        if t.starts_with('%') {
            Reg::from_name(t).ok_or_else(|| format!("unknown register '{}'", t))
        } else if let Some(r) = bare_reg(t) { Ok(r) }
        else { Err(format!("expected register, got '{}'", t)) }
    }
    fn parse_operand(&self, raw: &str) -> Result<Operand, String> {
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
fn take_token(s: &str) -> (&str, &str) {
    let t = s.trim_start();
    match t.find(|c: char| c.is_whitespace()) {
        Some(i) => (&t[..i], t[i..].trim_start()),
        None => (t, ""),
    }
}

fn is_cond_directive(w: &str) -> bool {
    matches!(w, ".if" | ".ifdef" | ".ifndef" | ".else" | ".elseif" | ".endif" | ".ifeq" | ".ifne" | ".iflt" | ".ifle" | ".ifgt" | ".ifge" | ".ifnc")
}

impl TextParser {
    fn sym_defined(&self, name: &str) -> bool {
        self.consts.contains_key(name) || self.set_syms.contains_key(name)
            || self.labels_defined.contains(name) || self.sym_index.contains_key(name)
    }
    fn handle_cond(&mut self, name: &str, args: &str) -> Result<(), String> {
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

    fn parse_instruction(&mut self, stmt: &str) -> Result<(), String> {
        let mut prefixes: Vec<String> = std::mem::take(&mut self.pending_prefixes);
        match self.code_mode {
            1 => prefixes.push("__code32".to_string()),
            2 => prefixes.push("__code16".to_string()),
            3 => prefixes.push("__code16gcc".to_string()),
            4 => prefixes.push("__code64".to_string()),
            _ => {}
        }
        let mut cur: &str = stmt;
        let mut cur_owned = String::new();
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

fn norm_is_sse_name(b: &str) -> bool {
    ["ss", "sd", "ps", "pd"].iter().any(|s| b.ends_with(s)) && !["push"].contains(&b)
}

fn abs_kind_for_size(size: u8) -> RelocKind {
    match size { 1 => RelocKind::Abs8, 2 => RelocKind::Abs16, 4 => RelocKind::Abs32, _ => RelocKind::Abs64 }
}
fn pc_kind_for_size(size: u8) -> Result<RelocKind, String> {
    match size { 2 => Ok(RelocKind::Pc16), 4 => Ok(RelocKind::Pc32), 8 => Ok(RelocKind::Pc64),
                 _ => Err("pc-relative expression with 1-byte field".to_string()) }
}

impl TextParser {
    fn data_directive(&mut self, size: u8, args: &str) -> Result<(), String> {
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

    fn handle_section_args(&mut self, args: &str, push: bool) -> Result<(), String> {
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

    fn handle_directive(&mut self, stmt: &str) -> Result<(), String> {
        let (dtok, rest) = take_token(stmt);
        let mut name = dtok.to_lowercase();
        let mut args_owned: String;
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

    fn process_stmt(&mut self, stmt: &str) -> Result<(), String> {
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

fn find_assign_eq(s: &str) -> Option<usize> {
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

fn parse_text_program(text: &str, arch: Arch, file_name: &str, raw_scope: Option<u32>, init_section: Option<&str>) -> Result<(AsmProgram, HashSet<String>), String> {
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

#[cfg(test)]
mod tests {
    use super::*;
    fn obj(text: &str, arch: Arch) -> crate::elf::ElfFile {
        let bytes = assemble_text(text, arch, "t.s").expect("assemble_text failed");
        crate::elf::parse_elf(&bytes).expect("parse_elf failed")
    }
    fn sec<'a>(f: &'a crate::elf::ElfFile, name: &str) -> &'a crate::elf::ElfSection {
        f.sections.iter().find(|s| s.name == name).unwrap_or_else(|| panic!("no section {}", name))
    }
    fn sym<'a>(f: &'a crate::elf::ElfFile, name: &str) -> &'a crate::elf::ElfSymbol {
        f.symbols.iter().find(|s| s.name == name).unwrap_or_else(|| panic!("no symbol {}", name))
    }

    #[test]
    fn simple_text() {
        let f = obj(".text\n.globl foo\n.type foo,@function\nfoo:\n\tmov $42, %eax\n\tret\n", Arch::X86_64);
        assert_eq!(f.machine, 62);
        assert_eq!(sec(&f, ".text").data, vec![0xb8, 42, 0, 0, 0, 0xc3]);
        let s = sym(&f, "foo");
        assert_eq!(s.value, 0);
        assert_eq!(s.ty(), STT_FUNC);
        assert!(f.relocs.is_empty());
    }

    #[test]
    fn jmp_same_section_resolves() {
        let f = obj(".text\nfoo:\n\tnop\n\tjmp foo\n", Arch::X86_64);
        assert_eq!(sec(&f, ".text").data, vec![0x90, 0xe9, 0xfa, 0xff, 0xff, 0xff]);
        assert!(f.relocs.is_empty());
    }

    #[test]
    fn call_external_plt_reloc() {
        let f = obj(".text\n\tcall ext@PLT\n", Arch::X86_64);
        assert_eq!(sec(&f, ".text").data, vec![0xe8, 0, 0, 0, 0]);
        assert_eq!(f.relocs.len(), 1);
        let r = &f.relocs[0];
        assert_eq!(r.ty, 4);
        assert_eq!(r.addend, -4);
        assert_eq!(f.symbols[r.sym].name, "ext");
    }

    #[test]
    fn structured_mov_immediates() {
        let mut prog = AsmProgram::default();
        prog.machine = 62; prog.is64 = true;
        prog.items = vec![
            AsmItem::Section { name: ".text".into(), flags: 0, entsize: 0 },
            AsmItem::Instr(Insn::sized("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Imm(5)])),
            AsmItem::Instr(Insn::new("movabs", vec![Operand::Reg(Reg::RCX), Operand::Imm(-1)])),
        ];
        let (o, _i) = assemble_to_object(&prog, Arch::X86_64).unwrap();
        let expect: Vec<u8> = vec![0x48, 0xc7, 0xc0, 5, 0, 0, 0, 0x48, 0xb9, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff];
        assert_eq!(o.sections[0].data, expect);
    }

    #[test]
    fn lea_rip_external() {
        let f = obj(".text\n\tlea foo(%rip), %rax\n", Arch::X86_64);
        assert_eq!(sec(&f, ".text").data, vec![0x48, 0x8d, 0x05, 0, 0, 0, 0]);
        assert_eq!(f.relocs.len(), 1);
        assert_eq!(f.relocs[0].ty, 2);
        assert_eq!(f.relocs[0].addend, -4);
    }

    #[test]
    fn data_relocs() {
        let f = obj(".text\n.globl foo\nfoo:\n\tret\n.data\n\t.quad ext\n\t.long foo - .\n", Arch::X86_64);
        let d = sec(&f, ".data");
        assert_eq!(d.data.len(), 12);
        assert_eq!(f.relocs.len(), 2);
        let r0 = f.relocs.iter().find(|r| r.offset == 0).unwrap();
        assert_eq!(r0.ty, 1);
        assert_eq!(f.symbols[r0.sym].name, "ext");
        let r1 = f.relocs.iter().find(|r| r.offset == 8).unwrap();
        assert_eq!(r1.ty, 2);
        assert_eq!(r1.addend, 0);
    }

    #[test]
    fn rept_and_numeric_labels() {
        let f = obj(".text\n1:\n.rept 2\n\tnop\n.endr\n\tjmp 1b\n", Arch::X86_64);
        // nop nop jmp->0 : jmp at 2, rel = 0 - 7 = -7
        assert_eq!(sec(&f, ".text").data, vec![0x90, 0x90, 0xe9, 0xf9, 0xff, 0xff, 0xff]);
    }

    #[test]
    fn i686_basics_and_rel_patch() {
        let f = obj(".text\n\tmov $1, %eax\n\tpush %ebp\n\tmov %esp, %ebp\n\tpop %ebp\n\tret\n", Arch::I686);
        assert_eq!(f.machine, 3);
        assert!(!f.is64);
        assert_eq!(sec(&f, ".text").data, vec![0xb8, 1, 0, 0, 0, 0x55, 0x89, 0xe5, 0x5d, 0xc3]);
        let g = obj(".text\n\tcall ext\n", Arch::I686);
        // REL: elf writer patches addend (-4) into the field
        assert_eq!(sec(&g, ".text").data, vec![0xe8, 0xfc, 0xff, 0xff, 0xff]);
        assert_eq!(g.relocs.len(), 1);
        assert_eq!(g.relocs[0].ty, 2);
    }

    #[test]
    fn common_symbol() {
        let f = obj(".bss\n.comm buf, 16, 8\n", Arch::X86_64);
        let s = sym(&f, "buf");
        assert_eq!(s.shndx, 0xfff2);
        assert_eq!(s.value, 8);
        assert_eq!(s.size, 16);
    }

    #[test]
    fn sse_scalar() {
        let f = obj(".text\n\tmovss .LC0(%rip), %xmm0\n\taddss %xmm1, %xmm0\n", Arch::X86_64);
        let d = &sec(&f, ".text").data;
        assert_eq!(&d[..3], &[0xf3, 0x0f, 0x10]);
        assert_eq!(&d[d.len() - 3..], &[0xf3, 0x0f, 0x58, 0xc1][1..]);
        assert_eq!(f.relocs.len(), 1);
    }

    #[test]
    fn unknown_instruction_errors() {
        let e = assemble_text(".text\n\tfrobnicate %rax\n", Arch::X86_64, "t.s").unwrap_err();
        assert!(e.contains("unsupported instruction 'frobnicate'"), "err: {}", e);
    }

    #[test]
    fn emit_roundtrip() {
        let mut prog = AsmProgram::default();
        prog.machine = 62; prog.is64 = true;
        prog.symbols = vec![AsmSymbol { name: "ext".into(), section: None, bind: STB_GLOBAL, ty: STT_NOTYPE, abs: None,
                                        weak: false, size: 0, common_align: None, alias: None, hidden: false }];
        prog.items = vec![
            AsmItem::Section { name: ".text".into(), flags: 0, entsize: 0 },
            AsmItem::Label("start".into()),
            AsmItem::Instr(Insn::sized("mov", 8, vec![Operand::Mem(Mem { base: Some(Reg::RIP), index: None, scale: 0, disp: 0,
                sym: Some(("ext".into(), 0)), hint: RelocHint::PcRel, seg: 0 }), Operand::Reg(Reg::RAX)])),
            AsmItem::Instr(Insn::new("call", vec![Operand::Sym("ext".into(), 0, RelocHint::Plt)])),
            AsmItem::Instr(Insn::new("ret", vec![])),
        ];
        let orig = assemble(&prog, Arch::X86_64).unwrap();
        let text = emit_asm_text(&prog);
        let again = assemble_text(&text, Arch::X86_64, "rt.s").unwrap();
        let fo = crate::elf::parse_elf(&orig).unwrap();
        let fa = crate::elf::parse_elf(&again).unwrap();
        assert_eq!(sec(&fo, ".text").data, sec(&fa, ".text").data);
        assert_eq!(fo.relocs.len(), fa.relocs.len());
    }

    #[test]
    fn macro_expansion() {
        let f = obj(".macro INCR reg\n\tincq \\reg\n.endm\n.text\n\tmov $0, %rax\n\tINCR %rax\n\tINCR %rax\n", Arch::X86_64);
        // mov $0,%rax (48 c7 c0 0) incq %rax (48 ff c0) x2
        assert_eq!(sec(&f, ".text").data.len(), 7 + 3 + 3);
    }

    #[test]
    fn conditional_and_set() {
        let f = obj(".set VAL, 7\n.text\n.if VAL\n\tmov $VAL, %eax\n.else\n\tmov $9, %eax\n.endif\n", Arch::X86_64);
        assert_eq!(sec(&f, ".text").data, vec![0xb8, 7, 0, 0, 0]);
    }

    #[test]
    fn opcode_extended_regs_use_rex_b() {
        let f = obj(".text\n\tpushq %r8\n\tpopq %r15\n\tmovabs $0x1122334455667788, %r9\n\txchgq %rax, %r10\n", Arch::X86_64);
        let d = &sec(&f, ".text").data;
        assert_eq!(&d[0..2], &[0x41, 0x50]);
        assert_eq!(&d[2..4], &[0x41, 0x5f]);
        assert_eq!(&d[4..6], &[0x49, 0xb9]);
        assert_eq!(&d[14..16], &[0x49, 0x92]);
    }

    #[test]
    fn movzx_signextend_sil_and_high_bytes() {
        let f = obj(".text\n\tmovzbl %sil, %ecx\n\tmovzbl %ah, %ecx\n\tmovsbl %dil, %ecx\n\tmovsbq %r9b, %r10\n", Arch::X86_64);
        let d = &sec(&f, ".text").data;
        assert_eq!(&d[0..4], &[0x40, 0x0f, 0xb6, 0xce]);
        assert_eq!(&d[4..7], &[0x0f, 0xb6, 0xcc]);
        assert_eq!(&d[7..11], &[0x40, 0x0f, 0xbe, 0xcf]);
        assert_eq!(&d[11..15], &[0x4d, 0x0f, 0xbe, 0xd1]);
    }

    #[test]
    fn iretq_has_rex_w() {
        let f = obj(".text\n\tiretq\n\tiret\n\tsysretq\n", Arch::X86_64);
        let d = &sec(&f, ".text").data;
        assert_eq!(&d[0..2], &[0x48, 0xcf]);
        assert_eq!(d[2], 0xcf);
        assert_eq!(&d[3..6], &[0x48, 0x0f, 0x07]);
    }

    #[test]
    fn x87_sub_div_direction_encodings() {
        // Bytes verified against GNU as for the same AT&T mnemonics.
        let f = obj(".text\n\
            \tfsubp %st, %st(1)\n\
            \tfsubrp %st, %st(1)\n\
            \tfdivp %st, %st(1)\n\
            \tfdivrp %st, %st(1)\n\
            \tfsubp %st(1)\n\
            \tfsubrp %st(1)\n\
            \tfdivp %st(1)\n\
            \tfdivrp %st(1)\n", Arch::X86_64);
        let d = &sec(&f, ".text").data;
        assert_eq!(d, &[
            0xde, 0xe1, 0xde, 0xe9, 0xde, 0xf1, 0xde, 0xf9,
            0xde, 0xe1, 0xde, 0xe9, 0xde, 0xf1, 0xde, 0xf9,
        ]);
    }

    #[test]
    fn vex_moves_match_gas() {
        let f = obj(".text\n\
            \tvmovdqa %xmm0, %xmm1\n\
            \tvmovdqa (%rax), %xmm2\n\
            \tvmovdqa %xmm3, (%rax)\n\
            \tvmovdqa (%r8), %xmm9\n\
            \tvmovdqa %xmm10, 8(%r9,%r10,1)\n\
            \tvmovdqu (%rax), %xmm1\n\
            \tvmovdqu %xmm1, (%rax)\n\
            \tvmovdqu (%r12), %xmm15\n\
            \tvmovaps %xmm0, %xmm1\n\
            \tvmovaps (%rax), %xmm2\n\
            \tvmovaps %xmm3, (%rax)\n\
            \tvmovapd %xmm0, %xmm1\n\
            \tvmovups %xmm0, %xmm1\n\
            \tvmovupd %xmm0, %xmm1\n\
            \tvmovdqa %ymm0, %ymm1\n\
            \tvmovdqa (%rax), %ymm2\n\
            \tvmovdqa %ymm3, (%rax)\n\
            \tvmovdqu (%r8), %ymm9\n\
            \tvmovdqu %ymm10, 8(%r9,%r10,1)\n\
            \tvmovaps %ymm0, %ymm1\n\
            \tvmovss (%rax), %xmm1\n\
            \tvmovss %xmm1, (%rax)\n\
            \tvmovsd (%rax), %xmm1\n\
            \tvmovsd %xmm1, (%rax)\n", Arch::X86_64);
        let expected: &[u8] = &[
            0xc5, 0xf9, 0x6f, 0xc8,
            0xc5, 0xf9, 0x6f, 0x10,
            0xc5, 0xf9, 0x7f, 0x18,
            0xc4, 0x41, 0x79, 0x6f, 0x08,
            0xc4, 0x01, 0x79, 0x7f, 0x54, 0x11, 0x08,
            0xc5, 0xfa, 0x6f, 0x08,
            0xc5, 0xfa, 0x7f, 0x08,
            0xc4, 0x41, 0x7a, 0x6f, 0x3c, 0x24,
            0xc5, 0xf8, 0x28, 0xc8,
            0xc5, 0xf8, 0x28, 0x10,
            0xc5, 0xf8, 0x29, 0x18,
            0xc5, 0xf9, 0x28, 0xc8,
            0xc5, 0xf8, 0x10, 0xc8,
            0xc5, 0xf9, 0x10, 0xc8,
            0xc5, 0xfd, 0x6f, 0xc8,
            0xc5, 0xfd, 0x6f, 0x10,
            0xc5, 0xfd, 0x7f, 0x18,
            0xc4, 0x41, 0x7e, 0x6f, 0x08,
            0xc4, 0x01, 0x7e, 0x7f, 0x54, 0x11, 0x08,
            0xc5, 0xfc, 0x28, 0xc8,
            0xc5, 0xfa, 0x10, 0x08,
            0xc5, 0xfa, 0x11, 0x08,
            0xc5, 0xfb, 0x10, 0x08,
            0xc5, 0xfb, 0x11, 0x08,
        ];
        assert_eq!(sec(&f, ".text").data, expected);
    }

    #[test]
    fn fill_rept_absolute_stride() {
        let f = obj(".text\ntable:\ni = 0\n.rept 3\n\tpushq $i\n\tjmp common\ni = i + 1\n\t.fill table + i*9 - ., 1, 0xcc\n.endr\ncommon:\n\tret\n", Arch::X86_64);
        let d = &sec(&f, ".text").data;
        assert_eq!(d.len(), 27 + 1);
        assert_eq!(d[0], 0x6a);
        assert_eq!(d[1], 0x00);
        assert_eq!(&d[7..9], &[0xcc, 0xcc]);
        assert_eq!(d[9], 0x6a);
        assert_eq!(d[10], 0x01);
        assert_eq!(&d[16..18], &[0xcc, 0xcc]);
        assert_eq!(d[18], 0x6a);
        assert_eq!(d[19], 0x02);
        assert_eq!(&d[25..27], &[0xcc, 0xcc]);
    }
}











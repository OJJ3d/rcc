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

const STT_TLS: u8 = 6;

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
pub enum RelocHint { None, PcRel, GotPcRel, Plt, Gotoff, Tpoff, Dtpoff, GotTpOff, TlsGd, TlsLd }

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
pub struct SectionInfo { pub name: String, pub index: usize, pub size: u64 }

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


mod assemble;
mod encode;
mod render;
mod expr;
mod prep;
mod text;
#[cfg(test)] mod tests;
use assemble::{assemble_core, FixKind};
use text::parse_text_program;

#[derive(Clone, Debug)]
struct PPart { pos: usize, size: u8, kind: FixKind, sym: String, add: i64, pc_start: bool }

#[derive(Clone, Copy)]
struct Ctx { is64: bool, addr16: bool, pic: bool }

#[derive(Clone, Debug, Default)]
struct Lin { k: i64, terms: Vec<(String, i64)> }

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
pub use assemble::{assemble, assemble_to_object};
pub use render::emit_asm_text;



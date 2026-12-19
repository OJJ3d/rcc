//! SSA IR -> AsmProgram code generation (x86-64 and i686). Owner: codegen agent.
//! Register allocation strategy (correctness first): every SSA value gets a stack home slot
//! in the frame (8-byte slots on x86-64, 4-byte on i686 with 8-byte values using two slots).
//! Instructions compute into scratch registers then store to home. Scratch pool (x86-64):
//! rax, rcx, rdx, rsi, rdi - allocate operand regs per instruction with a small allocator
//! that picks distinct regs for up to 3 operands + rax/rdx for div. This is simple and
//! correct for all patterns; peephole cleans up. Callees must preserve rbx/rbp/r12-r15 -
//! we never use callee-saved except rbp as frame pointer (always set up). Red zone: unused
//! (all locals in frame) so -mno-red-zone/-mred-zone both safe.
//! ABI implementation:
//! - x86-64 SysV: integer args rdi,rsi,rdx,rcx,r8,r9; float xmm0-7; stack args at rbp+16..
//!   Aggregate classification from target::classify_agg. Returns: int rax(/rdx), float xmm0(/1),
//!   aggregates per classification. Hidden struct-return pointer is first integer arg.
//! - Variadic x86-64: prologue saves reg save area (6 gp + 8 xmm + al) into a 176+8 byte
//!   frame area; va_list layout struct __va_list_tag. VaStart/VaArg/VaCopy/VaEnd expanded here.
//! - i686 SysV: all args on stack (callee cleans nothing; caller cleans), hidden return ptr
//!   for non-reg returns, float in xmm regs? NO: i686 SysV floats pass on stack and return
//!   in st(0)/xmm0 depending on -mfpmath; we choose SSE2 scalar (movss/addss...) with
//!   arguments on stack converted by CALLEE prologue to home slots (all params get homes,
//!   loads from stack args). Float returns in xmm0 (deviation from ABI st(0) - local
//!   consistency preserved since our codegen is self-consistent; documented limitation:
//!   mixing with GCC-compiled i686 objects for float args/returns will break. Kernel -m32
//!   build is mostly integer so acceptable; prefer st(0) return if time permits.)
//! - Calls: direct calls to globals use PLT hint when pic or when symbol preemptible
//!   (weak/extern function) else direct PC32; indirect calls through registers.
//!   Tail calls: jump when args fully set up and no alloca/VLA in caller frame (simplify:
//!   only when function has no locals needing cleanup i.e. frame size 0 besides homes - safest:
//!   implement tail call only for leaf-ish frames; else normal call+ret (not a tail call).
//! - Pseudo-builtin callees from lowering ("@builtin.ctz" etc.): emit tzcnt/bsf+fixups,
//!   popcnt, lzcnt/bsr, parity, ffs; frame_address/return_address via rbp chain walks.
//! - Atomics: lock-prefixed ops; loads: plain mov (x86 TSO) + mfence for SeqCst acquire
//!   patterns simplified to mfence where SeqCst ordering demands; stores with xchg for
//!   SeqCst (x86 lock xchg), RMW + lock op, CmpXchg lock cmpxchg loop. Fences: mfence/sfence/
//!   lfence by order class (Release->sfence? use mfence for SeqCst, sfence for Release stores
//!   is insufficient for loads ordering on TSO - TSO already orders stores; emit mfence only
//!   for SeqCst, nothing (compiler barrier only) for Acquire/Release on x86 TSO is correct).
//! - InlineAsm: allocate registers per constraints (r/=w/a/b/c/d/S/D/q + %reg names + xmm
//!   constraints "x"/"v"/"Y" patterns; memory constraints m/o/V push address operand).
//!   Inputs loaded into chosen regs; template %n/%[name] substituted with reg names or
//!   memory operand text (disp(%rbp) forms using the temp alloca address: lowering supplies
//!   output temps as pointer values; when constraint includes memory, substitute the temp's
//!   memory operand text directly and skip reg copy; when register, allocate reg, after asm
//!   store reg to temp home so lowering's subsequent Load reads it.) Early clobbers (&)
//!   force distinct regs from inputs. Unknown constraint letters: still try reg assignment
//!   (any scratch) to keep kernel asm working; log nothing.
//! - PIC mode: global variable/function address loads via GOTPCREL (%rip) when symbol is
//!   preemptible/undefined; defined local globals direct PC32 in non-PIC. String literals
//!   (.rodata) direct lea %rip in both modes when local.
//! - Stack protector: if opts.stack_protector: canary from %fs:40 into frame slot, check at
//!   epilogue, call __stack_chk_fail on mismatch (kernel passes -fno-stack-protector usually).
//! - Debug: emit SwitchLine items before instructions with spans (Instr.span) when opts.debug.

use crate::ast::{align_of, size_of, BinOp, DataModel, StructTable, Type, TypeKind, UnOp};
use crate::asm::{parse_raw_text, AsmItem, AsmProgram, AsmSymbol, Insn, Mem, Operand, Reg, RelocHint, RelocKind};
use crate::ir::{AtomicOrder, AtomicRmwOp, BlockId, CastKind, Instr, InstrKind, IrConst, IrFunction, IrGlobal, IrModule, Terminator, ValueId};
use crate::opt::OptLevel;
use crate::target::{classify_agg, i386_return_in_regs, AggClass, Arch, RegClass, TargetInfo};
use std::collections::{HashMap, HashSet};
use emit::emit_global;

mod fngen;
mod color;
mod addr;
mod frame;
mod arith;
mod call;
mod inline_asm;
mod peephole;
mod regcache;
mod emit;
pub use emit::f64_to_x80;


const SHF_WRITE: u64 = 0x1;
const SHF_ALLOC: u64 = 0x2;
const SHF_EXECINSTR: u64 = 0x4;
const SHF_TLS: u64 = 0x400;
const STB_LOCAL: u8 = 0;
const STB_GLOBAL: u8 = 1;
const STB_WEAK: u8 = 2;
const STT_OBJECT: u8 = 1;
const STT_FUNC: u8 = 2;
const STT_TLS: u8 = 6;

const GP64: [Reg; 6] = [Reg::RDI, Reg::RSI, Reg::RDX, Reg::RCX, Reg::R8, Reg::R9];
const GP_RET64: [Reg; 2] = [Reg::RAX, Reg::RDX];

#[derive(Clone, Copy, Debug)]
pub struct CodeGenOpts {
    pub pic: bool,
    /// Linking as a PIE executable (`-fPIE`/`-pie`): locally-defined TLS
    /// symbols can use local-exec and extern ones initial-exec.
    pub pie: bool,
    pub debug: bool,
    #[allow(dead_code)]
    pub opt_level: OptLevel,
    pub stack_protector: bool,
    /// Accepted from driver options; frame layout is red-zone-free on both modes.
    #[allow(dead_code)]
    pub no_red_zone: bool,
    /// `-mno-sse`/`-mno-sse2`/`-mgeneral-regs-only`: avoid emitting SIMD
    /// register saves/uses.
    pub no_sse: bool,
    pub function_sections: bool,
    pub data_sections: bool,
    /// `-mregparm=N`: number of integer argument registers on i386 targets.
    pub regparm: u8,
    /// `-mpreferred-stack-boundary` in bytes (default 16; setup uses 4).
    pub stack_boundary: usize,
}

pub fn compile_module(
    m: &IrModule,
    target: &TargetInfo,
    structs: &StructTable,
    model: &DataModel,
    opts: CodeGenOpts,
) -> Result<crate::asm::AsmProgram, String> {
    let mut prog = AsmProgram {
        items: Vec::new(),
        symbols: Vec::new(),
        machine: target.elf_machine,
        is64: model.is64(),
        pic: opts.pic,
    };
    let tls: HashSet<String> = m.tls_globals.iter().cloned().collect();
    let ctx = ModCtx { funcs: &m.functions, globals: &m.globals, hidden: &m.hidden_symbols, target, structs, model, opts, tls };
    for raw in &m.top_asm {
        prog.items.push(AsmItem::RawText(raw.clone()));
    }
    if target.arch == Arch::I686 && opts.pic {
        prog.items.push(AsmItem::Section { name: ".text".to_string(), flags: SHF_ALLOC | SHF_EXECINSTR, entsize: 0 });
        prog.items.push(AsmItem::Label("__x86.get_pc_thunk.bx".to_string()));
        prog.items.push(AsmItem::Instr(Insn::sized("mov", 4, vec![mem_reg(Reg::RSP, 0), Operand::Reg(Reg::RBX)])));
        prog.items.push(AsmItem::Instr(Insn::new("ret", vec![])));
        prog.symbols.push(AsmSymbol {
            name: "__x86.get_pc_thunk.bx".to_string(), section: Some(".text".to_string()),
            bind: STB_WEAK, ty: STT_FUNC, weak: true, size: 0, common_align: None, alias: None, hidden: false, abs: None,
        });
    }
    for (idx, f) in m.functions.iter().enumerate() {
        if let Some(alias) = &f.alias {
            prog.symbols.push(AsmSymbol {
                name: f.name.clone(),
                section: f.section.clone().or_else(|| Some(".text".to_string())),
                bind: bind_of(f.weak, f.is_static), ty: STT_FUNC, weak: f.weak,
                size: 0, common_align: None, alias: Some(alias.clone()), hidden: false, abs: None,
            });
            continue;
        }
        let mut gen = FnGen::new(&ctx, idx, f);
        gen.generate()?;
        prog.items.append(&mut gen.items);
        prog.symbols.push(gen.symbol);
        if f.constructor || f.destructor {
            let ptr_sz = model.ptr_size;
            let is64 = model.is64();
            for (enabled, prio, base) in [
                (f.constructor, f.ctor_priority, ".init_array"),
                (f.destructor, f.dtor_priority, ".fini_array"),
            ] {
                if !enabled {
                    continue;
                }
                let sect = match prio {
                    Some(p) => format!("{}.{:05}", base, p),
                    None => base.to_string(),
                };
                prog.items.push(AsmItem::Section {
                    name: sect,
                    flags: SHF_ALLOC | SHF_WRITE,
                    entsize: ptr_sz as u64,
                });
                prog.items.push(AsmItem::Align(ptr_sz));
                prog.items.push(AsmItem::DataReloc {
                    kind: if is64 { RelocKind::Abs64 } else { RelocKind::Abs32 },
                    sym: f.name.clone(),
                    addend: 0,
                });
            }
        }
    }
    for g in &m.globals {
        emit_global(&mut prog, &ctx, g);
    }
    let mut locals: Vec<AsmSymbol> = Vec::new();
    let mut globals: Vec<AsmSymbol> = Vec::new();
    for s in prog.symbols { if s.bind == STB_LOCAL { locals.push(s); } else { globals.push(s); } }
    locals.extend(globals);
    prog.symbols = locals;
    Ok(prog)
}

fn bind_of(weak: bool, is_static: bool) -> u8 {
    if weak { STB_WEAK } else if is_static { STB_LOCAL } else { STB_GLOBAL }
}

struct ModCtx<'a> {
    funcs: &'a [IrFunction],
    globals: &'a [IrGlobal],
    target: &'a TargetInfo,
    structs: &'a StructTable,
    model: &'a DataModel,
    opts: CodeGenOpts,
    hidden: &'a std::collections::BTreeSet<String>,
    tls: HashSet<String>,
}

impl<'a> ModCtx<'a> {
    fn is_tls(&self, name: &str) -> bool {
        self.tls.contains(name)
    }
    fn defined_here(&self, name: &str) -> bool {
        self.globals.iter().any(|g| g.name == name)
    }
    fn defined_local(&self, name: &str) -> bool {
        if name.starts_with(".L") || self.hidden.contains(name) { return true; }
        for g in self.globals { if g.name == name { return g.is_static; } }
        for f in self.funcs { if f.name == name { return f.is_static; } }
        false
    }
    fn preemptible(&self, name: &str) -> bool {
        if self.defined_local(name) { return false; }
        for g in self.globals { if g.name == name { return g.weak || !g.is_static; } }
        for f in self.funcs { if f.name == name { return f.weak || !f.is_static; } }
        true
    }
}

fn sanitize(s: &str) -> String {
    s.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '$' { c } else { '_' }).collect()
}

fn block_label_name(func_idx: usize, block_id: u32, label: Option<&str>) -> String {
    match label {
        Some(l) => format!(".L{}.__rcc{}_{}", sanitize(l), func_idx, block_id),
        None => format!(".Lrcc{}_b{}", func_idx, block_id),
    }
}

fn resolve_block_addr(funcs: &[IrFunction], fname: &str, label: &str) -> String {
    for (idx, f) in funcs.iter().enumerate() {
        if f.name == fname {
            for b in &f.blocks {
                if b.label.as_deref() == Some(label) {
                    return block_label_name(idx, b.id.0, Some(label));
                }
            }
            return block_label_name(idx, 0, Some(label));
        }
    }
    format!(".L{}.__rcc0_0", sanitize(label))
}

fn align_up(x: usize, a: usize) -> usize {
    if a == 0 { x } else { (x + a - 1) / a * a }
}

fn size_opt(ty: &Type, model: &DataModel, structs: &StructTable) -> Option<usize> {
    size_of(ty, model, structs)
}

fn ty_size(ty: &Type, model: &DataModel, structs: &StructTable) -> usize {
    size_opt(ty, model, structs).unwrap_or(model.ptr_size)
}

fn opsize_of_size(sz: usize) -> u8 {
    match sz { 0 | 1 => 1, 2 => 2, 3..=4 => 4, _ => 8 }
}

fn opsize_ty(ty: &Type, model: &DataModel, structs: &StructTable) -> u8 {
    if ty.is_pointer() { return model.ptr_size as u8; }
    opsize_of_size(ty_size(ty, model, structs))
}

fn float_bits(ty: &Type) -> Option<u32> {
    match &ty.kind { TypeKind::Float { bits } => Some(*bits), _ => None }
}

fn is_float_scalar(ty: &Type) -> bool {
    matches!(float_bits(ty), Some(32) | Some(64))
}

fn signed_of(ty: &Type, structs: &StructTable) -> bool {
    match &ty.kind {
        TypeKind::Int { signed, .. } => *signed,
        TypeKind::Enum(id) => structs.enums.get(*id as usize).map(|e| signed_of(&e.underlying, structs)).unwrap_or(true),
        _ => false,
    }
}

fn is_aggregate(ty: &Type) -> bool {
    matches!(ty.kind, TypeKind::Struct(_) | TypeKind::Union(_))
}

fn trunc_imm(v: i128, width: u8) -> i64 {
    match width {
        1 => (v as i8) as i64,
        2 => (v as i16) as i64,
        4 => (v as i32) as i64,
        _ => v as i64,
    }
}

fn xmm_reg(i: usize) -> Reg {
    match i % 16 {
        0 => Reg::XMM0, 1 => Reg::XMM1, 2 => Reg::XMM2, 3 => Reg::XMM3,
        4 => Reg::XMM4, 5 => Reg::XMM5, 6 => Reg::XMM6, 7 => Reg::XMM7,
        8 => Reg::XMM8, 9 => Reg::XMM9, 10 => Reg::XMM10, 11 => Reg::XMM11,
        12 => Reg::XMM12, 13 => Reg::XMM13, 14 => Reg::XMM14, _ => Reg::XMM15,
    }
}

fn st_reg(i: usize) -> Reg {
    match i % 8 {
        0 => Reg::ST0, 1 => Reg::ST1, 2 => Reg::ST2, 3 => Reg::ST3,
        4 => Reg::ST4, 5 => Reg::ST5, 6 => Reg::ST6, _ => Reg::ST7,
    }
}

fn mem_base(base: Reg, disp: i64) -> Operand {
    Operand::Mem(Mem { base: Some(base), index: None, scale: 1, disp, sym: None, hint: RelocHint::None, seg: 0 })
}

fn mem_reg(base: Reg, disp: i64) -> Operand { mem_base(base, disp) }

fn mem_rbp(disp: i64) -> Operand { mem_base(Reg::RBP, disp) }

fn mem_sym(base: Option<Reg>, name: &str, add: i64, hint: RelocHint) -> Operand {
    Operand::Mem(Mem { base, index: None, scale: 1, disp: 0, sym: Some((name.to_string(), add)), hint, seg: 0 })
}

fn mem_seg(seg: u8, disp: i64) -> Operand {
    Operand::Mem(Mem { base: None, index: None, scale: 1, disp, sym: None, hint: RelocHint::None, seg })
}

fn chunks_of(size: usize, maxw: usize) -> Vec<(i64, u8)> {
    let mut out = Vec::new();
    let mut off = 0usize;
    let mut rem = size;
    while rem > 0 {
        let mut w = maxw;
        while w > 1 && w > rem { w /= 2; }
        if w == 0 { w = 1; }
        out.push((off as i64, w as u8));
        off += w;
        rem -= w;
    }
    out
}

fn return_needs_hidden(ty: &Type, target: &TargetInfo, structs: &StructTable, model: &DataModel) -> bool {
    if ty.is_vector {
        return ty_size(ty, model, structs) > 16;
    }
    if is_aggregate(ty) {
        let sz = size_opt(ty, model, structs).unwrap_or(0);
        if sz == 0 { return false; }
        if target.arch == Arch::I686 {
            return !i386_return_in_regs(ty, target, structs);
        }
        matches!(classify_agg(ty, target, structs), AggClass::Memory)
    } else if float_bits(ty) == Some(80) {
        true
    } else if matches!(&ty.kind, TypeKind::Int { bits: 128, .. }) && target.arch == Arch::I686 {
        true
    } else {
        false
    }
}

#[derive(Clone, Debug)]
enum ArgLoc64 {
    Gp(usize),
    Xmm(usize),
    Stack(usize),
    Agg(Vec<(RegClass, Reg)>),
    AggStack(usize, usize),
    Empty,
}

fn decayed_size(ty: &Type, model: &DataModel, structs: &StructTable) -> usize {
    if ty.is_vector { return ty_size(ty, model, structs); }
    if ty.is_array() || ty.is_func() { model.ptr_size } else { ty_size(ty, model, structs) }
}

fn classify_args64(
    tys: &[Type],
    target: &TargetInfo,
    structs: &StructTable,
    model: &DataModel,
    init_gp: usize,
) -> (Vec<ArgLoc64>, usize, usize, usize) {
    let mut gp = init_gp;
    let mut xmm = 0usize;
    let mut stack = 0usize;
    let mut out: Vec<ArgLoc64> = Vec::new();
    for ty in tys {
        if ty.is_vector {
            let sz = ty_size(ty, model, structs);
            if sz <= 8 {
                if gp < 6 { out.push(ArgLoc64::Gp(gp)); gp += 1; } else { out.push(ArgLoc64::Stack(stack)); stack += 8; }
            } else if sz <= 16 {
                if xmm < 8 { out.push(ArgLoc64::Xmm(xmm)); xmm += 1; } else { out.push(ArgLoc64::Stack(stack)); stack += 16; }
            } else {
                out.push(ArgLoc64::Stack(stack));
                stack += align_up(sz, 8);
            }
            continue;
        }
        if ty.is_array() || ty.is_func() {
            if gp < 6 { out.push(ArgLoc64::Gp(gp)); gp += 1; } else { out.push(ArgLoc64::Stack(stack)); stack += 8; }
            continue;
        }
        if let Some(bits) = float_bits(ty) {
            if bits == 80 {
                let sz = ty_size(ty, model, structs);
                let slot = align_up(sz, 8);
                out.push(ArgLoc64::Stack(stack));
                stack += slot;
            } else if xmm < 8 {
                out.push(ArgLoc64::Xmm(xmm));
                xmm += 1;
            } else {
                out.push(ArgLoc64::Stack(stack));
                stack += 8;
            }
            continue;
        }
        if is_aggregate(ty) {
            let sz = size_opt(ty, model, structs).unwrap_or(0);
            if sz == 0 { out.push(ArgLoc64::Empty); continue; }
            match classify_agg(ty, target, structs) {
                AggClass::Memory => {
                    let slot = align_up(sz, 8);
                    out.push(ArgLoc64::AggStack(stack, sz));
                    stack += slot;
                }
                AggClass::Regs(classes) => {
                    let ni = classes.iter().filter(|c| **c == RegClass::Int).count();
                    let nf = classes.iter().filter(|c| **c == RegClass::Float).count();
                    if gp + ni <= 6 && xmm + nf <= 8 {
                        let mut pieces = Vec::new();
                        for c in &classes {
                            match c {
                                RegClass::Int => { pieces.push((*c, GP64[gp])); gp += 1; }
                                RegClass::Float => { pieces.push((*c, xmm_reg(xmm))); xmm += 1; }
                            }
                        }
                        out.push(ArgLoc64::Agg(pieces));
                    } else {
                        let slot = align_up(sz, 8);
                        out.push(ArgLoc64::AggStack(stack, sz));
                        stack += slot;
                    }
                }
            }
            continue;
        }
        if ty.is_integer() || ty.is_pointer() {
            let sz = decayed_size(ty, model, structs);
            if sz > 8 {
                let slot = align_up(sz, 8);
                out.push(ArgLoc64::Stack(stack));
                stack += slot;
            } else if gp < 6 {
                out.push(ArgLoc64::Gp(gp));
                gp += 1;
            } else {
                out.push(ArgLoc64::Stack(stack));
                stack += 8;
            }
            continue;
        }
        if ty.is_void() { out.push(ArgLoc64::Empty); continue; }
        if gp < 6 { out.push(ArgLoc64::Gp(gp)); gp += 1; } else { out.push(ArgLoc64::Stack(stack)); stack += 8; }
    }
    (out, gp, xmm, stack)
}

fn stack_slot_i386(ty: &Type, model: &DataModel, structs: &StructTable) -> usize {
    align_up(decayed_size(ty, model, structs), 4)
}

const GP32_ARG_REGS: [Reg; 3] = [Reg::RAX, Reg::RDX, Reg::RCX];

#[derive(Clone, Copy, Debug)]
enum ArgLocI386 {
    Regs { r1: Reg, r2: Option<Reg> },
    Stack { size: usize },
}

/// Classify i386/m16 arguments under `-mregparm=N`. GCC passes scalar
/// integer/pointer arguments (and 64-bit pairs when two registers remain) in
/// EAX, EDX, ECX; floats and aggregates stay on the stack without consuming
/// integer registers. `gp_start` accounts for a hidden struct-return pointer
/// occupying the first register. Once a multi-register integer cannot fit,
/// the remaining register slots are not handed to later arguments.
fn classify_args_i386(
    tys: &[Type],
    model: &DataModel,
    structs: &StructTable,
    regparm: usize,
    gp_start: usize,
) -> Vec<ArgLocI386> {
    let mut used = gp_start;
    let mut out = Vec::with_capacity(tys.len());
    for ty in tys {
        if regparm > 0 && (ty.is_integer() || ty.is_pointer()) {
            let sz = ty_size(ty, model, structs);
            let need = if sz <= 4 { 1 } else if sz == 8 { 2 } else { 0 };
            if need > 0 {
                if used + need <= regparm.min(3) {
                    let r1 = GP32_ARG_REGS[used];
                    let r2 = if need == 2 { Some(GP32_ARG_REGS[used + 1]) } else { None };
                    used += need;
                    out.push(ArgLocI386::Regs { r1, r2 });
                    continue;
                }
                // GCC leaves no later register assignment after an integer
                // argument that could not be placed in registers.
                used = (used + need).min(3);
            }
            out.push(ArgLocI386::Stack { size: stack_slot_i386(ty, model, structs) });
        } else {
            out.push(ArgLocI386::Stack { size: stack_slot_i386(ty, model, structs) });
        }
    }
    out
}

fn func_parts_of(ty: &Type) -> Option<(Type, Vec<Type>, bool)> {
    match &ty.kind {
        TypeKind::Func { ret, params, variadic } => Some(((**ret).clone(), params.clone(), *variadic)),
        TypeKind::Pointer(p) => func_parts_of(p),
        _ => None,
    }
}

#[derive(Clone, Debug)]
enum FusedCond {
    Cmp { op: BinOp, a: ValueId, b: ValueId, signed: bool, cw: u8 },
    Load { ptr: ValueId, width: u8 },
    Alu { op: BinOp, a: ValueId, b: ValueId, rty: Type },
}

/// Statically-known address values (local frame addresses and global symbol
/// addresses with constant addends). These can be rematerialized cheaply and
/// folded directly into memory operands instead of living in a home slot.
#[derive(Clone, Debug)]
enum KnownAddr {
    /// A frame-relative address: the base object's displacement and an
    /// accumulated constant byte offset. Keeping them separate lets stack
    /// compaction remap the base object without confusing an offset that
    /// reaches the next object (e.g. a one-past pointer) for that object.
    Frame(i64, i64),
    Sym(String, i64),
}

fn count_instr_operands<F: FnMut(ValueId)>(k: &InstrKind, f: &mut F) {
    match k {
        InstrKind::BinOp(_, a, b) => { f(*a); f(*b); }
        InstrKind::UnOp(_, a) => f(*a),
        InstrKind::Cast(_, a) => f(*a),
        InstrKind::Load { ptr } => f(*ptr),
        InstrKind::Store { ptr, val } => { f(*ptr); f(*val); }
        InstrKind::PtrAdd(a, b) => { f(*a); f(*b); }
        InstrKind::Call { callee, args, sizes, chain, .. } => {
            f(*callee);
            for a in args { f(*a); }
            for s in sizes.iter().flatten() { f(*s); }
            if let Some(c) = chain { f(*c); }
        }
        InstrKind::Phi { incoming } => { for (v, _) in incoming { f(*v); } }
        InstrKind::Alloca { count } => { if let Some(c) = count { f(*c); } }
        InstrKind::Select { cond, a, b } => { f(*cond); f(*a); f(*b); }
        InstrKind::VaStart { ap, .. } => f(*ap),
        InstrKind::VaCopy { dst, src } => { f(*dst); f(*src); }
        InstrKind::VaEnd { ap } => f(*ap),
        InstrKind::VaArg { ap, size } => { f(*ap); if let Some(s)=size { f(*s); } }
        InstrKind::AggCopyFromValue { dst, src, size } => { f(*dst); f(*src); if let Some(s)=size { f(*s); } }
        InstrKind::SaveRsp { slot } => f(*slot),
        InstrKind::RestoreRsp { slot } => f(*slot),
        InstrKind::AtomicLoad { ptr, .. } => f(*ptr),
        InstrKind::AtomicStore { ptr, val, .. } => { f(*ptr); f(*val); }
        InstrKind::AtomicRmw { ptr, val, .. } => { f(*ptr); f(*val); }
        InstrKind::AtomicCmpXchg { ptr, expected_ptr, new_val, .. } => { f(*ptr); f(*expected_ptr); f(*new_val); }
        InstrKind::InlineAsm { inputs, .. } => { for i in inputs { f(i.2); } }
        _ => {}
    }
}

// ---------------- per-function generator ----------------

struct FnGen<'a> {
    ctx: &'a ModCtx<'a>,
    func: &'a IrFunction,
    func_idx: usize,
    items: Vec<AsmItem>,
    symbol: AsmSymbol,
    homes: std::collections::HashMap<u32, i64>,
    alloca_storage: std::collections::HashMap<u32, i64>,
    /// Static allocas whose alignment exceeds the frame's 16-byte guarantee:
    /// value id -> (reserved region displacement, required alignment). The
    /// pointer is computed at runtime as `(rbp + disp + al - 1) & -al`.
    over_aligned: std::collections::HashMap<u32, (i64, usize)>,
    val_ty: std::collections::HashMap<u32, Type>,
    instr_pos: std::collections::HashMap<u32, (usize, usize)>,
    block_labels: std::collections::HashMap<u32, String>,
    frame_size: usize,
    frame_align: usize,
    frame_objs: Vec<(i64, usize, usize)>,
    canary_disp: Option<i64>,
    hidden_disp: Option<i64>,
    regsave_disp: Option<i64>,
    saved_ebx_disp: Option<i64>,
    hidden_needed: bool,
    is_variadic: bool,
    ret_ty: Type,
    param_tys: Vec<Type>,
    counter: usize,
    scope_counter: u32,
    cur_section: String,
    cur_span: crate::token::Span,
    is64: bool,
    ptr_sz: usize,
    branch_fusions: std::collections::HashMap<u32, FusedCond>,
    skip_ids: std::collections::HashSet<u32>,
    trampolines: Vec<AsmItem>,
    known_addr: std::collections::HashMap<u32, KnownAddr>,
    fold_ptr_ids: std::collections::HashSet<u32>,
    phi_homes: std::collections::HashSet<i64>,
    shared_homes: std::collections::HashSet<i64>,
}


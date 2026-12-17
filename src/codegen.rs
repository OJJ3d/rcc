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

const SHF_WRITE: u64 = 0x1;
const SHF_ALLOC: u64 = 0x2;
const SHF_EXECINSTR: u64 = 0x4;
const SHF_TLS: u64 = 0x400;
const STB_LOCAL: u8 = 0;
const STB_GLOBAL: u8 = 1;
const STB_WEAK: u8 = 2;
const STT_OBJECT: u8 = 1;
const STT_FUNC: u8 = 2;

const GP64: [Reg; 6] = [Reg::RDI, Reg::RSI, Reg::RDX, Reg::RCX, Reg::R8, Reg::R9];
const GP_RET64: [Reg; 2] = [Reg::RAX, Reg::RDX];

#[derive(Clone, Copy, Debug)]
pub struct CodeGenOpts {
    pub pic: bool,
    pub debug: bool,
    #[allow(dead_code)]
    pub opt_level: OptLevel,
    pub stack_protector: bool,
    pub no_red_zone: bool,
    /// `-mno-sse`/`-mno-sse2`: avoid emitting SSE register saves/uses.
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
    let ctx = ModCtx { funcs: &m.functions, globals: &m.globals, target, structs, model, opts };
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
}

impl<'a> ModCtx<'a> {
    fn defined_local(&self, name: &str) -> bool {
        if name.starts_with(".L") { return true; }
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
    fn is_defined(&self, name: &str) -> bool {
        self.globals.iter().any(|g| g.name == name) || self.funcs.iter().any(|f| f.name == name)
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
}

impl<'a> FnGen<'a> {
    fn new(ctx: &'a ModCtx<'a>, func_idx: usize, func: &'a IrFunction) -> Self {
        let is64 = ctx.model.is64();
        let ptr_sz = ctx.model.ptr_size;
        let (ret_ty, _params, variadic) = func.ty.func_parts().map(|(r, p, v)| (r.clone(), p.to_vec(), v)).unwrap_or_else(|| (Type::void(), Vec::new(), false));
        let param_tys: Vec<Type> = func.params.iter().map(|p| p.ty.clone()).collect();
        let has_vastart = func.blocks.iter().any(|b| b.instrs.iter().any(|i| matches!(i.kind, InstrKind::VaStart { .. })));
        let hidden_needed = return_needs_hidden(&ret_ty, ctx.target, ctx.structs, ctx.model);
        let mut g = FnGen {
            ctx, func, func_idx, items: Vec::new(),
            symbol: AsmSymbol {
                name: func.name.clone(),
                section: func.section.clone().or_else(|| Some(".text".to_string())),
                bind: bind_of(func.weak, func.is_static), ty: STT_FUNC, weak: func.weak,
                size: 0, common_align: None, alias: None, hidden: false, abs: None,
            },
            homes: std::collections::HashMap::new(),
            alloca_storage: std::collections::HashMap::new(),
            val_ty: std::collections::HashMap::new(),
            instr_pos: std::collections::HashMap::new(),
            block_labels: std::collections::HashMap::new(),
            frame_size: 0,
            frame_align: 16,
            frame_objs: Vec::new(),
            canary_disp: None, hidden_disp: None, regsave_disp: None, saved_ebx_disp: None,
            hidden_needed, is_variadic: variadic, ret_ty, param_tys,
            counter: 0, scope_counter: 0, cur_section: ".text".to_string(),
            cur_span: crate::token::Span::dummy(),
            is64, ptr_sz,
            branch_fusions: std::collections::HashMap::new(),
            skip_ids: std::collections::HashSet::new(),
            trampolines: Vec::new(),
            known_addr: std::collections::HashMap::new(),
            fold_ptr_ids: std::collections::HashSet::new(),
        };
        // value types + blocks
        for (i, p) in func.params.iter().enumerate() {
            g.val_ty.insert(i as u32, p.ty.clone());
        }
        for (bi, b) in func.blocks.iter().enumerate() {
            g.block_labels.insert(b.id.0, block_label_name(func_idx, b.id.0, b.label.as_deref()));
            for (ii, ins) in b.instrs.iter().enumerate() {
                g.val_ty.insert(ins.id.0, ins.ty.clone());
                g.instr_pos.insert(ins.id.0, (bi, ii));
            }
        }
        // Single-use comparison results consumed by CondBr: suppress their
        // materialization and branch directly on the comparison flags.
        {
            let mut uses: std::collections::HashMap<u32, usize> = std::collections::HashMap::new();
            for b in &func.blocks {
                for ins in &b.instrs {
                    count_instr_operands(&ins.kind, &mut |v| {
                        *uses.entry(v.0).or_insert(0) += 1;
                    });
                }
                match &b.term {
                    Terminator::CondBr { cond, .. } => { *uses.entry(cond.0).or_insert(0) += 1; }
                    Terminator::Switch { val, .. } => { *uses.entry(val.0).or_insert(0) += 1; }
                    Terminator::Ret(Some(v)) => { *uses.entry(v.0).or_insert(0) += 1; }
                    _ => {}
                }
            }
            for (bi, b) in func.blocks.iter().enumerate() {
                let Terminator::CondBr { cond, .. } = &b.term else { continue };
                if uses.get(&cond.0).copied().unwrap_or(0) != 1 { continue; }
                let Some(&(dbi, dii)) = g.instr_pos.get(&cond.0) else { continue };
                if dbi != bi { continue; }
                let def = &func.blocks[dbi].instrs[dii];
                match &def.kind {
                    InstrKind::BinOp(op @ (BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne), a, bb) => {
                        let aty = g.val_ty_of(*a);
                        let bty = g.val_ty_of(*bb);
                        if float_bits(&aty).is_some() || float_bits(&bty).is_some() { continue; }
                        if !(aty.is_integer() || aty.is_pointer()) || !(bty.is_integer() || bty.is_pointer()) { continue; }
                        let asize = ty_size(&aty, ctx.model, ctx.structs);
                        let bsize = ty_size(&bty, ctx.model, ctx.structs);
                        let wide = (is64 && asize == 16 && bsize == 16) || (!is64 && asize == 8 && bsize == 8);
                        if wide { continue; }
                        let cw: u8 = opsize_ty(&aty, ctx.model, ctx.structs)
                            .max(opsize_ty(&bty, ctx.model, ctx.structs))
                            .max(4)
                            .min(ptr_sz as u8);
                        let signed = signed_of(&aty, ctx.structs);
                        g.skip_ids.insert(cond.0);
                        g.branch_fusions.insert(b.id.0, FusedCond::Cmp { op: *op, a: *a, b: *bb, signed, cw });
                    }
                    InstrKind::BinOp(op @ (BinOp::Add | BinOp::Sub | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor), a, bb) => {
                        let aty = g.val_ty_of(*a);
                        let bty = g.val_ty_of(*bb);
                        if float_bits(&aty).is_some() || float_bits(&bty).is_some() { continue; }
                        if !(aty.is_integer() || aty.is_pointer()) || !(bty.is_integer() || bty.is_pointer()) { continue; }
                        let rty = def.ty.clone();
                        if rty.is_float() || rty.is_void() { continue; }
                        let rsize = ty_size(&rty, ctx.model, ctx.structs);
                        if rsize == 0 || rsize > ptr_sz || is_aggregate(&rty) { continue; }
                        let rw = opsize_ty(&rty, ctx.model, ctx.structs);
                        let _ = rw;
                        g.skip_ids.insert(cond.0);
                        g.branch_fusions.insert(b.id.0, FusedCond::Alu { op: *op, a: *a, b: *bb, rty });
                    }
                    InstrKind::Load { ptr } => {
                        let ty = &def.ty;
                        if ty.is_float() || ty.is_void() || is_aggregate(ty) || float_bits(ty).is_some() { continue; }
                        if !(ty.is_integer() || ty.is_pointer()) { continue; }
                        let w = opsize_ty(ty, ctx.model, ctx.structs);
                        if w == 0 || w > 4 { continue; }
                        g.skip_ids.insert(cond.0);
                        g.branch_fusions.insert(b.id.0, FusedCond::Load { ptr: *ptr, width: w });
                    }
                    _ => {}
                }
            }
            // Direct calls emit their symbol in the call instruction; a
            // ConstGlobal value used only as that callee never needs a home.
            for b in &func.blocks {
                for ins in &b.instrs {
                    if let InstrKind::Call { callee, .. } = &ins.kind {
                        if uses.get(&callee.0).copied().unwrap_or(0) != 1 { continue; }
                        if let Some(def) = g.find_instr(*callee) {
                            match &def.kind {
                                InstrKind::ConstGlobal(name, _) if !name.starts_with("@builtin.") => {
                                    g.skip_ids.insert(callee.0);
                                }
                                InstrKind::Load { ptr } => {
                                    let mut direct = false;
                                    if let Some(pdef) = g.find_instr(*ptr) {
                                        if let InstrKind::ConstGlobal(pn, pa) = &pdef.kind {
                                            direct = g.direct_mem_for_symbol(pn, *pa).is_some();
                                        }
                                    }
                                    if direct {
                                        g.skip_ids.insert(callee.0);
                                        if uses.get(&ptr.0).copied().unwrap_or(0) == 1 {
                                            if let Some(pdef) = g.find_instr(*ptr) {
                                                if matches!(&pdef.kind, InstrKind::ConstGlobal(..)) {
                                                    g.skip_ids.insert(ptr.0);
                                                }
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
        // i386/m16 stack-passed scalar arguments can be read directly from
        // their incoming stack slots (positive rbp offsets) instead of being
        // copied into a frame home in the prologue. Parameters are SSA values
        // (never written after entry), so a positive home is read-only.
        let mut i386_stack_params: std::collections::HashMap<u32, i64> = std::collections::HashMap::new();
        if !is64 {
            let use_reg = !variadic && ctx.opts.regparm > 0;
            let regparm = if use_reg { (ctx.opts.regparm as usize).min(3) } else { 0 };
            let hidden_on_stack = hidden_needed && !use_reg;
            let gp_start = if hidden_needed && use_reg { 1 } else { 0 };
            let ptys: Vec<Type> = func.params.iter().map(|p| p.ty.clone()).collect();
            let locs = classify_args_i386(&ptys, ctx.model, ctx.structs, regparm, gp_start);
            let mut off: i64 = if hidden_on_stack { 12 } else { 8 };
            for (i, loc) in locs.iter().enumerate() {
                if let ArgLocI386::Stack { size } = loc {
                    i386_stack_params.insert(i as u32, off);
                    off += *size as i64;
                }
            }
        }
        // Phi coalescing: when a phi's incoming value is a non-phi value used
        // only by that phi, give the phi the same home slot. The defining edge
        // then needs no copy; other incoming edges copy into that slot.
        let mut phi_alias: std::collections::HashMap<u32, u32> = std::collections::HashMap::new();
        {
            let mut phi_ids: std::collections::HashSet<u32> = std::collections::HashSet::new();
            for b in &func.blocks {
                for ins in &b.instrs {
                    if matches!(ins.kind, InstrKind::Phi { .. }) {
                        phi_ids.insert(ins.id.0);
                    }
                }
            }
            let mut uses: std::collections::HashMap<u32, usize> = std::collections::HashMap::new();
            for b in &func.blocks {
                for ins in &b.instrs {
                    count_instr_operands(&ins.kind, &mut |v| { *uses.entry(v.0).or_insert(0) += 1; });
                }
                match &b.term {
                    Terminator::CondBr { cond, .. } => { *uses.entry(cond.0).or_insert(0) += 1; }
                    Terminator::Switch { val, .. } => { *uses.entry(val.0).or_insert(0) += 1; }
                    Terminator::Ret(Some(v)) => { *uses.entry(v.0).or_insert(0) += 1; }
                    _ => {}
                }
            }
            let mut block_idx: std::collections::HashMap<u32, usize> = std::collections::HashMap::new();
            for (bi, b) in func.blocks.iter().enumerate() {
                block_idx.insert(b.id.0, bi);
            }
            let entry_id = func.blocks.first().map(|b| b.id.0).unwrap_or(0);
            let mut used_srcs: std::collections::HashSet<u32> = std::collections::HashSet::new();
            for b in &func.blocks {
                for ins in &b.instrs {
                    if let InstrKind::Phi { incoming } = &ins.kind {
                        let sz_phi = ty_size(&ins.ty, ctx.model, ctx.structs);
                        if sz_phi == 0 { continue; }
                        for (val, pred) in incoming {
                            if *val == ins.id || phi_ids.contains(&val.0) || used_srcs.contains(&val.0) {
                                continue;
                            }
                            if uses.get(&val.0).copied().unwrap_or(0) != 1 { continue; }
                            if (val.0 as usize) < func.params.len() && i386_stack_params.contains_key(&val.0) {
                                continue;
                            }
                            let sty = g.val_ty_of(*val);
                            let sz_src = ty_size(&sty, ctx.model, ctx.structs);
                            if sz_src != sz_phi { continue; }
                            // Safety: the source value must either be a parameter
                            // entering from the entry block, or be defined in the
                            // predecessor block itself after the last use of the
                            // phi's old value, with an unconditional branch to
                            // this phi block. This guarantees overwriting the
                            // shared home at the source definition cannot
                            // clobber the old phi value.
                            let is_param = (val.0 as usize) < func.params.len();
                            if is_param {
                                if pred.0 != entry_id { continue; }
                            } else {
                                let Some(&(dbi, dii)) = g.instr_pos.get(&val.0) else { continue; };
                                let Some(&pbi) = block_idx.get(&pred.0) else { continue; };
                                if dbi != pbi { continue; }
                                let pb = &func.blocks[pbi];
                                if !matches!(&pb.term, Terminator::Br(t) if t.0 == b.id.0) { continue; }
                                let mut old_use_after = false;
                                for (ii, pins) in pb.instrs.iter().enumerate() {
                                    if ii <= dii { continue; }
                                    let mut hit = false;
                                    count_instr_operands(&pins.kind, &mut |v| {
                                        if v == ins.id { hit = true; }
                                    });
                                    if hit { old_use_after = true; break; }
                                }
                                if old_use_after { continue; }
                            }
                            phi_alias.insert(ins.id.0, val.0);
                            used_srcs.insert(val.0);
                            break;
                        }
                    }
                }
            }
        }
        // Bit-preserving scalar casts can share their source's home slot;
        // their codegen is skipped and both values read/write the same bytes.
        let mut noop_cast_alias: std::collections::HashMap<u32, u32> = std::collections::HashMap::new();
        {
            let scalar = |t: &Type| matches!(t.kind,
                TypeKind::Int { .. } | TypeKind::Enum(_) | TypeKind::Pointer(_) | TypeKind::Float { .. });
            for b in &func.blocks {
                for ins in &b.instrs {
                    let InstrKind::Cast(ck, a) = &ins.kind else { continue };
                    let ok_kind = matches!(ck,
                        CastKind::BitCast | CastKind::PtrToInt | CastKind::IntToPtr
                        | CastKind::Trunc | CastKind::ExtS | CastKind::ExtU | CastKind::FPToFP);
                    if !ok_kind { continue; }
                    let sty = g.val_ty_of(*a);
                    if !scalar(&sty) || !scalar(&ins.ty) { continue; }
                    if matches!(ck, CastKind::FPToFP) && !(sty.is_float() && ins.ty.is_float()) { continue; }
                    if !matches!(ck, CastKind::BitCast | CastKind::FPToFP) && (sty.is_float() || ins.ty.is_float()) { continue; }
                    let ss = ty_size(&sty, ctx.model, ctx.structs);
                    let ds = ty_size(&ins.ty, ctx.model, ctx.structs);
                    if ss == 0 || ss != ds { continue; }
                    noop_cast_alias.insert(ins.id.0, a.0);
                }
            }
        }
        // frame layout
        let mut used: usize = 0;
        let mut objs: Vec<(i64, usize, usize)> = Vec::new();
        let mut alloc = |used: &mut usize, sz: usize, al: usize| -> i64 {
            *used = align_up(*used + sz, al.max(1));
            -(*used as i64)
        };
        if ctx.opts.stack_protector {
            let d = alloc(&mut used, ptr_sz, ptr_sz);
            g.canary_disp = Some(d);
            objs.push((d, ptr_sz, ptr_sz));
        }
        if hidden_needed {
            let d = alloc(&mut used, ptr_sz, ptr_sz);
            g.hidden_disp = Some(d);
            objs.push((d, ptr_sz, ptr_sz));
        }
        if is64 && (variadic || has_vastart) {
            let d = alloc(&mut used, 184, 16);
            g.regsave_disp = Some(d);
            objs.push((d, 184, 16));
        }
        if !is64 && ctx.opts.pic {
            let d = alloc(&mut used, 4, 4);
            g.saved_ebx_disp = Some(d);
            objs.push((d, 4, 4));
        }
        let mut alloc_val = |used: &mut usize, homes: &mut std::collections::HashMap<u32, i64>, objs: &mut Vec<(i64, usize, usize)>, vid: u32, ty: &Type| {
            if homes.contains_key(&vid) { return; }
            let raw = ty_size(ty, ctx.model, ctx.structs).max(1);
            let sz = if ty.is_void() || is_aggregate(ty) || ty.is_vector { align_up(raw, ptr_sz) } else { raw };
            let al = align_of(ty, ctx.model, ctx.structs).min(16).max(1);
            *used = align_up(*used + sz, al);
            let d = -(*used as i64);
            objs.push((d, sz, al));
            homes.insert(vid, d);
        };
        for (i, p) in func.params.iter().enumerate() {
            if let Some(&off) = i386_stack_params.get(&(i as u32)) {
                g.homes.insert(i as u32, off);
                continue;
            }
            alloc_val(&mut used, &mut g.homes, &mut objs, i as u32, &p.ty);
        }
        for b in &func.blocks {
            for ins in &b.instrs {
                if matches!(ins.kind, InstrKind::Phi { .. }) { continue; }
                if noop_cast_alias.contains_key(&ins.id.0) { continue; }
                alloc_val(&mut used, &mut g.homes, &mut objs, ins.id.0, &ins.ty);
            }
        }
        // Allocate phi homes after all non-phi values so coalesced phis can
        // share their incoming source's home slot.
        for b in &func.blocks {
            for ins in &b.instrs {
                if !matches!(ins.kind, InstrKind::Phi { .. }) { continue; }
                if let Some(&src_id) = phi_alias.get(&ins.id.0) {
                    if let Some(&d) = g.homes.get(&src_id) {
                        if d < 0 {
                            g.homes.insert(ins.id.0, d);
                            continue;
                        }
                    }
                }
                alloc_val(&mut used, &mut g.homes, &mut objs, ins.id.0, &ins.ty);
            }
        }
        // static alloca storage
        for b in &func.blocks {
            for ins in &b.instrs {
                if let InstrKind::Alloca { count: None } = &ins.kind {
                    if g.alloca_storage.contains_key(&ins.id.0) { continue; }
                    let elem = alloca_elem_ty(&ins.ty);
                    let esz = ty_size(&elem, ctx.model, ctx.structs).max(1);
                    let sz = align_up(esz, ptr_sz);
                    let al = align_of(&elem, ctx.model, ctx.structs).min(16).max(1);
                    let d = alloc(&mut used, sz, al);
                    objs.push((d, sz, al));
                    g.alloca_storage.insert(ins.id.0, d);
                }
            }
        }
        if !noop_cast_alias.is_empty() {
            let pairs: Vec<(u32, u32)> = noop_cast_alias.iter().map(|(&k, &v)| (k, v)).collect();
            for (id, src0) in pairs {
                let mut cur = src0;
                let mut guard = 0;
                while let Some(&nx) = noop_cast_alias.get(&cur) {
                    if nx == cur || guard > 32 { break; }
                    cur = nx; guard += 1;
                }
                if let Some(&d) = g.homes.get(&cur) {
                    g.homes.insert(id, d);
                    g.skip_ids.insert(id);
                } else {
                    let ty = g.val_ty.get(&id).cloned().unwrap_or_else(|| Type::int(32, true));
                    let ty = if ty.is_void() { Type::int(32, true) } else { ty };
                    alloc_val(&mut used, &mut g.homes, &mut objs, id, &ty);
                }
            }
        }
        let frame_align = if is64 { 16 } else { ctx.opts.stack_boundary.max(4) };
        g.frame_size = align_up(used, frame_align);
        g.frame_align = frame_align;
        g.frame_objs = objs;
        g.build_known_addrs();
        g.build_fold_ptr_ids();
        g
    }

    fn generate(&mut self) -> Result<(), String> {
        let sect_name = self.func.section.clone().unwrap_or_else(|| {
            if self.ctx.opts.function_sections {
                format!(".text.{}", self.func.name)
            } else {
                ".text".to_string()
            }
        });
        self.cur_section = sect_name.clone();
        self.items.push(AsmItem::Section { name: sect_name, flags: SHF_ALLOC | SHF_EXECINSTR, entsize: 0 });
        self.items.push(AsmItem::Label(self.func.name.clone()));
        self.prologue();
        // Weighted trace layout: fallthrough removes an unconditional jump per edge.
        let layout = compute_block_layout(self.func);
        let mut idx_of: HashMap<u32, usize> = HashMap::new();
        for (i, b) in self.func.blocks.iter().enumerate() {
            idx_of.insert(b.id.0, i);
        }
        let order: Vec<usize> = layout.iter().filter_map(|id| idx_of.get(&id.0).copied()).collect();
        for (pos, &bi) in order.iter().enumerate() {
            let block = self.func.blocks[bi].clone();
            let next_bid = order.get(pos + 1).map(|&ni| self.func.blocks[ni].id);
            if let Some(first) = block.instrs.first() {
                self.cur_span = first.span;
                self.emit_switch_line(first.span);
            }
            let lbl = self.block_label(block.id);
            self.items.push(AsmItem::Label(lbl));
            if bi == 0 {
                self.emit_static_allocas();
            }
            for ins in &block.instrs {
                if self.skip_ids.contains(&ins.id.0) {
                    continue;
                }
                self.cur_span = ins.span;
                self.emit_switch_line(ins.span);
                self.gen_instr(ins)?;
            }
            if let Some(last) = block.instrs.last() { self.cur_span = last.span; }
            self.gen_term(&block, next_bid)?;
        }
        self.items.extend(self.trampolines.drain(..));
        self.items.push(AsmItem::SymbolSize { name: self.func.name.clone(), size: -1 });
        if self.ctx.opts.opt_level != OptLevel::O0 && std::env::var_os("RCC_NO_ASMOPT").is_none() {
            let homes_set: HashSet<i64> = self.homes.values().copied().collect();
            let mut home_map: HashMap<i64, i64> = HashMap::new();
            for &d in &homes_set {
                if d >= 0 {
                    home_map.insert(d, d);
                    continue;
                }
                let sz = self.frame_objs.iter()
                    .filter(|&&(od, _, _)| od == d)
                    .map(|&(_, sz, _)| sz)
                    .max()
                    .unwrap_or(1);
                for off in 0..sz as i64 {
                    home_map.insert(d + off, d);
                }
            }
            optimize_fn_asm(&mut self.items, &home_map, self.is64, self.ctx.opts.pic);
            if !self.is64 && !self.ctx.opts.pic && std::env::var_os("RCC_NO_REGCACHE").is_none() {
                let has_inline_asm = self.func.blocks.iter().any(|b| b.instrs.iter().any(|i| matches!(i.kind, InstrKind::InlineAsm { .. })));
                optimize_reg_cache(
                    &mut self.items,
                    &home_map,
                    &mut self.frame_objs,
                    &mut self.frame_size,
                    self.frame_align,
                    has_inline_asm,
                    self.ctx.target.arch == Arch::X86_16,
                );
            }
            if std::env::var_os("RCC_NO_COMPACT").is_none() {
                compact_frame(&mut self.items, &self.frame_objs, self.frame_size, self.frame_align);
            }
        }
        Ok(())
    }

    fn block_label(&self, id: BlockId) -> String {
        self.block_labels.get(&id.0).cloned().unwrap_or_else(|| block_label_name(self.func_idx, id.0, None))
    }

    fn new_label(&mut self, prefix: &str) -> String {
        let n = self.counter;
        self.counter += 1;
        format!(".Lrcc{}_{}{}", self.func_idx, prefix, n)
    }

    fn emit_switch_line(&mut self, span: crate::token::Span) {
        if self.ctx.opts.debug {
            self.items.push(AsmItem::SwitchLine { file: span.file, line: span.line });
        }
    }

    fn emit(&mut self, op: &str, size: u8, args: Vec<Operand>) {
        self.items.push(AsmItem::Instr(Insn { op: op.to_string(), prefixes: Vec::new(), size, args, line: self.cur_span.line, file: self.cur_span.file }));
    }

    fn emitp(&mut self, op: &str, prefixes: Vec<String>, size: u8, args: Vec<Operand>) {
        self.items.push(AsmItem::Instr(Insn { op: op.to_string(), prefixes, size, args, line: self.cur_span.line, file: self.cur_span.file }));
    }

    fn mov_rr(&mut self, dst: Reg, src: Reg, width: u8) {
        if dst != src { self.emit("mov", width, vec![Operand::Reg(src), Operand::Reg(dst)]); }
    }

    fn jmp(&mut self, label: &str) {
        self.emit("jmp", 0, vec![Operand::Label(label.to_string())]);
    }

    fn jcc(&mut self, cc: &str, label: &str) {
        self.emit(cc, 0, vec![Operand::Label(label.to_string())]);
    }

    fn val_ty_of(&self, v: ValueId) -> Type {
        self.val_ty.get(&v.0).cloned().unwrap_or_else(|| if self.is64 { Type::int(64, true) } else { Type::int(32, true) })
    }

    fn home_disp(&self, v: ValueId) -> i64 {
        self.homes.get(&v.0).copied().unwrap_or(-(self.ptr_sz as i64))
    }

    fn home_op(&self, v: ValueId) -> Operand { mem_rbp(self.home_disp(v)) }

    fn home_off_op(&self, v: ValueId, off: i64) -> Operand { mem_rbp(self.home_disp(v) + off) }

    fn find_instr(&self, v: ValueId) -> Option<&'a Instr> {
        self.instr_pos.get(&v.0).map(|&(b, i)| &self.func.blocks[b].instrs[i])
    }

    // ---- load/store helpers ----
    fn load_val_internal(&mut self, vid: ValueId, dst: Reg, width: u8, ext_signed: Option<bool>) {
        if self.try_load_const_int(vid, dst, width, ext_signed) {
            return;
        }
        if width as usize == self.ptr_sz {
            if let Some(a) = self.known_addr.get(&vid.0).cloned() {
                match a {
                    KnownAddr::Frame(base, off) => {
                        if let Some(op) = self.addr_mem(&KnownAddr::Frame(base, 0), 0) {
                            self.emit("lea", width, vec![op, Operand::Reg(dst)]);
                            if off != 0 {
                                self.emit("add", width, vec![Operand::Imm(off), Operand::Reg(dst)]);
                            }
                            return;
                        }
                    }
                    KnownAddr::Sym(name, add) => {
                        self.load_global_addr(&name, add, dst);
                        return;
                    }
                }
            }
        }
        let ty = self.val_ty_of(vid);
        let src_sz = opsize_ty(&ty, self.ctx.model, self.ctx.structs);
        if src_sz >= width {
            self.emit("mov", width, vec![self.home_op(vid), Operand::Reg(dst)]);
            return;
        }
        let signed = ext_signed.unwrap_or_else(|| signed_of(&ty, self.ctx.structs));
        // Narrow-to-32-bit extension from a home slot can be a single
        // movsx/movzx instruction instead of mov + shift/xor sequences.
        if width == 4 && (src_sz == 1 || src_sz == 2) {
            let op = match (signed, src_sz) {
                (true, 1) => "movsbl",
                (true, 2) => "movswl",
                (false, 1) => "movzbl",
                _ => "movzwl",
            };
            let mut ins = Insn::new(op, vec![self.home_op(vid), Operand::Reg(dst)]);
            ins.size = 4;
            ins.line = self.cur_span.line;
            ins.file = self.cur_span.file;
            self.items.push(AsmItem::Instr(ins));
            return;
        }
        if signed {
            self.emit("mov", src_sz, vec![self.home_op(vid), Operand::Reg(dst)]);
            let shift = ((width - src_sz) * 8) as i64;
            if width >= 2 {
                self.emit("shl", width, vec![Operand::Imm(shift), Operand::Reg(dst)]);
                self.emit("sar", width, vec![Operand::Imm(shift), Operand::Reg(dst)]);
            }
        } else {
            self.emit("xor", width, vec![Operand::Reg(dst), Operand::Reg(dst)]);
            self.emit("mov", src_sz, vec![self.home_op(vid), Operand::Reg(dst)]);
        }
    }

    fn load_val(&mut self, vid: ValueId, dst: Reg, width: u8) {
        self.load_val_internal(vid, dst, width, None);
    }

    fn load_val_trunc(&mut self, vid: ValueId, dst: Reg, width: u8) {
        if self.try_load_const_int(vid, dst, width, None) { return; }
        self.emit("mov", width, vec![self.home_op(vid), Operand::Reg(dst)]);
    }

    fn test_val_flags(&mut self, vid: ValueId) {
        let ty = self.val_ty_of(vid);
        let sz = ty_size(&ty, self.ctx.model, self.ctx.structs);
        if sz <= self.ptr_sz {
            let w = opsize_ty(&ty, self.ctx.model, self.ctx.structs);
            if w <= 4 && !is_float_scalar(&ty) && !ty.is_float() && self.homes.contains_key(&vid.0) {
                // cmp $0, home sets ZF iff the value is zero without needing
                // a scratch register or a separate test.
                self.emit("cmp", w, vec![Operand::Imm(0), self.home_op(vid)]);
                return;
            }
            self.load_val(vid, Reg::RAX, w);
            self.emit("test", w, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
            return;
        }
        let done = self.new_label("testnz");
        let chunks = chunks_of(sz, self.ptr_sz);
        for (off, w) in chunks.iter() {
            let is_first = *off == 0;
            if is_first {
                self.emit("mov", *w, vec![self.home_op(vid), Operand::Reg(Reg::RAX)]);
            } else {
                self.emit("mov", *w, vec![self.home_off_op(vid, *off), Operand::Reg(Reg::RAX)]);
            }
            self.emit("test", *w, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
            self.jcc("jne", &done);
        }
        self.items.push(AsmItem::Label(done));
    }

    fn store_val(&mut self, vid: ValueId, src: Reg, width: u8) {
        self.emit("mov", width, vec![Operand::Reg(src), self.home_op(vid)]);
    }

    fn const_imm(&self, v: ValueId, width: u8) -> Option<i64> {
        let ins = self.find_instr(v)?;
        let InstrKind::ConstInt(c) = &ins.kind else { return None };
        let ty = &ins.ty;
        let src_sz = opsize_ty(ty, self.ctx.model, self.ctx.structs).min(8);
        let w = width as usize;
        let signed = signed_of(ty, self.ctx.structs);
        let val = if usize::from(src_sz) < w {
            crate::ast::truncate_int((*c as i128) as u128, (src_sz as u32) * 8, signed)
        } else {
            *c
        };
        Some(trunc_imm(val, width))
    }

    fn imm_fits(&self, imm: i64, width: u8) -> bool {
        width <= 4 || (imm >= i32::MIN as i64 && imm <= i32::MAX as i64)
    }

    fn build_known_addrs(&mut self) {
        if self.ctx.opts.opt_level == OptLevel::O0 { return; }
        let ids: Vec<ValueId> = self.func.blocks.iter()
            .flat_map(|b| b.instrs.iter().map(|i| i.id))
            .collect();
        for id in ids {
            let mut visiting = std::collections::HashSet::new();
            self.resolve_known_addr(id, &mut visiting);
        }
    }

    fn resolve_known_addr(&mut self, vid: ValueId, visiting: &mut HashSet<u32>) -> Option<KnownAddr> {
        if let Some(a) = self.known_addr.get(&vid.0) { return Some(a.clone()); }
        if !visiting.insert(vid.0) { return None; }
        let (kind, ty) = match self.find_instr(vid) {
            Some(ins) => (ins.kind.clone(), ins.ty.clone()),
            None => { visiting.remove(&vid.0); return None; }
        };
        let res = match kind {
            InstrKind::Alloca { count: None } => {
                self.alloca_storage.get(&vid.0).copied().map(|d| KnownAddr::Frame(d, 0))
            }
            InstrKind::ConstGlobal(name, add) => {
                if name.starts_with("@builtin.") { None } else { Some(KnownAddr::Sym(name, add)) }
            }
            InstrKind::Cast(CastKind::BitCast, a) => {
                if ty.is_pointer() { self.resolve_known_addr(a, visiting) } else { None }
            }
            InstrKind::UnOp(UnOp::Addr, a) => {
                if ty.is_pointer() { self.resolve_known_addr(a, visiting) } else { None }
            }
            InstrKind::PtrAdd(a, b) => {
                let base = self.resolve_known_addr(a, visiting);
                match base {
                    Some(ba) => {
                        let off = self.const_imm(b, self.ptr_sz as u8)
                            .filter(|v| self.imm_fits(*v, self.ptr_sz as u8));
                        match (ba, off) {
                            (KnownAddr::Frame(base, off0), Some(off)) => {
                                let total = off0.checked_add(off)?;
                                if self.addr_mem(&KnownAddr::Frame(base, 0), total).is_some() {
                                    Some(KnownAddr::Frame(base, total))
                                } else {
                                    None
                                }
                            }
                            (KnownAddr::Sym(name, add), Some(off)) => {
                                let ni = add.wrapping_add(off);
                                if self.sym_add_ok(ni) { Some(KnownAddr::Sym(name, ni)) } else { None }
                            }
                            _ => None,
                        }
                    }
                    None => None,
                }
            }
            _ => None,
        };
        visiting.remove(&vid.0);
        if let Some(a) = &res { self.known_addr.insert(vid.0, a.clone()); }
        res
    }

    /// Memory operand for a known address plus byte offset, when it can be
    /// encoded directly on this target (respecting PIC and relocation limits).
    fn addr_mem(&self, a: &KnownAddr, off: i64) -> Option<Operand> {
        match a {
            KnownAddr::Frame(base, base_off) => {
                let disp = base.checked_add(*base_off)?.checked_add(off)?;
                if self.ctx.target.arch == Arch::X86_16 {
                    if disp < i16::MIN as i64 || disp > i16::MAX as i64 { return None; }
                } else if disp < i32::MIN as i64 || disp > i32::MAX as i64 {
                    return None;
                }
                Some(mem_rbp(disp))
            }
            KnownAddr::Sym(name, add) => {
                let total = add.checked_add(off)?;
                if !self.sym_add_ok(total) { return None; }
                let local = self.ctx.defined_local(name);
                if self.ctx.opts.pic && !self.is64 && !local { return None; }
                if self.is64 {
                    if self.ctx.opts.pic && !local { return None; }
                    Some(mem_sym(Some(Reg::RIP), name, total, RelocHint::PcRel))
                } else {
                    Some(mem_sym(None, name, total, RelocHint::None))
                }
            }
        }
    }

    fn known_addr_mem(&self, vid: ValueId, off: i64) -> Option<Operand> {
        let a = self.known_addr.get(&vid.0)?;
        self.addr_mem(a, off)
    }

    fn addr_chunks(&self, vid: ValueId, size: usize) -> Option<Vec<(i64, u8, Operand)>> {
        let a = self.known_addr.get(&vid.0)?;
        let mut out = Vec::new();
        for (off, w) in chunks_of(size, self.ptr_sz) {
            let m = self.addr_mem(a, off)?;
            out.push((off, w, m));
        }
        Some(out)
    }

    /// Split a PtrAdd(base, constant) chain into its underlying pointer and
    /// combined byte offset when the total fits a signed x86 displacement.
    fn peel_const_ptr(&self, vid: ValueId) -> Option<(ValueId, i64)> {
        let pw = self.ptr_sz as u8;
        let mut cur = vid;
        let mut off: i64 = 0;
        let mut depth = 0;
        loop {
            let Some(ins) = self.find_instr(cur) else { break };
            let InstrKind::PtrAdd(a, b) = &ins.kind else { break };
            let Some(o) = self.const_imm(*b, pw).filter(|v| self.imm_fits(*v, pw)) else { break };
            off = if self.ptr_sz == 4 {
                (((off as u32).wrapping_add(o as u32)) as i32) as i64
            } else {
                let s = off.checked_add(o)?;
                if s < i32::MIN as i64 || s > i32::MAX as i64 { return None; }
                s
            };
            cur = *a;
            depth += 1;
            if depth > 16 { return None; }
        }
        if depth == 0 { None } else { Some((cur, off)) }
    }

    /// Whether a symbol+addend fits the relocation field used for an absolute
    /// memory displacement on this target.
    fn sym_add_ok(&self, add: i64) -> bool {
        if self.ctx.target.arch == Arch::X86_16 {
            add >= i16::MIN as i64 && add <= i16::MAX as i64
        } else {
            add >= i32::MIN as i64 && add <= i32::MAX as i64
        }
    }

    /// Mark PtrAdd-by-constant values whose every use is a direct Load/Store
    /// pointer, so they can be folded into the memory operand displacement and
    /// their own definition skipped.
    fn build_fold_ptr_ids(&mut self) {
        if self.ctx.opts.opt_level == OptLevel::O0 { return; }
        let mut total: HashMap<u32, usize> = HashMap::new();
        let mut ptr_uses: HashMap<u32, usize> = HashMap::new();
        for b in &self.func.blocks {
            for ins in &b.instrs {
                match &ins.kind {
                    InstrKind::Load { ptr } => {
                        *total.entry(ptr.0).or_insert(0) += 1;
                        *ptr_uses.entry(ptr.0).or_insert(0) += 1;
                    }
                    InstrKind::Store { ptr, val } => {
                        *total.entry(ptr.0).or_insert(0) += 1;
                        *ptr_uses.entry(ptr.0).or_insert(0) += 1;
                        *total.entry(val.0).or_insert(0) += 1;
                    }
                    _ => {
                        count_instr_operands(&ins.kind, &mut |v| {
                            *total.entry(v.0).or_insert(0) += 1;
                        });
                    }
                }
            }
            match &b.term {
                Terminator::CondBr { cond, .. } => { *total.entry(cond.0).or_insert(0) += 1; }
                Terminator::Switch { val, .. } => { *total.entry(val.0).or_insert(0) += 1; }
                Terminator::Ret(Some(v)) => { *total.entry(v.0).or_insert(0) += 1; }
                _ => {}
            }
        }
        for b in &self.func.blocks {
            for ins in &b.instrs {
                if let InstrKind::PtrAdd(_, _) = &ins.kind {
                    let tu = total.get(&ins.id.0).copied().unwrap_or(0);
                    let pu = ptr_uses.get(&ins.id.0).copied().unwrap_or(0);
                    if pu > 0 && pu == tu && self.peel_const_ptr(ins.id).is_some() {
                        self.fold_ptr_ids.insert(ins.id.0);
                    }
                }
            }
        }
    }

    /// Rematerialize constant integer values directly into a register instead
    /// of reading their materialized home slot.
    fn try_load_const_int(&mut self, vid: ValueId, dst: Reg, width: u8, ext_signed: Option<bool>) -> bool {
        let Some(ins) = self.find_instr(vid) else { return false };
        let InstrKind::ConstInt(c) = &ins.kind else { return false };
        let ty = ins.ty.clone();
        let c = *c;
        if ty.is_float() || ty.is_vector || is_aggregate(&ty) { return false; }
        if !matches!(ty.kind, TypeKind::Int { .. } | TypeKind::Bool | TypeKind::Enum(_) | TypeKind::Pointer(_)) { return false; }
        let tsz = ty_size(&ty, self.ctx.model, self.ctx.structs);
        if tsz == 0 || tsz > 8 { return false; }
        let src_sz = opsize_ty(&ty, self.ctx.model, self.ctx.structs);
        if src_sz == 8 && !self.is64 { return false; }
        if !matches!(src_sz, 1 | 2 | 4 | 8) { return false; }
        if src_sz >= width {
            self.load_imm(dst, c, width);
            return true;
        }
        let signed = ext_signed.unwrap_or_else(|| signed_of(&ty, self.ctx.structs));
        let bits = (src_sz as u32) * 8;
        let mask = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
        let raw = (c as u128) & mask;
        let val: i128 = if signed {
            let signbit = 1u128 << (bits - 1);
            if raw & signbit != 0 { (raw | !mask) as i128 } else { raw as i128 }
        } else {
            raw as i128
        };
        self.load_imm(dst, val, width);
        true
    }

    /// A plain home memory operand for a value whose width matches `width`
    /// exactly (so no sign/zero extension is needed).
    fn mem_operand_for_binop(&self, v: ValueId, width: u8) -> Option<Operand> {
        let ty = self.val_ty_of(v);
        if ty.is_float() || ty.is_void() || is_aggregate(&ty) {
            return None;
        }
        if float_bits(&ty).is_some() {
            return None;
        }
        if opsize_ty(&ty, self.ctx.model, self.ctx.structs) != width {
            return None;
        }
        if !self.homes.contains_key(&v.0) {
            return None;
        }
        Some(self.home_op(v))
    }

    fn emit_cmp_flags(&mut self, plan: &FusedCond) -> String {
        let FusedCond::Cmp { op, a, b, signed, cw } = plan else {
            return "e".to_string();
        };
        let (op, a, b, signed, cw) = (*op, *a, *b, *signed, *cw);
        let imm_b = self.const_imm(b, cw).filter(|v| self.imm_fits(*v, cw));
        if let Some(imm) = imm_b {
            self.load_val(a, Reg::RAX, cw);
            self.emit("cmp", cw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
        } else if matches!(op, BinOp::Eq | BinOp::Ne) {
            if let Some(imm) = self.const_imm(a, cw).filter(|v| self.imm_fits(*v, cw)) {
                self.load_val(b, Reg::RAX, cw);
                self.emit("cmp", cw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
            } else if let Some(mem_b) = self.mem_operand_for_binop(b, cw) {
                self.load_val(a, Reg::RAX, cw);
                self.emit("cmp", cw, vec![mem_b, Operand::Reg(Reg::RAX)]);
            } else if let Some(mem_a) = self.mem_operand_for_binop(a, cw) {
                self.load_val(b, Reg::RAX, cw);
                self.emit("cmp", cw, vec![mem_a, Operand::Reg(Reg::RAX)]);
            } else {
                self.load_val(a, Reg::RAX, cw);
                self.load_val(b, Reg::RCX, cw);
                self.emit("cmp", cw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
            }
        } else if let Some(mem_b) = self.mem_operand_for_binop(b, cw) {
            self.load_val(a, Reg::RAX, cw);
            self.emit("cmp", cw, vec![mem_b, Operand::Reg(Reg::RAX)]);
        } else {
            self.load_val(a, Reg::RAX, cw);
            self.load_val(b, Reg::RCX, cw);
            self.emit("cmp", cw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
        }
        let cc = match (op, signed) {
            (BinOp::Lt, true) => "l", (BinOp::Lt, false) => "b",
            (BinOp::Gt, true) => "g", (BinOp::Gt, false) => "a",
            (BinOp::Le, true) => "le", (BinOp::Le, false) => "be",
            (BinOp::Ge, true) => "ge", (BinOp::Ge, false) => "ae",
            (BinOp::Eq, _) => "e",
            _ => "ne",
        };
        cc.to_string()
    }

    fn emit_load_cond_flags(&mut self, ptr: ValueId, width: u8) {
        if let Some((name, add)) = self.callee_const_name(ptr) {
            if let Some(m) = self.direct_mem_for_symbol(&name, add) {
                self.emit("cmp", width, vec![Operand::Imm(0), m]);
                return;
            }
        }
        if let Some(m) = self.known_addr_mem(ptr, 0) {
            self.emit("cmp", width, vec![Operand::Imm(0), m]);
            return;
        }
        if let Some((base, off)) = self.peel_const_ptr(ptr) {
            self.load_val(base, Reg::RAX, self.ptr_sz as u8);
            self.emit("cmp", width, vec![Operand::Imm(0), mem_reg(Reg::RAX, off)]);
            return;
        }
        self.load_val(ptr, Reg::RAX, self.ptr_sz as u8);
        self.emit("cmp", width, vec![Operand::Imm(0), mem_reg(Reg::RAX, 0)]);
    }

    fn emit_alu_flags(&mut self, op: BinOp, a: ValueId, b: ValueId, rty: &Type) {
        let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs);
        let mop = match op {
            BinOp::Add => "add",
            BinOp::Sub => "sub",
            BinOp::BitAnd => "and",
            BinOp::BitOr => "or",
            _ => "xor",
        };
        let cb = self.const_imm(b, rw).filter(|v| self.imm_fits(*v, rw));
        let ca = if op != BinOp::Sub {
            self.const_imm(a, rw).filter(|v| self.imm_fits(*v, rw))
        } else {
            None
        };
        if let Some(imm) = cb {
            self.load_val(a, Reg::RAX, rw);
            self.emit(mop, rw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
        } else if let Some(imm) = ca {
            self.load_val(b, Reg::RAX, rw);
            self.emit(mop, rw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
        } else if let Some(mem_b) = self.mem_operand_for_binop(b, rw) {
            self.load_val(a, Reg::RAX, rw);
            self.emit(mop, rw, vec![mem_b, Operand::Reg(Reg::RAX)]);
        } else if op != BinOp::Sub {
            if let Some(mem_a) = self.mem_operand_for_binop(a, rw) {
                self.load_val(b, Reg::RAX, rw);
                self.emit(mop, rw, vec![mem_a, Operand::Reg(Reg::RAX)]);
            } else {
                self.load_val(a, Reg::RAX, rw);
                self.load_val(b, Reg::RCX, rw);
                self.emit(mop, rw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
            }
        } else {
            self.load_val(a, Reg::RAX, rw);
            self.load_val(b, Reg::RCX, rw);
            self.emit(mop, rw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
        }
    }

    fn load_imm(&mut self, dst: Reg, v: i128, width: u8) {
        self.emit("mov", width, vec![Operand::Imm(trunc_imm(v, width)), Operand::Reg(dst)]);
    }

    fn load_float_val(&mut self, vid: ValueId, xmm: Reg) {
        let ty = self.val_ty_of(vid);
        match float_bits(&ty) {
            Some(32) => self.emit("movss", 0, vec![self.home_op(vid), Operand::Reg(xmm)]),
            _ => self.emit("movsd", 0, vec![self.home_op(vid), Operand::Reg(xmm)]),
        }
    }

    fn store_float_val(&mut self, vid: ValueId, xmm: Reg) {
        let ty = self.val_ty_of(vid);
        match float_bits(&ty) {
            Some(32) => self.emit("movss", 0, vec![Operand::Reg(xmm), self.home_op(vid)]),
            _ => self.emit("movsd", 0, vec![Operand::Reg(xmm), self.home_op(vid)]),
        }
    }

    fn zero_val(&mut self, vid: ValueId) {
        let ty = self.val_ty_of(vid);
        let sz = ty_size(&ty, self.ctx.model, self.ctx.structs);
        self.emit("xor", self.ptr_sz as u8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
        for (off, w) in chunks_of(sz.max(1), self.ptr_sz) {
            self.emit("mov", w, vec![Operand::Reg(Reg::RAX), self.home_off_op(vid, off)]);
        }
    }

    fn copy_val(&mut self, src: ValueId, dst: ValueId) {
        if src == dst { return; }
        let dty = self.val_ty_of(dst);
        let sz = ty_size(&dty, self.ctx.model, self.ctx.structs);
        if is_float_scalar(&dty) {
            self.load_float_val(src, Reg::XMM0);
            self.store_float_val(dst, Reg::XMM0);
        } else if !is_aggregate(&dty) && sz <= 8 && (self.is64 || sz <= 4) {
            let w = opsize_ty(&dty, self.ctx.model, self.ctx.structs);
            self.load_val(src, Reg::RAX, w);
            self.store_val(dst, Reg::RAX, w);
        } else {
            for (off, w) in chunks_of(sz, self.ptr_sz) {
                self.emit("mov", w, vec![self.home_off_op(src, off), Operand::Reg(Reg::RAX)]);
                self.emit("mov", w, vec![Operand::Reg(Reg::RAX), self.home_off_op(dst, off)]);
            }
        }
    }

    fn copy_ptr_reg_to_home(&mut self, ptr_reg: Reg, dst: ValueId, size: usize) {
        for (off, w) in chunks_of(size, self.ptr_sz) {
            self.emit("mov", w, vec![mem_reg(ptr_reg, off), Operand::Reg(Reg::RCX)]);
            self.emit("mov", w, vec![Operand::Reg(Reg::RCX), self.home_off_op(dst, off)]);
        }
    }

    fn copy_ptr_to_home(&mut self, ptr_vid: ValueId, dst: ValueId, size: usize) {
        self.load_val(ptr_vid, Reg::RAX, self.ptr_sz as u8);
        self.copy_ptr_reg_to_home(Reg::RAX, dst, size);
    }

    fn copy_home_to_ptr(&mut self, src: ValueId, ptr_vid: ValueId, size: usize) {
        self.load_val(ptr_vid, Reg::RAX, self.ptr_sz as u8);
        for (off, w) in chunks_of(size, self.ptr_sz) {
            self.emit("mov", w, vec![self.home_off_op(src, off), Operand::Reg(Reg::RCX)]);
            self.emit("mov", w, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, off)]);
        }
    }

    fn copy_home_to_ptr_disp(&mut self, src: ValueId, ptr_disp: i64, size: usize) {
        self.emit("mov", self.ptr_sz as u8, vec![mem_rbp(ptr_disp), Operand::Reg(Reg::RAX)]);
        for (off, w) in chunks_of(size, self.ptr_sz) {
            self.emit("mov", w, vec![self.home_off_op(src, off), Operand::Reg(Reg::RCX)]);
            self.emit("mov", w, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, off)]);
        }
    }

    fn copy_stack_to_home(&mut self, stack_disp: i64, dst: ValueId, size: usize) {
        for (off, w) in chunks_of(size, self.ptr_sz) {
            self.emit("mov", w, vec![mem_rbp(stack_disp + off), Operand::Reg(Reg::RAX)]);
            self.emit("mov", w, vec![Operand::Reg(Reg::RAX), self.home_off_op(dst, off)]);
        }
    }

    fn direct_mem_for_symbol(&self, name: &str, add: i64) -> Option<Operand> {
        if name.starts_with("@builtin.") { return None; }
        if !self.is64 && self.ctx.opts.pic { return None; }
        if self.is64 && self.ctx.opts.pic && !self.ctx.defined_local(name) { return None; }
        if add < i32::MIN as i64 || add > i32::MAX as i64 { return None; }
        if self.is64 {
            Some(mem_sym(Some(Reg::RIP), name, add, RelocHint::PcRel))
        } else {
            Some(mem_sym(None, name, add, RelocHint::None))
        }
    }

    fn callee_mem_symbol(&self, callee: ValueId) -> Option<(String, i64)> {
        let ins = self.find_instr(callee)?;
        if let InstrKind::Load { ptr } = &ins.kind {
            let (name, add) = self.callee_const_name(*ptr)?;
            if self.direct_mem_for_symbol(&name, add).is_some() {
                return Some((name, add));
            }
        }
        None
    }

    /// Resolve a pointer value that is statically a local Alloca (possibly
    /// through same-width casts and constant PtrAdds) to an rbp frame offset.
    fn static_ptr_addr(&self, v: ValueId) -> Option<i64> {
        self.static_ptr_addr_fuel(v, 16)
    }

    fn static_ptr_addr_fuel(&self, v: ValueId, fuel: u32) -> Option<i64> {
        if fuel == 0 { return None; }
        let ins = self.find_instr(v)?;
        match &ins.kind {
            InstrKind::Alloca { count: None } => self.alloca_storage.get(&v.0).copied(),
            InstrKind::Cast(ck, a) if matches!(ck, CastKind::BitCast | CastKind::IntToPtr | CastKind::PtrToInt) => {
                if self.val_ty_of(*a).is_pointer() || self.val_ty_of(*a).is_integer() || self.val_ty_of(*a).is_pointer() {
                    self.static_ptr_addr_fuel(*a, fuel - 1)
                } else { None }
            }
            InstrKind::PtrAdd(a, b) => {
                let base = self.static_ptr_addr_fuel(*a, fuel - 1)?;
                let off = match self.find_instr(*b).map(|i| &i.kind) {
                    Some(InstrKind::ConstInt(n)) if *n >= i32::MIN as i128 && *n <= i32::MAX as i128 => *n as i64,
                    _ => return None,
                };
                Some(base + off)
            }
            _ => None,
        }
    }

    fn load_from_ptr_val(&mut self, ptr_vid: ValueId, dst: ValueId) {
        let dty = self.val_ty_of(dst);
        let sz = ty_size(&dty, self.ctx.model, self.ctx.structs);
        let direct = self.known_addr_mem(ptr_vid, 0);
        let indirect = if direct.is_none() { self.peel_const_ptr(ptr_vid) } else { None };
        if is_float_scalar(&dty) {
            let op = if float_bits(&dty) == Some(32) { "movss" } else { "movsd" };
            if let Some(m) = direct {
                self.emit(op, 0, vec![m, Operand::Reg(Reg::XMM0)]);
            } else if let Some((base, off)) = indirect {
                self.load_val(base, Reg::RAX, self.ptr_sz as u8);
                self.emit(op, 0, vec![mem_reg(Reg::RAX, off), Operand::Reg(Reg::XMM0)]);
            } else {
                self.load_val(ptr_vid, Reg::RAX, self.ptr_sz as u8);
                self.emit(op, 0, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::XMM0)]);
            }
            self.store_float_val(dst, Reg::XMM0);
        } else if is_aggregate(&dty) || sz > 8 || (!self.is64 && sz == 8) {
            if let Some(chunks) = self.addr_chunks(ptr_vid, sz) {
                for (off, w, m) in chunks {
                    self.emit("mov", w, vec![m, Operand::Reg(Reg::RAX)]);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RAX), self.home_off_op(dst, off)]);
                }
            } else if let Some((base, off0)) = indirect {
                self.load_val(base, Reg::RAX, self.ptr_sz as u8);
                for (off, w) in chunks_of(sz, self.ptr_sz) {
                    self.emit("mov", w, vec![mem_reg(Reg::RAX, off0 + off), Operand::Reg(Reg::RCX)]);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RCX), self.home_off_op(dst, off)]);
                }
            } else {
                self.copy_ptr_to_home(ptr_vid, dst, sz);
            }
        } else {
            let w = opsize_ty(&dty, self.ctx.model, self.ctx.structs);
            if let Some(m) = direct {
                self.emit("mov", w, vec![m, Operand::Reg(Reg::RCX)]);
            } else if let Some((base, off)) = indirect {
                self.load_val(base, Reg::RAX, self.ptr_sz as u8);
                self.emit("mov", w, vec![mem_reg(Reg::RAX, off), Operand::Reg(Reg::RCX)]);
            } else {
                self.load_val(ptr_vid, Reg::RAX, self.ptr_sz as u8);
                self.emit("mov", w, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RCX)]);
            }
            self.store_val(dst, Reg::RCX, w);
        }
    }

    fn store_to_ptr_val(&mut self, ptr_vid: ValueId, src: ValueId) {
        let sty = self.val_ty_of(src);
        let sz = ty_size(&sty, self.ctx.model, self.ctx.structs);
        let direct = self.known_addr_mem(ptr_vid, 0);
        let indirect = if direct.is_none() { self.peel_const_ptr(ptr_vid) } else { None };
        if is_float_scalar(&sty) {
            self.load_float_val(src, Reg::XMM0);
            let op = if float_bits(&sty) == Some(32) { "movss" } else { "movsd" };
            if let Some(m) = direct {
                self.emit(op, 0, vec![Operand::Reg(Reg::XMM0), m]);
            } else if let Some((base, off)) = indirect {
                self.load_val(base, Reg::RAX, self.ptr_sz as u8);
                self.emit(op, 0, vec![Operand::Reg(Reg::XMM0), mem_reg(Reg::RAX, off)]);
            } else {
                self.load_val(ptr_vid, Reg::RAX, self.ptr_sz as u8);
                self.emit(op, 0, vec![Operand::Reg(Reg::XMM0), mem_reg(Reg::RAX, 0)]);
            }
        } else if is_aggregate(&sty) || sz > 8 || (!self.is64 && sz == 8) {
            if let Some(chunks) = self.addr_chunks(ptr_vid, sz) {
                for (off, w, m) in chunks {
                    self.emit("mov", w, vec![self.home_off_op(src, off), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RAX), m]);
                }
            } else if let Some((base, off0)) = indirect {
                self.load_val(base, Reg::RAX, self.ptr_sz as u8);
                for (off, w) in chunks_of(sz, self.ptr_sz) {
                    self.emit("mov", w, vec![self.home_off_op(src, off), Operand::Reg(Reg::RCX)]);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, off0 + off)]);
                }
            } else {
                self.copy_home_to_ptr(src, ptr_vid, sz);
            }
        } else {
            let w = opsize_ty(&sty, self.ctx.model, self.ctx.structs);
            if let Some(m) = direct {
                let imm = if w <= 4 { self.const_imm(src, w) } else { None };
                if let Some(v) = imm {
                    self.emit("mov", w, vec![Operand::Imm(v), m]);
                } else {
                    self.load_val(src, Reg::RCX, w);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RCX), m]);
                }
            } else if let Some((base, off)) = indirect {
                self.load_val(base, Reg::RAX, self.ptr_sz as u8);
                let imm = if w <= 4 { self.const_imm(src, w) } else { None };
                if let Some(v) = imm {
                    self.emit("mov", w, vec![Operand::Imm(v), mem_reg(Reg::RAX, off)]);
                } else {
                    self.load_val(src, Reg::RCX, w);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, off)]);
                }
            } else {
                self.load_val(src, Reg::RCX, w);
                self.load_val(ptr_vid, Reg::RAX, self.ptr_sz as u8);
                self.emit("mov", w, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, 0)]);
            }
        }
    }

    fn pointee_size(&self, ptr_vid: ValueId, fallback: &Type) -> usize {
        let ty = self.val_ty_of(ptr_vid);
        match &ty.kind {
            TypeKind::Pointer(p) => ty_size(p, self.ctx.model, self.ctx.structs),
            _ => ty_size(fallback, self.ctx.model, self.ctx.structs),
        }
    }

    fn pointee_ty(&self, ptr_vid: ValueId) -> Option<Type> {
        match &self.val_ty_of(ptr_vid).kind {
            TypeKind::Pointer(p) => Some((**p).clone()),
            _ => None,
        }
    }

    // ---- prologue / epilogue ----
    fn emit_static_allocas(&mut self) {
        // Materialize static-alloca pointers at entry to the first block for
        // declarations in non-entry blocks (a declaration in a switch body or
        // jumped over by goto may never execute its Alloca instruction).
        // Emitting them after the entry label rather than before it lets the
        // straight-line optimizer drop dead address materializations.
        let pw = self.ptr_sz as u8;
        let static_allocas: Vec<(u32, i64)> = self
            .alloca_storage
            .iter()
            .filter(|(k, _)| self.instr_pos.get(*k).map(|&(bi, _)| bi != 0).unwrap_or(true))
            .map(|(k, v)| (*k, *v))
            .collect();
        for (bid, disp) in static_allocas {
            self.emit("lea", pw, vec![mem_rbp(disp), Operand::Reg(Reg::RAX)]);
            self.store_val(ValueId(bid), Reg::RAX, pw);
        }
    }

    fn prologue(&mut self) {
        let pw = self.ptr_sz as u8;
        self.emit("push", pw, vec![Operand::Reg(Reg::RBP)]);
        self.emit("mov", pw, vec![Operand::Reg(Reg::RSP), Operand::Reg(Reg::RBP)]);
        if self.frame_size > 0 {
            self.emit("sub", pw, vec![Operand::Imm(self.frame_size as i64), Operand::Reg(Reg::RSP)]);
        }
        if self.is64 {
            self.prologue_x64();
        } else {
            self.prologue_i386();
        }
        if self.ctx.opts.stack_protector {
            if let Some(cd) = self.canary_disp {
                if self.is64 {
                    self.emit("mov", 8, vec![mem_seg(0x64, 40), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), mem_rbp(cd)]);
                } else {
                    self.emit("mov", 4, vec![mem_seg(0x65, 20), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_rbp(cd)]);
                }
            }
        }
        if !self.is64 {
            if let Some(sd) = self.saved_ebx_disp {
                self.emit("mov", 4, vec![Operand::Reg(Reg::RBX), mem_rbp(sd)]);
                self.emit("call", 0, vec![Operand::Sym("__x86.get_pc_thunk.bx".to_string(), 0, RelocHint::PcRel)]);
                // load GOT base: _GLOBAL_OFFSET_TABLE_ relative to thunk result in ebx
                self.emit("add", 4, vec![Operand::ImmSym("_GLOBAL_OFFSET_TABLE_".to_string(), 0, RelocHint::PcRel), Operand::Reg(Reg::RBX)]);
            }
        }
    }

    fn prologue_x64(&mut self) {
        if let Some(rs) = self.regsave_disp {
            let gp = [Reg::RDI, Reg::RSI, Reg::RDX, Reg::RCX, Reg::R8, Reg::R9];
            for (i, r) in gp.iter().enumerate() {
                self.emit("mov", 8, vec![Operand::Reg(*r), mem_rbp(rs + (i as i64) * 8)]);
            }
            if !self.ctx.opts.no_sse {
                for i in 0..8usize {
                    self.emit("movups", 0, vec![Operand::Reg(xmm_reg(i)), mem_rbp(rs + 48 + (i as i64) * 16)]);
                }
            }
            self.emit("mov", 1, vec![Operand::Reg(Reg::RAX), mem_rbp(rs + 176)]);
        }
        if self.hidden_needed {
            if let Some(hd) = self.hidden_disp {
                self.emit("mov", 8, vec![Operand::Reg(Reg::RDI), mem_rbp(hd)]);
            }
        }
        let init_gp = if self.hidden_needed { 1 } else { 0 };
        let (locs, _, _, _) = classify_args64(&self.param_tys.clone(), self.ctx.target, self.ctx.structs, self.ctx.model, init_gp);
        // register params first (direct reg->mem, no scratch clobber)
        for (i, loc) in locs.iter().enumerate() {
            let vid = ValueId(i as u32);
            let pty = self.param_tys[i].clone();
            match loc {
                ArgLoc64::Gp(g) => {
                    let r = GP64[*g];
                    let w = opsize_ty(&pty, self.ctx.model, self.ctx.structs);
                    self.emit("mov", w, vec![Operand::Reg(r), self.home_op(vid)]);
                }
                ArgLoc64::Xmm(x) => {
                    if pty.is_vector {
                        self.emit("movups", 0, vec![Operand::Reg(xmm_reg(*x)), self.home_op(vid)]);
                    } else {
                        let op = if float_bits(&pty) == Some(32) { "movss" } else { "movsd" };
                        self.emit(op, 0, vec![Operand::Reg(xmm_reg(*x)), self.home_op(vid)]);
                    }
                }
                ArgLoc64::Agg(pieces) => {
                    for (ci, (class, reg)) in pieces.iter().enumerate() {
                        match class {
                            RegClass::Int => self.emit("mov", 8, vec![Operand::Reg(*reg), self.home_off_op(vid, (ci as i64) * 8)]),
                            RegClass::Float => self.emit("movsd", 0, vec![Operand::Reg(*reg), self.home_off_op(vid, (ci as i64) * 8)]),
                        }
                    }
                }
                _ => {}
            }
        }
        // stack params after (scratch free to clobber)
        for (i, loc) in locs.iter().enumerate() {
            let vid = ValueId(i as u32);
            let pty = self.param_tys[i].clone();
            match loc {
                ArgLoc64::Stack(off) => {
                    let dsz = decayed_size(&pty, self.ctx.model, self.ctx.structs);
                    // Scalar homes are compact (raw type size), so only copy
                    // the parameter's own bytes from its 8-byte incoming slot.
                    let sz = if dsz > 8 { align_up(dsz, 8) } else { dsz.max(1) };
                    self.copy_stack_to_home(16 + *off as i64, vid, sz);
                }
                ArgLoc64::AggStack(off, sz) => {
                    self.copy_stack_to_home(16 + *off as i64, vid, align_up(*sz, 8));
                }
                _ => {}
            }
        }
    }

    fn prologue_i386(&mut self) {
        let use_regparm = !self.is_variadic && self.ctx.opts.regparm > 0;
        if use_regparm {
            let regparm = (self.ctx.opts.regparm as usize).min(3);
            let gp_start = if self.hidden_needed { 1 } else { 0 };
            if self.hidden_needed {
                if let Some(hd) = self.hidden_disp {
                    // Hidden struct-return pointer is the first integer
                    // argument: EAX under -mregparm=N (N >= 1).
                    self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_rbp(hd)]);
                }
            }
            let locs = classify_args_i386(&self.param_tys, self.ctx.model, self.ctx.structs, regparm, gp_start);
            let mut off: i64 = 8;
            for (i, loc) in locs.iter().enumerate() {
                let vid = ValueId(i as u32);
                let pty = self.param_tys[i].clone();
                match loc {
                    ArgLocI386::Regs { r1, r2 } => {
                        if let Some(r2) = r2 {
                            self.emit("mov", 4, vec![Operand::Reg(*r1), self.home_op(vid)]);
                            self.emit("mov", 4, vec![Operand::Reg(*r2), self.home_off_op(vid, 4)]);
                        } else {
                            let w = opsize_ty(&pty, self.ctx.model, self.ctx.structs).min(4);
                            self.emit("mov", w, vec![Operand::Reg(*r1), self.home_op(vid)]);
                        }
                    }
                    ArgLocI386::Stack { size } => {
                        if self.homes.get(&vid.0).copied().unwrap_or(-1) < 0 {
                            self.copy_stack_to_home(off, vid, *size);
                        }
                        off += *size as i64;
                    }
                }
            }
            return;
        }
        let mut off: i64 = 8;
        if self.hidden_needed {
            if let Some(hd) = self.hidden_disp {
                self.emit("mov", 4, vec![mem_rbp(off), Operand::Reg(Reg::RAX)]);
                self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_rbp(hd)]);
            }
            off += 4;
        }
        for (i, pty) in self.param_tys.clone().iter().enumerate() {
            let vid = ValueId(i as u32);
            let slot = stack_slot_i386(pty, self.ctx.model, self.ctx.structs);
            if self.homes.get(&vid.0).copied().unwrap_or(-1) < 0 {
                self.copy_stack_to_home(off, vid, slot);
            }
            off += slot as i64;
        }
    }

    fn epilogue(&mut self) {
        let pw = self.ptr_sz as u8;
        if self.ctx.opts.stack_protector {
            if let Some(cd) = self.canary_disp {
                let ok = self.new_label("chkok");
                if self.is64 {
                    self.emit("mov", 8, vec![mem_rbp(cd), Operand::Reg(Reg::R10)]);
                    self.emit("mov", 8, vec![mem_seg(0x64, 40), Operand::Reg(Reg::R11)]);
                    self.emit("cmp", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::R10)]);
                    self.jcc("je", &ok);
                    self.emit("call", 0, vec![Operand::Sym("__stack_chk_fail".to_string(), 0, RelocHint::PcRel)]);
                    self.items.push(AsmItem::Label(ok));
                } else {
                    self.emit("push", 4, vec![Operand::Reg(Reg::RAX)]);
                    self.emit("push", 4, vec![Operand::Reg(Reg::RDX)]);
                    self.emit("mov", 4, vec![mem_rbp(cd), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 4, vec![mem_seg(0x65, 20), Operand::Reg(Reg::RDX)]);
                    self.emit("cmp", 4, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::RAX)]);
                    self.emit("pop", 4, vec![Operand::Reg(Reg::RDX)]);
                    self.emit("pop", 4, vec![Operand::Reg(Reg::RAX)]);
                    self.jcc("je", &ok);
                    self.emit("call", 0, vec![Operand::Sym("__stack_chk_fail".to_string(), 0, RelocHint::PcRel)]);
                    self.items.push(AsmItem::Label(ok));
                }
            }
        }
        if !self.is64 {
            if let Some(sd) = self.saved_ebx_disp {
                self.emit("mov", 4, vec![mem_rbp(sd), Operand::Reg(Reg::RBX)]);
            }
        }
        self.emit("leave", 0, vec![]);
        self.emit("ret", 0, vec![]);
    }

    fn emit_return_value(&mut self, v: Option<ValueId>) {
        if self.hidden_needed {
            if let (Some(vid), Some(hd)) = (v, self.hidden_disp) {
                let sz = ty_size(&self.ret_ty, self.ctx.model, self.ctx.structs);
                self.copy_home_to_ptr_disp(vid, hd, sz);
            }
            if let Some(hd) = self.hidden_disp {
                self.emit("mov", self.ptr_sz as u8, vec![mem_rbp(hd), Operand::Reg(Reg::RAX)]);
            }
            return;
        }
        let vid = match v { Some(x) => x, None => return };
        let rty = self.ret_ty.clone();
        if self.is64 {
            if is_aggregate(&rty) {
                if let AggClass::Regs(classes) = classify_agg(&rty, self.ctx.target, self.ctx.structs) {
                    let mut gi = 0usize;
                    let mut fi = 0usize;
                    for (ci, c) in classes.iter().enumerate() {
                        match c {
                            RegClass::Int => { let r = GP_RET64[gi.min(1)]; gi += 1; self.emit("mov", 8, vec![self.home_off_op(vid, (ci as i64) * 8), Operand::Reg(r)]); }
                            RegClass::Float => { let r = xmm_reg(fi); fi += 1; self.emit("movsd", 0, vec![self.home_off_op(vid, (ci as i64) * 8), Operand::Reg(r)]); }
                        }
                    }
                }
                return;
            }
            if ty_size(&rty, self.ctx.model, self.ctx.structs) == 16 && rty.is_integer() {
                self.emit("mov", 8, vec![self.home_op(vid), Operand::Reg(Reg::RAX)]);
                self.emit("mov", 8, vec![self.home_off_op(vid, 8), Operand::Reg(Reg::RDX)]);
                return;
            }
            if rty.is_vector {
                let sz = ty_size(&rty, self.ctx.model, self.ctx.structs);
                if sz <= 8 {
                    self.load_val(vid, Reg::RAX, 8);
                } else {
                    self.emit("movups", 0, vec![self.home_op(vid), Operand::Reg(Reg::XMM0)]);
                }
                return;
            }
            if is_float_scalar(&rty) {
                self.load_float_val(vid, Reg::XMM0);
                return;
            }
            if float_bits(&rty) == Some(80) {
                self.emit("fldt", 0, vec![self.home_op(vid)]);
                return;
            }
            self.load_val(vid, Reg::RAX, 8);
        } else {
            if is_aggregate(&rty) {
                let sz = ty_size(&rty, self.ctx.model, self.ctx.structs);
                if sz >= 1 && sz <= 8 {
                    self.emit("mov", 4, vec![self.home_op(vid), Operand::Reg(Reg::RAX)]);
                    if sz > 4 {
                        self.emit("mov", 4, vec![self.home_off_op(vid, 4), Operand::Reg(Reg::RDX)]);
                    }
                }
                return;
            }
            if is_float_scalar(&rty) {
                self.load_float_val(vid, Reg::XMM0);
                return;
            }
            if float_bits(&rty) == Some(80) {
                self.emit("fldt", 0, vec![self.home_op(vid)]);
                return;
            }
            let sz = ty_size(&rty, self.ctx.model, self.ctx.structs);
            if sz == 8 && rty.is_integer() {
                self.emit("mov", 4, vec![self.home_op(vid), Operand::Reg(Reg::RAX)]);
                self.emit("mov", 4, vec![self.home_off_op(vid, 4), Operand::Reg(Reg::RDX)]);
                return;
            }
            self.load_val(vid, Reg::RAX, 4);
        }
    }

    fn collect_phi_copies(&self, pred: BlockId, succ: BlockId) -> Vec<(ValueId, ValueId)> {
        let mut copies: Vec<(ValueId, ValueId)> = Vec::new();
        if let Some(sb) = self.func.blocks.iter().find(|b| b.id == succ) {
            for ins in &sb.instrs {
                if let InstrKind::Phi { incoming } = &ins.kind {
                    for (val, blk) in incoming {
                        if *blk == pred && *val != ins.id {
                            copies.push((ins.id, *val));
                        }
                    }
                }
            }
        }
        copies
    }

    fn has_phi_copies(&self, pred: BlockId, succ: BlockId) -> bool {
        let copies = self.collect_phi_copies(pred, succ);
        let pw = self.ptr_sz;
        for (dst, src) in copies {
            if dst == src { continue; }
            let dty = self.val_ty_of(dst);
            let sz = if dty.is_void() { pw } else { ty_size(&dty, self.ctx.model, self.ctx.structs).max(1) };
            let d = self.home_disp(dst);
            let s = self.home_disp(src);
            if d != s { return true; }
            for (off, _w) in chunks_of(sz, pw) {
                let _ = off;
            }
        }
        false
    }

    fn emit_phi_copies_into(&mut self, pred: BlockId, succ: BlockId, out: &mut Vec<AsmItem>) {
        let copies = self.collect_phi_copies(pred, succ);
        if copies.is_empty() { return; }
        let line = self.cur_span.line;
        let file = self.cur_span.file;
        let pw = self.ptr_sz;
        let mut pending: Vec<(i64, i64, u8)> = Vec::new();
        for (dst, src) in copies {
            if dst == src { continue; }
            let dty = self.val_ty_of(dst);
            let sz = if dty.is_void() { pw } else { ty_size(&dty, self.ctx.model, self.ctx.structs).max(1) };
            let d = self.home_disp(dst);
            let s = self.home_disp(src);
            for (off, w) in chunks_of(sz, pw) {
                let (doff, soff) = (d + off, s + off);
                if doff != soff {
                    pending.push((doff, soff, w));
                }
            }
        }
        while !pending.is_empty() {
            // A destination not used as a source by any remaining copy can be
            // written directly (emit source->RAX->dest).
            let mut safe: Option<usize> = None;
            for i in 0..pending.len() {
                let d = pending[i].0;
                let mut used = false;
                for (j, &(_, s, _)) in pending.iter().enumerate() {
                    if j != i && s == d {
                        used = true;
                        break;
                    }
                }
                if !used {
                    safe = Some(i);
                    break;
                }
            }
            if let Some(i) = safe {
                let (d, s, w) = pending.remove(i);
                push_asm(out, "mov", w, vec![mem_rbp(s), Operand::Reg(Reg::RAX)], line, file);
                push_asm(out, "mov", w, vec![Operand::Reg(Reg::RAX), mem_rbp(d)], line, file);
                continue;
            }
            // A permutation cycle: save one destination's old value in RDX,
            // follow the chain overwriting each freed slot, then write the
            // saved value last.
            let i0 = 0usize;
            let (orig_d, _, w0) = pending[i0];
            let mut load_w = w0;
            for &(_, s, w) in pending.iter() {
                if s == orig_d && w > load_w { load_w = w; }
            }
            push_asm(out, "mov", load_w, vec![mem_rbp(orig_d), Operand::Reg(Reg::RDX)], line, file);
            let mut cur = i0;
            loop {
                if cur >= pending.len() { break; }
                let (d, s, w) = pending[cur];
                if s == orig_d {
                    push_asm(out, "mov", w, vec![Operand::Reg(Reg::RDX), mem_rbp(d)], line, file);
                    pending.remove(cur);
                    break;
                }
                push_asm(out, "mov", w, vec![mem_rbp(s), Operand::Reg(Reg::RAX)], line, file);
                push_asm(out, "mov", w, vec![Operand::Reg(Reg::RAX), mem_rbp(d)], line, file);
                pending.remove(cur);
                let Some(next) = pending.iter().position(|&(pd, _, _)| pd == s) else { break };
                cur = next;
            }
        }
    }

    fn emit_phi_copies(&mut self, pred: BlockId, succ: BlockId) {
        let mut out = Vec::new();
        self.emit_phi_copies_into(pred, succ, &mut out);
        self.items.extend(out);
    }

    fn emit_edge_trampoline(&mut self, pred: BlockId, succ: BlockId) -> String {
        let lbl = self.new_label("edge");
        let line = self.cur_span.line;
        let file = self.cur_span.file;
        let mut tr: Vec<AsmItem> = Vec::new();
        tr.push(AsmItem::Label(lbl.clone()));
        self.emit_phi_copies_into(pred, succ, &mut tr);
        let sl = self.block_label(succ);
        push_asm(&mut tr, "jmp", 0, vec![Operand::Label(sl)], line, file);
        self.trampolines.extend(tr);
        lbl
    }

    fn edge_target(&mut self, pred: BlockId, succ: BlockId) -> String {
        if !self.has_phi_copies(pred, succ) {
            self.block_label(succ)
        } else {
            self.emit_edge_trampoline(pred, succ)
        }
    }

    fn emit_cond_flags_pair(&mut self, block_id: BlockId, cond: ValueId) -> (String, String) {
        if let Some(plan) = self.branch_fusions.get(&block_id.0).cloned() {
            match plan {
                FusedCond::Cmp { .. } => {
                    let cc = self.emit_cmp_flags(&plan);
                    (format!("j{}", cc), format!("j{}", negate_cc(&cc)))
                }
                FusedCond::Load { ptr, width } => {
                    self.emit_load_cond_flags(ptr, width);
                    ("jne".to_string(), "je".to_string())
                }
                FusedCond::Alu { op, a, b, rty } => {
                    self.emit_alu_flags(op, a, b, &rty);
                    ("jne".to_string(), "je".to_string())
                }
            }
        } else {
            self.test_val_flags(cond);
            ("jne".to_string(), "je".to_string())
        }
    }

    fn emit_cond_jump(&mut self, block_id: BlockId, cond: ValueId, want_true: bool, label: &str) {
        let (tcc, fcc) = self.emit_cond_flags_pair(block_id, cond);
        self.jcc(if want_true { &tcc } else { &fcc }, label);
    }

    fn gen_term(&mut self, block: &crate::ir::Block, next: Option<BlockId>) -> Result<(), String> {
        match &block.term {
            Terminator::Br(t) => {
                self.emit_phi_copies(block.id, *t);
                if next != Some(*t) {
                    let l = self.block_label(*t);
                    self.jmp(&l);
                }
            }
            Terminator::CondBr { cond, t, f } => {
                if *t == *f {
                    self.emit_phi_copies(block.id, *t);
                    if next != Some(*t) {
                        let l = self.block_label(*t);
                        self.jmp(&l);
                    }
                } else if next == Some(*t) {
                    let ft = self.edge_target(block.id, *f);
                    self.emit_cond_jump(block.id, *cond, false, &ft);
                    self.emit_phi_copies(block.id, *t);
                } else if next == Some(*f) {
                    let tt = self.edge_target(block.id, *t);
                    self.emit_cond_jump(block.id, *cond, true, &tt);
                    self.emit_phi_copies(block.id, *f);
                } else {
                    let tt = self.edge_target(block.id, *t);
                    let ft = self.edge_target(block.id, *f);
                    let (tcc, fcc) = self.emit_cond_flags_pair(block.id, *cond);
                    let _ = fcc;
                    self.jcc(&tcc, &tt);
                    self.jmp(&ft);
                }
            }
            Terminator::Switch { val, default, cases } => {
                let vty = self.val_ty_of(*val);
                let vsz = ty_size(&vty, self.ctx.model, self.ctx.structs);
                if vsz > self.ptr_sz {
                    // Wide switch value (__int128): match iff every chunk matches.
                    let mut tramps: Vec<(String, BlockId)> = Vec::new();
                    let chunks = chunks_of(vsz, self.ptr_sz);
                    let nch = chunks.len();
                    for (cv, tgt) in cases {
                        let tl = self.new_label("swcase");
                        let next_lbl = self.new_label("swnext");
                        for (ci, (off, w)) in chunks.iter().enumerate() {
                            self.emit("mov", *w, vec![self.home_off_op(*val, *off), Operand::Reg(Reg::RAX)]);
                            let chunk_bits = ((*cv as u128) >> (off * 8)) as i128;
                            self.load_imm(Reg::RCX, chunk_bits, *w);
                            self.emit("cmp", *w, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                            if ci + 1 < nch {
                                self.jcc("jne", &next_lbl);
                            } else {
                                self.jcc("je", &tl);
                            }
                        }
                        self.items.push(AsmItem::Label(next_lbl));
                        tramps.push((tl, *tgt));
                    }
                    let dl = self.new_label("swdef");
                    self.jmp(&dl);
                    tramps.push((dl, *default));
                    for (tl, tgt) in tramps {
                        self.items.push(AsmItem::Label(tl));
                        self.emit_phi_copies(block.id, tgt);
                        let l = self.block_label(tgt);
                        self.jmp(&l);
                    }
                    return Ok(());
                }
                self.load_val(*val, Reg::RAX, self.ptr_sz as u8);
                for (cv, tgt) in cases {
                    let tl = self.edge_target(block.id, *tgt);
                    if *cv >= i32::MIN as i128 && *cv <= i32::MAX as i128 {
                        self.emit("cmp", self.ptr_sz as u8, vec![Operand::Imm(*cv as i64), Operand::Reg(Reg::RAX)]);
                    } else {
                        self.load_imm(Reg::RCX, *cv, self.ptr_sz as u8);
                        self.emit("cmp", self.ptr_sz as u8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    }
                    self.jcc("je", &tl);
                }
                if next == Some(*default) {
                    self.emit_phi_copies(block.id, *default);
                } else {
                    let dl = self.edge_target(block.id, *default);
                    self.jmp(&dl);
                }
            }
            Terminator::Ret(v) => {
                self.emit_return_value(*v);
                self.epilogue();
            }
            Terminator::Unreachable => {
                self.emit("ud2", 0, vec![]);
            }
        }
        Ok(())
    }

    // ---- global address ----
    fn load_global_addr(&mut self, name: &str, add: i64, dst: Reg) {
        let local = self.ctx.defined_local(name);
        // Offsets outside i32 range cannot be a PC32 addend (linker
        // truncation error): materialize the base, then add the wrapped
        // 64-bit offset at runtime (movabs + add), matching C's
        // modulo-2^64 pointer arithmetic for absurd indices.
        let big = self.is64 && (add < i32::MIN as i64 || add > i32::MAX as i64);
        if self.is64 {
            if self.ctx.opts.pic && !local {
                self.emit("mov", 8, vec![mem_sym(Some(Reg::RIP), name, 0, RelocHint::GotPcRel), Operand::Reg(dst)]);
            } else if big {
                // Let the linker fold symbol+addend modulo 2^64. The sum may
                // be a small constant (e.g. _text - __START_KERNEL_map on a
                // kernel link) even when the addend alone exceeds i32.
                self.emit("mov", 8, vec![Operand::ImmSym(name.to_string(), add, RelocHint::None), Operand::Reg(dst)]);
                return;
            } else {
                self.emit("lea", 8, vec![mem_sym(Some(Reg::RIP), name, add, RelocHint::PcRel), Operand::Reg(dst)]);
                return;
            }
        } else {
            if self.ctx.opts.pic && !local {
                self.emit("mov", 4, vec![mem_sym(Some(Reg::RBX), name, 0, RelocHint::GotPcRel), Operand::Reg(dst)]);
            } else {
                self.emit("mov", 4, vec![Operand::ImmSym(name.to_string(), add, RelocHint::None), Operand::Reg(dst)]);
                return;
            }
        }
        if add != 0 {
            if big {
                let scratch = if dst == Reg::RCX { Reg::RDX } else { Reg::RCX };
                self.load_imm(scratch, add as i128, 8);
                self.emit("add", 8, vec![Operand::Reg(scratch), Operand::Reg(dst)]);
            } else {
                self.emit("add", self.ptr_sz as u8, vec![Operand::Imm(add), Operand::Reg(dst)]);
            }
        }
    }

    // ---- instruction dispatch ----
    fn gen_instr(&mut self, ins: &Instr) -> Result<(), String> {
        let id = ins.id;
        if self.fold_ptr_ids.contains(&id.0) {
            return Ok(());
        }
        match &ins.kind {
            InstrKind::ConstInt(v) => {
                if !self.is64 && ty_size(&ins.ty, self.ctx.model, self.ctx.structs) == 8 {
                    self.emit("mov", 4, vec![Operand::Imm(trunc_imm(*v, 4)), self.home_off_op(id, 0)]);
                    self.emit("mov", 4, vec![Operand::Imm(trunc_imm(*v >> 32, 4)), self.home_off_op(id, 4)]);
                } else if self.is64 && ty_size(&ins.ty, self.ctx.model, self.ctx.structs) == 16 && ins.ty.is_integer() {
                    // __int128 constants: materialize both qwords.
                    self.load_imm(Reg::RAX, *v, 8);
                    self.store_val(id, Reg::RAX, 8);
                    self.load_imm(Reg::RAX, *v >> 64, 8);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 8)]);
                } else {
                    let w = opsize_ty(&ins.ty, self.ctx.model, self.ctx.structs);
                    if w <= 4 {
                        if w == 4 && *v == 0 {
                            self.emit("xor", 4, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                            self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_op(id)]);
                        } else {
                            self.emit("mov", w, vec![Operand::Imm(trunc_imm(*v, w)), self.home_op(id)]);
                        }
                    } else {
                        self.load_imm(Reg::RAX, *v, w);
                        self.store_val(id, Reg::RAX, w);
                    }
                }
            }
            InstrKind::ConstFloat(f) => {
                match float_bits(&ins.ty) {
                    Some(32) => {
                        let bits = (*f as f32).to_bits();
                        self.emit("mov", 4, vec![Operand::Imm(bits as i32 as i64), Operand::Reg(Reg::RAX)]);
                        self.emit("movd", 0, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM0)]);
                        self.store_float_val(id, Reg::XMM0);
                    }
                    Some(80) => {
                        // Store the 10-byte x87 encoding (same bytes
                        // emit_const uses for static initializers), then
                        // zero-fill the rest of the home slot.
                        let bytes = f64_to_x80(*f);
                        let mut off = 0usize;
                        while off < 10 {
                            let w = if off + 4 <= 10 { 4 } else { 2 };
                            let mut v: u32 = 0;
                            for i in 0..w { v |= (bytes[off + i] as u32) << (8 * i); }
                            self.emit("mov", w as u8, vec![Operand::Imm(v as i32 as i64), self.home_off_op(id, off as i64)]);
                            off += w;
                        }
                        self.emit("xor", self.ptr_sz as u8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                        let sz = ty_size(&ins.ty, self.ctx.model, self.ctx.structs);
                        let mut off = 10usize;
                        while off < sz { let w = if sz - off >= self.ptr_sz { self.ptr_sz } else { sz - off }; self.emit("mov", w as u8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, off as i64)]); off += w; }
                    }
                    _ => {
                        let bits = f.to_bits();
                        if self.is64 {
                            self.load_imm(Reg::RAX, bits as u64 as i128, 8);
                            self.emit("movq", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM0)]);
                            self.store_float_val(id, Reg::XMM0);
                        } else {
                            self.emit("mov", 4, vec![Operand::Imm(bits as u32 as i32 as i64), self.home_op(id)]);
                            self.emit("mov", 4, vec![Operand::Imm((bits >> 32) as u32 as i32 as i64), self.home_off_op(id, 4)]);
                        }
                    }
                }
            }
            InstrKind::ConstGlobal(name, add) => {
                // @builtin.* pseudo-callees are intercepted in gen_call and
                // never materialized; emitting the lea would create an
                // undefined-reference reloc to a nonexistent symbol.
                if name.starts_with("@builtin.") { return Ok(()); }
                self.load_global_addr(name, *add, Reg::RAX);
                self.store_val(id, Reg::RAX, self.ptr_sz as u8);
            }
            InstrKind::ConstReg(name) => {
                let r = Reg::from_name(name).unwrap_or(Reg::RAX);
                let w = opsize_ty(&ins.ty, self.ctx.model, self.ctx.structs);
                self.emit("mov", w, vec![Operand::Reg(r), Operand::Reg(Reg::RAX)]);
                self.store_val(id, Reg::RAX, w);
            }
            InstrKind::ConstBlockAddr(fname, label) => {
                let lbl = resolve_block_addr(self.ctx.funcs, fname, label);
                if self.is64 {
                    self.emit("lea", 8, vec![mem_sym(Some(Reg::RIP), &lbl, 0, RelocHint::PcRel), Operand::Reg(Reg::RAX)]);
                } else {
                    self.emit("mov", 4, vec![Operand::ImmSym(lbl, 0, RelocHint::None), Operand::Reg(Reg::RAX)]);
                }
                self.store_val(id, Reg::RAX, self.ptr_sz as u8);
            }
            InstrKind::Undef => self.zero_val(id),
            InstrKind::BinOp(op, a, b) => self.gen_binop(*op, *a, *b, id, &ins.ty.clone()),
            InstrKind::UnOp(op, a) => self.gen_unop(*op, *a, id, &ins.ty.clone()),
            InstrKind::Cast(kind, a) => self.gen_cast(*kind, *a, id, &ins.ty.clone()),
            InstrKind::Load { ptr } => self.load_from_ptr_val(*ptr, id),
            InstrKind::Store { ptr, val } => self.store_to_ptr_val(*ptr, *val),
            InstrKind::PtrAdd(a, b) => {
                let pw = self.ptr_sz as u8;
                if let Some(imm) = self.const_imm(*b, pw).filter(|v| self.imm_fits(*v, pw)) {
                    self.load_val(*a, Reg::RAX, pw);
                    self.emit("add", pw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
                } else if let Some(mem_b) = self.mem_operand_for_binop(*b, pw) {
                    self.load_val(*a, Reg::RAX, pw);
                    self.emit("add", pw, vec![mem_b, Operand::Reg(Reg::RAX)]);
                } else if let Some(mem_a) = self.mem_operand_for_binop(*a, pw) {
                    self.load_val(*b, Reg::RAX, pw);
                    self.emit("add", pw, vec![mem_a, Operand::Reg(Reg::RAX)]);
                } else {
                    self.load_val(*a, Reg::RAX, pw);
                    self.load_val(*b, Reg::RCX, pw);
                    self.emit("add", pw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                }
                self.store_val(id, Reg::RAX, pw);
            }
            InstrKind::Call { callee, args, sizes, tail: _, chain } => self.gen_call(ins, *callee, args, sizes, *chain)?,
            InstrKind::Phi { .. } => {}
            InstrKind::Alloca { count } => self.gen_alloca(id, &ins.ty.clone(), *count),
            InstrKind::Select { cond, a, b } => {
                let else_lbl = self.new_label("sel");
                let end_lbl = self.new_label("selend");
                self.test_val_flags(*cond);
                self.jcc("je", &else_lbl);
                self.copy_val(*a, id);
                self.jmp(&end_lbl);
                self.items.push(AsmItem::Label(else_lbl));
                self.copy_val(*b, id);
                self.items.push(AsmItem::Label(end_lbl));
            }
            InstrKind::VaStart { ap, last_param } => self.gen_vastart(*ap, *last_param),
            InstrKind::VaCopy { dst, src } => {
                self.load_val(*src, Reg::RAX, self.ptr_sz as u8);
                self.load_val(*dst, Reg::RCX, self.ptr_sz as u8);
                let total = if self.is64 { 24 } else { 4 };
                for (off, w) in chunks_of(total, self.ptr_sz) {
                    self.emit("mov", w, vec![mem_reg(Reg::RAX, off), Operand::Reg(Reg::RDX)]);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RDX), mem_reg(Reg::RCX, off)]);
                }
            }
            InstrKind::VaEnd { .. } => {}
            InstrKind::VaArg { ap, size } => self.gen_vaarg(*ap, id, &ins.ty.clone(), *size),
            InstrKind::SaveRsp { slot } => {
                let pw = self.ptr_sz as u8;
                self.load_val(*slot, Reg::RAX, pw);
                self.emit("mov", pw, vec![Operand::Reg(Reg::RSP), mem_reg(Reg::RAX, 0)]);
            }
            InstrKind::RestoreRsp { slot } => {
                let pw = self.ptr_sz as u8;
                self.load_val(*slot, Reg::RAX, pw);
                self.emit("mov", pw, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RCX)]);
                if self.is64 {
                    self.emit("test", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                } else {
                    self.emit("test", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                }
                let done = self.new_label("rspok");
                self.jcc("jz", &done);
                self.emit("mov", pw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RSP)]);
                self.items.push(AsmItem::Label(done));
            }
            InstrKind::AggCopyFromValue { dst, src, size } => {
                // dst: pointer value; src: aggregate value (home holds bytes)
                self.load_val(*dst, Reg::RDI, self.ptr_sz as u8);
                self.emit("lea", 8, vec![self.home_op(*src), Operand::Reg(Reg::RAX)]);
                match size {
                    Some(sv) => self.load_val(*sv, Reg::R11, 8),
                    None => {
                        let sz = ty_size(&ins.ty, self.ctx.model, self.ctx.structs);
                        self.load_imm(Reg::R11, sz as i128, 8);
                    }
                }
                let loop_lbl = self.new_label("aggcpy");
                let done_lbl = self.new_label("aggcpyend");
                self.items.push(AsmItem::Label(loop_lbl.clone()));
                self.emit("test", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::R11)]);
                self.jcc("jz", &done_lbl);
                self.emit("mov", 1, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RDX)]);
                self.emit("mov", 1, vec![Operand::Reg(Reg::RDX), mem_reg(Reg::RDI, 0)]);
                self.emit("inc", 8, vec![Operand::Reg(Reg::RAX)]);
                self.emit("inc", 8, vec![Operand::Reg(Reg::RDI)]);
                self.emit("dec", 8, vec![Operand::Reg(Reg::R11)]);
                self.jmp(&loop_lbl);
                self.items.push(AsmItem::Label(done_lbl));
            }
            InstrKind::AtomicLoad { ptr, order } => {
                let w = opsize_ty(&ins.ty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                self.load_val(*ptr, Reg::RAX, self.ptr_sz as u8);
                self.emit("mov", w, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RCX)]);
                self.store_val(id, Reg::RCX, w);
                if *order == AtomicOrder::SeqCst { self.emit("mfence", 0, vec![]); }
            }
            InstrKind::AtomicStore { ptr, val, order } => {
                let w = opsize_ty(&self.val_ty_of(*val), self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                if *order == AtomicOrder::SeqCst {
                    self.load_val(*val, Reg::RAX, w);
                    self.load_val(*ptr, Reg::RCX, self.ptr_sz as u8);
                    self.emitp("xchg", vec!["lock".to_string()], w, vec![Operand::Reg(Reg::RAX), mem_reg(Reg::RCX, 0)]);
                } else {
                    self.load_val(*val, Reg::RCX, w);
                    self.load_val(*ptr, Reg::RAX, self.ptr_sz as u8);
                    self.emit("mov", w, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, 0)]);
                }
            }
            InstrKind::AtomicRmw { op, ptr, val, order: _ } => self.gen_atomic_rmw(*op, *ptr, *val, id, &ins.ty.clone()),
            InstrKind::AtomicCmpXchg { ptr, expected_ptr, new_val, order: _ } => self.gen_atomic_cmpxchg(*ptr, *expected_ptr, *new_val, id, &ins.ty.clone()),
            InstrKind::Fence { order } => {
                match order {
                    AtomicOrder::SeqCst | AtomicOrder::AcqRel => self.emit("mfence", 0, vec![]),
                    AtomicOrder::Acquire => self.emit("lfence", 0, vec![]),
                    AtomicOrder::Release => self.emit("sfence", 0, vec![]),
                    AtomicOrder::Relaxed => {}
                }
            }
            InstrKind::InlineAsm { template, outputs, inputs, clobbers, volatile_: _, targets } => {
                self.gen_inline_asm(template, outputs, inputs, clobbers, targets);
            }
        }
        Ok(())
    }

    fn gen_alloca(&mut self, id: ValueId, rty: &Type, count: Option<ValueId>) {
        let pw = self.ptr_sz as u8;
        match count {
            None => {
                // Static allocas in non-entry blocks were already materialized
                // by the prologue (required for declarations skipped by
                // goto/switch). Entry-block allocas emit their address here.
                let in_entry = self.instr_pos.get(&id.0).map(|&(bi, _)| bi == 0).unwrap_or(true);
                if self.alloca_storage.contains_key(&id.0) && !in_entry {
                    return;
                }
                if let Some(disp) = self.alloca_storage.get(&id.0).copied() {
                    self.emit("lea", pw, vec![mem_rbp(disp), Operand::Reg(Reg::RAX)]);
                } else {
                    self.emit("lea", pw, vec![self.home_op(id), Operand::Reg(Reg::RAX)]);
                }
                self.store_val(id, Reg::RAX, pw);
            }
            Some(cnt) => {
                let elem = alloca_elem_ty(rty);
                let esz = ty_size(&elem, self.ctx.model, self.ctx.structs).max(1);
                self.load_val(cnt, Reg::RAX, pw);
                self.load_imm(Reg::RCX, esz as i128, pw);
                self.emit("imul", pw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                self.emit("add", pw, vec![Operand::Imm(15), Operand::Reg(Reg::RAX)]);
                self.emit("and", pw, vec![Operand::Imm(-16), Operand::Reg(Reg::RAX)]);
                self.emit("sub", pw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RSP)]);
                self.mov_rr(Reg::RAX, Reg::RSP, pw);
                self.store_val(id, Reg::RAX, pw);
            }
        }
    }

    fn gen_binop(&mut self, op: BinOp, a: ValueId, b: ValueId, id: ValueId, rty: &Type) {
        let aty = self.val_ty_of(a);
        let bty = self.val_ty_of(b);
        // 80-bit long double is not covered by is_float_scalar (32/64 only)
        // and must not fall into integer paths keyed on 16-byte size.
        if float_bits(rty) == Some(80) || float_bits(&aty) == Some(80) || float_bits(&bty) == Some(80) {
            self.gen_ld_binop(op, a, b, id, rty);
            return;
        }
        if is_float_scalar(rty) || is_float_scalar(&aty) {
            self.gen_float_binop(op, a, b, id, rty, &aty);
            return;
        }
        let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs);
        let rsize = ty_size(rty, self.ctx.model, self.ctx.structs);
        let a_signed = signed_of(&aty, self.ctx.structs);
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                if rsize == 16 && (op == BinOp::Add || op == BinOp::Sub) {
                    // __int128 low/high qword pair
                    let mop = if op == BinOp::Add { "add" } else { "sub" };
                    self.emit("mov", 8, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![self.home_op(b), Operand::Reg(Reg::RCX)]);
                    self.emit(mop, 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    self.store_val(id, Reg::RAX, 8);
                    self.emit("mov", 8, vec![self.home_off_op(a, 8), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![self.home_off_op(b, 8), Operand::Reg(Reg::RCX)]);
                    let carry = if op == BinOp::Add { "adc" } else { "sbb" };
                    self.emit(carry, 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 8)]);
                    return;
                }
                if rsize == 16 && op == BinOp::Mul && self.is64 {
                    // Full low-128 product via 64-bit limbs:
                    // rdx:rax = a_lo*b_lo; rdx += a_lo*b_hi + a_hi*b_lo (low halves).
                    self.emit("mov", 8, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![self.home_op(b), Operand::Reg(Reg::RCX)]);
                    self.emit("mul", 8, vec![Operand::Reg(Reg::RCX)]);
                    self.store_val(id, Reg::RAX, 8);
                    // rdx += a_lo * b_hi
                    self.emit("mov", 8, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![self.home_off_op(b, 8), Operand::Reg(Reg::RCX)]);
                    self.emit("imul", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    self.emit("add", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RDX)]);
                    // rdx += a_hi * b_lo
                    self.emit("mov", 8, vec![self.home_off_op(a, 8), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![self.home_op(b), Operand::Reg(Reg::RCX)]);
                    self.emit("imul", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    self.emit("add", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RDX)]);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RDX), self.home_off_op(id, 8)]);
                    return;
                }
                if rsize == 16 && matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor) && self.is64 {
                    let mop = match op { BinOp::BitAnd => "and", BinOp::BitOr => "or", _ => "xor" };
                    for chunk in [0i64, 8] {
                        self.emit("mov", 8, vec![self.home_off_op(a, chunk), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 8, vec![self.home_off_op(b, chunk), Operand::Reg(Reg::RCX)]);
                        self.emit(mop, 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, chunk)]);
                    }
                    return;
                }
                if !self.is64 && rsize == 8 {
                    if op == BinOp::Mul {
                        // Full 64-bit product from 32-bit limbs:
                        // edx:eax = a_lo*b_lo; edx += a_lo*b_hi + a_hi*b_lo.
                        self.load_val(a, Reg::RAX, 4);
                        self.load_val(b, Reg::RCX, 4);
                        self.emit("mul", 4, vec![Operand::Reg(Reg::RCX)]);
                        self.store_val(id, Reg::RAX, 4);
                        self.emit("mov", 4, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![self.home_off_op(b, 4), Operand::Reg(Reg::RCX)]);
                        self.emit("imul", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit("add", 4, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RDX)]);
                        self.emit("mov", 4, vec![self.home_off_op(a, 4), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![self.home_op(b), Operand::Reg(Reg::RCX)]);
                        self.emit("imul", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit("add", 4, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RDX)]);
                        self.emit("mov", 4, vec![Operand::Reg(Reg::RDX), self.home_off_op(id, 4)]);
                        return;
                    }
                    let mop0 = match op { BinOp::Add => "add", BinOp::Sub => "sub", BinOp::BitAnd => "and", BinOp::BitOr => "or", _ => "xor" };
                    for chunk in [0i64, 4] {
                        self.emit("mov", 4, vec![self.home_off_op(a, chunk), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![self.home_off_op(b, chunk), Operand::Reg(Reg::RCX)]);
                        let mop = if chunk == 4 && op == BinOp::Add { "adc" } else if chunk == 4 && op == BinOp::Sub { "sbb" } else { mop0 };
                        self.emit(mop, 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, chunk)]);
                    }
                    return;
                }
                let mop = match op { BinOp::Add => "add", BinOp::Sub => "sub", BinOp::Mul => "imul", BinOp::BitAnd => "and", BinOp::BitOr => "or", _ => "xor" };
                let cb = self.const_imm(b, rw).filter(|v| self.imm_fits(*v, rw));
                let ca = if op != BinOp::Sub {
                    self.const_imm(a, rw).filter(|v| self.imm_fits(*v, rw))
                } else {
                    None
                };
                if let Some(imm) = cb {
                    self.load_val(a, Reg::RAX, rw);
                    self.emit(mop, rw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
                } else if let Some(imm) = ca {
                    self.load_val(b, Reg::RAX, rw);
                    self.emit(mop, rw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
                } else if let Some(mem_b) = self.mem_operand_for_binop(b, rw) {
                    self.load_val(a, Reg::RAX, rw);
                    self.emit(mop, rw, vec![mem_b, Operand::Reg(Reg::RAX)]);
                } else if op != BinOp::Sub {
                    if let Some(mem_a) = self.mem_operand_for_binop(a, rw) {
                        self.load_val(b, Reg::RAX, rw);
                        self.emit(mop, rw, vec![mem_a, Operand::Reg(Reg::RAX)]);
                    } else {
                        self.load_val(a, Reg::RAX, rw);
                        self.load_val(b, Reg::RCX, rw);
                        self.emit(mop, rw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    }
                } else {
                    self.load_val(a, Reg::RAX, rw);
                    self.load_val(b, Reg::RCX, rw);
                    self.emit(mop, rw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                }
                self.store_val(id, Reg::RAX, rw);
            }
            BinOp::Shl | BinOp::Shr => {
                if rsize == 16 && self.is64 {
                    // Full 128-bit shift: rax=a_lo, rsi=a_hi, rcx=count.
                    self.emit("mov", 8, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![self.home_off_op(a, 8), Operand::Reg(Reg::RSI)]);
                    self.load_val(b, Reg::RCX, opsize_ty(&bty, self.ctx.model, self.ctx.structs));
                    let big = self.new_label("sh128big");
                    let end = self.new_label("sh128end");
                    self.emit("cmp", 8, vec![Operand::Imm(64), Operand::Reg(Reg::RCX)]);
                    self.jcc("jae", &big);
                    if op == BinOp::Shl {
                        let done = self.new_label("sh128done");
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::R10)]);
                        self.emit("shl", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.store_val(id, Reg::RAX, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RSI), Operand::Reg(Reg::RDX)]);
                        self.emit("shl", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RDX)]);
                        self.emit("test", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                        self.jcc("je", &done);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::R11)]);
                        self.emit("mov", 4, vec![Operand::Imm(64), Operand::Reg(Reg::RCX)]);
                        self.emit("sub", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::RCX)]);
                        self.emit("shr", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::R10)]);
                        self.emit("or", 8, vec![Operand::Reg(Reg::R10), Operand::Reg(Reg::RDX)]);
                        self.items.push(AsmItem::Label(done));
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RDX), self.home_off_op(id, 8)]);
                    } else {
                        let done = self.new_label("sh128done");
                        let mop = if a_signed { "sar" } else { "shr" };
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RDX)]);
                        self.emit("shr", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RDX)]);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RSI), Operand::Reg(Reg::R10)]);
                        self.emit(mop, 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::R10)]);
                        self.emit("test", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                        self.jcc("je", &done);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::R11)]);
                        self.emit("mov", 4, vec![Operand::Imm(64), Operand::Reg(Reg::RCX)]);
                        self.emit("sub", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::RCX)]);
                        self.emit("shl", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RSI)]);
                        self.emit("or", 8, vec![Operand::Reg(Reg::RSI), Operand::Reg(Reg::RDX)]);
                        self.items.push(AsmItem::Label(done));
                        self.store_val(id, Reg::RDX, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::R10), self.home_off_op(id, 8)]);
                    }
                    self.jmp(&end);
                    self.items.push(AsmItem::Label(big));
                    let zero = self.new_label("sh128zero");
                    self.emit("cmp", 8, vec![Operand::Imm(128), Operand::Reg(Reg::RCX)]);
                    self.jcc("jae", &zero);
                    self.emit("sub", 8, vec![Operand::Imm(64), Operand::Reg(Reg::RCX)]);
                    if op == BinOp::Shl {
                        self.emit("shl", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RDX)]);
                        self.emit("xor", 4, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                        self.store_val(id, Reg::RAX, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RDX), self.home_off_op(id, 8)]);
                    } else if a_signed {
                        self.emit("sar", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RSI)]);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RSI), Operand::Reg(Reg::RAX)]);
                        self.store_val(id, Reg::RAX, 8);
                        self.emit("sar", 8, vec![Operand::Imm(63), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 8)]);
                    } else {
                        self.emit("shr", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RSI)]);
                        self.store_val(id, Reg::RSI, 8);
                        self.emit("xor", 4, vec![Operand::Reg(Reg::RSI), Operand::Reg(Reg::RSI)]);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RSI), self.home_off_op(id, 8)]);
                    }
                    self.jmp(&end);
                    self.items.push(AsmItem::Label(zero));
                    if op == BinOp::Shr && a_signed {
                        // all bits = sign of a_hi
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RSI), Operand::Reg(Reg::RAX)]);
                        self.emit("sar", 8, vec![Operand::Imm(63), Operand::Reg(Reg::RAX)]);
                        self.store_val(id, Reg::RAX, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 8)]);
                    } else {
                        self.emit("xor", 4, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                        self.store_val(id, Reg::RAX, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 8)]);
                    }
                    self.items.push(AsmItem::Label(end));
                    return;
                }
                if !self.is64 && rsize == 8 {
                    self.load_val(a, Reg::RAX, 4);
                    self.load_val(b, Reg::RCX, 4);
                    let mop = if op == BinOp::Shl { "shl" } else if a_signed { "sar" } else { "shr" };
                    // shift amount is in %cl; truncate to low 32 bits (64-bit i386 shifts approximate)
                    self.emit(mop, 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    self.store_val(id, Reg::RAX, 4);
                    return;
                }
                let bsz = opsize_ty(&bty, self.ctx.model, self.ctx.structs);
                let mop = if op == BinOp::Shl { "shl" } else if a_signed { "sar" } else { "shr" };
                if let Some(imm) = self.const_imm(b, bsz.min(rw)) {
                    self.load_val(a, Reg::RAX, rw);
                    self.emit(mop, rw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
                } else {
                    self.load_val(a, Reg::RAX, rw);
                    self.load_val(b, Reg::RCX, bsz);
                    self.emit(mop, rw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                }
                self.store_val(id, Reg::RAX, rw);
            }
            BinOp::Div | BinOp::Mod => {
                self.gen_divmod(op, a, b, id, rty, a_signed);
            }
            BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne => {
                // Wide compares (i686 long long, x86-64 __int128): compare the
                // high chunk first, then the low chunk if they tie. Keyed on
                // OPERAND size: the result type here is int, so rsize (result
                // size) would never select the wide path.
                let asize = ty_size(&aty, self.ctx.model, self.ctx.structs);
                let bsize = ty_size(&bty, self.ctx.model, self.ctx.structs);
                let wide = (self.is64 && asize == 16 && bsize == 16) || (!self.is64 && asize == 8 && bsize == 8);
                if wide {
                    let chunkw = self.ptr_sz as u8;
                    let hi_off = self.ptr_sz as i64;
                    let cc = match (op, a_signed) {
                        (BinOp::Lt, true) => "setl", (BinOp::Lt, false) => "setb",
                        (BinOp::Gt, true) => "setg", (BinOp::Gt, false) => "seta",
                        (BinOp::Le, true) => "setle", (BinOp::Le, false) => "setbe",
                        (BinOp::Ge, true) => "setge", (BinOp::Ge, false) => "setae",
                        (BinOp::Eq, _) => "sete", _ => "setne",
                    };
                    let done = self.new_label("cmpdone");
                    self.emit("xor", 4, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::RDX)]);
                    self.emit("mov", chunkw, vec![self.home_off_op(a, hi_off), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", chunkw, vec![self.home_off_op(b, hi_off), Operand::Reg(Reg::RCX)]);
                    self.emit("cmp", chunkw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    if matches!(op, BinOp::Eq | BinOp::Ne) {
                        let noteq = self.new_label("cmpnoteq");
                        // hi differs -> result is (op == Ne)
                        self.jcc("jne", &noteq);
                        self.emit("mov", chunkw, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", chunkw, vec![self.home_op(b), Operand::Reg(Reg::RCX)]);
                        self.emit("cmp", chunkw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit(cc, 1, vec![Operand::Reg(Reg::RDX)]);
                        self.jmp(&done);
                        self.items.push(AsmItem::Label(noteq));
                        if op == BinOp::Ne {
                            self.emit("mov", 4, vec![Operand::Imm(1), Operand::Reg(Reg::RDX)]);
                        }
                        self.items.push(AsmItem::Label(done));
                    } else {
                        // High chunks tie: the low chunk decides the order as
                        // an UNSIGNED quantity for both signed and unsigned
                        // comparisons (signed setcc on the low dword is wrong
                        // when its sign bit differs).
                        let cc_lo = match op {
                            BinOp::Lt => "setb", BinOp::Gt => "seta",
                            BinOp::Le => "setbe", BinOp::Ge => "setae",
                            _ => cc,
                        };
                        let sethi = self.new_label("cmpsethi");
                        self.jcc("jne", &sethi);
                        self.emit("mov", chunkw, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", chunkw, vec![self.home_op(b), Operand::Reg(Reg::RCX)]);
                        self.emit("cmp", chunkw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit(cc_lo, 1, vec![Operand::Reg(Reg::RDX)]);
                        self.jmp(&done);
                        self.items.push(AsmItem::Label(sethi));
                        self.emit(cc, 1, vec![Operand::Reg(Reg::RDX)]);
                        self.items.push(AsmItem::Label(done));
                    }
                    self.store_val(id, Reg::RDX, rw);
                    return;
                }
                let cw: u8 = opsize_ty(&aty, self.ctx.model, self.ctx.structs).max(opsize_ty(&bty, self.ctx.model, self.ctx.structs)).max(4).min(self.ptr_sz as u8);
                self.emit("xor", 4, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::RDX)]);
                let cb = self.const_imm(b, cw).filter(|v| self.imm_fits(*v, cw));
                let ca = if matches!(op, BinOp::Eq | BinOp::Ne) {
                    self.const_imm(a, cw).filter(|v| self.imm_fits(*v, cw))
                } else {
                    None
                };
                if let Some(imm) = cb {
                    self.load_val(a, Reg::RAX, cw);
                    self.emit("cmp", cw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
                } else if let Some(imm) = ca {
                    self.load_val(b, Reg::RAX, cw);
                    self.emit("cmp", cw, vec![Operand::Imm(imm), Operand::Reg(Reg::RAX)]);
                } else if let Some(mem_b) = self.mem_operand_for_binop(b, cw) {
                    self.load_val(a, Reg::RAX, cw);
                    self.emit("cmp", cw, vec![mem_b, Operand::Reg(Reg::RAX)]);
                } else if matches!(op, BinOp::Eq | BinOp::Ne) {
                    if let Some(mem_a) = self.mem_operand_for_binop(a, cw) {
                        self.load_val(b, Reg::RAX, cw);
                        self.emit("cmp", cw, vec![mem_a, Operand::Reg(Reg::RAX)]);
                    } else {
                        self.load_val(a, Reg::RAX, cw);
                        self.load_val(b, Reg::RCX, cw);
                        self.emit("cmp", cw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                    }
                } else {
                    self.load_val(a, Reg::RAX, cw);
                    self.load_val(b, Reg::RCX, cw);
                    self.emit("cmp", cw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                }
                let cc = match (op, a_signed) {
                    (BinOp::Lt, true) => "setl", (BinOp::Lt, false) => "setb",
                    (BinOp::Gt, true) => "setg", (BinOp::Gt, false) => "seta",
                    (BinOp::Le, true) => "setle", (BinOp::Le, false) => "setbe",
                    (BinOp::Ge, true) => "setge", (BinOp::Ge, false) => "setae",
                    (BinOp::Eq, _) => "sete", _ => "setne",
                };
                self.emit(cc, 1, vec![Operand::Reg(Reg::RDX)]);
                self.store_val(id, Reg::RDX, rw);
            }
            BinOp::LogAnd | BinOp::LogOr => {
                self.emit("xor", 4, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::RDX)]);
                self.test_val_flags(a);
                self.emit("setne", 1, vec![Operand::Reg(Reg::RDX)]);
                self.emit("xor", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.test_val_flags(b);
                self.emit("setne", 1, vec![Operand::Reg(Reg::RCX)]);
                let mop = if op == BinOp::LogAnd { "and" } else { "or" };
                self.emit(mop, 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RDX)]);
                self.store_val(id, Reg::RDX, rw);
            }
        }
    }

    fn gen_divmod(&mut self, op: BinOp, a: ValueId, b: ValueId, id: ValueId, rty: &Type, signed: bool) {
        let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs);
        let is_mod = op == BinOp::Mod;
        let rsize = ty_size(rty, self.ctx.model, self.ctx.structs);
        if !self.is64 && rsize == 8 {
            // i386 64-bit division via libgcc helpers
            let helper = match (is_mod, signed) { (false, true) => "__divdi3", (false, false) => "__udivdi3", (true, true) => "__moddi3", _ => "__umoddi3" };
            // push divisor h/l then dividend h/l (last push = first arg low)
            self.emit("push", 4, vec![self.home_off_op(b, 4)]);
            self.emit("push", 4, vec![self.home_off_op(b, 0)]);
            self.emit("push", 4, vec![self.home_off_op(a, 4)]);
            self.emit("push", 4, vec![self.home_off_op(a, 0)]);
            self.emit("call", 0, vec![Operand::Sym(helper.to_string(), 0, RelocHint::PcRel)]);
            self.emit("add", 4, vec![Operand::Imm(16), Operand::Reg(Reg::RSP)]);
            self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_op(id)]);
            self.emit("mov", 4, vec![Operand::Reg(Reg::RDX), self.home_off_op(id, 4)]);
            return;
        }
        if self.is64 && rw == 8 {
            self.load_val(a, Reg::RAX, 8);
            self.load_val(b, Reg::RSI, 8);
            if signed {
                self.emit("cqo", 0, vec![]);
                self.emit("idiv", 8, vec![Operand::Reg(Reg::RSI)]);
            } else {
                self.emit("xor", 8, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::RDX)]);
                self.emit("div", 8, vec![Operand::Reg(Reg::RSI)]);
            }
            let src = if is_mod { Reg::RDX } else { Reg::RAX };
            self.store_val(id, src, 8);
            return;
        }
        // 32-bit (promoted) division
        self.load_val(a, Reg::RAX, 4);
        self.load_val(b, Reg::RCX, 4);
        if signed {
            self.emit("cltd", 0, vec![]);
            self.emit("idiv", 4, vec![Operand::Reg(Reg::RCX)]);
        } else {
            self.emit("xor", 4, vec![Operand::Reg(Reg::RDX), Operand::Reg(Reg::RDX)]);
            self.emit("div", 4, vec![Operand::Reg(Reg::RCX)]);
        }
        let src = if is_mod { Reg::RDX } else { Reg::RAX };
        self.store_val(id, src, rw);
    }

    fn gen_ld_binop(&mut self, op: BinOp, a: ValueId, b: ValueId, id: ValueId, rty: &Type) {
        // 80-bit x87 path: values live as 10-byte x87 in the 16-byte homes.
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                // No m80real arithmetic opcodes exist: load b then a and use
                // the register pop forms (st(1) op= st(1) OP st(0), pop).
                self.emit("fldt", 0, vec![self.home_op(b)]);
                self.emit("fldt", 0, vec![self.home_op(a)]);
                let mop = match op { BinOp::Add => "faddp", BinOp::Sub => "fsubp", BinOp::Mul => "fmulp", _ => "fdivp" };
                self.emit(mop, 0, vec![Operand::Reg(Reg::ST1)]);
                self.emit("fstpt", 0, vec![self.home_op(id)]);
            }
            BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne => {
                // Load b first so st(0)=a, st(1)=b; FUCOMIP then sets flags
                // for a vs b exactly like UCOMISD would.
                self.emit("xor", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.emit("fldt", 0, vec![self.home_op(b)]);
                self.emit("fldt", 0, vec![self.home_op(a)]);
                self.emit("fucomip", 0, vec![Operand::Reg(Reg::ST1)]);
                let unord = self.new_label("ldfunord");
                let done = self.new_label("ldfdone");
                self.jcc("jp", &unord);
                let cc = match op { BinOp::Lt => "setb", BinOp::Gt => "seta", BinOp::Le => "setbe", BinOp::Ge => "setae", BinOp::Eq => "sete", _ => "setne" };
                self.emit(cc, 1, vec![Operand::Reg(Reg::RCX)]);
                let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs);
                self.store_val(id, Reg::RCX, rw);
                self.emit("fstp", 0, vec![Operand::Reg(Reg::ST0)]);
                self.emit("fstp", 0, vec![Operand::Reg(Reg::ST0)]);
                self.jmp(&done);
                self.items.push(AsmItem::Label(unord));
                let v: i64 = if op == BinOp::Ne { 1 } else { 0 };
                self.emit("mov", 4, vec![Operand::Imm(v), Operand::Reg(Reg::RCX)]);
                self.store_val(id, Reg::RCX, rw);
                self.emit("fstp", 0, vec![Operand::Reg(Reg::ST0)]);
                self.emit("fstp", 0, vec![Operand::Reg(Reg::ST0)]);
                self.items.push(AsmItem::Label(done));
            }
            _ => self.copy_val(a, id),
        }
    }

    fn gen_float_binop(&mut self, op: BinOp, a: ValueId, b: ValueId, id: ValueId, rty: &Type, aty: &Type) {
        if float_bits(rty) == Some(80) || float_bits(aty) == Some(80) {
            self.gen_ld_binop(op, a, b, id, rty);
            return;
        }
        let is32 = float_bits(rty) == Some(32) || float_bits(aty) == Some(32);
        let (addop, subop) = if is32 { ("addss", "subss") } else { ("addsd", "subsd") };
        let (mulop, divop) = if is32 { ("mulss", "mulss") } else { ("mulsd", "divsd") };
        let _ = divop;
        let mulop2 = if is32 { "mulss" } else { "mulsd" };
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                self.load_float_val(a, Reg::XMM0);
                self.load_float_val(b, Reg::XMM1);
                let mop = match op { BinOp::Add => addop, BinOp::Sub => subop, BinOp::Mul => mulop2, _ => if is32 { "divss" } else { "divsd" } };
                let _ = mulop;
                self.emit(mop, 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM0)]);
                self.store_float_val(id, Reg::XMM0);
            }
            BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne => {
                self.load_float_val(a, Reg::XMM0);
                self.load_float_val(b, Reg::XMM1);
                let uop = if is32 { "ucomiss" } else { "ucomisd" };
                self.emit("xor", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.emit(uop, 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM0)]);
                let unord = self.new_label("funord");
                let done = self.new_label("fdone");
                self.jcc("jp", &unord);
                let cc = match op { BinOp::Lt => "setb", BinOp::Gt => "seta", BinOp::Le => "setbe", BinOp::Ge => "setae", BinOp::Eq => "sete", _ => "setne" };
                self.emit(cc, 1, vec![Operand::Reg(Reg::RCX)]);
                let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs);
                self.store_val(id, Reg::RCX, rw);
                self.jmp(&done);
                self.items.push(AsmItem::Label(unord));
                let v: i64 = if op == BinOp::Ne { 1 } else { 0 };
                self.emit("mov", 4, vec![Operand::Imm(v), Operand::Reg(Reg::RCX)]);
                self.store_val(id, Reg::RCX, rw);
                self.items.push(AsmItem::Label(done));
            }
            _ => {
                self.load_float_val(a, Reg::XMM0);
                self.store_float_val(id, Reg::XMM0);
            }
        }
    }

    fn gen_unop(&mut self, op: UnOp, a: ValueId, id: ValueId, rty: &Type) {
        let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs);
        match op {
            UnOp::Neg => {
                if float_bits(rty) == Some(80) {
                    self.emit("fldt", 0, vec![self.home_op(a)]);
                    self.emit("fchs", 0, vec![]);
                    self.emit("fstpt", 0, vec![self.home_op(id)]);
                } else if is_float_scalar(rty) {
                    self.load_float_val(a, Reg::XMM0);
                    let bits: i128 = if float_bits(rty) == Some(32) { 0x8000_0000u64 as i128 } else { (0x8000_0000_0000_0000u64) as i128 };
                    self.load_imm(Reg::RAX, bits, 8);
                    if float_bits(rty) == Some(32) {
                        self.emit("movd", 0, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM1)]);
                        self.emit("xorps", 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM0)]);
                    } else {
                        self.emit("movq", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM1)]);
                        self.emit("xorpd", 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM0)]);
                    }
                    self.store_float_val(id, Reg::XMM0);
                } else if rty.is_integer() && ty_size(rty, self.ctx.model, self.ctx.structs) > self.ptr_sz {
                    // Wide negate: negate all chunks descending (lo last),
                    // then propagate the lo chunk's borrow upward with sbb.
                    let pw = self.ptr_sz as u8;
                    let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
                    let chunks = chunks_of(sz, self.ptr_sz);
                    for (off, w) in chunks.iter().rev().skip(1) {
                        self.emit("mov", *w, vec![self.home_off_op(a, *off), Operand::Reg(Reg::RAX)]);
                        self.emit("neg", *w, vec![Operand::Reg(Reg::RAX)]);
                        self.emit("mov", *w, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, *off)]);
                    }
                    self.emit("mov", pw, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.emit("neg", pw, vec![Operand::Reg(Reg::RAX)]);
                    self.emit("mov", pw, vec![Operand::Reg(Reg::RAX), self.home_op(id)]);
                    for (off, w) in chunks.iter().skip(1) {
                        self.emit("sbb", *w, vec![Operand::Imm(0), self.home_off_op(id, *off)]);
                    }
                } else if !self.is64 && ty_size(rty, self.ctx.model, self.ctx.structs) == 8 {
                    self.emit("mov", 4, vec![self.home_off_op(a, 4), Operand::Reg(Reg::RCX)]);
                    self.emit("neg", 4, vec![Operand::Reg(Reg::RCX)]);
                    self.emit("mov", 4, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.emit("neg", 4, vec![Operand::Reg(Reg::RAX)]);
                    self.emit("sbb", 4, vec![Operand::Imm(0), Operand::Reg(Reg::RCX)]);
                    self.store_val(id, Reg::RAX, 4);
                    self.emit("mov", 4, vec![Operand::Reg(Reg::RCX), self.home_off_op(id, 4)]);
                } else {
                    self.load_val(a, Reg::RAX, rw);
                    self.emit("neg", rw, vec![Operand::Reg(Reg::RAX)]);
                    self.store_val(id, Reg::RAX, rw);
                }
            }
            UnOp::Pos => self.copy_val(a, id),
            UnOp::Not => {
                self.emit("xor", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.test_val_flags(a);
                self.emit("sete", 1, vec![Operand::Reg(Reg::RCX)]);
                self.store_val(id, Reg::RCX, rw);
            }
            UnOp::BitNot => {
                if rty.is_integer() && ty_size(rty, self.ctx.model, self.ctx.structs) > self.ptr_sz {
                    let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
                    for (off, w) in chunks_of(sz, self.ptr_sz) {
                        self.emit("mov", w, vec![self.home_off_op(a, off), Operand::Reg(Reg::RAX)]);
                        self.emit("not", w, vec![Operand::Reg(Reg::RAX)]);
                        self.emit("mov", w, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, off)]);
                    }
                } else if !self.is64 && ty_size(rty, self.ctx.model, self.ctx.structs) == 8 {
                    for off in [0i64, 4] {
                        self.emit("mov", 4, vec![self.home_off_op(a, off), Operand::Reg(Reg::RAX)]);
                        self.emit("not", 4, vec![Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, off)]);
                    }
                } else {
                    self.load_val(a, Reg::RAX, rw);
                    self.emit("not", rw, vec![Operand::Reg(Reg::RAX)]);
                    self.store_val(id, Reg::RAX, rw);
                }
            }
            UnOp::Deref => self.load_from_ptr_val(a, id),
            UnOp::Addr => self.copy_val(a, id),
            UnOp::PreInc | UnOp::PreDec | UnOp::PostInc | UnOp::PostDec => {
                let inc = matches!(op, UnOp::PreInc | UnOp::PostInc);
                let post = matches!(op, UnOp::PostInc | UnOp::PostDec);
                let amount: i128 = if rty.is_pointer() {
                    match &rty.kind { TypeKind::Pointer(p) => ty_size(p, self.ctx.model, self.ctx.structs) as i128, _ => 1 }
                } else { 1 };
                let signed_amt = if inc { amount } else { -amount };
                if is_float_scalar(rty) {
                    self.copy_val(a, id);
                    return;
                }
                self.load_val(a, Reg::RAX, self.ptr_sz as u8);
                self.emit("mov", rw, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RCX)]);
                if post { self.mov_rr(Reg::RDX, Reg::RCX, rw); }
                let mop = if inc { "add" } else { "sub" };
                self.emit(mop, rw, vec![Operand::Imm(signed_amt as i64), Operand::Reg(Reg::RCX)]);
                self.emit("mov", rw, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, 0)]);
                let src = if post { Reg::RDX } else { Reg::RCX };
                self.store_val(id, src, rw);
            }
        }
    }

    fn gen_cast(&mut self, kind: CastKind, a: ValueId, id: ValueId, rty: &Type) {
        let sty = self.val_ty_of(a);
        let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs);
        if !self.is64 && ty_size(rty, self.ctx.model, self.ctx.structs) == 8 && matches!(kind, CastKind::Trunc | CastKind::ExtS | CastKind::ExtU) {
            match kind {
                CastKind::Trunc => {
                    self.emit("mov", 4, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.store_val(id, Reg::RAX, 4);
                    self.emit("mov", 4, vec![self.home_off_op(a, 4), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 4)]);
                }
                CastKind::ExtS => {
                    self.load_val_internal(a, Reg::RAX, 4, Some(true));
                    self.store_val(id, Reg::RAX, 4);
                    self.mov_rr(Reg::RCX, Reg::RAX, 4);
                    self.emit("sar", 4, vec![Operand::Imm(31), Operand::Reg(Reg::RCX)]);
                    self.emit("mov", 4, vec![Operand::Reg(Reg::RCX), self.home_off_op(id, 4)]);
                }
                _ => {
                    self.load_val_internal(a, Reg::RAX, 4, Some(false));
                    self.store_val(id, Reg::RAX, 4);
                    self.emit("xor", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                    self.emit("mov", 4, vec![Operand::Reg(Reg::RCX), self.home_off_op(id, 4)]);
                }
            }
            return;
        }
        if self.is64 && ty_size(rty, self.ctx.model, self.ctx.structs) == 16 && matches!(kind, CastKind::Trunc | CastKind::ExtS | CastKind::ExtU) {
            match kind {
                CastKind::Trunc => {
                    self.emit("mov", 8, vec![self.home_op(a), Operand::Reg(Reg::RAX)]);
                    self.store_val(id, Reg::RAX, 8);
                    self.emit("mov", 8, vec![self.home_off_op(a, 8), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 8)]);
                }
                CastKind::ExtS => {
                    self.load_val_internal(a, Reg::RAX, 8, Some(true));
                    self.store_val(id, Reg::RAX, 8);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RCX)]);
                    self.emit("sar", 8, vec![Operand::Imm(63), Operand::Reg(Reg::RCX)]);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RCX), self.home_off_op(id, 8)]);
                }
                _ => {
                    self.load_val_internal(a, Reg::RAX, 8, Some(false));
                    self.store_val(id, Reg::RAX, 8);
                    self.emit("xor", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                    self.emit("mov", 8, vec![Operand::Reg(Reg::RCX), self.home_off_op(id, 8)]);
                }
            }
            return;
        }
        match kind {
            CastKind::Trunc => {
                self.load_val_trunc(a, Reg::RAX, rw);
                self.store_val(id, Reg::RAX, rw);
            }
            CastKind::ExtS => {
                self.load_val_internal(a, Reg::RAX, rw, Some(true));
                self.store_val(id, Reg::RAX, rw);
            }
            CastKind::ExtU => {
                self.load_val_internal(a, Reg::RAX, rw, Some(false));
                self.store_val(id, Reg::RAX, rw);
            }
            CastKind::FPToInt => {
                let unsigned_tgt = self.is64 && !signed_of(&rty, self.ctx.structs) && rty.is_integer();
                if float_bits(&sty) == Some(80) {
                    // x87: FISTPQ uses the current rounding mode (nearest by
                    // default) but C casts truncate: save CW, set round-to-
                    // zero (bits 10-11 = 11), convert into a stack scratch
                    // (never directly into the result home, whose slot may
                    // be narrower than 8 bytes), restore CW, copy out.
                    let pw = self.ptr_sz as u8;
                    self.emit("sub", pw, vec![Operand::Imm(40), Operand::Reg(Reg::RSP)]);
                    self.emit("fnstcw", 0, vec![mem_reg(Reg::RSP, 16)]);
                    self.emit("mov", 2, vec![mem_reg(Reg::RSP, 16), Operand::Reg(Reg::RAX)]);
                    self.emit("or", 2, vec![Operand::Imm(0x0C00), Operand::Reg(Reg::RAX)]);
                    self.emit("mov", 2, vec![Operand::Reg(Reg::RAX), mem_reg(Reg::RSP, 8)]);
                    self.emit("fldcw", 0, vec![mem_reg(Reg::RSP, 8)]);
                    self.emit("fldt", 0, vec![self.home_op(a)]);
                    self.emit("fistp", 8, vec![mem_reg(Reg::RSP, 0)]);
                    if unsigned_tgt {
                        // Values >= 2^63 fistp to INT64_MIN; redo via
                        // (src - 2^63) fistp then set the top bit.
                        // Materialize 2^63L at [rsp+24] (mantissa 0x80.., exp 0x403E).
                        self.load_imm(Reg::RAX, 0x8000_0000_0000_0000u64 as i128, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), mem_reg(Reg::RSP, 24)]);
                        self.load_imm(Reg::RAX, 0x403E, 4);
                        self.emit("mov", 2, vec![Operand::Reg(Reg::RAX), mem_reg(Reg::RSP, 32)]);
                        self.emit("fldt", 0, vec![mem_reg(Reg::RSP, 24)]);
                        self.emit("fldt", 0, vec![self.home_op(a)]);
                        self.emit("fucomi", 0, vec![Operand::Reg(Reg::ST1)]);
                        let l_cleanup = self.new_label("ld2uclean");
                        let l_end = self.new_label("ld2uend");
                        self.jcc("jb", &l_cleanup);
                        self.emit("fsubp", 0, vec![Operand::Reg(Reg::ST1)]);
                        self.emit("fistp", 8, vec![mem_reg(Reg::RSP, 0)]);
                        self.emit("mov", 8, vec![mem_reg(Reg::RSP, 0), Operand::Reg(Reg::RAX)]);
                        self.load_imm(Reg::RCX, 0x8000_0000_0000_0000u64 as i128, 8);
                        self.emit("xor", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), mem_reg(Reg::RSP, 0)]);
                        self.jmp(&l_end);
                        self.items.push(AsmItem::Label(l_cleanup));
                        self.emit("fstp", 0, vec![Operand::Reg(Reg::ST0)]);
                        self.emit("fstp", 0, vec![Operand::Reg(Reg::ST0)]);
                        self.items.push(AsmItem::Label(l_end));
                    }
                    self.emit("fldcw", 0, vec![mem_reg(Reg::RSP, 16)]);
                    if self.is64 {
                        self.emit("mov", 8, vec![mem_reg(Reg::RSP, 0), Operand::Reg(Reg::RAX)]);
                        self.store_val(id, Reg::RAX, rw);
                    } else {
                        self.emit("mov", 4, vec![mem_reg(Reg::RSP, 0), Operand::Reg(Reg::RAX)]);
                        self.store_val(id, Reg::RAX, rw.min(4));
                        if rw > 4 {
                            self.emit("mov", 4, vec![mem_reg(Reg::RSP, 4), Operand::Reg(Reg::RAX)]);
                            self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 4)]);
                        }
                    }
                    self.emit("add", pw, vec![Operand::Imm(40), Operand::Reg(Reg::RSP)]);
                } else {
                    self.load_float_val(a, Reg::XMM0);
                    let dw: u8 = if rw >= 8 && self.is64 { 8 } else { 4 };
                    let mop = if float_bits(&sty) == Some(32) { "cvttss2si" } else { "cvttsd2si" };
                    if unsigned_tgt {
                        // Convert via signed 64, then fix values >= 2^63 by
                        // biasing: (x - 2^63) cvtt, set top bit. Truncation
                        // to narrower unsigned targets happens at store.
                        self.emit(mop, 8, vec![Operand::Reg(Reg::XMM0), Operand::Reg(Reg::RAX)]);
                        self.load_imm(Reg::RCX, 0x43e0_0000_0000_0000u64 as i128, 8);
                        self.emit("movq", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::XMM1)]);
                        let is32f = float_bits(&sty) == Some(32);
                        if is32f {
                            self.emit("cvtsd2ss", 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM1)]);
                        }
                        let ucmp = if is32f { "ucomiss" } else { "ucomisd" };
                        let sop = if is32f { "subss" } else { "subsd" };
                        self.emit(ucmp, 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM0)]);
                        let done = self.new_label("f2u");
                        self.jcc("jb", &done);
                        self.emit(sop, 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM0)]);
                        self.emit(mop, 8, vec![Operand::Reg(Reg::XMM0), Operand::Reg(Reg::RAX)]);
                        self.load_imm(Reg::RCX, 0x8000_0000_0000_0000u64 as i128, 8);
                        self.emit("xor", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                        self.items.push(AsmItem::Label(done));
                    } else {
                        self.emit(mop, dw, vec![Operand::Reg(Reg::XMM0), Operand::Reg(Reg::RAX)]);
                    }
                    self.store_val(id, Reg::RAX, rw);
                }
            }
            CastKind::IntToFP => {
                if float_bits(rty) == Some(80) {
                    // x87: extend source to 64 bits in RAX, spill into the
                    // result home as scratch, FILDQ then FSTPT back over it.
                    // Unsigned 64-bit sources >= 2^63: FILDQ reads them as
                    // negative; add 2^64 (materialized constant) to fix up.
                    let src_sz80 = opsize_ty(&sty, self.ctx.model, self.ctx.structs);
                    if self.is64 && !signed_of(&sty, self.ctx.structs) && src_sz80 == 8 {
                        self.load_val_trunc(a, Reg::RAX, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_op(id)]);
                        self.emit("fild", 8, vec![self.home_op(id)]);
                        let done = self.new_label("u64ld");
                        self.emit("test", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                        self.jcc("jns", &done);
                        let pw = self.ptr_sz as u8;
                        self.emit("sub", pw, vec![Operand::Imm(16), Operand::Reg(Reg::RSP)]);
                        self.load_imm(Reg::RAX, 0x8000_0000_0000_0000u64 as i128, 8);
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), mem_reg(Reg::RSP, 0)]);
                        self.load_imm(Reg::RAX, 0x403F, 4);
                        self.emit("mov", 2, vec![Operand::Reg(Reg::RAX), mem_reg(Reg::RSP, 8)]);
                        self.emit("fldt", 0, vec![mem_reg(Reg::RSP, 0)]);
                        self.emit("add", pw, vec![Operand::Imm(16), Operand::Reg(Reg::RSP)]);
                        self.emit("faddp", 0, vec![Operand::Reg(Reg::ST1)]);
                        self.items.push(AsmItem::Label(done));
                        self.emit("fstpt", 0, vec![self.home_op(id)]);
                        return;
                    }
                    if self.is64 {
                        self.load_val_internal(a, Reg::RAX, 8, Some(signed_of(&sty, self.ctx.structs)));
                        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_op(id)]);
                    } else {
                        self.load_val_internal(a, Reg::RAX, 4, Some(signed_of(&sty, self.ctx.structs)));
                        self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_op(id)]);
                        self.emit("sar", 4, vec![Operand::Imm(31), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_off_op(id, 4)]);
                    }
                    self.emit("fild", 8, vec![self.home_op(id)]);
                    self.emit("fstpt", 0, vec![self.home_op(id)]);
                    return;
                }
                let is32 = float_bits(rty) == Some(32);
                let mop = if is32 { "cvtsi2ss" } else { "cvtsi2sd" };
                let src_sz = opsize_ty(&sty, self.ctx.model, self.ctx.structs);
                let unsigned64 = self.is64 && !signed_of(&sty, self.ctx.structs) && src_sz == 8;
                let unsigned32 = self.is64 && !signed_of(&sty, self.ctx.structs) && src_sz == 4;
                if unsigned32 {
                    // Zero-extend to 64 bits, then signed-convert (exact for
                    // all u32 values); a 32-bit signed cvtsi2ss would negate
                    // values >= 2^31 (floatunsisf-1.c).
                    self.load_val_trunc(a, Reg::RAX, 4);
                    self.emit(mop, 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM0)]);
                } else if unsigned64 {
                    self.load_val_trunc(a, Reg::RAX, 8);
                    self.emit(mop, 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM0)]);
                    let done = self.new_label("u64fp");
                    self.emit("test", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                    self.jcc("jns", &done);
                    self.load_imm(Reg::RAX, 0x43f0_0000_0000_0000u64 as i128, 8);
                    self.emit("movq", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM1)]);
                    let aop = if is32 { "addss" } else { "addsd" };
                    // convert the 2^64 constant in xmm1 to float32 if needed via cvtsd2ss when is32
                    if is32 {
                        self.emit("cvtsd2ss", 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM1)]);
                    }
                    self.emit(aop, 0, vec![Operand::Reg(Reg::XMM1), Operand::Reg(Reg::XMM0)]);
                    self.items.push(AsmItem::Label(done));
                } else {
                    let dw: u8 = if src_sz < 4 { 4 } else { src_sz.min(self.ptr_sz as u8) };
                    self.load_val_internal(a, Reg::RAX, dw, None);
                    self.emit(mop, dw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM0)]);
                }
                self.store_float_val(id, Reg::XMM0);
            }
            CastKind::FPToFP => {
                let sb = float_bits(&sty).unwrap_or(64);
                let db = float_bits(rty).unwrap_or(64);
                if sb == 80 && db == 80 {
                    self.copy_val(a, id);
                } else if sb == 80 {
                    self.emit("fldt", 0, vec![self.home_op(a)]);
                    self.emit("fstp", if db == 32 { 4 } else { 8 }, vec![self.home_op(id)]);
                } else if db == 80 {
                    self.emit("fld", if sb == 32 { 4 } else { 8 }, vec![self.home_op(a)]);
                    self.emit("fstpt", 0, vec![self.home_op(id)]);
                } else if sb == db {
                    self.load_float_val(a, Reg::XMM0);
                    self.store_float_val(id, Reg::XMM0);
                } else if db == 64 {
                    self.load_float_val(a, Reg::XMM0);
                    self.emit("cvtss2sd", 0, vec![Operand::Reg(Reg::XMM0), Operand::Reg(Reg::XMM1)]);
                    self.emit("movsd", 0, vec![Operand::Reg(Reg::XMM1), self.home_op(id)]);
                } else {
                    self.load_float_val(a, Reg::XMM0);
                    self.emit("cvtsd2ss", 0, vec![Operand::Reg(Reg::XMM0), Operand::Reg(Reg::XMM1)]);
                    self.emit("movss", 0, vec![Operand::Reg(Reg::XMM1), self.home_op(id)]);
                }
            }
            CastKind::BitCast => {
                if is_float_scalar(rty) && is_float_scalar(&sty) {
                    self.copy_val(a, id);
                } else if is_float_scalar(rty) {
                    let w = opsize_ty(&sty, self.ctx.model, self.ctx.structs);
                    self.load_val_trunc(a, Reg::RAX, w);
                    if w == 4 || !self.is64 { self.emit("movd", 0, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM0)]); }
                    else { self.emit("movq", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::XMM0)]); }
                    self.store_float_val(id, Reg::XMM0);
                } else if is_float_scalar(&sty) {
                    self.load_float_val(a, Reg::XMM0);
                    if rw == 4 || !self.is64 { self.emit("movd", 0, vec![Operand::Reg(Reg::XMM0), Operand::Reg(Reg::RAX)]); }
                    else { self.emit("movq", 8, vec![Operand::Reg(Reg::XMM0), Operand::Reg(Reg::RAX)]); }
                    self.store_val(id, Reg::RAX, rw);
                } else {
                    self.copy_val(a, id);
                }
            }
            CastKind::PtrToInt => {
                if rw <= self.ptr_sz as u8 {
                    self.load_val_trunc(a, Reg::RAX, rw);
                } else {
                    self.load_val_internal(a, Reg::RAX, rw, Some(false));
                }
                self.store_val(id, Reg::RAX, rw);
            }
            CastKind::IntToPtr => {
                self.load_val_internal(a, Reg::RAX, self.ptr_sz as u8, None);
                self.store_val(id, Reg::RAX, self.ptr_sz as u8);
            }
        }
    }

    fn gen_atomic_rmw(&mut self, op: AtomicRmwOp, ptr: ValueId, val: ValueId, id: ValueId, rty: &Type) {
        let w = opsize_ty(rty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
        let ptr_reg = if self.is64 { Reg::RSI } else { Reg::RDX };
        self.load_val(ptr, ptr_reg, self.ptr_sz as u8);
        if op == AtomicRmwOp::Xchg {
            self.load_val(val, Reg::RAX, w);
            self.emitp("xchg", vec!["lock".to_string()], w, vec![Operand::Reg(Reg::RAX), mem_reg(ptr_reg, 0)]);
            self.store_val(id, Reg::RAX, w);
            return;
        }
        let loop_lbl = self.new_label("rmwloop");
        self.items.push(AsmItem::Label(loop_lbl.clone()));
        self.emit("mov", w, vec![mem_reg(ptr_reg, 0), Operand::Reg(Reg::RAX)]);
        self.mov_rr(Reg::RCX, Reg::RAX, w);
        match op {
            AtomicRmwOp::Add => self.emit("add", w, vec![self.home_op(val), Operand::Reg(Reg::RCX)]),
            AtomicRmwOp::Sub => self.emit("sub", w, vec![self.home_op(val), Operand::Reg(Reg::RCX)]),
            AtomicRmwOp::And => self.emit("and", w, vec![self.home_op(val), Operand::Reg(Reg::RCX)]),
            AtomicRmwOp::Or => self.emit("or", w, vec![self.home_op(val), Operand::Reg(Reg::RCX)]),
            AtomicRmwOp::Xor => self.emit("xor", w, vec![self.home_op(val), Operand::Reg(Reg::RCX)]),
            AtomicRmwOp::Nand => {
                self.emit("and", w, vec![self.home_op(val), Operand::Reg(Reg::RCX)]);
                self.emit("not", w, vec![Operand::Reg(Reg::RCX)]);
            }
            AtomicRmwOp::Xchg => unreachable!(),
        }
        self.emitp("cmpxchg", vec!["lock".to_string()], w, vec![Operand::Reg(Reg::RCX), mem_reg(ptr_reg, 0)]);
        self.jcc("jne", &loop_lbl);
        self.store_val(id, Reg::RAX, w);
    }

    fn gen_atomic_cmpxchg(&mut self, ptr: ValueId, expected_ptr: ValueId, new_val: ValueId, id: ValueId, rty: &Type) {
        let w = self.pointee_size(ptr, rty);
        let ww = opsize_of_size(w.max(1)).min(self.ptr_sz as u8);
        let rw = opsize_ty(rty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
        let (ptr_reg, new_reg, tmp_reg): (Reg, Reg, Reg) = if self.is64 { (Reg::RSI, Reg::RDX, Reg::R10) } else { (Reg::RDX, Reg::RCX, Reg::RCX) };
        self.load_val(expected_ptr, tmp_reg, self.ptr_sz as u8);
        self.emit("mov", ww, vec![mem_reg(tmp_reg, 0), Operand::Reg(Reg::RAX)]);
        self.load_val(new_val, new_reg, ww);
        self.load_val(ptr, ptr_reg, self.ptr_sz as u8);
        self.emitp("cmpxchg", vec!["lock".to_string()], ww, vec![Operand::Reg(new_reg), mem_reg(ptr_reg, 0)]);
        let fail_lbl = self.new_label("cxfail");
        let done_lbl = self.new_label("cxdone");
        self.jcc("jne", &fail_lbl);
        self.load_imm(Reg::RCX, 1, rw);
        self.store_val(id, Reg::RCX, rw);
        self.jmp(&done_lbl);
        self.items.push(AsmItem::Label(fail_lbl));
        self.load_val(expected_ptr, tmp_reg, self.ptr_sz as u8);
        self.emit("mov", ww, vec![Operand::Reg(Reg::RAX), mem_reg(tmp_reg, 0)]);
        self.load_imm(Reg::RCX, 0, rw);
        self.store_val(id, Reg::RCX, rw);
        self.items.push(AsmItem::Label(done_lbl));
    }

    // ---- variadic ----
    fn gen_vastart(&mut self, ap: ValueId, last_param: usize) {
        if !self.is64 {
            // i386: *ap = address of first stack vararg
            let named: Vec<Type> = self.param_tys.iter().take(last_param + 1).cloned().collect();
            let mut off: usize = 8;
            for ty in &named { off += stack_slot_i386(ty, self.ctx.model, self.ctx.structs); }
            if self.hidden_needed { off += self.ptr_sz; }
            // stack varargs begin after saved ebp + retaddr + named stack params (+hidden handled above via offset base)
            // recompute precisely: rbp + 8 + hidden + named slots
            let mut disp: i64 = 8;
            if self.hidden_needed { disp += 4; }
            for ty in &named { disp += stack_slot_i386(ty, self.ctx.model, self.ctx.structs) as i64; }
            let _ = off;
            self.load_val(ap, Reg::RAX, 4);
            self.emit("lea", 4, vec![mem_rbp(disp), Operand::Reg(Reg::RCX)]);
            self.emit("mov", 4, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, 0)]);
            return;
        }
        let named: Vec<Type> = self.param_tys.iter().take(last_param + 1).cloned().collect();
        let init_gp = if self.hidden_needed { 1 } else { 0 };
        let (_locs, gp_next, fp_next, stack_used) = classify_args64(&named, self.ctx.target, self.ctx.structs, self.ctx.model, init_gp);
        let gp_off = (gp_next * 8).min(48) as i64;
        let fp_off = (48 + fp_next * 16).min(176) as i64;
        let overflow_disp = 16 + stack_used as i64;
        self.load_val(ap, Reg::RAX, 8);
        self.emit("mov", 4, vec![Operand::Imm(gp_off), mem_reg(Reg::RAX, 0)]);
        self.emit("mov", 4, vec![Operand::Imm(fp_off), mem_reg(Reg::RAX, 4)]);
        self.emit("lea", 8, vec![mem_rbp(overflow_disp), Operand::Reg(Reg::RCX)]);
        self.emit("mov", 8, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, 8)]);
        if let Some(rs) = self.regsave_disp {
            self.emit("lea", 8, vec![mem_rbp(rs), Operand::Reg(Reg::RCX)]);
        } else {
            self.emit("xor", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
        }
        self.emit("mov", 8, vec![Operand::Reg(Reg::RCX), mem_reg(Reg::RAX, 16)]);
    }

    fn vaarg_overflow_copy(&mut self, ap_reg: Reg, dst: ValueId, rty: &Type, slot: usize) {
        // ap_reg holds pointer to va_list; overflow ptr at +8. advances by slot.
        self.emit("mov", 8, vec![mem_reg(ap_reg, 8), Operand::Reg(Reg::RAX)]);
        if is_float_scalar(rty) {
            let op = if float_bits(rty) == Some(32) { "movss" } else { "movsd" };
            self.emit(op, 0, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::XMM0)]);
            self.store_float_val(dst, Reg::XMM0);
        } else if is_aggregate(rty) || ty_size(rty, self.ctx.model, self.ctx.structs) > 8 {
            self.copy_ptr_reg_to_home(Reg::RAX, dst, ty_size(rty, self.ctx.model, self.ctx.structs));
        } else {
            let w = opsize_ty(rty, self.ctx.model, self.ctx.structs);
            self.emit("mov", w, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RCX)]);
            self.store_val(dst, Reg::RCX, w);
        }
        self.emit("mov", 8, vec![mem_reg(ap_reg, 8), Operand::Reg(Reg::RAX)]);
        self.emit("add", 8, vec![Operand::Imm(slot as i64), Operand::Reg(Reg::RAX)]);
        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 8)]);
    }

    fn gen_vaarg(&mut self, ap: ValueId, id: ValueId, rty: &Type, size_val: Option<ValueId>) {
        if !self.is64 {
            let ap_reg = Reg::RDX;
            self.load_val(ap, ap_reg, 4);
            self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
            if let Some(sv) = size_val {
                // Runtime-size aggregate: byte-copy sv bytes, advance by align4(sv).
                self.load_val(sv, Reg::RCX, 4);
                self.emit("lea", 4, vec![self.home_op(id), Operand::Reg(Reg::RDI)]);
                let loop_lbl = self.new_label("vabyte");
                let done_lbl = self.new_label("vabyteend");
                self.items.push(AsmItem::Label(loop_lbl.clone()));
                self.emit("test", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.jcc("jz", &done_lbl);
                self.emit("mov", 1, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RDX)]);
                self.emit("mov", 1, vec![Operand::Reg(Reg::RDX), mem_reg(Reg::RDI, 0)]);
                self.emit("inc", 4, vec![Operand::Reg(Reg::RAX)]);
                self.emit("inc", 4, vec![Operand::Reg(Reg::RDI)]);
                self.emit("dec", 4, vec![Operand::Reg(Reg::RCX)]);
                self.jmp(&loop_lbl);
                self.items.push(AsmItem::Label(done_lbl));
                self.load_val(ap, ap_reg, 4);
                self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
                self.load_val(sv, Reg::RCX, 4);
                self.emit("add", 4, vec![Operand::Imm(3), Operand::Reg(Reg::RCX)]);
                self.emit("and", 4, vec![Operand::Imm(-4), Operand::Reg(Reg::RCX)]);
                self.emit("add", 4, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 0)]);
                return;
            }
            let slot = align_up(decayed_size(rty, self.ctx.model, self.ctx.structs), 4);
            if is_float_scalar(rty) {
                let op = if float_bits(rty) == Some(32) { "movss" } else { "movsd" };
                self.emit(op, 0, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::XMM0)]);
                self.store_float_val(id, Reg::XMM0);
            } else if is_aggregate(rty) || ty_size(rty, self.ctx.model, self.ctx.structs) > 4 {
                self.copy_ptr_reg_to_home(Reg::RAX, id, ty_size(rty, self.ctx.model, self.ctx.structs));
            } else {
                let w = opsize_ty(rty, self.ctx.model, self.ctx.structs);
                self.emit("mov", w, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RCX)]);
                self.store_val(id, Reg::RCX, w);
            }
            self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
            self.emit("add", 4, vec![Operand::Imm(slot as i64), Operand::Reg(Reg::RAX)]);
            self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 0)]);
            return;
        }
        let ap_reg = Reg::RSI;
        self.load_val(ap, ap_reg, 8);
        let done_lbl = self.new_label("vaend");
        if float_bits(rty) == Some(80) {
            // Long double varargs always live in the overflow (stack) area
            // at long-double alignment; slot size is sizeof(long double).
            let align = self.ctx.model.long_double_align.max(1) as i64;
            let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
            self.emit("mov", 8, vec![mem_reg(ap_reg, 8), Operand::Reg(Reg::RAX)]);
            if align > 8 {
                self.emit("add", 8, vec![Operand::Imm(align - 1), Operand::Reg(Reg::RAX)]);
                self.emit("and", 8, vec![Operand::Imm(-align), Operand::Reg(Reg::RAX)]);
            }
            self.copy_ptr_reg_to_home(Reg::RAX, id, sz);
            self.emit("add", 8, vec![Operand::Imm(sz as i64), Operand::Reg(Reg::RAX)]);
            self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 8)]);
            self.items.push(AsmItem::Label(done_lbl));
            return;
        }
        if rty.is_vector {
            // <=8 bytes: GP regsave; <=16: single xmm save slot; else stack.
            let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
            if sz <= 8 {
                let over_lbl = self.new_label("vaover");
                self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
                self.emit("cmp", 8, vec![Operand::Imm(48), Operand::Reg(Reg::RAX)]);
                self.jcc("jae", &over_lbl);
                self.emit("mov", 8, vec![mem_reg(ap_reg, 16), Operand::Reg(Reg::RCX)]);
                self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
                self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                self.copy_ptr_reg_to_home(Reg::RAX, id, sz);
                self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
                self.emit("add", 4, vec![Operand::Imm(8), Operand::Reg(Reg::RAX)]);
                self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 0)]);
                self.jmp(&done_lbl);
                self.items.push(AsmItem::Label(over_lbl));
                self.vaarg_overflow_copy(ap_reg, id, rty, 8);
                self.items.push(AsmItem::Label(done_lbl));
            } else if sz <= 16 {
                let over_lbl = self.new_label("vaover");
                self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
                self.emit("cmp", 8, vec![Operand::Imm(176 - 16), Operand::Reg(Reg::RAX)]);
                self.jcc("ja", &over_lbl);
                self.emit("mov", 8, vec![mem_reg(ap_reg, 16), Operand::Reg(Reg::RCX)]);
                self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
                self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                self.copy_ptr_reg_to_home(Reg::RAX, id, sz);
                self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
                self.emit("add", 4, vec![Operand::Imm(16), Operand::Reg(Reg::RAX)]);
                self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 4)]);
                self.jmp(&done_lbl);
                self.items.push(AsmItem::Label(over_lbl));
                self.vaarg_overflow_copy(ap_reg, id, rty, align_up(sz, 8));
                self.items.push(AsmItem::Label(done_lbl));
            } else {
                self.vaarg_overflow_copy(ap_reg, id, rty, align_up(sz, 8));
                self.items.push(AsmItem::Label(done_lbl));
            }
            return;
        }
        if is_aggregate(rty) {
            if let Some(sv) = size_val {
                // Runtime-size aggregate: overflow-area byte copy, advance by align8(sv).
                self.emit("mov", 8, vec![mem_reg(ap_reg, 8), Operand::Reg(Reg::RAX)]);
                self.load_val(sv, Reg::RCX, 8);
                self.emit("lea", 8, vec![self.home_op(id), Operand::Reg(Reg::RDI)]);
                let loop_lbl = self.new_label("vabyte");
                let done2 = self.new_label("vabyteend");
                self.items.push(AsmItem::Label(loop_lbl.clone()));
                self.emit("test", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.jcc("jz", &done2);
                self.emit("mov", 1, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RDX)]);
                self.emit("mov", 1, vec![Operand::Reg(Reg::RDX), mem_reg(Reg::RDI, 0)]);
                self.emit("inc", 8, vec![Operand::Reg(Reg::RAX)]);
                self.emit("inc", 8, vec![Operand::Reg(Reg::RDI)]);
                self.emit("dec", 8, vec![Operand::Reg(Reg::RCX)]);
                self.jmp(&loop_lbl);
                self.items.push(AsmItem::Label(done2));
                self.load_val(sv, Reg::RCX, 8);
                self.emit("add", 8, vec![Operand::Imm(7), Operand::Reg(Reg::RCX)]);
                self.emit("and", 8, vec![Operand::Imm(-8), Operand::Reg(Reg::RCX)]);
                self.emit("mov", 8, vec![mem_reg(ap_reg, 8), Operand::Reg(Reg::RAX)]);
                self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 8)]);
                self.jmp(&done_lbl);
                self.items.push(AsmItem::Label(done_lbl));
                return;
            }
            let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
            match classify_agg(rty, self.ctx.target, self.ctx.structs) {
                AggClass::Memory => {
                    self.vaarg_overflow_copy(ap_reg, id, rty, align_up(sz, 8));
                }
                AggClass::Regs(classes) => {
                    let ni = classes.iter().filter(|c| **c == RegClass::Int).count() as i64;
                    let nf = classes.iter().filter(|c| **c == RegClass::Float).count() as i64;
                    let over_lbl = self.new_label("vaover");
                    // gp check: gp_offset > 48-8*ni -> overflow
                    self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
                    self.emit("cmp", 8, vec![Operand::Imm(48 - 8 * ni), Operand::Reg(Reg::RAX)]);
                    self.jcc("ja", &over_lbl);
                    self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
                    self.emit("cmp", 8, vec![Operand::Imm(176 - 16 * nf), Operand::Reg(Reg::RAX)]);
                    self.jcc("ja", &over_lbl);
                    let mut gp_cum: i64 = 0;
                    let mut fp_cum: i64 = 0;
                    for (ci, c) in classes.iter().enumerate() {
                        match c {
                            RegClass::Int => {
                                self.emit("mov", 8, vec![mem_reg(ap_reg, 16), Operand::Reg(Reg::RCX)]);
                                self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
                                self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                                if gp_cum != 0 { self.emit("add", 8, vec![Operand::Imm(gp_cum), Operand::Reg(Reg::RAX)]); }
                                self.emit("mov", 8, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RDX)]);
                                self.emit("mov", 8, vec![Operand::Reg(Reg::RDX), self.home_off_op(id, (ci as i64) * 8)]);
                                gp_cum += 8;
                            }
                            RegClass::Float => {
                                self.emit("mov", 8, vec![mem_reg(ap_reg, 16), Operand::Reg(Reg::RCX)]);
                                self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
                                self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
                                if fp_cum != 0 { self.emit("add", 8, vec![Operand::Imm(fp_cum), Operand::Reg(Reg::RAX)]); }
                                self.emit("movsd", 0, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::XMM0)]);
                                self.emit("movsd", 0, vec![Operand::Reg(Reg::XMM0), self.home_off_op(id, (ci as i64) * 8)]);
                                fp_cum += 16;
                            }
                        }
                    }
                    if ni > 0 {
                        self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
                        self.emit("add", 4, vec![Operand::Imm(8 * ni), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 0)]);
                    }
                    if nf > 0 {
                        self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
                        self.emit("add", 4, vec![Operand::Imm(16 * nf), Operand::Reg(Reg::RAX)]);
                        self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 4)]);
                    }
                    self.jmp(&done_lbl);
                    self.items.push(AsmItem::Label(over_lbl));
                    self.vaarg_overflow_copy(ap_reg, id, rty, align_up(sz, 8));
                    self.items.push(AsmItem::Label(done_lbl));
                }
            }
            return;
        }
        if is_float_scalar(rty) {
            let over_lbl = self.new_label("vaover");
            self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
            self.emit("cmp", 8, vec![Operand::Imm(176), Operand::Reg(Reg::RAX)]);
            self.jcc("jae", &over_lbl);
            self.emit("mov", 8, vec![mem_reg(ap_reg, 16), Operand::Reg(Reg::RCX)]);
            self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
            self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
            let op = if float_bits(rty) == Some(32) { "movss" } else { "movsd" };
            self.emit(op, 0, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::XMM0)]);
            self.store_float_val(id, Reg::XMM0);
            self.emit("mov", 4, vec![mem_reg(ap_reg, 4), Operand::Reg(Reg::RAX)]);
            self.emit("add", 4, vec![Operand::Imm(16), Operand::Reg(Reg::RAX)]);
            self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 4)]);
            self.jmp(&done_lbl);
            self.items.push(AsmItem::Label(over_lbl));
            self.vaarg_overflow_copy(ap_reg, id, rty, 8);
            self.items.push(AsmItem::Label(done_lbl));
            return;
        }
        // __int128 varargs: our caller always stacks them (16-byte slot).
        if rty.is_integer() && ty_size(rty, self.ctx.model, self.ctx.structs) == 16 {
            self.vaarg_overflow_copy(ap_reg, id, rty, 16);
            self.items.push(AsmItem::Label(done_lbl));
            return;
        }
        // integer / pointer
        {
            let over_lbl = self.new_label("vaover");
            self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
            self.emit("cmp", 8, vec![Operand::Imm(48), Operand::Reg(Reg::RAX)]);
            self.jcc("jae", &over_lbl);
            self.emit("mov", 8, vec![mem_reg(ap_reg, 16), Operand::Reg(Reg::RCX)]);
            self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
            self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
            let w = opsize_ty(rty, self.ctx.model, self.ctx.structs);
            self.emit("mov", w, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RDX)]);
            self.store_val(id, Reg::RDX, w);
            self.emit("mov", 4, vec![mem_reg(ap_reg, 0), Operand::Reg(Reg::RAX)]);
            self.emit("add", 4, vec![Operand::Imm(8), Operand::Reg(Reg::RAX)]);
            self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), mem_reg(ap_reg, 0)]);
            self.jmp(&done_lbl);
            self.items.push(AsmItem::Label(over_lbl));
            self.vaarg_overflow_copy(ap_reg, id, rty, 8);
            self.items.push(AsmItem::Label(done_lbl));
        }
    }

    // ---- calls ----
    fn proto_of_callee(&self, callee: ValueId) -> Option<(Type, Vec<Type>, bool)> {
        if let Some(ins) = self.find_instr(callee) {
            if let InstrKind::ConstGlobal(name, _) = &ins.kind {
                for f in self.ctx.funcs { if f.name == *name { if let Some(p) = f.ty.func_parts() { return Some((p.0.clone(), p.1.to_vec(), p.2)); } } }
                return func_parts_of(&ins.ty);
            }
            return func_parts_of(&ins.ty);
        }
        let ty = self.val_ty_of(callee);
        func_parts_of(&ty)
    }

    fn callee_const_name(&self, callee: ValueId) -> Option<(String, i64)> {
        self.callee_const_name_fuel(callee, 32)
    }

    fn callee_const_name_fuel(&self, callee: ValueId, fuel: u32) -> Option<(String, i64)> {
        if fuel == 0 { return None; }
        let ins = self.find_instr(callee)?;
        match &ins.kind {
            InstrKind::ConstGlobal(name, add) => Some((name.clone(), *add)),
            InstrKind::Cast(_, src) => self.callee_const_name_fuel(*src, fuel - 1),
            InstrKind::Phi { incoming } => {
                // All non-self incoming edges must resolve to the same const.
                let mut found: Option<(String, i64)> = None;
                for (val, _) in incoming {
                    if *val == callee { continue; }
                    match self.callee_const_name_fuel(*val, fuel - 1) {
                        Some(x) => {
                            if let Some(f) = &found { if *f != x { return None; } } else { found = Some(x); }
                        }
                        None => return None,
                    }
                }
                found
            }
            _ => None,
        }
    }

    fn emit_call_target(&mut self, callee: ValueId) {
        self.emit_call_target_with(callee, None);
    }

    fn emit_call_target_with(&mut self, callee: ValueId, indirect_reg: Option<Reg>) {
        if let Some((name, add)) = self.callee_mem_symbol(callee) {
            if let Some(m) = self.direct_mem_for_symbol(&name, add) {
                self.emit("call", 0, vec![m]);
                return;
            }
        }
        if let Some((name, add)) = self.callee_const_name(callee) {
            let hint = if !self.ctx.defined_local(&name) && (self.ctx.opts.pic || self.ctx.preemptible(&name)) && self.is64 {
                RelocHint::Plt
            } else if self.ctx.opts.pic && !self.ctx.defined_local(&name) {
                RelocHint::Plt
            } else {
                RelocHint::PcRel
            };
            let hint = if self.is64 || hint == RelocHint::Plt { hint } else { RelocHint::PcRel };
            self.emit("call", 0, vec![Operand::Sym(name, add, hint)]);
        } else {
            let r = indirect_reg.unwrap_or(if self.is64 { Reg::R10 } else { Reg::RAX });
            self.load_val(callee, r, self.ptr_sz as u8);
            self.emit("call", 0, vec![Operand::Reg(r)]);
        }
    }

    fn store_return_regs(&mut self, dst: ValueId, rty: &Type) {
        if rty.is_void() { return; }
        if self.is64 {
            if is_aggregate(rty) {
                if let AggClass::Regs(classes) = classify_agg(rty, self.ctx.target, self.ctx.structs) {
                    let mut gi = 0usize;
                    let mut fi = 0usize;
                    for (ci, c) in classes.iter().enumerate() {
                        match c {
                            RegClass::Int => { let r = GP_RET64[gi.min(1)]; gi += 1; self.emit("mov", 8, vec![Operand::Reg(r), self.home_off_op(dst, (ci as i64) * 8)]); }
                            RegClass::Float => { let r = xmm_reg(fi); fi += 1; self.emit("movsd", 0, vec![Operand::Reg(r), self.home_off_op(dst, (ci as i64) * 8)]); }
                        }
                    }
                }
                return;
            }
            if ty_size(rty, self.ctx.model, self.ctx.structs) == 16 && rty.is_integer() {
                self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), self.home_op(dst)]);
                self.emit("mov", 8, vec![Operand::Reg(Reg::RDX), self.home_off_op(dst, 8)]);
                return;
            }
            if rty.is_vector {
                let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
                if sz <= 8 {
                    self.store_val(dst, Reg::RAX, 8);
                } else {
                    self.emit("movups", 0, vec![Operand::Reg(Reg::XMM0), self.home_op(dst)]);
                }
                return;
            }
            if is_float_scalar(rty) {
                self.store_float_val(dst, Reg::XMM0);
                return;
            }
            if float_bits(rty) == Some(80) {
                self.emit("fstpt", 0, vec![self.home_op(dst)]);
                return;
            }
            let w = opsize_ty(rty, self.ctx.model, self.ctx.structs);
            self.store_val(dst, Reg::RAX, w);
        } else {
            if is_aggregate(rty) {
                let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
                if sz >= 1 && sz <= 8 {
                    self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_op(dst)]);
                    if sz > 4 { self.emit("mov", 4, vec![Operand::Reg(Reg::RDX), self.home_off_op(dst, 4)]); }
                }
                return;
            }
            if is_float_scalar(rty) {
                self.store_float_val(dst, Reg::XMM0);
                return;
            }
            if float_bits(rty) == Some(80) {
                self.emit("fstpt", 0, vec![self.home_op(dst)]);
                return;
            }
            let sz = ty_size(rty, self.ctx.model, self.ctx.structs);
            if sz == 8 && rty.is_integer() {
                self.emit("mov", 4, vec![Operand::Reg(Reg::RAX), self.home_op(dst)]);
                self.emit("mov", 4, vec![Operand::Reg(Reg::RDX), self.home_off_op(dst, 4)]);
                return;
            }
            let w = opsize_ty(rty, self.ctx.model, self.ctx.structs);
            self.store_val(dst, Reg::RAX, w);
        }
    }

    fn gen_call(&mut self, ins: &Instr, callee: ValueId, args: &[ValueId], sizes: &[Option<ValueId>], chain: Option<ValueId>) -> Result<(), String> {
        if let Some((name, _add)) = self.callee_const_name(callee) {
            let key = name.strip_prefix("@builtin.").or_else(|| name.strip_prefix("__builtin_")).map(|s| s.to_string());
            if key.is_some() || name.starts_with('@') {
                let k = key.unwrap_or_else(|| name.trim_start_matches('@').to_string());
                return self.gen_builtin(&k, ins, args);
            }
        }
        let dst = ins.id;
        let rty = ins.ty.clone();
        let hidden_needed = return_needs_hidden(&rty, self.ctx.target, self.ctx.structs, self.ctx.model);
        let proto = self.proto_of_callee(callee);
        let mut supplied_hidden: Option<ValueId> = None;
        if hidden_needed {
            if let Some((_, params, variadic)) = &proto {
                if !*variadic && args.len() == params.len() + 1 {
                    let first_ty = self.val_ty_of(args[0]);
                    if first_ty.is_pointer() {
                        supplied_hidden = Some(args[0]);
                    }
                }
            }
        }
        let eff_args: Vec<ValueId> = if let Some(h) = supplied_hidden {
            let _ = h;
            args.iter().skip(1).copied().collect()
        } else {
            args.to_vec()
        };
        let eff_sizes: Vec<Option<ValueId>> = if supplied_hidden.is_some() {
            sizes.iter().skip(1).copied().collect()
        } else {
            sizes.to_vec()
        };
        if self.is64 {
            self.gen_call_x64(callee, &eff_args, &eff_sizes, supplied_hidden, hidden_needed && supplied_hidden.is_none(), dst, &rty, &proto, chain);
        } else {
            self.gen_call_i386(callee, &eff_args, supplied_hidden, hidden_needed && supplied_hidden.is_none(), dst, &rty, &proto);
        }
        Ok(())
    }

    fn gen_call_x64(&mut self, callee: ValueId, eff_args: &[ValueId], eff_sizes: &[Option<ValueId>], supplied_hidden: Option<ValueId>, temp_hidden: bool, dst: ValueId, rty: &Type, proto: &Option<(Type, Vec<Type>, bool)>, chain: Option<ValueId>) {
        let _ = proto;
        if eff_sizes.iter().any(|s| s.is_some()) {
            self.gen_call_x64_dyn(callee, eff_args, eff_sizes, supplied_hidden, temp_hidden, dst, rty, chain);
            return;
        }
        let arg_tys: Vec<Type> = eff_args.iter().map(|v| self.val_ty_of(*v)).collect();
        let init_gp = if self.hidden_needed_call(rty) { 1 } else { 0 };
        let (locs, _gp_next, fp_next, stack_bytes) = classify_args64(&arg_tys, self.ctx.target, self.ctx.structs, self.ctx.model, init_gp);
        let ret_sz = ty_size(rty, self.ctx.model, self.ctx.structs);
        let temp_alloc = if temp_hidden { align_up(ret_sz.max(1), 16) } else { 0 };
        let pad = (16 - ((temp_alloc + stack_bytes) % 16)) % 16;
        let pw = 8u8;
        if let Some(hv) = supplied_hidden {
            self.load_val(hv, Reg::RDI, 8);
        }
        for (ai, loc) in locs.iter().enumerate() {
            let av = eff_args[ai];
            let aty = &arg_tys[ai];
            match loc {
                ArgLoc64::Gp(g) => {
                    let w = opsize_ty(aty, self.ctx.model, self.ctx.structs);
                    self.load_val(av, GP64[*g], w);
                }
                ArgLoc64::Xmm(x) => {
                    if aty.is_vector {
                        self.emit("movups", 0, vec![self.home_op(av), Operand::Reg(xmm_reg(*x))]);
                    } else if is_float_scalar(aty) {
                        self.load_float_val(av, xmm_reg(*x));
                    } else {
                        self.load_val(av, Reg::RAX, opsize_ty(aty, self.ctx.model, self.ctx.structs));
                        if opsize_ty(aty, self.ctx.model, self.ctx.structs) == 4 { self.emit("movd", 0, vec![Operand::Reg(Reg::RAX), Operand::Reg(xmm_reg(*x))]); }
                        else { self.emit("movq", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(xmm_reg(*x))]); }
                    }
                }
                ArgLoc64::Agg(pieces) => {
                    for (ci, (class, reg)) in pieces.iter().enumerate() {
                        match class {
                            RegClass::Int => self.emit("mov", 8, vec![self.home_off_op(av, (ci as i64) * 8), Operand::Reg(*reg)]),
                            RegClass::Float => self.emit("movsd", 0, vec![self.home_off_op(av, (ci as i64) * 8), Operand::Reg(*reg)]),
                        }
                    }
                }
                _ => {}
            }
        }
        // %al = number of vector regs used (harmless for non-variadic)
        self.load_imm(Reg::RAX, fp_next as i128, 4);
        let pre_sub = temp_alloc + pad;
        if pre_sub > 0 {
            self.emit("sub", pw, vec![Operand::Imm(pre_sub as i64), Operand::Reg(Reg::RSP)]);
        }
        if temp_hidden {
            self.emit("lea", 8, vec![mem_reg(Reg::RSP, pad as i64), Operand::Reg(Reg::RDI)]);
        }
        // push stack args in reverse, chunks descending within each arg
        for (ai, loc) in locs.iter().enumerate().rev() {
            let av = eff_args[ai];
            let slot = match loc {
                ArgLoc64::Stack(_) => {
                    let sz = decayed_size(&self.val_ty_of(av), self.ctx.model, self.ctx.structs);
                    if sz > 8 { align_up(sz, 8) } else { 8 }
                }
                ArgLoc64::AggStack(_, sz) => align_up(*sz, 8),
                _ => continue,
            };
            for (off, w) in chunks_of(slot, 8).into_iter().rev() {
                let _ = w;
                self.emit("push", 8, vec![self.home_off_op(av, off)]);
            }
        }
        // Nested-function static chain goes in %r10 (GCC x86-64 ABI),
        // loaded last so arg setup scratch use cannot clobber it.
        if let Some(cv) = chain {
            self.emit("mov", 8, vec![self.home_op(cv), Operand::Reg(Reg::R10)]);
        }
        self.emit_call_target(callee);
        if temp_hidden {
            // Stack args are still pushed below the temp buffer at this point.
            self.emit("lea", 8, vec![mem_reg(Reg::RSP, (pad + stack_bytes) as i64), Operand::Reg(Reg::RAX)]);
            self.copy_ptr_reg_to_home(Reg::RAX, dst, ret_sz);
            let cleanup = pre_sub + stack_bytes;
            if cleanup > 0 { self.emit("add", pw, vec![Operand::Imm(cleanup as i64), Operand::Reg(Reg::RSP)]); }
        } else {
            let cleanup = pre_sub + stack_bytes;
            if cleanup > 0 { self.emit("add", pw, vec![Operand::Imm(cleanup as i64), Operand::Reg(Reg::RSP)]); }
            if let Some(hv) = supplied_hidden {
                self.copy_ptr_to_home(hv, dst, ret_sz);
            } else if self.hidden_needed_call(rty) {
                // handled above (temp) - unreachable
            } else {
                self.store_return_regs(dst, rty);
            }
        }
    }

    /// Emit total+pad stack bytes for a dynamic-size call into RAX.
    /// items: (static_slot_bytes, Option<runtime_size_value>) per stack arg
    /// in forward (callee overflow) order.
    fn emit_dyn_total(&mut self, items: &[(usize, Option<ValueId>)]) {
        self.emit("xor", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
        for (static_slot, sz) in items {
            match sz {
                Some(sv) => {
                    self.load_val(*sv, Reg::R11, 8);
                    self.emit("add", 8, vec![Operand::Imm(7), Operand::Reg(Reg::R11)]);
                    self.emit("and", 8, vec![Operand::Imm(-8), Operand::Reg(Reg::R11)]);
                    self.emit("add", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::RAX)]);
                }
                None => {
                    if *static_slot > 0 {
                        self.emit("add", 8, vec![Operand::Imm(*static_slot as i64), Operand::Reg(Reg::RAX)]);
                    }
                }
            }
        }
        // pad = (-total) & 15 ; rax += pad
        self.emit("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RCX)]);
        self.emit("neg", 8, vec![Operand::Reg(Reg::RCX)]);
        self.emit("and", 8, vec![Operand::Imm(15), Operand::Reg(Reg::RCX)]);
        self.emit("add", 8, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RAX)]);
    }

    /// Call path for arguments with runtime (VLA-derived) sizes: stack
    /// layout and copies are computed at runtime. Register args load after
    /// placement so the copy loops may clobber caller-saved registers.
    fn gen_call_x64_dyn(&mut self, callee: ValueId, eff_args: &[ValueId], eff_sizes: &[Option<ValueId>], supplied_hidden: Option<ValueId>, temp_hidden: bool, dst: ValueId, rty: &Type, chain: Option<ValueId>) {
        let arg_tys: Vec<Type> = eff_args.iter().map(|v| self.val_ty_of(*v)).collect();
        let init_gp = if self.hidden_needed_call(rty) { 1 } else { 0 };
        let (mut locs, _gp_next, fp_next, _stack_bytes) = classify_args64(&arg_tys, self.ctx.target, self.ctx.structs, self.ctx.model, init_gp);
        for (i, s) in eff_sizes.iter().enumerate() {
            if s.is_some() {
                if i < locs.len() {
                    locs[i] = ArgLoc64::Stack(0);
                }
            }
        }
        let ret_sz = ty_size(rty, self.ctx.model, self.ctx.structs);
        // Stack items in forward order: (arg index, static slot, copy size static)
        let mut items: Vec<(usize, usize, usize)> = Vec::new();
        for (ai, loc) in locs.iter().enumerate() {
            match loc {
                ArgLoc64::Stack(_) => {
                    let aty = &arg_tys[ai];
                    let csz = decayed_size(aty, self.ctx.model, self.ctx.structs);
                    let slot = if eff_sizes[ai].is_some() { 0 } else { align_up(csz, 8).max(8) };
                    items.push((ai, slot, csz));
                }
                ArgLoc64::AggStack(_, sz) => {
                    items.push((ai, align_up(*sz, 8), *sz));
                }
                _ => {}
            }
        }
        let total_items: Vec<(usize, Option<ValueId>)> = items.iter().map(|(ai, slot, _)| (*slot, eff_sizes[*ai])).collect();
        // total+pad -> rax; sub rsp
        self.emit_dyn_total(&total_items);
        self.emit("sub", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RSP)]);
        // placement: r10 = cursor offset from rsp
        self.emit("xor", 8, vec![Operand::Reg(Reg::R10), Operand::Reg(Reg::R10)]);
        for (ai, slot, copy_static) in &items {
            let av = eff_args[*ai];
            // rdi = rsp + r10
            self.emit("mov", 8, vec![Operand::Reg(Reg::RSP), Operand::Reg(Reg::RDI)]);
            self.emit("add", 8, vec![Operand::Reg(Reg::R10), Operand::Reg(Reg::RDI)]);
            // rax = src addr: sized (dynamic) args carry a pointer to the
            // bytes; static args live in their home slot.
            match eff_sizes[*ai] {
                Some(_) => self.load_val(av, Reg::RAX, 8),
                None => self.emit("lea", 8, vec![self.home_op(av), Operand::Reg(Reg::RAX)]),
            }
            // r11 = copy size
            match eff_sizes[*ai] {
                Some(sv) => self.load_val(sv, Reg::R11, 8),
                None => {
                    self.load_imm(Reg::R11, *copy_static as i128, 8);
                }
            }
            let loop_lbl = self.new_label("dynmv");
            let done_lbl = self.new_label("dynmvend");
            self.items.push(AsmItem::Label(loop_lbl.clone()));
            self.emit("test", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::R11)]);
            self.jcc("jz", &done_lbl);
            self.emit("mov", 1, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RDX)]);
            self.emit("mov", 1, vec![Operand::Reg(Reg::RDX), mem_reg(Reg::RDI, 0)]);
            self.emit("inc", 8, vec![Operand::Reg(Reg::RAX)]);
            self.emit("inc", 8, vec![Operand::Reg(Reg::RDI)]);
            self.emit("dec", 8, vec![Operand::Reg(Reg::R11)]);
            self.jmp(&loop_lbl);
            self.items.push(AsmItem::Label(done_lbl));
            // r10 += slot (runtime or static)
            match eff_sizes[*ai] {
                Some(sv) => {
                    self.load_val(sv, Reg::R11, 8);
                    self.emit("add", 8, vec![Operand::Imm(7), Operand::Reg(Reg::R11)]);
                    self.emit("and", 8, vec![Operand::Imm(-8), Operand::Reg(Reg::R11)]);
                    self.emit("add", 8, vec![Operand::Reg(Reg::R11), Operand::Reg(Reg::R10)]);
                }
                None => {
                    if *slot > 0 {
                        self.emit("add", 8, vec![Operand::Imm(*slot as i64), Operand::Reg(Reg::R10)]);
                    }
                }
            }
        }
        // register args
        if let Some(hv) = supplied_hidden {
            self.load_val(hv, Reg::RDI, 8);
        }
        for (ai, loc) in locs.iter().enumerate() {
            let av = eff_args[ai];
            let aty = &arg_tys[ai];
            match loc {
                ArgLoc64::Gp(g) => {
                    let w = opsize_ty(aty, self.ctx.model, self.ctx.structs);
                    self.load_val(av, GP64[*g], w);
                }
                ArgLoc64::Xmm(x) => {
                    if aty.is_vector {
                        self.emit("movups", 0, vec![self.home_op(av), Operand::Reg(xmm_reg(*x))]);
                    } else if is_float_scalar(aty) {
                        self.load_float_val(av, xmm_reg(*x));
                    } else {
                        self.load_val(av, Reg::RAX, opsize_ty(aty, self.ctx.model, self.ctx.structs));
                        if opsize_ty(aty, self.ctx.model, self.ctx.structs) == 4 { self.emit("movd", 0, vec![Operand::Reg(Reg::RAX), Operand::Reg(xmm_reg(*x))]); }
                        else { self.emit("movq", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(xmm_reg(*x))]); }
                    }
                }
                ArgLoc64::Agg(pieces) => {
                    for (ci, (class, reg)) in pieces.iter().enumerate() {
                        match class {
                            RegClass::Int => self.emit("mov", 8, vec![self.home_off_op(av, (ci as i64) * 8), Operand::Reg(*reg)]),
                            RegClass::Float => self.emit("movsd", 0, vec![self.home_off_op(av, (ci as i64) * 8), Operand::Reg(*reg)]),
                        }
                    }
                }
                _ => {}
            }
        }
        self.load_imm(Reg::RAX, fp_next as i128, 4);
        if temp_hidden {
            // temp buffer above stack args: rdi = rsp + (total+pad)
            self.emit_dyn_total(&total_items);
            self.emit("mov", 8, vec![Operand::Reg(Reg::RSP), Operand::Reg(Reg::RDI)]);
            self.emit("add", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RDI)]);
        }
        if let Some(cv) = chain {
            self.emit("mov", 8, vec![self.home_op(cv), Operand::Reg(Reg::R10)]);
        }
        self.emit_call_target(callee);
        if temp_hidden {
            self.emit_dyn_total(&total_items);
            self.emit("mov", 8, vec![Operand::Reg(Reg::RSP), Operand::Reg(Reg::RCX)]);
            self.emit("add", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RCX)]);
            self.copy_ptr_reg_to_home(Reg::RCX, dst, ret_sz);
        } else if let Some(hv) = supplied_hidden {
            self.copy_ptr_to_home(hv, dst, ret_sz);
        } else if !self.hidden_needed_call(rty) {
            self.store_return_regs(dst, rty);
        }
        self.emit_dyn_total(&total_items);
        self.emit("add", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RSP)]);
    }

    fn hidden_needed_call(&self, rty: &Type) -> bool {
        return_needs_hidden(rty, self.ctx.target, self.ctx.structs, self.ctx.model)
    }

    fn gen_call_i386(&mut self, callee: ValueId, eff_args: &[ValueId], supplied_hidden: Option<ValueId>, temp_hidden: bool, dst: ValueId, rty: &Type, proto: &Option<(Type, Vec<Type>, bool)>) {
        let arg_tys: Vec<Type> = eff_args.iter().map(|v| self.val_ty_of(*v)).collect();
        let variadic_call = proto.as_ref().map(|p| p.2).unwrap_or(false);
        let regparm = if self.ctx.opts.regparm > 0 && !variadic_call {
            (self.ctx.opts.regparm as usize).min(3)
        } else {
            0
        };
        let hidden_call = self.hidden_needed_call(rty);
        let hidden_uses_reg = hidden_call && regparm > 0;
        let gp_start = if hidden_uses_reg { 1 } else { 0 };
        let locs = classify_args_i386(&arg_tys, self.ctx.model, self.ctx.structs, regparm, gp_start);
        let mut used_regs: Vec<Reg> = Vec::new();
        if hidden_uses_reg {
            used_regs.push(Reg::RAX);
        }
        for loc in &locs {
            if let ArgLocI386::Regs { r1, r2 } = loc {
                if !used_regs.contains(r1) { used_regs.push(*r1); }
                if let Some(r2) = r2 {
                    if !used_regs.contains(r2) { used_regs.push(*r2); }
                }
            }
        }
        let is_direct = self.callee_const_name(callee).is_some() || self.callee_mem_symbol(callee).is_some();
        let mut indirect_reg: Option<Reg> = None;
        let mut save_rbx = false;
        if !is_direct {
            let mut pick: Option<Reg> = None;
            for r in [Reg::RAX, Reg::RCX, Reg::RDX] {
                if !used_regs.contains(&r) { pick = Some(r); break; }
            }
            if pick.is_none() {
                // All three argument registers are occupied: use RBX as the
                // indirect call target holding register (saved around the
                // complete call setup so it does not disturb stack arguments).
                save_rbx = true;
                pick = Some(Reg::RBX);
            }
            indirect_reg = pick;
        }
        let hidden_slot = if hidden_call && !hidden_uses_reg { 4usize } else { 0 };
        let stack_bytes: usize = hidden_slot
            + locs.iter().map(|l| match l { ArgLocI386::Stack { size } => *size, _ => 0 }).sum::<usize>();
        let saved_rbx_bytes = if save_rbx { 4 } else { 0 };
        let ret_sz = ty_size(rty, self.ctx.model, self.ctx.structs);
        let temp_alloc = if temp_hidden { align_up(ret_sz.max(1), 16) } else { 0 };
        let align = if self.is64 { 16 } else { self.ctx.opts.stack_boundary.max(4) };
        let rem = (stack_bytes + temp_alloc + saved_rbx_bytes) % align;
        let pad = ((align as i64 - 8 - rem as i64).rem_euclid(align as i64)) as usize;
        let pre_sub = temp_alloc + pad;
        if save_rbx {
            self.emit("push", 4, vec![Operand::Reg(Reg::RBX)]);
        }
        if pre_sub > 0 {
            self.emit("sub", 4, vec![Operand::Imm(pre_sub as i64), Operand::Reg(Reg::RSP)]);
        }
        if temp_hidden && (!hidden_uses_reg || hidden_call) {
            self.emit("lea", 4, vec![mem_reg(Reg::RSP, pad as i64), Operand::Reg(Reg::RAX)]);
        }
        for (ai, av) in eff_args.iter().enumerate().rev() {
            let slot = match &locs[ai] {
                ArgLocI386::Stack { size } => *size,
                ArgLocI386::Regs { .. } => continue,
            };
            for (off, _w) in chunks_of(slot, 4).into_iter().rev() {
                self.emit("push", 4, vec![self.home_off_op(*av, off)]);
            }
        }
        if hidden_call && !hidden_uses_reg {
            if temp_hidden {
                self.emit("push", 4, vec![Operand::Reg(Reg::RAX)]);
            } else if let Some(hv) = supplied_hidden {
                self.emit("push", 4, vec![self.home_op(hv)]);
            }
        }
        // Load register-classified arguments, then the hidden pointer in EAX
        // and the indirect call target (in a register not used by arguments).
        for (ai, av) in eff_args.iter().enumerate() {
            if let ArgLocI386::Regs { r1, r2 } = locs[ai] {
                if let Some(r2) = r2 {
                    self.load_val(*av, r1, 4);
                    self.emit("mov", 4, vec![self.home_off_op(*av, 4), Operand::Reg(r2)]);
                } else {
                    let w = opsize_ty(&arg_tys[ai], self.ctx.model, self.ctx.structs).min(4).max(1);
                    self.load_val(*av, r1, w);
                }
            }
        }
        if hidden_uses_reg {
            if temp_hidden {
                // Pointer to the temporary return buffer prepared above in RAX.
            } else if let Some(hv) = supplied_hidden {
                self.load_val(hv, Reg::RAX, 4);
            }
        }
        if !is_direct {
            if let Some(r) = indirect_reg {
                self.load_val(callee, r, 4);
                self.emit("call", 0, vec![Operand::Reg(r)]);
            }
        } else {
            self.emit_call_target(callee);
        }
        if temp_hidden {
            self.emit("lea", 4, vec![mem_reg(Reg::RSP, (pad + stack_bytes) as i64), Operand::Reg(Reg::RAX)]);
            self.copy_ptr_reg_to_home(Reg::RAX, dst, ret_sz);
            let cleanup = pre_sub + stack_bytes;
            if cleanup > 0 { self.emit("add", 4, vec![Operand::Imm(cleanup as i64), Operand::Reg(Reg::RSP)]); }
        } else {
            let cleanup = pre_sub + stack_bytes;
            if cleanup > 0 { self.emit("add", 4, vec![Operand::Imm(cleanup as i64), Operand::Reg(Reg::RSP)]); }
            if let Some(hv) = supplied_hidden {
                self.copy_ptr_to_home(hv, dst, ret_sz);
            } else if !hidden_call {
                self.store_return_regs(dst, rty);
            }
        }
        if save_rbx {
            self.emit("pop", 4, vec![Operand::Reg(Reg::RBX)]);
        }
    }

    fn gen_builtin(&mut self, key: &str, ins: &Instr, args: &[ValueId]) -> Result<(), String> {
        let dst = ins.id;
        let rty = ins.ty.clone();
        let rw = opsize_ty(&rty, self.ctx.model, self.ctx.structs);
        let base = key.strip_suffix("ll").unwrap_or(key);
        let base = base.strip_suffix('l').unwrap_or(base);
        match base {
            "ctz" => {
                let aty = args.first().map(|v| self.val_ty_of(*v)).unwrap_or_else(|| Type::int(32, false));
                let aw = opsize_ty(&aty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                let bits = (aw as i64) * 8;
                let a0 = args[0];
                self.load_val(a0, Reg::RAX, aw);
                let l_bsf = self.new_label("bsf");
                let l_done = self.new_label("bsfdone");
                self.emit("test", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.jcc("jne", &l_bsf);
                self.load_imm(Reg::RAX, bits as i128, rw);
                self.jmp(&l_done);
                self.items.push(AsmItem::Label(l_bsf));
                self.emit("bsf", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.items.push(AsmItem::Label(l_done));
                self.store_val(dst, Reg::RAX, rw);
            }
            "clz" => {
                let aty = args.first().map(|v| self.val_ty_of(*v)).unwrap_or_else(|| Type::int(32, false));
                let aw = opsize_ty(&aty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                let bits = (aw as i64) * 8;
                self.load_val(args[0], Reg::RAX, aw);
                let l_bsr = self.new_label("bsr");
                let l_done = self.new_label("bsrdone");
                self.emit("test", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.jcc("jne", &l_bsr);
                self.load_imm(Reg::RAX, bits as i128, rw);
                self.jmp(&l_done);
                self.items.push(AsmItem::Label(l_bsr));
                self.emit("bsr", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.load_imm(Reg::RCX, (bits - 1) as i128, 4);
                self.emit("sub", 4, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RCX)]);
                self.mov_rr(Reg::RAX, Reg::RCX, rw);
                self.items.push(AsmItem::Label(l_done));
                self.store_val(dst, Reg::RAX, rw);
            }
            "ffs" => {
                let aty = args.first().map(|v| self.val_ty_of(*v)).unwrap_or_else(|| Type::int(32, true));
                let aw = opsize_ty(&aty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                self.load_val(args[0], Reg::RAX, aw);
                let l_bsf = self.new_label("ffs");
                let l_done = self.new_label("ffsdone");
                self.emit("test", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.jcc("jne", &l_bsf);
                self.emit("xor", 4, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.jmp(&l_done);
                self.items.push(AsmItem::Label(l_bsf));
                self.emit("bsf", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.emit("add", rw, vec![Operand::Imm(1), Operand::Reg(Reg::RAX)]);
                self.items.push(AsmItem::Label(l_done));
                self.store_val(dst, Reg::RAX, rw);
            }
            "popcount" => {
                let aty = args.first().map(|v| self.val_ty_of(*v)).unwrap_or_else(|| Type::int(32, false));
                let aw = opsize_ty(&aty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                self.load_val(args[0], Reg::RAX, aw);
                self.emit("popcnt", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.store_val(dst, Reg::RAX, rw);
            }
            "parity" => {
                let aty = args.first().map(|v| self.val_ty_of(*v)).unwrap_or_else(|| Type::int(32, false));
                let aw = opsize_ty(&aty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                self.load_val(args[0], Reg::RAX, aw);
                self.emit("popcnt", aw, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)]);
                self.emit("and", 4, vec![Operand::Imm(1), Operand::Reg(Reg::RAX)]);
                self.store_val(dst, Reg::RAX, rw);
            }
            "bswap" => {
                let aty = args.first().map(|v| self.val_ty_of(*v)).unwrap_or_else(|| Type::int(32, false));
                let aw = opsize_ty(&aty, self.ctx.model, self.ctx.structs).min(self.ptr_sz as u8);
                self.load_val(args[0], Reg::RAX, aw);
                if aw >= 2 { self.emit("bswap", aw, vec![Operand::Reg(Reg::RAX)]); }
                self.store_val(dst, Reg::RAX, rw);
            }
            "expect" | "launder" => {
                if let Some(a0) = args.first() { self.copy_val(*a0, dst); }
            }
            "assume_aligned" => {
                if let Some(a0) = args.first() { self.copy_val(*a0, dst); }
            }
            "object_size" => {
                self.load_imm(Reg::RAX, -1, rw);
                self.store_val(dst, Reg::RAX, rw);
            }
            "trap" | "unreachable" => {
                self.emit("ud2", 0, vec![]);
            }
            "frame_address" => {
                let pw = self.ptr_sz as u8;
                self.load_val(args[0], Reg::RCX, pw);
                self.mov_rr(Reg::RAX, Reg::RBP, pw);
                let l_loop = self.new_label("frloop");
                let l_done = self.new_label("frdone");
                self.items.push(AsmItem::Label(l_loop.clone()));
                self.emit("test", pw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.jcc("je", &l_done);
                self.emit("mov", pw, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RAX)]);
                self.emit("dec", pw, vec![Operand::Reg(Reg::RCX)]);
                self.jmp(&l_loop);
                self.items.push(AsmItem::Label(l_done));
                self.store_val(dst, Reg::RAX, pw);
            }
            "return_address" => {
                let pw = self.ptr_sz as u8;
                self.load_val(args[0], Reg::RCX, pw);
                self.mov_rr(Reg::RAX, Reg::RBP, pw);
                let l_loop = self.new_label("retloop");
                let l_done = self.new_label("retdone");
                self.items.push(AsmItem::Label(l_loop.clone()));
                self.emit("test", pw, vec![Operand::Reg(Reg::RCX), Operand::Reg(Reg::RCX)]);
                self.jcc("je", &l_done);
                self.emit("mov", pw, vec![mem_reg(Reg::RAX, 0), Operand::Reg(Reg::RAX)]);
                self.emit("dec", pw, vec![Operand::Reg(Reg::RCX)]);
                self.jmp(&l_loop);
                self.items.push(AsmItem::Label(l_done));
                self.emit("mov", pw, vec![mem_reg(Reg::RAX, self.ptr_sz as i64), Operand::Reg(Reg::RAX)]);
                self.store_val(dst, Reg::RAX, pw);
            }
            _ => return Err(format!("codegen: unsupported builtin '@builtin.{}'", key)),
        }
        Ok(())
    }

    // ---- inline asm ----
    fn gen_inline_asm(&mut self, template: &str, outputs: &[crate::ir::AsmOut], inputs: &[(String, Option<String>, ValueId)], clobbers: &[String], targets: &[(String, crate::ir::BlockId)]) {
        // Split real inputs from output-temp aux inputs. Lowering prepends one
        // alloca temp per output (constraint augmented with 'm', name None) before
        // the real inputs; that structural rule is authoritative. The template
        // index heuristic is only a fallback (templates may skip operand indices).
        let mut aux_temps: Vec<ValueId> = Vec::new();
        let mut real_inputs: Vec<(String, Option<String>, ValueId)> = inputs.to_vec();
        if !outputs.is_empty() && !inputs.is_empty() {
            let k = outputs.len();
            let first_k_alloca = inputs.len() >= k
                && inputs[..k].iter().all(|x| matches!(self.find_instr(x.2).map(|i| &i.kind), Some(InstrKind::Alloca { .. })));
            let first_k_m = inputs.len() >= k && inputs[..k].iter().all(|x| x.0.contains('m'));
            if first_k_alloca || first_k_m {
                aux_temps = inputs[..k].iter().map(|x| x.2).collect();
                real_inputs = inputs[k..].to_vec();
            } else if let Some(u) = template_max_index(template) {
                let real_est = u.saturating_sub(outputs.len());
                if inputs.len() > real_est && real_est > 0 {
                    aux_temps = inputs[real_est..].iter().map(|x| x.2).collect();
                    real_inputs = inputs[..real_est].to_vec();
                }
            }
        }
        #[derive(Clone, Copy, PartialEq)]
        enum Kind { Gp, Xmm, Mem, Specific(Reg), Imm, St }
        #[derive(Clone)]
        struct OpDesc {
            constraint: String,
            name: Option<String>,
            val: Option<ValueId>,
            temp_ptr: Option<ValueId>,
            is_output: unified_is_output,
            kind: Kind,
            reg: Option<Reg>,
            base_reg: Option<Reg>,
            mem_text: Option<String>,
            early_clobber: bool,
            plus: bool,
        }
        type unified_is_output = bool;
        let mut descs: Vec<OpDesc> = Vec::new();
        for (i, o) in outputs.iter().enumerate() {
            descs.push(OpDesc {
                constraint: o.constraint.clone(), name: o.name.clone(), val: None,
                temp_ptr: aux_temps.get(i).copied(), is_output: true, kind: Kind::Gp, reg: None, base_reg: None, mem_text: None,
                early_clobber: o.constraint.contains('&'), plus: o.constraint.contains('+'),
            });
        }
        for (c, n, v) in &real_inputs {
            descs.push(OpDesc {
                constraint: c.clone(), name: n.clone(), val: Some(*v), temp_ptr: None, is_output: false, kind: Kind::Gp, reg: None, base_reg: None, mem_text: None,
                early_clobber: c.contains('&'), plus: c.contains('+'),
            });
        }
        let n_out = outputs.len();
        // clobbered regs
        let mut clobbered: Vec<Reg> = Vec::new();
        for c in clobbers {
            if let Some(r) = Reg::from_name(c) { clobbered.push(r); }
        }
        // Caller-saved regs first, then callee-saved ones (saved/restored around
        // the asm below). A template may clobber every caller-saved register,
        // as the kernel's call_on_irqstack inline asm does; its "r" operands
        // then have to land in rbx/r12-r15.
        let gp_pool: Vec<Reg> = if self.is64 {
            vec![Reg::RAX, Reg::RCX, Reg::RDX, Reg::RSI, Reg::RDI, Reg::R8, Reg::R9, Reg::R10, Reg::R11,
                 Reg::RBX, Reg::R12, Reg::R13, Reg::R14, Reg::R15]
        } else {
            vec![Reg::RAX, Reg::RCX, Reg::RDX, Reg::RBX, Reg::RSI, Reg::RDI]
        };
        let value_ty_for = |d: &OpDesc, this: &Self| -> Type {
            if let Some(v) = d.val { return this.val_ty_of(v); }
            if let Some(tp) = d.temp_ptr {
                if let Some(p) = this.pointee_ty(tp) { return p; }
            }
            if this.is64 { Type::int(64, true) } else { Type::int(32, true) }
        };
        // choose kinds
        for d in descs.iter_mut() {
            let c = d.constraint.clone();
            let vty = value_ty_for(d, self);
            let mut specific: Option<Reg> = None;
            for ch in c.chars() {
                specific = match ch {
                    'a' => Some(Reg::RAX), 'b' => Some(Reg::RBX), 'c' => Some(Reg::RCX), 'd' => Some(Reg::RDX),
                    'S' => Some(Reg::RSI), 'D' => Some(Reg::RDI), _ => specific,
                };
                if specific.is_some() { break; }
            }
            if let Some(r) = specific {
                d.kind = Kind::Specific(r);
            } else if c.contains('f') || c.contains('t') || c.contains('u') {
                d.kind = Kind::St;
            } else if c.contains('x') || c.contains('v') || c.contains('w') {
                d.kind = Kind::Xmm;
            } else if c.contains('r') || c.contains('q') || c.contains('l') {
                d.kind = Kind::Gp;
            } else if c.contains('m') || c.contains('o') || c.contains('V') || c.contains('s') {
                if d.is_output && d.temp_ptr.is_none() { d.kind = Kind::Gp; } else { d.kind = Kind::Mem; }
            } else if c.contains('i') || c.contains('n') {
                // PIC: an "i" operand bound to a global/label address
                // (e.g. percpu_stable_op's &pcpu_hot, computed-goto labels
                // in vdso) cannot be an absolute immediate (R_X86_64_32S
                // is rejected by ld in ET_DYN); route it through the
                // GOT/lea-loaded memory operand path instead.
                let pic_indirect = self.ctx.opts.pic && d.val.map(|v| {
                    matches!(self.find_instr(v).map(|i| &i.kind),
                        Some(InstrKind::ConstGlobal(..)) | Some(InstrKind::ConstBlockAddr(..)))
                }).unwrap_or(false);
                d.kind = if pic_indirect { Kind::Mem } else { Kind::Imm };
            } else if vty.is_float() {
                d.kind = Kind::Xmm;
            } else {
                d.kind = Kind::Gp;
            }
        }
        let mut used_gp: Vec<Reg> = Vec::new();
        let mut used_xmm: Vec<usize> = Vec::new();
        let mut used_st: Vec<usize> = Vec::new();
        let mut alloc_gp = |used: &mut Vec<Reg>, avoid: &[Reg]| -> Option<Reg> {
            for r in &gp_pool {
                if !used.contains(r) && !avoid.contains(r) && !clobbered.contains(r) { return Some(*r); }
            }
            None
        };
        // Reserve outputs with explicit register constraints (e.g. "=&c")
        // before allocating inputs. Tied inputs ("0", "1", ...) may allocate
        // their referenced output early; without this the output's specific
        // register would be lost and implicit-register templates such as
        // `rep movsq` would read the wrong registers.
        for idx in 0..n_out {
            if descs[idx].reg.is_some() { continue; }
            if let Kind::Specific(r) = descs[idx].kind {
                descs[idx].reg = Some(r);
                if !used_gp.contains(&r) { used_gp.push(r); }
            }
        }
        // allocate inputs first (indices >= n_out)
        let mut input_gp_regs: Vec<Reg> = Vec::new();
        for idx in n_out..descs.len() {
            // Digit constraint ("0".."9"): this input must share the register of
            // output operand N. Allocate that output's register now and tie.
            let cons = descs[idx].constraint.clone();
            if cons.len() == 1 && cons.chars().next().is_some_and(|c| c.is_ascii_digit()) {
                let d = cons.chars().next().unwrap().to_digit(10).unwrap() as usize;
                if d < n_out && descs[d].reg.is_none() {
                    if descs[d].kind == Kind::St {
                        let oc = descs[d].constraint.clone();
                        let want = if oc.contains('u') { Some(1usize) } else if oc.contains('t') { Some(0) } else { None };
                        let si = match want { Some(n) => n, None => (0..8).find(|x| !used_st.contains(x)).unwrap_or(0) };
                        descs[d].reg = Some(st_reg(si));
                        if !used_st.contains(&si) { used_st.push(si); }
                    } else if let Some(r) = alloc_gp(&mut used_gp, &[]) {
                        // allocate output d now (GP pool), skipping early-clobber avoid logic
                        descs[d].reg = Some(r);
                        used_gp.push(r);
                    }
                }
                if d < n_out {
                    if let Some(r) = descs[d].reg {
                        if descs[d].kind == Kind::St {
                            descs[idx].reg = Some(r);
                            descs[idx].kind = Kind::St;
                            continue;
                        }
                        descs[idx].reg = Some(r);
                        descs[idx].kind = Kind::Gp;
                        input_gp_regs.push(r);
                        continue;
                    }
                }
            }
            let kind = descs[idx].kind.clone();
            match kind {
                Kind::Specific(r) => { descs[idx].reg = Some(r); if !used_gp.contains(&r) { used_gp.push(r); } input_gp_regs.push(r); }
                Kind::Gp => {
                    if let Some(r) = alloc_gp(&mut used_gp, &[]) { descs[idx].reg = Some(r); used_gp.push(r); input_gp_regs.push(r); }
                }
                Kind::Xmm => {
                    for i in 0..16usize { if !used_xmm.contains(&i) { descs[idx].reg = Some(xmm_reg(i)); used_xmm.push(i); break; } }
                }
                Kind::St => {
                    let c = descs[idx].constraint.clone();
                    let want = if c.contains('u') { Some(1usize) } else if c.contains('t') { Some(0) } else { None };
                    let si = match want { Some(n) => n, None => (0..8).find(|x| !used_st.contains(x)).unwrap_or(0) };
                    descs[idx].reg = Some(st_reg(si));
                    if !used_st.contains(&si) { used_st.push(si); }
                }
                Kind::Imm => {}
                Kind::Mem => {}
            }
        }
        // outputs
        for idx in 0..n_out {
            if descs[idx].reg.is_some() { continue; }
            let dkind = descs[idx].kind.clone();
            let early = descs[idx].early_clobber;
            let plus = descs[idx].plus;
            // '+' reuse matching input reg by name
            if plus {
                let oname = descs[idx].name.clone();
                let mut reused: Option<Reg> = None;
                for j in n_out..descs.len() {
                    if descs[j].name.is_some() && descs[j].name == oname { reused = descs[j].reg; break; }
                }
                if reused.is_some() && matches!(dkind, Kind::Gp | Kind::Specific(_)) && !early {
                    descs[idx].reg = reused;
                    continue;
                }
            }
            match dkind {
                Kind::Specific(r) => { descs[idx].reg = Some(r); if !used_gp.contains(&r) { used_gp.push(r); } }
                Kind::Gp => {
                    let avoid: Vec<Reg> = if early { let mut v = input_gp_regs.clone(); v.extend(clobbered.iter().copied()); v } else { Vec::new() };
                    if let Some(r) = alloc_gp(&mut used_gp, &avoid) { descs[idx].reg = Some(r); used_gp.push(r); }
                    else if let Some(r) = alloc_gp(&mut used_gp, &[]) { descs[idx].reg = Some(r); used_gp.push(r); }
                    else if !input_gp_regs.is_empty() { descs[idx].reg = Some(input_gp_regs[0]); }
                    else { descs[idx].kind = Kind::Mem; }
                }
                Kind::Xmm => {
                    for i in 0..16usize { if !used_xmm.contains(&i) { descs[idx].reg = Some(xmm_reg(i)); used_xmm.push(i); break; } }
                }
                Kind::St => {
                    let c = descs[idx].constraint.clone();
                    let want = if c.contains('u') { Some(1usize) } else if c.contains('t') { Some(0) } else { None };
                    let si = match want { Some(n) => n, None => (0..8).find(|x| !used_st.contains(x)).unwrap_or(0) };
                    descs[idx].reg = Some(st_reg(si));
                    if !used_st.contains(&si) { used_st.push(si); }
                }
                Kind::Imm => { descs[idx].kind = Kind::Mem; }
                Kind::Mem => {}
            }
        }
        // memory operand texts + base regs
        let rbp_name = if self.is64 { "%rbp" } else { "%ebp" };
        let mut used_base: Vec<Reg> = Vec::new();
        let allocated_regs: Vec<Reg> = descs.iter().filter_map(|x| x.reg).collect();
        for d in descs.iter_mut() {
            if d.kind != Kind::Mem { continue; }
            let v = if d.is_output { d.temp_ptr } else { d.val };
            let vid = match v { Some(x) => x, None => { d.kind = Kind::Gp; continue; } };
            if let Some(disp) = self.alloca_storage.get(&vid.0).copied() {
                d.mem_text = Some(format!("{}({})", disp, rbp_name));
            } else {
                // pick a base scratch not used as allocated reg
                let mut chosen: Option<Reg> = None;
                for r in gp_pool.iter().chain(std::iter::once(&Reg::R10)).chain(std::iter::once(&Reg::R11)) {
                    let allocated = allocated_regs.contains(r);
                    if !allocated && !used_base.contains(r) && !clobbered.contains(r) { chosen = Some(*r); break; }
                }
                if chosen.is_none() {
                    for r in gp_pool.iter() { if !allocated_regs.contains(r) { chosen = Some(*r); break; } }
                }
                let br = chosen.unwrap_or(Reg::RAX);
                used_base.push(br);
                d.base_reg = Some(br);
                d.mem_text = Some(format!("({})", br.name(self.ptr_sz as u8)));
            }
        }
        // operand text fn
        let operand_text = |d: &OpDesc, this: &Self| -> String {
            match d.kind {
                Kind::Mem => d.mem_text.clone().unwrap_or_else(|| "0(%rbp)".to_string()),
                Kind::Imm => {
                    let v = d.val.and_then(|vid| this.find_instr(vid));
                    match v.map(|ins| &ins.kind) {
                        Some(InstrKind::ConstInt(v)) => format!("${}", v),
                        Some(InstrKind::ConstGlobal(sym, add)) => {
                            if *add == 0 { format!("${}", sym) }
                            else if *add > 0 { format!("${}+{}", sym, add) }
                            else { format!("${}-{}", sym, -add) }
                        }
                        Some(InstrKind::ConstBlockAddr(fname, label)) => {
                            format!("${}", resolve_block_addr(this.ctx.funcs, fname, label))
                        }
                        _ => "$0".to_string(),
                    }
                }
                Kind::Xmm => d.reg.map(|r| r.name(0)).unwrap_or_else(|| "%xmm0".to_string()),
                Kind::St => d.reg.map(|r| r.name(0)).unwrap_or_else(|| "%st(0)".to_string()),
                _ => {
                    let r = d.reg.unwrap_or(Reg::RAX);
                    let vty = value_ty_for(d, this);
                    let sz = if r.is_xmm() { 0 } else { opsize_ty(&vty, this.ctx.model, this.ctx.structs) };
                    r.name(sz)
                }
            }
        };
        // substitution
        let const_texts: Vec<Option<String>> = descs.iter().map(|d| {
            d.val.and_then(|vid| self.find_instr(vid)).and_then(|ins| match &ins.kind {
                InstrKind::ConstInt(v) => Some(v.to_string()),
                _ => None,
            })
        }).collect();
        let sized_texts: Vec<Option<[String; 5]>> = descs.iter().map(|d| {
            match d.reg {
                Some(r) if !r.is_xmm() && !r.is_st() => {
                    let hi = match r {
                        Reg::RAX => "%ah".to_string(), Reg::RBX => "%bh".to_string(),
                        Reg::RCX => "%ch".to_string(), Reg::RDX => "%dh".to_string(),
                        _ => r.name(1),
                    };
                    Some([r.name(1), r.name(2), r.name(4), r.name(8), hi])
                }
                _ => None,
            }
        }).collect();
        let label_texts: Vec<(String, String)> = targets.iter().map(|(n, b)| (n.clone(), self.block_label(*b))).collect();
        let substituted = substitute_template(template, &descs.iter().map(|d| operand_text(d, self)).collect::<Vec<_>>(), &descs.iter().map(|d| d.name.clone()).collect::<Vec<_>>(), &const_texts, &label_texts, &sized_texts);
        // saved callee regs among allocated
        let mut saved_callee: Vec<Reg> = Vec::new();
        for d in &descs {
            if let Some(r) = d.reg {
                let callee_saved = if self.is64 {
                    matches!(r, Reg::RBX | Reg::R12 | Reg::R13 | Reg::R14 | Reg::R15)
                } else {
                    matches!(r, Reg::RBX | Reg::RSI | Reg::RDI)
                };
                if callee_saved && !saved_callee.contains(&r) { saved_callee.push(r); }
            }
        }
        for r in &saved_callee {
            self.emit("push", self.ptr_sz as u8, vec![Operand::Reg(*r)]);
        }
        // load memory bases
        for d in descs.clone() {
            if d.kind == Kind::Mem {
                if let (Some(br), Some(vid)) = (d.base_reg, if d.is_output { d.temp_ptr } else { d.val }) {
                    self.load_val(vid, br, self.ptr_sz as u8);
                }
            }
        }
        // load register inputs
        for idx in n_out..descs.len() {
            let d = descs[idx].clone();
            if let (Some(vid), Some(r)) = (d.val, d.reg) {
                match d.kind {
                    Kind::Xmm => {
                        let vty = self.val_ty_of(vid);
                        if vty.is_float() {
                            self.load_float_val(vid, r);
                        } else {
                            self.load_val(vid, Reg::RAX, opsize_ty(&vty, self.ctx.model, self.ctx.structs));
                            if opsize_ty(&vty, self.ctx.model, self.ctx.structs) == 4 { self.emit("movd", 0, vec![Operand::Reg(Reg::RAX), Operand::Reg(r)]); }
                            else { self.emit("movq", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(r)]); }
                        }
                    }
                    Kind::Mem => {}
                    Kind::St => {
                        // loaded in stack-slot order below
                    }
                    Kind::Imm => {}
                    _ => {
                        let vty = self.val_ty_of(vid);
                        let w = opsize_ty(&vty, self.ctx.model, self.ctx.structs);
                        self.load_val(vid, r, w);
                    }
                }
            }
        }
        // x87 inputs: fld pushes onto st(0), so load operands from the highest
        // target stack slot downward to finish with each value in its slot.
        let mut st_inputs: Vec<usize> = (n_out..descs.len())
            .filter(|&i| descs[i].kind == Kind::St && descs[i].val.is_some())
            .collect();
        st_inputs.sort_by_key(|&i| std::cmp::Reverse(descs[i].reg.map(|r| r.num()).unwrap_or(0)));
        for idx in st_inputs {
            let d = descs[idx].clone();
            if let Some(vid) = d.val {
                let vty = self.val_ty_of(vid);
                let (op, sz) = match float_bits(&vty) { Some(32) => ("fld", 4u8), Some(80) => ("fldt", 0u8), _ => ("fld", 8u8) };
                self.emit(op, sz, vec![self.home_op(vid)]);
            }
        }
        // load '+' output initial values (from same-named input, or from temp memory)
        for idx in 0..n_out {
            let d = descs[idx].clone();
            if !d.plus { continue; }
            let target_reg = match d.reg { Some(r) => r, None => continue };
            let mut init_val: Option<ValueId> = None;
            for j in n_out..descs.len() {
                if d.name.is_some() && descs[j].name == d.name { init_val = descs[j].val; break; }
            }
            if descs[idx].reg.is_some() && init_val.is_some() {
                // if reg was reused from that input, already loaded
                let reused = (n_out..descs.len()).any(|j| descs[j].reg == d.reg && descs[j].val == init_val);
                if reused { continue; }
            }
            if let Some(vid) = init_val {
                match d.kind {
                    Kind::Xmm => { let vty = self.val_ty_of(vid); if vty.is_float() { self.load_float_val(vid, target_reg); } else { self.load_val(vid, target_reg, opsize_ty(&vty, self.ctx.model, self.ctx.structs)); } }
                    Kind::St => { let vty = self.val_ty_of(vid); let (op, sz) = match float_bits(&vty) { Some(32) => ("fld", 4u8), Some(80) => ("fldt", 0u8), _ => ("fld", 8u8) }; self.emit(op, sz, vec![self.home_op(vid)]); }
                    Kind::Imm => {}
                    Kind::Mem => {}
                    _ => { let vty = self.val_ty_of(vid); self.load_val(vid, target_reg, opsize_ty(&vty, self.ctx.model, self.ctx.structs)); }
                }
            } else if let Some(tp) = d.temp_ptr {
                // initial value lives in temp memory
                match d.kind {
                    Kind::Mem => {}
                    Kind::Xmm => {
                        if let Some(disp) = self.alloca_storage.get(&tp.0).copied() {
                            let pty = self.pointee_ty(tp).unwrap_or_else(|| Type::float_ty(64));
                            let op = if float_bits(&pty) == Some(32) { "movss" } else { "movsd" };
                            self.emit(op, 0, vec![mem_rbp(disp), Operand::Reg(target_reg)]);
                        } else {
                            self.load_val(tp, Reg::RAX, self.ptr_sz as u8);
                            self.emit("movsd", 0, vec![mem_reg(Reg::RAX, 0), Operand::Reg(target_reg)]);
                        }
                    }
                    _ => {
                        let w = opsize_ty(&value_ty_for(&d, self), self.ctx.model, self.ctx.structs);
                        if let Some(disp) = self.alloca_storage.get(&tp.0).copied() {
                            self.emit("mov", w, vec![mem_rbp(disp), Operand::Reg(target_reg)]);
                        } else {
                            self.load_val(tp, Reg::RAX, self.ptr_sz as u8);
                            self.emit("mov", w, vec![mem_reg(Reg::RAX, 0), Operand::Reg(target_reg)]);
                        }
                    }
                }
            }
        }
        self.scope_counter += 1;
        let scope = self.func_idx as u32 * 100000 + self.scope_counter;
        match parse_raw_text(&substituted, self.ctx.target.arch, scope, &self.cur_section.clone()) {
            Ok(items) => {
                for it in &items {
                    if let AsmItem::Section { name, .. } = it { self.cur_section = name.clone(); }
                }
                self.items.extend(items);
            }
            Err(e) => {
                if std::env::var_os("RCC_DEBUG_ASM").is_some() {
                    eprintln!("asm fragment parse failed: {} | template={:?}", e, substituted);
                }
                for line in substituted.lines() {
                    if !line.trim().is_empty() {
                        self.items.push(AsmItem::RawText(line.to_string()));
                    }
                }
            }
        }
        // store register outputs to temps
        for idx in 0..n_out {
            let d = descs[idx].clone();
            if d.kind == Kind::Mem { continue; }
            let (tp, r) = match (d.temp_ptr, d.reg) { (Some(tp), Some(r)) => (tp, r), _ => continue };
            let oty = value_ty_for(&d, self);
            if d.kind == Kind::St {
                let (op, sz) = match float_bits(&oty) { Some(32) => ("fstp", 4u8), Some(80) => ("fstpt", 0u8), _ => ("fstp", 8u8) };
                if let Some(disp) = self.alloca_storage.get(&tp.0).copied() {
                    self.emit(op, sz, vec![mem_rbp(disp)]);
                } else {
                    let scratch = if r == Reg::RAX { Reg::RCX } else { Reg::RAX };
                    self.load_val(tp, scratch, self.ptr_sz as u8);
                    self.emit(op, sz, vec![mem_reg(scratch, 0)]);
                }
            } else if d.kind == Kind::Xmm {
                if let Some(disp) = self.alloca_storage.get(&tp.0).copied() {
                    let op = if float_bits(&oty) == Some(32) { "movss" } else { "movsd" };
                    self.emit(op, 0, vec![Operand::Reg(r), mem_rbp(disp)]);
                } else {
                    let scratch = if r == Reg::RAX { Reg::RCX } else { Reg::RAX };
                    self.load_val(tp, scratch, self.ptr_sz as u8);
                    let op = if float_bits(&oty) == Some(32) { "movss" } else { "movsd" };
                    self.emit(op, 0, vec![Operand::Reg(r), mem_reg(scratch, 0)]);
                }
            } else {
                let w = opsize_ty(&oty, self.ctx.model, self.ctx.structs);
                if let Some(disp) = self.alloca_storage.get(&tp.0).copied() {
                    self.emit("mov", w, vec![Operand::Reg(r), mem_rbp(disp)]);
                } else {
                    let scratch = if r == Reg::RAX { Reg::RCX } else { Reg::RAX };
                    // if scratch equals another allocated reg with pending output, pick R10/R8 fallback
                    let scratch = if descs.iter().take(n_out).any(|x| x.reg == Some(scratch) && x.reg != Some(r)) {
                        if self.is64 { Reg::R10 } else { scratch }
                    } else { scratch };
                    self.load_val(tp, scratch, self.ptr_sz as u8);
                    self.emit("mov", w, vec![Operand::Reg(r), mem_reg(scratch, 0)]);
                }
            }
        }
        for r in saved_callee.iter().rev() {
            self.emit("pop", self.ptr_sz as u8, vec![Operand::Reg(*r)]);
        }
    }
}

// ---------------- generated-function asm peephole ----------------
//
// Codegen deliberately uses memory homes for every SSA value. These local
// passes clean up the resulting redundancies on the emitted AsmProgram:
//  * fold `mov $imm, reg; mov reg, home` into a direct immediate store;
//  * forward home store -> reload into register moves/elision;
//  * delete stores to SSA homes that are never read in the function;
//  * delete dead flag-neutral register definitions (using local liveness).
// SSA home slots are never address-taken except for explicit `lea` uses
// (which we mark escaped and exclude).

fn is_gp_reg(r: Reg) -> bool {
    matches!(r, Reg::RAX | Reg::RCX | Reg::RDX | Reg::RBX | Reg::RSP | Reg::RBP | Reg::RSI | Reg::RDI
        | Reg::R8 | Reg::R9 | Reg::R10 | Reg::R11 | Reg::R12 | Reg::R13 | Reg::R14 | Reg::R15)
}

fn gp_bit(r: Reg) -> u16 {
    match r {
        Reg::RAX => 1 << 0, Reg::RCX => 1 << 1, Reg::RDX => 1 << 2, Reg::RBX => 1 << 3,
        Reg::RSP => 1 << 4, Reg::RBP => 1 << 5, Reg::RSI => 1 << 6, Reg::RDI => 1 << 7,
        Reg::R8 => 1 << 8, Reg::R9 => 1 << 9, Reg::R10 => 1 << 10, Reg::R11 => 1 << 11,
        Reg::R12 => 1 << 12, Reg::R13 => 1 << 13, Reg::R14 => 1 << 14, Reg::R15 => 1 << 15,
        _ => 0,
    }
}

fn home_slot_of(op: &Operand, homes: &HashMap<i64, i64>) -> Option<i64> {
    if let Operand::Mem(m) = op {
        if m.base == Some(Reg::RBP) && m.index.is_none() && m.sym.is_none() && m.seg == 0
            && homes.get(&m.disp) == Some(&m.disp) {
            return Some(m.disp);
        }
    }
    None
}

/// Owning home slot for any byte offset inside a slot (base or sub-field).
fn home_owner_of(op: &Operand, homes: &HashMap<i64, i64>) -> Option<i64> {
    if let Operand::Mem(m) = op {
        if m.base == Some(Reg::RBP) && m.index.is_none() && m.sym.is_none() && m.seg == 0 {
            return homes.get(&m.disp).copied();
        }
    }
    None
}

fn add_op_read_regs(op: &Operand, reads: &mut Vec<Reg>) {
    match op {
        Operand::Reg(r) if is_gp_reg(*r) => reads.push(*r),
        Operand::Mem(m) => {
            if let Some(b) = m.base { if is_gp_reg(b) { reads.push(b); } }
            if let Some(i) = m.index { if is_gp_reg(i) { reads.push(i); } }
        }
        _ => {}
    }
}

fn setcc_op(op: &str) -> bool {
    op.starts_with("set") && op.len() > 3
}

fn is_movx_op(op: &str) -> bool {
    matches!(op, "movzx" | "movsx" | "movsxd")
        || (op.len() == 6 && (op.starts_with("movz") || op.starts_with("movs")))
}

fn is_cf_op(op: &str) -> bool {
    (op.starts_with('j') && op.len() > 1)
        || matches!(op, "ret" | "retq" | "ud2" | "iret" | "iretd" | "iretq" | "sysret" | "sysexit"
            | "loop" | "loope" | "loopne" | "jecxz" | "jrcxz" | "int" | "int3" | "syscall" | "sysenter"
            | "hlt" | "into")
}

/// Home slots read by an instruction (conservative: unknown ops treat every
/// home operand as read).
fn home_reads_of(insn: &Insn, homes: &HashMap<i64, i64>) -> Vec<i64> {
    let op = insn.op.as_str();
    let mut out = Vec::new();
    if op == "lea" || op == "pop" {
        return out;
    }
    if setcc_op(op) {
        return out;
    }
    let store_like = matches!(op, "mov" | "movss" | "movsd" | "movups" | "movaps" | "movdqu" | "movd" | "movq");
    if store_like {
        if let Some(a) = insn.args.first() {
            if let Some(s) = home_owner_of(a, homes) {
                out.push(s);
            }
        }
        return out;
    }
    for a in &insn.args {
        if let Some(s) = home_owner_of(a, homes) {
            out.push(s);
        }
    }
    out
}

fn pure_store_slot(insn: &Insn, homes: &HashMap<i64, i64>) -> Option<i64> {
    if !insn.prefixes.is_empty() {
        return None;
    }
    let op = insn.op.as_str();
    let store_like = matches!(op, "mov" | "movss" | "movsd" | "movups" | "movaps" | "movdqu" | "movd" | "movq");
    if !store_like || insn.args.len() != 2 {
        return None;
    }
    if matches!(insn.args[0], Operand::Mem(_)) {
        return None;
    }
    home_slot_of(&insn.args[1], homes)
}

fn pass_dead_home_stores(items: &mut Vec<AsmItem>, homes: &HashMap<i64, i64>) -> bool {
    let mut reads: HashSet<i64> = HashSet::new();
    for it in items.iter() {
        if let AsmItem::Instr(insn) = it {
            for s in home_reads_of(insn, homes) {
                reads.insert(s);
            }
        }
    }
    let mut changed = false;
    items.retain(|it| {
        if let AsmItem::Instr(insn) = it {
            if let Some(slot) = pure_store_slot(insn, homes) {
                if !reads.contains(&slot) {
                    changed = true;
                    return false;
                }
            }
        }
        true
    });
    changed
}

fn next_code_item(items: &[AsmItem], mut i: usize) -> Option<usize> {
    i += 1;
    while i < items.len() {
        match &items[i] {
            AsmItem::SwitchLine { .. } => { i += 1; }
            AsmItem::Instr(_) => return Some(i),
            _ => return None,
        }
    }
    None
}

fn pass_fold_imm_stores(items: &mut Vec<AsmItem>, homes: &HashMap<i64, i64>) -> bool {
    let n = items.len();
    let mut changed = false;
    for i in 0..n {
        let mut sym_rep: Option<(Operand, Reg)> = None;
        if let AsmItem::Instr(ins) = &items[i] {
            if ins.op == "mov" && ins.prefixes.is_empty() && ins.args.len() == 2 && ins.size == 4 {
                if let (Operand::ImmSym(n, a, h), Operand::Reg(r)) = (&ins.args[0], &ins.args[1]) {
                    if is_gp_reg(*r) {
                        sym_rep = Some((Operand::ImmSym(n.clone(), *a, *h), *r));
                    }
                }
            }
        }
        if let Some((symop, reg)) = sym_rep {
            if let Some(j) = next_code_item(items, i) {
                let ok = if let AsmItem::Instr(store) = &items[j] {
                    store.prefixes.is_empty() && store.op == "mov" && store.args.len() == 2 && store.size == 4
                        && store.args[0] == Operand::Reg(reg) && matches!(store.args[1], Operand::Mem(_))
                } else { false };
                if ok {
                    if let AsmItem::Instr(store) = &mut items[j] {
                        store.args[0] = symop;
                        changed = true;
                    }
                }
            }
            continue;
        }
        let (imm, reg, width, was_xor) = match &items[i] {
            AsmItem::Instr(ins) if ins.prefixes.is_empty() && ins.args.len() == 2 => {
                match (&ins.args[0], &ins.args[1]) {
                    (Operand::Imm(v), Operand::Reg(r)) if ins.op == "mov" && is_gp_reg(*r) => (*v, *r, ins.size, false),
                    (Operand::Reg(r1), Operand::Reg(r2)) if r1 == r2 && is_gp_reg(*r1) && ins.op == "xor" => (0i64, *r1, ins.size, true),
                    _ => continue,
                }
            }
            _ => continue,
        };
        let Some(j) = next_code_item(items, i) else { continue };
        let mut replaced = None;
        if let AsmItem::Instr(store) = &items[j] {
            if store.prefixes.is_empty() && store.op == "mov" && store.args.len() == 2 && store.size <= width && store.size > 0 {
                if let (Operand::Reg(r2), Operand::Mem(_)) = (&store.args[0], &store.args[1]) {
                    if *r2 == reg {
                        // xor reg,reg + 32-bit store is shorter than a direct
                        // 32-bit immediate-to-memory zero store; keep it.
                        if was_xor && imm == 0 && store.size == 4 {
                            continue;
                        }
                        // On x86-64 a 64-bit immediate store encodes a
                        // sign-extended imm32; only fold values that fit.
                        let fits = store.size != 8
                            || (imm >= i32::MIN as i64 && imm <= i32::MAX as i64);
                        if fits {
                            replaced = Some(trunc_imm(imm as i128, store.size));
                        }
                    }
                }
            }
        }
        if let Some(v) = replaced {
            if let AsmItem::Instr(store) = &mut items[j] {
                store.args[0] = Operand::Imm(v);
                changed = true;
            }
        }
    }
    changed
}

fn written_home_slots(insn: &Insn, homes: &HashMap<i64, i64>) -> Vec<i64> {
    let op = insn.op.as_str();
    let mut out = Vec::new();
    if !insn.prefixes.is_empty() {
        return out;
    }
    let store_like = matches!(op, "mov" | "movss" | "movsd" | "movups" | "movaps" | "movdqu" | "movd" | "movq");
    if is_movx_op(op) {
        return out;
    }
    if store_like {
        if let Some(a) = insn.args.get(1) {
            if let Some(s) = home_owner_of(a, homes) { out.push(s); }
        }
        return out;
    }
    if op == "pop" || setcc_op(op) {
        if let Some(a) = insn.args.first() {
            if let Some(s) = home_owner_of(a, homes) { out.push(s); }
        }
        return out;
    }
    if matches!(op, "add" | "sub" | "adc" | "sbb" | "and" | "or" | "xor" | "shl" | "shr" | "sar"
        | "sal" | "rol" | "ror" | "inc" | "dec" | "neg" | "not" | "imul") {
        if let Some(a) = insn.args.last() {
            if let Some(s) = home_owner_of(a, homes) { out.push(s); }
        }
        return out;
    }
    if op == "lea" || op == "cmp" || op == "test" || op == "push" || op == "call" || is_cf_op(op) {
        return out;
    }
    for a in &insn.args {
        if let Some(s) = home_owner_of(a, homes) { out.push(s); }
    }
    out
}

fn reg_writes_of(insn: &Insn, _is64: bool) -> Option<Vec<Reg>> {
    if !insn.prefixes.is_empty() {
        return None;
    }
    let op = insn.op.as_str();
    let dst_last = |insn: &Insn| -> Option<Reg> {
        match insn.args.last() {
            Some(Operand::Reg(r)) if is_gp_reg(*r) => Some(*r),
            Some(_) => None,
            None => None,
        }
    };
    if setcc_op(op) {
        if let Some(Operand::Reg(r)) = insn.args.first() {
            return Some(if is_gp_reg(*r) { vec![*r] } else { vec![] });
        }
        return Some(vec![]);
    }
    if is_movx_op(op) {
        return match dst_last(insn) {
            Some(r) => Some(vec![r]),
            None => Some(vec![]),
        };
    }
    match op {
        "mov" | "movzx" | "movsx" | "movsxd" | "movabs" | "movss" | "movsd" | "movups" | "movaps"
        | "movdqu" | "movd" | "movq" | "lea" | "cvtsi2ss" | "cvtsi2sd" | "cvttss2si" | "cvttsd2si" => {
            match dst_last(insn) {
                Some(r) => Some(vec![r]),
                None => {
                    if insn.args.is_empty() { None } else { Some(vec![]) }
                }
            }
        }
        "add" | "sub" | "adc" | "sbb" | "and" | "or" | "xor" | "shl" | "shr" | "sar" | "sal"
        | "rol" | "ror" => match dst_last(insn) {
            Some(r) => Some(vec![r]),
            None => Some(vec![]),
        },
        "imul" => {
            if insn.args.len() == 1 {
                Some(vec![Reg::RAX, Reg::RDX])
            } else {
                match dst_last(insn) {
                    Some(r) => Some(vec![r]),
                    None => Some(vec![]),
                }
            }
        }
        "neg" | "not" | "inc" | "dec" => match insn.args.first() {
            Some(Operand::Reg(r)) if is_gp_reg(*r) => Some(vec![*r]),
            _ => Some(vec![]),
        },
        "cmp" | "test" | "nop" | "ucomiss" | "ucomisd" | "comiss" | "comisd" | "fwait" => Some(vec![]),
        "push" => Some(vec![Reg::RSP]),
        "pop" => {
            let mut w = vec![Reg::RSP];
            match insn.args.first() {
                Some(Operand::Reg(r)) if is_gp_reg(*r) => w.push(*r),
                _ => {}
            }
            Some(w)
        }
        "call" | "ret" | "retq" | "ud2" | "leave" => None,
        "cdq" | "cltd" | "cqo" | "cqto" => Some(vec![Reg::RDX]),
        "addss" | "addsd" | "subss" | "subsd" | "mulss" | "mulsd" | "divss" | "divsd" | "sqrtss"
        | "sqrtsd" | "minss" | "minsd" | "maxss" | "maxsd" | "xorps" | "xorpd" | "pxor" | "andps"
        | "andpd" | "orps" | "orpd" | "movaps" | "movups" | "movdqa" | "movdqu" => Some(vec![]),
        "movs" | "movsb" | "movsw" | "movsl" | "movsd" | "stos" | "stosb" | "stosw" | "stosl"
        | "scas" | "scasb" | "cmps" | "cmpsb" => None,
        _ => {
            if is_cf_op(op) { None } else {
                // Conservative: unknown instructions clear register tracking.
                None
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum SlotVal {
    Reg(Reg, u8),
    Imm(i64, u8),
}

fn pass_forward_home_loads(items: &mut Vec<AsmItem>, homes: &HashMap<i64, i64>, is64: bool) -> bool {
    let n = items.len();
    let mut deleted = vec![false; n];
    let mut slot_reg: HashMap<i64, SlotVal> = HashMap::new();
    let mut changed = false;
    for idx in 0..n {
        if let AsmItem::SwitchLine { .. } = &items[idx] { continue; }
        let mut insn = match &items[idx] {
            AsmItem::Instr(i) => i.clone(),
            _ => { slot_reg.clear(); continue; }
        };
        let op = insn.op.clone();
        if op == "call" {
            slot_reg.retain(|_, v| matches!(v, SlotVal::Imm(..)));
            continue;
        }
        if is_cf_op(&op) || !insn.prefixes.is_empty() {
            slot_reg.clear();
            continue;
        }
        let Some(writes) = reg_writes_of(&insn, is64) else {
            slot_reg.clear();
            continue;
        };
        let mut modified = false;
        let mut forwarded: Option<(i64, SlotVal)> = None;
        let mut loaded_slot: Option<(i64, Reg, u8)> = None;
        if op == "mov" && insn.args.len() == 2 {
            if let Operand::Reg(dst) = insn.args[1] {
                if is_gp_reg(dst) {
                    if let Some(slot) = home_slot_of(&insn.args[0], homes) {
                        match slot_reg.get(&slot).copied() {
                            Some(SlotVal::Reg(r, w)) if is_gp_reg(r) && insn.size >= 1 && insn.size <= w => {
                                if r == dst {
                                    // A 32-bit load into the same x86-64
                                    // register zero-extends the upper half;
                                    // keeping RAX in place does not.
                                    if !(is64 && insn.size == 4) {
                                        deleted[idx] = true;
                                        changed = true;
                                        continue;
                                    }
                                } else {
                                    insn.args[0] = Operand::Reg(r);
                                    forwarded = Some((slot, SlotVal::Reg(dst, insn.size)));
                                    modified = true;
                                    changed = true;
                                }
                            }
                            Some(SlotVal::Imm(v, w)) if insn.size >= 1 && insn.size <= w => {
                                insn.args[0] = Operand::Imm(trunc_imm(v as i128, insn.size));
                                modified = true;
                                changed = true;
                            }
                            _ => {
                                loaded_slot = Some((slot, dst, insn.size));
                            }
                        }
                    }
                }
            }
            // Redundant store of the exact value already known to be in the slot.
            if let Some(slot) = home_slot_of(&insn.args[1], homes) {
                if let Operand::Reg(r) = insn.args[0] {
                    if is_gp_reg(r) {
                        if let Some(SlotVal::Reg(mr, mw)) = slot_reg.get(&slot).copied() {
                            if mr == r && mw >= insn.size {
                                deleted[idx] = true;
                                changed = true;
                                continue;
                            }
                        }
                    }
                }
            }
        }
        for s in written_home_slots(&insn, homes) {
            slot_reg.remove(&s);
        }
        for w in &writes {
            slot_reg.retain(|_, v| match v {
                SlotVal::Reg(r, _) => r != w,
                SlotVal::Imm(..) => true,
            });
        }
        if insn.op == "mov" && insn.args.len() == 2 {
            if let Some(slot) = home_slot_of(&insn.args[1], homes) {
                match &insn.args[0] {
                    Operand::Reg(r) if is_gp_reg(*r) => {
                        slot_reg.insert(slot, SlotVal::Reg(*r, insn.size));
                    }
                    Operand::Imm(v) => {
                        slot_reg.insert(slot, SlotVal::Imm(*v, insn.size));
                    }
                    _ => { slot_reg.remove(&slot); }
                }
            }
        }
        if let Some((slot, sv)) = forwarded {
            slot_reg.insert(slot, sv);
        }
        if let Some((slot, dst, w)) = loaded_slot {
            if !modified && !deleted[idx] {
                slot_reg.insert(slot, SlotVal::Reg(dst, w));
            }
        }
        if modified {
            items[idx] = AsmItem::Instr(insn);
        }
    }
    if changed {
        let mut i = 0usize;
        items.retain(|_| {
            let keep = !deleted[i];
            i += 1;
            keep
        });
    }
    changed
}

#[derive(Clone, Debug, Default)]
struct LiveFx {
    reads: Vec<Reg>,
    writes: Vec<Reg>,
    flags_read: bool,
    flags_kill: bool,
    flags_mod: bool,
    has_mem_read: bool,
    has_mem_write: bool,
    can_delete: bool,
}

fn live_effects(insn: &Insn, is64: bool) -> Option<LiveFx> {
    if !insn.prefixes.is_empty() {
        return None;
    }
    let op = insn.op.as_str();
    let mut fx = LiveFx::default();
    if setcc_op(op) {
        if insn.args.len() != 1 { return None; }
        fx.flags_read = true;
        match &insn.args[0] {
            Operand::Reg(r) if is_gp_reg(*r) => {
                fx.reads.push(*r);
                fx.writes.push(*r);
            }
            Operand::Mem(m) => {
                fx.has_mem_write = true;
                if let Some(b) = m.base { if is_gp_reg(b) { fx.reads.push(b); } }
                if let Some(i) = m.index { if is_gp_reg(i) { fx.reads.push(i); } }
            }
            _ => return None,
        }
        return Some(fx);
    }
    let read_src = |opnd: &Operand, fx: &mut LiveFx, mem_is_read: bool| {
        match opnd {
            Operand::Reg(r) if is_gp_reg(*r) => fx.reads.push(*r),
            Operand::Mem(m) => {
                if mem_is_read { fx.has_mem_read = true; }
                if let Some(b) = m.base { if is_gp_reg(b) { fx.reads.push(b); } }
                if let Some(i) = m.index { if is_gp_reg(i) { fx.reads.push(i); } }
            }
            _ => {}
        }
    };
    let write_dst = |opnd: &Operand, size: u8, fx: &mut LiveFx| {
        match opnd {
            Operand::Reg(r) if is_gp_reg(*r) => {
                if size == 1 || size == 2 { fx.reads.push(*r); }
                fx.writes.push(*r);
            }
            Operand::Mem(m) => {
                fx.has_mem_write = true;
                if let Some(b) = m.base { if is_gp_reg(b) { fx.reads.push(b); } }
                if let Some(i) = m.index { if is_gp_reg(i) { fx.reads.push(i); } }
            }
            _ => {}
        }
    };
    if is_movx_op(op) {
        if insn.args.len() != 2 { return None; }
        read_src(&insn.args[0], &mut fx, true);
        let dst_gp = matches!(insn.args[1], Operand::Reg(r) if is_gp_reg(r));
        write_dst(&insn.args[1], insn.size, &mut fx);
        if dst_gp { fx.can_delete = true; }
        return Some(fx);
    }
    match op {
        "mov" | "movzx" | "movsx" | "movsxd" | "movabs" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            let dst_gp = matches!(insn.args[1], Operand::Reg(r) if is_gp_reg(r));
            write_dst(&insn.args[1], insn.size, &mut fx);
            if dst_gp { fx.can_delete = true; }
        }
        "lea" => {
            if insn.args.len() != 2 { return None; }
            match &insn.args[0] {
                Operand::Mem(m) => {
                    if let Some(b) = m.base { if is_gp_reg(b) { fx.reads.push(b); } }
                    if let Some(i) = m.index { if is_gp_reg(i) { fx.reads.push(i); } }
                }
                _ => return None,
            }
            let dst_gp = matches!(insn.args[1], Operand::Reg(r) if is_gp_reg(r));
            write_dst(&insn.args[1], insn.size, &mut fx);
            if dst_gp { fx.can_delete = true; }
        }
        "movss" | "movsd" | "movups" | "movaps" | "movdqu" | "movd" | "movq" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            write_dst(&insn.args[1], insn.size, &mut fx);
        }
        "cmp" | "test" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            read_src(&insn.args[1], &mut fx, true);
            fx.flags_kill = true;
        }
        "add" | "sub" | "and" | "or" | "xor" | "adc" | "sbb" => {
            if insn.args.len() != 2 { return None; }
            if op == "xor" {
                if let (Operand::Reg(r1), Operand::Reg(r2)) = (&insn.args[0], &insn.args[1]) {
                    if r1 == r2 && is_gp_reg(*r1) {
                        if insn.size == 1 || insn.size == 2 {
                            fx.reads.push(*r1);
                        }
                        fx.writes.push(*r1);
                        fx.flags_kill = true;
                        fx.can_delete = true;
                        return Some(fx);
                    }
                }
            }
            read_src(&insn.args[0], &mut fx, true);
            let dst_reg = matches!(insn.args[1], Operand::Reg(r) if is_gp_reg(r));
            if dst_reg {
                if let Operand::Reg(r) = insn.args[1] {
                    fx.reads.push(r);
                }
                write_dst(&insn.args[1], insn.size, &mut fx);
            } else {
                match &insn.args[1] {
                    Operand::Mem(m) => {
                        fx.has_mem_read = true;
                        fx.has_mem_write = true;
                        if let Some(b) = m.base { if is_gp_reg(b) { fx.reads.push(b); } }
                        if let Some(i) = m.index { if is_gp_reg(i) { fx.reads.push(i); } }
                    }
                    _ => return None,
                }
            }
            if op == "adc" || op == "sbb" {
                fx.flags_read = true;
            }
            fx.flags_kill = true;
            if !fx.has_mem_read && !fx.has_mem_write && dst_reg {
                fx.can_delete = true;
            }
        }
        "inc" | "dec" | "neg" | "not" => {
            if insn.args.len() != 1 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            write_dst(&insn.args[0], insn.size, &mut fx);
            if op == "neg" { fx.flags_kill = true; }
            if op == "inc" || op == "dec" { fx.flags_mod = true; }
            if !fx.has_mem_read && !fx.has_mem_write { fx.can_delete = true; }
        }
        "imul" => {
            if insn.args.is_empty() || insn.args.len() > 3 { return None; }
            if insn.args.len() == 1 {
                read_src(&insn.args[0], &mut fx, true);
                fx.reads.push(Reg::RAX);
                fx.writes.push(Reg::RAX);
                fx.writes.push(Reg::RDX);
            } else if insn.args.len() == 2 {
                read_src(&insn.args[0], &mut fx, true);
                if let Operand::Reg(r) = insn.args[1] {
                    if is_gp_reg(r) { fx.reads.push(r); }
                }
                write_dst(&insn.args[1], insn.size, &mut fx);
            } else {
                read_src(&insn.args[1], &mut fx, true);
                write_dst(&insn.args[2], insn.size, &mut fx);
            }
            fx.flags_mod = true;
        }
        "shl" | "shr" | "sar" | "sal" | "rol" | "ror" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, false);
            read_src(&insn.args[1], &mut fx, true);
            write_dst(&insn.args[1], insn.size, &mut fx);
            fx.flags_mod = true;
        }
        "cdq" | "cltd" | "cqo" | "cqto" => {
            fx.reads.push(Reg::RAX);
            fx.writes.push(Reg::RDX);
        }
        "push" => {
            if insn.args.len() != 1 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            fx.writes.push(Reg::RSP);
            fx.has_mem_write = true;
        }
        "pop" => {
            if insn.args.len() != 1 { return None; }
            write_dst(&insn.args[0], insn.size, &mut fx);
            fx.reads.push(Reg::RSP);
            fx.has_mem_read = true;
        }
        "call" => {
            if let Some(opnd) = insn.args.first() {
                read_src(opnd, &mut fx, true);
                if matches!(opnd, Operand::Mem(_)) { fx.has_mem_read = true; }
            }
            if is64 {
                for r in [Reg::RDI, Reg::RSI, Reg::RDX, Reg::RCX, Reg::R8, Reg::R9] { fx.reads.push(r); }
                fx.reads.push(Reg::RAX);
                for r in [Reg::RAX, Reg::RCX, Reg::RDX, Reg::RSI, Reg::RDI, Reg::R8, Reg::R9, Reg::R10, Reg::R11] { fx.writes.push(r); }
            } else {
                for r in [Reg::RAX, Reg::RDX, Reg::RCX] { fx.reads.push(r); }
                for r in [Reg::RAX, Reg::RCX, Reg::RDX] { fx.writes.push(r); }
            }
            fx.flags_kill = true;
            fx.has_mem_read = true;
            fx.has_mem_write = true;
        }
        "nop" => {}
        "ucomiss" | "ucomisd" | "comiss" | "comisd" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            read_src(&insn.args[1], &mut fx, true);
            fx.flags_kill = true;
        }
        "addss" | "addsd" | "subss" | "subsd" | "mulss" | "mulsd" | "divss" | "divsd" | "sqrtss"
        | "sqrtsd" | "minss" | "minsd" | "maxss" | "maxsd" | "xorps" | "xorpd" | "pxor" | "andps"
        | "andpd" | "orps" | "orpd" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            write_dst(&insn.args[1], insn.size, &mut fx);
        }
        "cvtsi2ss" | "cvtsi2sd" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            write_dst(&insn.args[1], insn.size, &mut fx);
        }
        "cvttss2si" | "cvttsd2si" => {
            if insn.args.len() != 2 { return None; }
            read_src(&insn.args[0], &mut fx, true);
            write_dst(&insn.args[1], insn.size, &mut fx);
        }
        _ => return None,
    }
    Some(fx)
}

fn process_live_segment(items: &mut Vec<AsmItem>, seg: &[usize], deleted: &mut [bool], is64: bool, pic: bool, boundary: Option<usize>) -> bool {
    // The frame pointer and stack pointer are fixed function-wide state used
    // by instructions in later blocks; they must stay live across every
    // control-flow boundary.
    let frame_live = gp_bit(Reg::RBP) | gp_bit(Reg::RSP);
    let (mut live, mut flags_live) = match boundary.and_then(|bi| match &items[bi] {
        AsmItem::Instr(i) => Some(i),
        _ => None,
    }) {
        Some(bi) => {
            let op = bi.op.as_str();
            if op == "leave" || op == "ret" || op == "retq" || op == "retl" || op == "retw" || op == "ud2" {
                (gp_bit(Reg::RAX) | gp_bit(Reg::RDX) | frame_live, false)
            } else if op == "jmp" || op.starts_with('j') {
                // The other branch path can still read any register.
                (0xffff, true)
            } else {
                (0xffff, true)
            }
        }
        None => {
            match boundary.and_then(|bi| items.get(bi)) {
                Some(AsmItem::Label(_)) => (0xffff, true),
                Some(AsmItem::SwitchLine { .. }) => (0xffff, true),
                _ => (0xffff, true),
            }
        }
    };
    let mut changed = false;
    for &idx in seg.iter().rev() {
        let insn = match &items[idx] {
            AsmItem::Instr(i) => i.clone(),
            _ => continue,
        };
        let Some(fx) = live_effects(&insn, is64) else {
            live = 0xffff;
            flags_live = true;
            continue;
        };
        let mut write_mask = 0u16;
        for w in &fx.writes { write_mask |= gp_bit(*w); }
        let mut read_mask = 0u16;
        for r in &fx.reads { read_mask |= gp_bit(*r); }
        let writes_dead = (write_mask & live) == 0;
        let flags_ok = !fx.flags_read && !((fx.flags_kill || fx.flags_mod) && flags_live);
        if fx.can_delete && !fx.has_mem_read && !fx.has_mem_write && writes_dead && flags_ok {
            deleted[idx] = true;
            changed = true;
            continue;
        }
        // mov $0, %r32/%r64 -> xor %r,%r is much shorter and flags are
        // provably dead here.
        if !flags_live && insn.prefixes.is_empty() && insn.op == "mov" && insn.size >= 4 && insn.args.len() == 2 {
            if let (Operand::Imm(0), Operand::Reg(r)) = (&insn.args[0], &insn.args[1]) {
                if is_gp_reg(*r) {
                    if let AsmItem::Instr(slot) = &mut items[idx] {
                        slot.op = "xor".to_string();
                        slot.args = vec![Operand::Reg(*r), Operand::Reg(*r)];
                        changed = true;
                    }
                }
            }
        }
        let mut newlive = (live & !write_mask) | read_mask;
        newlive |= 1 << 4; // RSP is always live
        live = newlive;
        if fx.flags_read {
            flags_live = true;
        } else if fx.flags_kill {
            flags_live = false;
        } else if fx.flags_mod {
            // flags may be partially preserved/modified; keep prior state forward
        } else {
            // no flag effect
        }
    }
    changed
}

/// Delete pure register-defining moves/LEAs whose destination is dead across
/// the CFG. Unlike `pass_dead_reg_defs`, this uses full backward liveness, so
/// dead defs immediately before branches are removed too.
fn pass_dead_reg_defs_cfg(items: &mut Vec<AsmItem>, is64: bool) -> bool {
    let Some(live_out) = compute_live_out(items, is64) else { return false };
    let mut deleted = vec![false; items.len()];
    let mut changed = false;
    for i in 0..items.len() {
        let AsmItem::Instr(insn) = &items[i] else { continue };
        if !insn.prefixes.is_empty() || insn.args.len() != 2 { continue; }
        let op = insn.op.as_str();
        let pure = op == "mov" || op == "lea" || is_movx_op(op);
        if !pure { continue; }
        let Operand::Reg(dst) = insn.args[1] else { continue };
        if !is_gp_reg(dst) { continue; }
        if op != "lea" && matches!(insn.args[0], Operand::Mem(_)) { continue; }
        if live_out[i] & gp_bit(dst) != 0 { continue; }
        deleted[i] = true;
        changed = true;
    }
    if changed {
        let mut idx = 0usize;
        items.retain(|_| { let keep = !deleted[idx]; idx += 1; keep });
    }
    changed
}

fn pass_dead_reg_defs(items: &mut Vec<AsmItem>, is64: bool, pic: bool) -> bool {
    let n = items.len();
    let mut deleted = vec![false; n];
    let mut segments: Vec<(Vec<usize>, Option<usize>)> = Vec::new();
    let mut seg: Vec<usize> = Vec::new();
    for idx in 0..n {
        match &items[idx] {
            AsmItem::SwitchLine { .. } => {}
            AsmItem::Instr(insn) => {
                let op = insn.op.as_str();
                if is_cf_op(op) || live_effects(insn, is64).is_none() {
                    if !seg.is_empty() {
                        segments.push((std::mem::take(&mut seg), Some(idx)));
                    }
                } else {
                    seg.push(idx);
                }
            }
            _ => {
                if !seg.is_empty() {
                    segments.push((std::mem::take(&mut seg), Some(idx)));
                }
            }
        }
    }
    if !seg.is_empty() {
        segments.push((seg, None));
    }
    let mut changed = false;
    for (s, boundary) in &segments {
        changed |= process_live_segment(items, s, &mut deleted, is64, pic, *boundary);
    }
    if changed {
        let mut i = 0usize;
        items.retain(|_| {
            let keep = !deleted[i];
            i += 1;
            keep
        });
    }
    changed
}

fn ext_load_src_size(op: &str) -> Option<u8> {
    match op {
        "movzbl" | "movsbl" | "movsbq" => Some(1),
        "movzwl" | "movswl" | "movswq" => Some(2),
        "movslq" | "movsxd" => Some(4),
        _ => None,
    }
}

fn is_ext_load_op(op: &str) -> bool {
    ext_load_src_size(op).is_some()
}

fn is_string_opname(op: &str) -> bool {
    matches!(op,
        "movsb" | "movsw" | "movsl" | "movsq"
        | "cmpsb" | "cmpsw" | "cmpsl" | "cmpsq"
        | "stosb" | "stosw" | "stosl" | "stosq"
        | "lodsb" | "lodsw" | "lodsl" | "lodsq"
        | "scasb" | "scasw" | "scasl" | "scasq"
        | "insb" | "insw" | "insl" | "insq"
        | "outsb" | "outsw" | "outsl" | "outsq")
}


/// Compute backward GP-register liveness for the per-function asm stream.
/// Returns live-out masks (bits from `gp_bit`) for every item, or None when
/// the stream contains data items with no instruction-level CFG.
fn compute_live_out(items: &[AsmItem], is64: bool) -> Option<Vec<u16>> {
    use std::collections::VecDeque;
    let n = items.len();
    let mut labels: HashMap<&str, usize> = HashMap::new();
    for (i, it) in items.iter().enumerate() {
        if let AsmItem::Label(name) = it {
            labels.insert(name.as_str(), i);
        }
    }
    let frame_live = gp_bit(Reg::RBP) | gp_bit(Reg::RSP);
    const ALL_GP: u16 = 0xffff;
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut gens: Vec<u16> = vec![0; n];
    let mut kills: Vec<u16> = vec![0; n];
    for i in 0..n {
        let next = if i + 1 < n { vec![i + 1] } else { Vec::new() };
        match &items[i] {
            AsmItem::Label(_) | AsmItem::SwitchLine { .. } | AsmItem::Section { .. } => {
                succs[i] = next;
            }
            AsmItem::SymbolSize { .. } => {}
            AsmItem::Instr(insn) => {
                let op = insn.op.as_str();
                if op == "jmp" {
                    let target = insn.args.iter().find_map(|a| match a {
                        Operand::Label(s) => Some(s.as_str()),
                        Operand::Sym(s, _, _) => Some(s.as_str()),
                        _ => None,
                    });
                    if let Some(t) = target {
                        if let Some(&ti) = labels.get(t) { succs[i].push(ti); }
                        else { return None; }
                    }
                } else if op.starts_with('j') && op.len() > 1 && op != "jmp" {
                    succs[i] = next;
                    if let Some(Operand::Label(t)) = insn.args.first() {
                        if let Some(&ti) = labels.get(t.as_str()) {
                            succs[i].push(ti);
                        } else { return None; }
                    }
                } else if matches!(op, "ret" | "retq" | "retl" | "retw" | "ud2" | "hlt"
                    | "iret" | "iretd" | "iretq") {
                    // No successors. Preserve return-value registers.
                    if op.starts_with("ret") {
                        gens[i] = gp_bit(Reg::RAX) | gp_bit(Reg::RDX) | frame_live;
                    }
                } else if op == "leave" {
                    succs[i] = next;
                    gens[i] = frame_live;
                    kills[i] = frame_live;
                } else if op == "call" {
                    succs[i] = next;
                    // Conservative: unknown call may read any incoming arg reg
                    // and clobbers caller-saved state.
                    gens[i] = ALL_GP;
                } else if let Some(fx) = live_effects(insn, is64) {
                    succs[i] = next;
                    let mut gm = 0u16;
                    for r in &fx.reads { gm |= gp_bit(*r); }
                    let mut km = 0u16;
                    for w in &fx.writes { km |= gp_bit(*w); }
                    gens[i] = gm | frame_live;
                    kills[i] = km;
                } else {
                    succs[i] = next;
                    gens[i] = ALL_GP;
                }
            }
            _ => return None,
        }
    }
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for i in 0..n {
        for &s in &succs[i] {
            if s < n { preds[s].push(i); }
        }
    }
    let mut live_in: Vec<u16> = vec![0; n];
    let mut live_out: Vec<u16> = vec![0; n];
    let mut queue: VecDeque<usize> = (0..n).collect();
    let mut in_queue: Vec<bool> = vec![true; n];
    while let Some(i) = queue.pop_front() {
        in_queue[i] = false;
        let mut out = 0u16;
        for &s in &succs[i] { out |= live_in[s]; }
        let new_in = (gens[i] | (out & !kills[i]) | frame_live) & ALL_GP;
        if out != live_out[i] || new_in != live_in[i] {
            live_out[i] = out;
            live_in[i] = new_in;
            for &p in &preds[i] {
                if !in_queue[p] { in_queue[p] = true; queue.push_back(p); }
            }
        }
    }
    Some(live_out)
}

fn reg_dead_after(live_out: Option<&[u16]>, idx: usize, reg: Reg, _is64: bool) -> bool {
    if matches!(reg, Reg::RBP | Reg::RSP) { return false; }
    match live_out {
        Some(masks) => masks.get(idx).map(|m| (*m & gp_bit(reg)) == 0).unwrap_or(false),
        None => false,
    }
}

/// Forward immediate stores to SSA homes (`mov $imm, home`) into later
/// plain loads from that home within the same straight-line region.
fn pass_forward_home_imms(items: &mut Vec<AsmItem>, homes: &HashMap<i64, i64>) -> bool {
    let mut slot_imm: HashMap<i64, (i64, u8)> = HashMap::new();
    let mut changed = false;
    let n = items.len();
    for idx in 0..n {
        match &items[idx] {
            AsmItem::SwitchLine { .. } => continue,
            AsmItem::Instr(insn) => {
                let op = insn.op.clone();
                if op == "call" || is_cf_op(&op) || !insn.prefixes.is_empty() {
                    slot_imm.clear();
                    continue;
                }
                let mut insn = insn.clone();
                let mut modified = false;
                if op == "mov" && insn.args.len() == 2 {
                    if let Some(slot) = home_slot_of(&insn.args[0], homes) {
                        if let Some(&(imm, w)) = slot_imm.get(&slot) {
                            if insn.size > 0 && insn.size <= w {
                                insn.args[0] = Operand::Imm(trunc_imm(imm as i128, insn.size));
                                modified = true;
                                changed = true;
                            }
                        }
                    }
                }
                for s in written_home_slots(&insn, homes) {
                    slot_imm.remove(&s);
                }
                if op == "mov" && insn.args.len() == 2 && insn.prefixes.is_empty() {
                    if let Some(slot) = home_slot_of(&insn.args[1], homes) {
                        if let Operand::Imm(v) = insn.args[0] {
                            if insn.size > 0 {
                                slot_imm.insert(slot, (v, insn.size));
                            }
                        }
                    }
                }
                if modified {
                    items[idx] = AsmItem::Instr(insn);
                }
            }
            _ => slot_imm.clear(),
        }
    }
    changed
}

/// Fold `mov regA/imm, regB; mov regB, dst` into `mov regA/imm, dst` when
/// regB is dead afterwards and the second instruction does not address
/// through regB.
fn pass_fold_reg_copies(items: &mut Vec<AsmItem>, is64: bool) -> bool {
    let n = items.len();
    let mut deleted = vec![false; n];
    let mut changed = false;
    let live_out = compute_live_out(items, is64);
    for i in 0..n {
        if deleted[i] { continue; }
        let AsmItem::Instr(first) = &items[i] else { continue };
        if first.op != "mov" || !first.prefixes.is_empty() || first.args.len() != 2 { continue; }
        let Operand::Reg(b) = first.args[1] else { continue };
        if !is_gp_reg(b) { continue; }
        let w1 = first.size;
        if !(1..=4).contains(&w1) { continue; }
        let src_is_reg = match &first.args[0] {
            Operand::Reg(a) if is_gp_reg(*a) && *a != b => true,
            Operand::Reg(_) => false,
            Operand::Imm(_) | Operand::Mem(_) => false,
            _ => continue,
        };
        let src_mem = match &first.args[0] {
            Operand::Mem(m) if m.base != Some(b) && m.index != Some(b) => true,
            Operand::Mem(_) => false,
            _ => false,
        };
        if src_mem {
            // ok
        } else if !src_is_reg && !matches!(first.args[0], Operand::Imm(_)) { continue; }
        let Some(j) = next_code_item(items, i) else { continue };
        if deleted[j] { continue; }
        let new_src = {
            let AsmItem::Instr(second) = &items[j] else { continue };
            if second.op != "mov" || !second.prefixes.is_empty() || second.args.len() != 2 { continue; }
            if second.args[0] != Operand::Reg(b) { continue; }
            let w2 = second.size;
            if w2 == 0 || w2 > w1 || w2 > 4 { continue; }
            match &second.args[1] {
                Operand::Mem(m) => {
                    if m.base == Some(b) || m.index == Some(b) { continue; }
                    if src_mem { continue; }
                }
                Operand::Reg(c) if *c == b => continue,
                Operand::Reg(_) => {}
                _ => continue,
            }
            if src_mem && w2 != w1 { continue; }
            if !reg_dead_after(live_out.as_deref(), j, b, is64) { continue; }
            // x86 has no mov-immediate to segment/control/XMM/x87 registers;
            // only fold an immediate when the destination can encode it.
            if matches!(first.args[0], Operand::Imm(_)) {
                if let Operand::Reg(c) = &second.args[1] {
                    if !is_gp_reg(*c) { continue; }
                }
            }
            match &first.args[0] {
                Operand::Reg(a) => Operand::Reg(*a),
                Operand::Imm(v) => Operand::Imm(trunc_imm(*v as i128, w2)),
                Operand::Mem(m) => Operand::Mem(m.clone()),
                _ => continue,
            }
        };
        if let AsmItem::Instr(second) = &mut items[j] {
            second.args[0] = new_src;
        }
        deleted[i] = true;
        changed = true;
    }
    if changed {
        let mut k = 0usize;
        items.retain(|_| { let keep = !deleted[k]; k += 1; keep });
    }
    changed
}

/// Fold `mov X, regB; movz/movs regB, regC` into a direct extended load from
/// X when regB is dead (or overwritten by the extension) afterwards.
fn pass_fuse_load_extend(items: &mut Vec<AsmItem>, is64: bool) -> bool {
    let n = items.len();
    let mut deleted = vec![false; n];
    let mut changed = false;
    let live_out = compute_live_out(items, is64);
    for i in 0..n {
        if deleted[i] { continue; }
        let AsmItem::Instr(first) = &items[i] else { continue };
        if first.op != "mov" || !first.prefixes.is_empty() || first.args.len() != 2 { continue; }
        let Operand::Reg(b) = first.args[1] else { continue };
        if !is_gp_reg(b) { continue; }
        let w1 = first.size;
        if w1 == 0 || w1 > 4 { continue; }
        match &first.args[0] {
            Operand::Mem(_) => {}
            Operand::Reg(a) if is_gp_reg(*a) && *a != b => {}
            _ => continue,
        }
        let Some(j) = next_code_item(items, i) else { continue };
        if deleted[j] { continue; }
        let new_src = {
            let AsmItem::Instr(second) = &items[j] else { continue };
            let Some(sw) = ext_load_src_size(&second.op) else { continue };
            if second.args.len() != 2 || sw > w1 { continue; }
            if second.args[0] != Operand::Reg(b) { continue; }
            let Operand::Reg(c) = second.args[1] else { continue };
            if !is_gp_reg(c) { continue; }
            if c != b && !reg_dead_after(live_out.as_deref(), j, b, is64) { continue; }
            match &first.args[0] {
                Operand::Mem(m) => Operand::Mem(m.clone()),
                Operand::Reg(a) => Operand::Reg(*a),
                _ => continue,
            }
        };
        if let AsmItem::Instr(second) = &mut items[j] {
            second.args[0] = new_src;
        }
        deleted[i] = true;
        changed = true;
    }
    if changed {
        let mut k = 0usize;
        items.retain(|_| { let keep = !deleted[k]; k += 1; keep });
    }
    changed
}

/// Fold `mov home, reg; ALU/immediate, reg; mov reg, same_home` into a
/// single read-modify-write on the home slot when `reg` is dead afterwards.
/// The ALU op and width are unchanged, so condition flags are preserved too.
fn pass_fold_home_rmw(items: &mut Vec<AsmItem>, homes: &HashMap<i64, i64>, is64: bool) -> bool {
    let n = items.len();
    let mut deleted = vec![false; n];
    let mut changed = false;
    let live_out = compute_live_out(items, is64);
    for i in 0..n {
        if deleted[i] { continue; }
        let AsmItem::Instr(load) = &items[i] else { continue };
        if load.op != "mov" || !load.prefixes.is_empty() || load.args.len() != 2 { continue; }
        let (Operand::Mem(_), Operand::Reg(r)) = (&load.args[0], &load.args[1]) else { continue };
        let r = *r;
        if !is_gp_reg(r) { continue; }
        if load.size == 0 || load.size > 4 { continue; }
        let Some(slot) = home_slot_of(&load.args[0], homes) else { continue };
        let load_size = load.size;
        let Some(j) = next_code_item(items, i) else { continue };
        if deleted[j] { continue; }
        let AsmItem::Instr(opins) = &items[j] else { continue };
        if !opins.prefixes.is_empty() { continue; }
        let op = opins.op.as_str();
        let binary = matches!(op, "add" | "sub" | "and" | "or" | "xor" | "adc" | "sbb" | "shl" | "shr" | "sar" | "sal" | "rol" | "ror");
        let unary = matches!(op, "neg" | "not" | "inc" | "dec");
        let mut mem_src = false;
        if binary {
            if opins.args.len() != 2 || opins.args[1] != Operand::Reg(r) { continue; }
            if matches!(opins.args[0], Operand::Reg(x) if x == r) { continue; }
            match &opins.args[0] {
                Operand::Imm(_) | Operand::Reg(_) => {}
                Operand::Mem(m) => {
                    if matches!(op, "shl" | "shr" | "sar" | "sal" | "rol" | "ror") { continue; }
                    if m.base == Some(r) || m.index == Some(r) { continue; }
                    mem_src = true;
                }
                _ => continue,
            }
            if opins.size != 0 && opins.size != load_size { continue; }
        } else if unary {
            if opins.args.len() != 1 || opins.args[0] != Operand::Reg(r) { continue; }
            if opins.size != 0 && opins.size != load_size { continue; }
        } else { continue; }
        let Some(k) = next_code_item(items, j) else { continue };
        if deleted[k] { continue; }
        let AsmItem::Instr(store) = &items[k] else { continue };
        if store.op != "mov" || !store.prefixes.is_empty() || store.args.len() != 2 { continue; }
        if store.args[0] != Operand::Reg(r) || store.size != load_size { continue; }
        let Some(slot2) = home_slot_of(&store.args[1], homes) else { continue };
        if slot2 != slot { continue; }
        if !reg_dead_after(live_out.as_deref(), k, r, is64) { continue; }
        let mem_dest = store.args[1].clone();
        if mem_src {
            let src_mem = match &items[j] {
                AsmItem::Instr(o) => o.args[0].clone(),
                _ => continue,
            };
            if let AsmItem::Instr(lm) = &mut items[i] { lm.args[0] = src_mem; }
            if let AsmItem::Instr(opmut) = &mut items[j] {
                opmut.args[0] = Operand::Reg(r);
                opmut.args[1] = mem_dest;
            }
            deleted[k] = true;
        } else {
            if let AsmItem::Instr(opmut) = &mut items[j] {
                if binary { opmut.args[1] = mem_dest; } else { opmut.args[0] = mem_dest; }
            }
            deleted[i] = true;
            deleted[k] = true;
        }
        changed = true;
    }
    if changed {
        let mut idx = 0usize;
        items.retain(|_| { let keep = !deleted[idx]; idx += 1; keep });
    }
    changed
}

/// Fold `mov mem, reg; cmp $imm, reg` (or `test reg, reg`) into a direct
/// memory compare when `reg` is dead afterwards. The comparison result and
/// flags are identical for the same operand width.
fn pass_fold_load_cmp(items: &mut Vec<AsmItem>, is64: bool) -> bool {
    let n = items.len();
    let mut deleted = vec![false; n];
    let mut changed = false;
    let live_out = compute_live_out(items, is64);
    for i in 0..n {
        if deleted[i] { continue; }
        let AsmItem::Instr(load) = &items[i] else { continue };
        if load.op != "mov" || !load.prefixes.is_empty() || load.args.len() != 2 { continue; }
        let (Operand::Mem(m0), Operand::Reg(r)) = (&load.args[0], &load.args[1]) else { continue };
        let r = *r;
        if !is_gp_reg(r) || m0.base == Some(r) || m0.index == Some(r) || m0.seg != 0 { continue; }
        if !matches!(load.size, 1 | 2 | 4) { continue; }
        let Some(j) = next_code_item(items, i) else { continue };
        if deleted[j] { continue; }
        let AsmItem::Instr(cmp) = &items[j] else { continue };
        if !cmp.prefixes.is_empty() || cmp.size != load.size || cmp.args.len() != 2 { continue; }
        if cmp.args[1] != Operand::Reg(r) { continue; }
        let new_args = match (cmp.op.as_str(), &cmp.args[0]) {
            ("cmp", Operand::Imm(v)) => vec![Operand::Imm(*v), load.args[0].clone()],
            ("test", Operand::Reg(x)) if *x == r => vec![Operand::Imm(0), load.args[0].clone()],
            _ => continue,
        };
        if !reg_dead_after(live_out.as_deref(), j, r, is64) { continue; }
        if let AsmItem::Instr(c) = &mut items[j] {
            c.op = "cmp".to_string();
            c.args = new_args;
        }
        deleted[i] = true;
        changed = true;
    }
    if changed {
        let mut idx = 0usize;
        items.retain(|_| { let keep = !deleted[idx]; idx += 1; keep });
    }
    changed
}

fn optimize_fn_asm(items: &mut Vec<AsmItem>, home_map: &HashMap<i64, i64>, is64: bool, pic: bool) {
    let mut homes = home_map.clone();
    // Slots whose address is taken (lea) may be read/written through the
    // pointer later; never treat them as private homes.
    for it in items.iter() {
        if let AsmItem::Instr(insn) = it {
            if insn.op == "lea" && insn.prefixes.is_empty() {
                if let Some(a) = insn.args.first() {
                    if let Some(s) = home_owner_of(a, &homes) {
                        homes.retain(|_, v| *v != s);
                    }
                }
            }
        }
    }
    for _ in 0..5 {
        let mut changed = false;
        if std::env::var_os("RCC_NO_FOLD").is_none() { changed |= pass_fold_imm_stores(items, &homes); }
        if std::env::var_os("RCC_NO_FORWARD").is_none() { changed |= pass_forward_home_loads(items, &homes, is64); }
        if std::env::var_os("RCC_DISABLE_NEW_PEEPH").is_none() {
            changed |= pass_forward_home_imms(items, &homes);
            changed |= pass_fold_reg_copies(items, is64);
            changed |= pass_fuse_load_extend(items, is64);
        }
        if std::env::var_os("RCC_NO_RMW_FOLD").is_none() { changed |= pass_fold_home_rmw(items, &homes, is64); }
        if std::env::var_os("RCC_NO_CMP_FOLD").is_none() { changed |= pass_fold_load_cmp(items, is64); }
        if std::env::var_os("RCC_NO_CMP0_FOLD").is_none() {
            for it in items.iter_mut() {
                if let AsmItem::Instr(i) = it {
                    if i.op == "cmp" && i.prefixes.is_empty() && i.args.len() == 2 && i.size >= 1 {
                        if let (Operand::Imm(0), Operand::Reg(r)) = (&i.args[0], &i.args[1]) {
                            if is_gp_reg(*r) {
                                let r = *r;
                                i.op = "test".to_string();
                                i.args = vec![Operand::Reg(r), Operand::Reg(r)];
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        if std::env::var_os("RCC_NO_DSE").is_none() { changed |= pass_dead_home_stores(items, &homes); }
        if std::env::var_os("RCC_NO_LIVE").is_none() {
            changed |= pass_dead_reg_defs(items, is64, pic);
            changed |= pass_dead_reg_defs_cfg(items, is64);
        }
        if !changed {
            break;
        }
    }
}

fn optimize_reg_cache(
    items: &mut Vec<AsmItem>,
    homes: &HashMap<i64, i64>,
    frame_objs: &mut Vec<(i64, usize, usize)>,
    frame_size: &mut usize,
    frame_align: usize,
    has_inline_asm: bool,
    push_save: bool,
) -> bool {
    if has_inline_asm {
        // Inline asm is still allowed: registers it mentions (or implicitly
        // clobbers) are added to used_regs below, and SSA home slots are never
        // passed as inline-asm memory operands.
    }
    for it in items.iter() {
        if matches!(it, AsmItem::RawText(_) | AsmItem::DataExpr { .. } | AsmItem::DataSkip { .. } | AsmItem::Bytes(_)) {
            return false;
        }
    }
    let pw = 4usize;
    let mut used_regs: HashSet<Reg> = HashSet::new();
    for it in items.iter() {
        if let AsmItem::Instr(insn) = it {
            let op = insn.op.as_str();
            let implicit: &[Reg] = match op {
                "cpuid" => &[Reg::RAX, Reg::RBX, Reg::RCX, Reg::RDX],
                "movs" | "movsb" | "movsw" | "movsl" => &[Reg::RSI, Reg::RDI],
                "cmps" | "cmpsb" | "cmpsw" | "cmpsl" => &[Reg::RSI, Reg::RDI],
                "stos" | "stosb" | "stosw" | "stosl" => &[Reg::RDI],
                "lods" | "lodsb" | "lodsw" | "lodsl" => &[Reg::RSI],
                "scas" | "scasb" | "scasw" | "scasl" => &[Reg::RDI],
                "xlat" => &[Reg::RBX],
                "mul" | "imul" | "div" | "idiv" => &[Reg::RAX, Reg::RDX],
                "rdmsr" | "wrmsr" => &[Reg::RAX, Reg::RCX, Reg::RDX],
                _ => &[],
            };
            for r in implicit {
                used_regs.insert(*r);
            }
            if insn.prefixes.iter().any(|p| p == "rep" || p == "repz" || p == "repe" || p == "repnz" || p == "repne") {
                used_regs.insert(Reg::RSI);
                used_regs.insert(Reg::RDI);
            }
            for a in &insn.args {
                match a {
                    Operand::Reg(r) => { used_regs.insert(*r); }
                    Operand::Mem(m) => {
                        if let Some(b) = m.base { used_regs.insert(b); }
                        if let Some(i) = m.index { used_regs.insert(i); }
                    }
                    _ => {}
                }
            }
        }
    }
    let mut counts: HashMap<i64, usize> = HashMap::new();
    let mut byte_slots: HashSet<i64> = HashSet::new();
    let mut bad: HashSet<i64> = HashSet::new();
    for it in items.iter() {
        if let AsmItem::Instr(insn) = it {
            let op = insn.op.as_str();
            let allowed = matches!(op, "mov" | "movzx" | "movsx" | "movsxd" | "add" | "sub" | "adc" | "sbb"
                | "and" | "or" | "xor" | "cmp" | "test" | "imul" | "push" | "call" | "inc" | "dec"
                | "neg" | "not" | "shl" | "shr" | "sar" | "sal" | "rol" | "ror") || setcc_op(op) || is_movx_op(op);
            let pref = !insn.prefixes.is_empty();
            let access_w: u8 = if let Some(sw) = ext_load_src_size(op) { sw }
                else if setcc_op(op) { 1 }
                else if op == "call" || op == "push" { pw as u8 }
                else { insn.size };
            for a in &insn.args {
                if let Operand::Mem(m) = a {
                    if m.base == Some(Reg::RBP) && m.index.is_none() && m.sym.is_none() && m.seg == 0 && m.disp < 0 {
                        if let Some(slot) = home_slot_of(a, homes) {
                            let oi = frame_objs.iter().position(|&(d, sz, _)| m.disp >= d && m.disp < d + sz as i64);
                            let Some(oi) = oi else { bad.insert(slot); continue; };
                            let (od, osz, _) = frame_objs[oi];
                            if !allowed || pref || osz > pw || m.disp != od || od != slot {
                                bad.insert(od);
                                bad.insert(slot);
                            } else {
                                *counts.entry(od).or_insert(0) += 1;
                                if access_w == 1 { byte_slots.insert(od); }
                            }
                        }
                    }
                }
            }
        }
    }
    let mut regs: Vec<Reg> = [Reg::RBX, Reg::RSI, Reg::RDI].iter().copied().filter(|r| !used_regs.contains(r)).collect();
    let min_uses: usize = std::env::var("RCC_RC_MIN").ok().and_then(|s| s.parse().ok()).unwrap_or(5);
    let mut cands: Vec<(usize, i64)> = counts.iter()
        .filter(|(slot, c)| **c >= min_uses && !bad.contains(*slot))
        .map(|(slot, c)| (*c, *slot))
        .collect();
    cands.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)));
    let mut chosen: Vec<(Reg, i64)> = Vec::new();
    for &(_, slot) in cands.iter() {
        if chosen.len() >= 3 || regs.is_empty() { break; }
        let need_byte = byte_slots.contains(&slot);
        let pick = regs.iter().position(|r| !need_byte || *r == Reg::RBX);
        if let Some(pos) = pick {
            let r = regs.remove(pos);
            chosen.push((r, slot));
        }
    }
    if chosen.is_empty() { return false; }
    if push_save {
        // x86-16 / i386 real-mode setup: save callee-saved registers with
        // push before the frame pointer and pop them after leave. The extra
        // stack words sit between the saved frame pointer and the return
        // address, so shift all positive rbp-relative offsets (stack args,
        // hidden return pointer, va_list overflow area, return address).
        let shift = (pw * chosen.len()) as i64;
        let map: HashMap<i64, Reg> = chosen.iter().map(|&(r, s)| (s, r)).collect();
        let mut push_rbp: Option<usize> = None;
        for (i, it) in items.iter().enumerate() {
            if let AsmItem::Instr(insn) = it {
                if insn.prefixes.is_empty() && insn.op == "push" && insn.args.len() == 1
                    && insn.args[0] == Operand::Reg(Reg::RBP)
                {
                    push_rbp = Some(i);
                    break;
                }
            }
        }
        let Some(pi) = push_rbp else { return false; };
        for it in items.iter_mut() {
            if let AsmItem::Instr(insn) = it {
                for a in insn.args.iter_mut() {
                    if let Operand::Mem(m) = a {
                        if m.base == Some(Reg::RBP) && m.index.is_none() && m.sym.is_none() && m.seg == 0 {
                            if m.disp < 0 {
                                if let Some(&r) = map.get(&m.disp) { *a = Operand::Reg(r); }
                            } else if m.disp > 0 {
                                m.disp += shift;
                            }
                        }
                    }
                }
            }
        }
        for (k, &(r, _)) in chosen.iter().enumerate() {
            let mut ins = Insn::new("push", vec![Operand::Reg(r)]);
            ins.size = 4;
            items.insert(pi + k, AsmItem::Instr(ins));
        }
        let leave_idxs: Vec<usize> = items.iter().enumerate().filter_map(|(i, it)| match it {
            AsmItem::Instr(ins) if ins.op == "leave" => Some(i),
            _ => None,
        }).collect();
        for li in leave_idxs.into_iter().rev() {
            for (j, &(r, _)) in chosen.iter().rev().enumerate() {
                let mut ins = Insn::new("pop", vec![Operand::Reg(r)]);
                ins.size = 4;
                items.insert(li + 1 + j, AsmItem::Instr(ins));
            }
        }
        return true;
    }
    let pw8 = pw as u8;
    let old_frame = *frame_size;
    let mut saved: Vec<(Reg, i64)> = Vec::new();
    for (k, &(r, _)) in chosen.iter().enumerate() {
        let disp = -((old_frame + pw * (k + 1)) as i64);
        frame_objs.push((disp, pw, pw));
        saved.push((r, disp));
    }
    let new_frame = align_up(old_frame + pw * chosen.len(), frame_align);
    *frame_size = new_frame;
    let map: HashMap<i64, Reg> = chosen.iter().map(|&(r, s)| (s, r)).collect();
    for it in items.iter_mut() {
        if let AsmItem::Instr(insn) = it {
            for a in insn.args.iter_mut() {
                if let Operand::Mem(m) = a {
                    if m.base == Some(Reg::RBP) && m.index.is_none() && m.sym.is_none() && m.seg == 0 && m.disp < 0 {
                        if let Some(&r) = map.get(&m.disp) {
                            *a = Operand::Reg(r);
                        }
                    }
                }
            }
        }
    }
    // Find prologue sub rsp and update to new frame size.
    let mut prologue_mov: Option<usize> = None;
    let mut sub_idx: Option<usize> = None;
    for (i, it) in items.iter().enumerate() {
        if let AsmItem::Instr(insn) = it {
            if insn.op == "mov" && insn.args.len() == 2 {
                if let (Operand::Reg(s), Operand::Reg(d)) = (&insn.args[0], &insn.args[1]) {
                    if *s == Reg::RSP && *d == Reg::RBP {
                        prologue_mov = Some(i);
                        let mut j = i + 1;
                        while j < items.len() && matches!(items[j], AsmItem::SwitchLine { .. }) { j += 1; }
                        if let Some(AsmItem::Instr(sub)) = items.get(j) {
                            if sub.op == "sub" && sub.args.len() == 2 {
                                if let (Operand::Imm(_), Operand::Reg(rr)) = (&sub.args[0], &sub.args[1]) {
                                    if *rr == Reg::RSP { sub_idx = Some(j); }
                                }
                            }
                        }
                        break;
                    }
                }
            }
        }
    }
    let Some(pmov) = prologue_mov else { return false; };
    let save_pos = if let Some(si) = sub_idx {
        if let AsmItem::Instr(sub) = &mut items[si] {
            sub.args[0] = Operand::Imm(new_frame as i64);
        }
        si + 1
    } else {
        let mut ins = Insn::new("sub", vec![Operand::Imm(new_frame as i64), Operand::Reg(Reg::RSP)]);
        ins.size = pw8;
        items.insert(pmov + 1, AsmItem::Instr(ins));
        // fix saved disps? they were based on old frame; new frame includes them; okay.
        let _ = pmov;
        // save position after inserted sub; but if selected chosen refs? insertion shifts indices; compute fresh? we know pmov+2
        // We'll recompute sub_idx not needed; use pmov+2, but insert at current index+1 relative after insertion
        // Actually pmov is index before insertion; sub at pmov+1; saves at pmov+2.
        // However restores scan below uses current items, fine.
        // We'll place saves via a helper variable.
        usize::MAX // temporary marker
    };
    let mut save_items: Vec<AsmItem> = Vec::new();
    for &(r, disp) in &saved {
        let mut ins = Insn::new("mov", vec![Operand::Reg(r), mem_rbp(disp)]);
        ins.size = pw8;
        save_items.push(AsmItem::Instr(ins));
    }
    if save_pos == usize::MAX {
        // Find the sub we just inserted after pmov (skipping SwitchLine).
        let mut j = pmov + 1;
        while j < items.len() && matches!(items[j], AsmItem::SwitchLine { .. }) { j += 1; }
        items.splice(j + 1..j + 1, save_items);
    } else {
        items.splice(save_pos..save_pos, save_items);
    }
    // Restore before every epilogue `leave; ret` (or legacy mov/pop pair).
    let mut inserts: Vec<usize> = Vec::new();
    for i in 0..items.len() {
        if let AsmItem::Instr(insn) = &items[i] {
            if insn.op == "leave" {
                inserts.push(i);
                continue;
            }
            if insn.op == "mov" && insn.args.len() == 2 {
                if let (Operand::Reg(s), Operand::Reg(d)) = (&insn.args[0], &insn.args[1]) {
                    if *s == Reg::RBP && *d == Reg::RSP {
                        let mut j = i + 1;
                        while j < items.len() && matches!(items[j], AsmItem::SwitchLine { .. }) { j += 1; }
                        if let Some(AsmItem::Instr(pop)) = items.get(j) {
                            if pop.op == "pop" && pop.args.len() == 1 {
                                if let Operand::Reg(pr) = pop.args[0] {
                                    if pr == Reg::RBP {
                                        inserts.push(i);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    for idx in inserts.into_iter().rev() {
        let mut restores: Vec<AsmItem> = Vec::new();
        for &(r, disp) in saved.iter().rev() {
            let mut ins = Insn::new("mov", vec![mem_rbp(disp), Operand::Reg(r)]);
            ins.size = pw8;
            restores.push(AsmItem::Instr(ins));
        }
        items.splice(idx..idx, restores);
    }
    true
}

fn compact_frame(items: &mut Vec<AsmItem>, objs: &[(i64, usize, usize)], old_frame: usize, frame_align: usize) {
    if objs.is_empty() || old_frame == 0 {
        return;
    }
    let find_obj = |disp: i64| -> Option<usize> {
        objs.iter().position(|&(d, sz, _)| disp >= d && disp < d + sz as i64)
    };
    let mut counts = vec![0usize; objs.len()];
    for it in items.iter() {
        if let AsmItem::Instr(insn) = it {
            for a in &insn.args {
                if let Operand::Mem(m) = a {
                    if m.base == Some(Reg::RBP) && m.index.is_none() && m.sym.is_none() && m.seg == 0 && m.disp < 0 {
                        match find_obj(m.disp) {
                            Some(k) => counts[k] += 1,
                            None => return,
                        }
                    }
                }
            }
        }
    }
    let mut order: Vec<usize> = (0..objs.len()).filter(|&i| counts[i] > 0).collect();
    order.sort_by(|&a, &b| {
        counts[b].cmp(&counts[a])
            .then(objs[a].1.cmp(&objs[b].1))
            .then(objs[a].0.cmp(&objs[b].0))
    });
    let mut used: usize = 0;
    let mut map: HashMap<i64, (i64, usize)> = HashMap::new();
    for i in order {
        let (od, sz, al) = objs[i];
        used = align_up(used + sz, al.max(1));
        let nd = -(used as i64);
        map.insert(od, (nd, sz));
    }
    let new_frame = align_up(used, frame_align);
    for it in items.iter_mut() {
        if let AsmItem::Instr(insn) = it {
            for a in insn.args.iter_mut() {
                if let Operand::Mem(m) = a {
                    if m.base == Some(Reg::RBP) && m.index.is_none() && m.sym.is_none() && m.seg == 0 && m.disp < 0 {
                        if let Some(k) = find_obj(m.disp) {
                            if let Some(&(nd, _)) = map.get(&objs[k].0) {
                                m.disp = nd + (m.disp - objs[k].0);
                            }
                        }
                    }
                }
            }
        }
    }
    let mut updated = false;
    let mut idx = 0usize;
    while idx < items.len() {
        if let AsmItem::Instr(insn) = &items[idx] {
            if !updated && insn.op == "sub" && insn.args.len() == 2 {
                if let (Operand::Imm(v), Operand::Reg(r)) = (&insn.args[0], &insn.args[1]) {
                    if *v == old_frame as i64 && *r == Reg::RSP {
                        if new_frame == 0 {
                            items.remove(idx);
                        } else if let AsmItem::Instr(insn) = &mut items[idx] {
                            insn.args[0] = Operand::Imm(new_frame as i64);
                        }
                        updated = true;
                        break;
                    }
                }
            }
        }
        idx += 1;
    }
}

fn alloca_elem_ty(rt: &Type) -> Type {
    match &rt.kind {
        TypeKind::Pointer(p) => (**p).clone(),
        TypeKind::Array { elem, .. } => (**elem).clone(),
        _ => rt.clone(),
    }
}

/// Weighted trace layout (greedy path cover over CFG edges): choosing a
/// successor as the physically next block lets its terminator fall through
/// and saves an unconditional jump. Br/Switch-default edges get weight 2;
/// each CondBr target gets weight 1. Traces never cycle, and all blocks keep
/// their labels, so jumps/asm-goto labels remain valid; entry stays first.
fn compute_block_layout(func: &IrFunction) -> Vec<BlockId> {
    let n = func.blocks.len();
    if n == 0 {
        return Vec::new();
    }
    let entry = func.blocks[0].id;
    let mut trace_of: HashMap<BlockId, usize> = HashMap::new();
    let mut traces: Vec<Vec<BlockId>> = Vec::with_capacity(n);
    for (i, b) in func.blocks.iter().enumerate() {
        trace_of.insert(b.id, i);
        traces.push(vec![b.id]);
    }
    let mut edges: Vec<(BlockId, BlockId, u32)> = Vec::new();
    for b in &func.blocks {
        match &b.term {
            Terminator::Br(t) => {
                if *t != b.id {
                    edges.push((b.id, *t, 2));
                }
            }
            Terminator::CondBr { t, f, .. } => {
                if t == f {
                    if *t != b.id {
                        edges.push((b.id, *t, 2));
                    }
                } else {
                    if *t != b.id {
                        edges.push((b.id, *t, 1));
                    }
                    if *f != b.id {
                        edges.push((b.id, *f, 1));
                    }
                }
            }
            Terminator::Switch { default, .. } => {
                if *default != b.id {
                    edges.push((b.id, *default, 2));
                }
            }
            Terminator::Ret(_) | Terminator::Unreachable => {}
        }
    }
    loop {
        let mut best: Option<(u32, usize)> = None;
        for (ei, (u, v, w)) in edges.iter().enumerate() {
            if *w == 0 || *v == entry {
                continue;
            }
            let (Some(&tu), Some(&tv)) = (trace_of.get(u), trace_of.get(v)) else { continue };
            if tu == tv {
                continue;
            }
            if traces[tu].last() != Some(u) || traces[tv].first() != Some(v) {
                continue;
            }
            if best.map_or(true, |(bw, _)| *w > bw) {
                best = Some((*w, ei));
            }
        }
        let Some((_, ei)) = best else { break };
        let (u, v, _) = edges[ei];
        let tu = trace_of[&u];
        let tv = trace_of[&v];
        let vblocks = std::mem::take(&mut traces[tv]);
        for b in &vblocks {
            trace_of.insert(*b, tu);
        }
        traces[tu].extend(vblocks);
    }
    let entry_tid = trace_of[&entry];
    let mut order: Vec<BlockId> = Vec::with_capacity(n);
    let mut seen: HashSet<usize> = HashSet::new();
    seen.insert(entry_tid);
    order.extend(traces[entry_tid].iter().copied());
    for b in &func.blocks {
        let tid = trace_of[&b.id];
        if seen.insert(tid) {
            order.extend(traces[tid].iter().copied());
        }
    }
    order
}

fn push_asm(out: &mut Vec<AsmItem>, op: &str, size: u8, args: Vec<Operand>, line: u32, file: u32) {
    out.push(AsmItem::Instr(Insn {
        op: op.to_string(),
        prefixes: Vec::new(),
        size,
        args,
        line,
        file,
    }));
}

fn negate_cc(cc: &str) -> &'static str {
    match cc {
        "e" => "ne", "ne" => "e",
        "l" => "ge", "ge" => "l",
        "g" => "le", "le" => "g",
        "b" => "ae", "ae" => "b",
        "a" => "be", "be" => "a",
        "s" => "ns", "ns" => "s",
        "o" => "no", "no" => "o",
        _ => "ne",
    }
}

fn template_max_index(t: &str) -> Option<usize> {
    let b = t.as_bytes();
    let mut max: Option<usize> = None;
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'%' && i + 1 < b.len() {
            if b[i + 1] == b'%' { i += 2; continue; }
            let mut j = i + 1;
            let mut is_label_mod = false;
            if j < b.len() && (b[j] as char).is_ascii_alphabetic() {
                is_label_mod = b[j] == b'l';
                j += 1;
            }
            if j < b.len() && (b[j] as char).is_ascii_digit() && !is_label_mod {
                let mut n: usize = 0;
                while j < b.len() && (b[j] as char).is_ascii_digit() { n = n * 10 + (b[j] - b'0') as usize; j += 1; }
                max = Some(max.map_or(n, |m: usize| m.max(n)));
                i = j;
                continue;
            }
        }
        i += 1;
    }
    max
}

fn substitute_template(
    template: &str,
    texts: &[String],
    names: &[Option<String>],
    consts: &[Option<String>],
    labels: &[(String, String)],
    sized: &[Option<[String; 5]>],
) -> String {
    let chars: Vec<char> = template.chars().collect();
    let mut out = String::new();
    let mut i = 0usize;
    // Resolve an operand reference with an optional modifier letter.
    let resolve = |modifier: Option<char>, idx: Option<usize>, name: Option<&str>, out: &mut String| {
        // %l[...] / %lN: asm-goto label operands.
        if modifier == Some('l') {
            // GCC numbers outputs and inputs first; goto labels follow them,
            // so %lN indexes labels[N - (outputs+inputs)] (texts.len() here).
            let txt: Option<&str> = match (idx, name) {
                (Some(n), _) => n.checked_sub(texts.len()).and_then(|li| labels.get(li)).map(|(_, t)| t.as_str()),
                (None, Some(nm)) => labels.iter().find(|(n, _)| n == nm).map(|(_, t)| t.as_str()),
                _ => None,
            };
            if let Some(t) = txt { out.push_str(t); }
            return;
        }
        let oi: Option<usize> = match (idx, name) {
            (Some(n), _) => Some(n),
            (None, Some(nm)) => names.iter().position(|n| n.as_deref() == Some(nm)),
            _ => None,
        };
        let Some(oi) = oi else { return };
        match modifier {
            Some('c') => {
                if let Some(Some(cv)) = consts.get(oi) {
                    out.push_str(cv);
                } else if let Some(t) = texts.get(oi) {
                    out.push_str(t.strip_prefix('$').unwrap_or(t));
                }
            }
            Some('b') | Some('w') | Some('k') | Some('q') | Some('h') => {
                let slot = match modifier { Some('b') => 0, Some('w') => 1, Some('k') => 2, Some('q') => 3, _ => 4 };
                if let Some(Some(sz)) = sized.get(oi) {
                    out.push_str(&sz[slot]);
                } else if let Some(t) = texts.get(oi) {
                    out.push_str(t);
                }
            }
            Some('a') | Some('P') => {
                if let Some(t) = texts.get(oi) {
                    out.push_str(t.strip_prefix('$').unwrap_or(t));
                }
            }
            _ => {
                if let Some(t) = texts.get(oi) {
                    out.push_str(t);
                }
            }
        }
    };
    while i < chars.len() {
        if chars[i] == '%' && i + 1 < chars.len() {
            if chars[i + 1] == '%' {
                out.push('%');
                i += 2;
                continue;
            }
            let mut j = i + 1;
            let mut modifier: Option<char> = None;
            if j < chars.len() && chars[j].is_ascii_alphabetic() {
                modifier = Some(chars[j]);
                j += 1;
            }
            if j < chars.len() && chars[j] == '[' {
                let mut k = j + 1;
                let mut name = String::new();
                while k < chars.len() && chars[k] != ']' { name.push(chars[k]); k += 1; }
                if k < chars.len() {
                    // __stringify layers may leave spaces inside the brackets.
                    let name = name.trim().to_string();
                    resolve(modifier, None, Some(&name), &mut out);
                    i = k + 1;
                    continue;
                }
            }
            if j < chars.len() && chars[j].is_ascii_digit() {
                let mut n: usize = 0;
                while j < chars.len() && chars[j].is_ascii_digit() {
                    n = n * 10 + (chars[j] as usize - '0' as usize);
                    j += 1;
                }
                resolve(modifier, Some(n), None, &mut out);
                i = j;
                continue;
            }
            out.push('%');
            i += 1;
            continue;
        }
        out.push(chars[i]);
        i += 1;
    }
    out
}

// ---------------- globals ----------------

fn section_flags_for(name: &str, writable: bool) -> u64 {
    let mut f = SHF_ALLOC;
    if name.contains("text") {
        f |= SHF_EXECINSTR;
    } else if writable {
        f |= SHF_WRITE;
    }
    f
}

fn emit_global(prog: &mut AsmProgram, ctx: &ModCtx, g: &IrGlobal) {
    let model = ctx.model;
    let structs = ctx.structs;
    let align = g.align_override.unwrap_or_else(|| align_of(&g.ty, model, structs)).max(1);
    let size = size_opt(&g.ty, model, structs).unwrap_or(0);
    let bind = bind_of(g.weak, g.is_static);
    if let Some(alias) = &g.alias {
        prog.symbols.push(AsmSymbol {
            name: g.name.clone(), section: g.section.clone(), bind, ty: STT_OBJECT, weak: g.weak,
            size: size as u64, common_align: None, alias: Some(alias.clone()), hidden: false, abs: None,
        });
        return;
    }
    if g.common && g.init.is_none() {
        prog.symbols.push(AsmSymbol {
            name: g.name.clone(), section: None, bind, ty: STT_OBJECT, weak: g.weak,
            size: size as u64, common_align: Some(align.max(1) as u64), alias: None, hidden: false, abs: None,
        });
        return;
    }
    let is_const = g.ty.quals.is_const;
    let base_sect: &str = if g.is_thread_local {
        if g.init.is_none() { ".tbss" } else { ".tdata" }
    } else if g.init.is_none() {
        ".bss"
    } else if is_const {
        ".rodata"
    } else {
        ".data"
    };
    let sect: String = if let Some(s) = &g.section {
        s.clone()
    } else if ctx.opts.data_sections {
        format!("{}.{}", base_sect, g.name)
    } else {
        base_sect.to_string()
    };
    let mut flags = section_flags_for(&sect, !is_const && g.section.is_none());
    if let Some(s) = &g.section {
        if s.contains("text") { flags = SHF_ALLOC | SHF_EXECINSTR; }
        else if s.contains("rodata") { flags = SHF_ALLOC; }
        else if s.starts_with(".bss") || s.contains("bss") { flags = SHF_ALLOC | SHF_WRITE; }
        else { flags = SHF_ALLOC | SHF_WRITE; }
    }
    if g.is_thread_local { flags |= SHF_TLS; }
    let is_bss = sect == ".bss" || sect == ".tbss" || sect.starts_with(".bss.");
    prog.items.push(AsmItem::Section { name: sect.clone(), flags, entsize: 0 });
    if align > 1 { prog.items.push(AsmItem::Align(align)); }
    prog.items.push(AsmItem::Label(g.name.clone()));
    match &g.init {
        None => {
            if size > 0 { prog.items.push(AsmItem::Space(size)); }
        }
        Some(c) => {
            if is_bss {
                if size > 0 { prog.items.push(AsmItem::Space(size)); }
            } else {
                emit_const(prog, ctx, c, &g.ty);
            }
        }
    }
    prog.items.push(AsmItem::SymbolSize { name: g.name.clone(), size: -1 });
    prog.symbols.push(AsmSymbol {
        name: g.name.clone(), section: Some(sect), bind, ty: STT_OBJECT, weak: g.weak,
        size: size as u64, common_align: None, alias: None, hidden: false, abs: None,
    });
}

fn reloc_kind_for_size(sz: usize) -> RelocKind {
    match sz { 1 => RelocKind::Abs8, 2 => RelocKind::Abs16, 3..=4 => RelocKind::Abs32, _ => RelocKind::Abs64 }
}

pub fn f64_to_x80(f: f64) -> [u8; 10] {
    let mut out = [0u8; 10];
    if f == 0.0 {
        if f.is_sign_negative() { out[9] = 0x80; }
        return out;
    }
    let bits = f.to_bits();
    let sign = ((bits >> 63) & 1) as u8;
    let exp = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    if f.is_infinite() || f.is_nan() {
        // x87 infinity/NaN: exponent all-ones (0x7FFF)
        let mantissa: u64 = (1u64 << 63) | (frac << 11) | if f.is_nan() { 1u64 << 62 } else { 0 };
        out[..8].copy_from_slice(&mantissa.to_le_bytes());
        out[8] = 0xFF;
        out[9] = 0x7F | (sign << 7);
        return out;
    }
    if exp == 0 {
        // subnormal double: approximate as zero (extremely rare in initializers)
        out[9] = sign << 7;
        return out;
    }
    let e80: u32 = (exp - 1023 + 16383) as u32;
    let mantissa: u64 = (1u64 << 63) | (frac << 11);
    out[..8].copy_from_slice(&mantissa.to_le_bytes());
    out[8] = (e80 & 0xff) as u8;
    out[9] = (((e80 >> 8) & 0x7f) as u8) | (sign << 7);
    out
}

fn bitfield_bytes(bf: &crate::ast::Bitfield, c: &IrConst) -> Vec<u8> {
    let iv = match c { IrConst::Int(v) => *v as u128, _ => 0 };
    let width = bf.width;
    let masked = if width >= 128 { iv } else { iv & ((1u128 << width) - 1) };
    let shifted = masked << bf.bit_offset;
    (0..bf.container_size).map(|k| ((shifted >> (8 * k)) & 0xff) as u8).collect()
}

fn emit_const(prog: &mut AsmProgram, ctx: &ModCtx, c: &IrConst, ty: &Type) -> usize {
    let model = ctx.model;
    let structs = ctx.structs;
    let sz = size_opt(ty, model, structs).unwrap_or(0);
    match c {
        IrConst::Int(v) => {
            let n = if sz == 0 { model.ptr_size } else if float_bits(ty).is_some() { sz } else { sz };
            if float_bits(ty) == Some(80) {
                // integer const for long double: emit x80 of its f64 value
                let bytes = f64_to_x80(*v as f64);
                let mut buf = bytes.to_vec();
                buf.resize(n.max(10), 0);
                prog.items.push(AsmItem::Bytes(buf));
                return n.max(10);
            }
            if float_bits(ty) == Some(32) {
                let b = (*v as f32).to_bits().to_le_bytes();
                prog.items.push(AsmItem::Bytes(b.to_vec()));
                return 4;
            }
            if float_bits(ty) == Some(64) {
                let b = (*v as f64).to_bits().to_le_bytes();
                prog.items.push(AsmItem::Bytes(b.to_vec()));
                return 8;
            }
            let u = *v as u128;
            let bytes: Vec<u8> = (0..n).map(|i| ((u >> (i * 8)) & 0xff) as u8).collect();
            prog.items.push(AsmItem::Bytes(bytes));
            n
        }
        IrConst::Float(f) => {
            match float_bits(ty) {
                Some(32) => { prog.items.push(AsmItem::Bytes((*f as f32).to_bits().to_le_bytes().to_vec())); 4 }
                Some(80) => {
                    let n = if sz == 0 { model.long_double_size } else { sz };
                    let mut buf = f64_to_x80(*f).to_vec();
                    buf.resize(n, 0);
                    prog.items.push(AsmItem::Bytes(buf));
                    n
                }
                _ => { prog.items.push(AsmItem::Bytes(f.to_bits().to_le_bytes().to_vec())); 8 }
            }
        }
        IrConst::Global(symb, add) => {
            let n = if sz == 0 { model.ptr_size } else { sz };
            prog.items.push(AsmItem::DataReloc { kind: reloc_kind_for_size(n), sym: symb.clone(), addend: *add });
            n
        }
        IrConst::BlockAddr(fname, label) => {
            let n = if sz == 0 { model.ptr_size } else { sz };
            let sym = resolve_block_addr(ctx.funcs, fname, label);
            prog.items.push(AsmItem::DataReloc { kind: reloc_kind_for_size(n), sym, addend: 0 });
            n
        }
        IrConst::Zero => {
            if sz > 0 { prog.items.push(AsmItem::Space(sz)); }
            sz
        }
        IrConst::Bytes(b) => {
            prog.items.push(AsmItem::Bytes(b.clone()));
            if b.len() < sz { prog.items.push(AsmItem::Space(sz - b.len())); }
            sz.max(b.len())
        }
        IrConst::Array(elems) => {
            let (elem_ty, expected) = match &ty.kind {
                TypeKind::Array { elem, len } => {
                    let exp = match len { crate::ast::ArrayLen::Const(n) => Some(n * ty_size(elem, model, structs)), _ => None };
                    ((**elem).clone(), exp)
                }
                _ => (Type::int(8, false), None),
            };
            let mut total = 0usize;
            for e in elems { total += emit_const(prog, ctx, e, &elem_ty); }
            if let Some(exp) = expected {
                if total < exp { prog.items.push(AsmItem::Space(exp - total)); total = exp; }
            } else if total < sz {
                prog.items.push(AsmItem::Space(sz - total));
                total = sz;
            }
            total
        }
        IrConst::Struct(fields) => {
            let info = match &ty.kind {
                TypeKind::Struct(id) | TypeKind::Union(id) => structs.structs.get(*id as usize).cloned(),
                _ => None,
            };
            match info {
                Some(info) => {
                    if info.is_union {
                        // Emit the chosen member: first field whose const is
                        // nonzero (all-zero unions emit field 0's zeros).
                        fn cis_zero(c: &IrConst) -> bool {
                            match c {
                                IrConst::Zero => true,
                                IrConst::Int(v) => *v == 0,
                                IrConst::Float(f) => *f == 0.0,
                                IrConst::Bytes(b) => b.iter().all(|x| *x == 0),
                                IrConst::Array(a) => a.iter().all(cis_zero),
                                IrConst::Struct(a) => a.iter().all(cis_zero),
                                _ => false,
                            }
                        }
                        let chosen = fields.iter().zip(info.fields.iter())
                            .position(|(fc, _)| !cis_zero(fc))
                            .unwrap_or(0);
                        let mut emitted = 0usize;
                        if let (Some(fc), Some(fi)) = (fields.get(chosen), info.fields.get(chosen)) {
                            if let Some(bf) = &fi.bitfield {
                                let buf = bitfield_bytes(bf, fc);
                                prog.items.push(AsmItem::Bytes(buf));
                                emitted = bf.container_size.max(bf.container_offset + bf.container_size);
                            } else {
                                emitted = emit_const(prog, ctx, fc, &fi.ty);
                            }
                        }
                        if sz > emitted { prog.items.push(AsmItem::Space(sz - emitted)); }
                        sz
                    } else {
                        let mut off = 0usize;
                        let mut idx = 0usize;
                        while idx < fields.len() && idx < info.fields.len() {
                            let fc = &fields[idx];
                            let fi = &info.fields[idx];
                            if let Some(bf) = &fi.bitfield {
                                // Consecutive bitfields share bytes; pack all fields
                                // in the group into one byte span honoring each
                                // field's absolute bit offset.
                                let start = bf.container_offset;
                                let mut end = start + bf.container_size;
                                let mut j = idx + 1;
                                while j < fields.len() && j < info.fields.len() {
                                    if let Some(b2) = &info.fields[j].bitfield {
                                        if b2.container_offset <= end {
                                            end = end.max(b2.container_offset + b2.container_size);
                                            j += 1;
                                            continue;
                                        }
                                    }
                                    break;
                                }
                                let mut buf = vec![0u8; end.saturating_sub(start)];
                                for k in idx..j {
                                    if let Some(bfk) = &info.fields[k].bitfield {
                                        let iv = match &fields[k] {
                                            IrConst::Int(v) => *v as u128,
                                            _ => 0,
                                        };
                                        let width = bfk.width;
                                        let masked = if width >= 128 { iv } else { iv & ((1u128 << width) - 1) };
                                        let abs_bit = bfk.container_offset * 8 + bfk.bit_offset as usize;
                                        let rel = abs_bit.saturating_sub(start * 8);
                                        if rel < 128 {
                                            let shifted = masked << rel;
                                            for bi in 0..buf.len() {
                                                let byte = ((shifted >> (8 * bi)) & 0xff) as u8;
                                                buf[bi] |= byte;
                                            }
                                        }
                                    }
                                }
                                if start > off { prog.items.push(AsmItem::Space(start - off)); off = start; }
                                prog.items.push(AsmItem::Bytes(buf));
                                off = end.max(off);
                                idx = j;
                                continue;
                            }
                            if fi.offset > off { prog.items.push(AsmItem::Space(fi.offset - off)); off = fi.offset; }
                            off += emit_const(prog, ctx, fc, &fi.ty);
                            idx += 1;
                        }
                        if off < sz { prog.items.push(AsmItem::Space(sz - off)); }
                        sz.max(off)
                    }
                }
                None => {
                    let mut total = 0usize;
                    for fc in fields { total += emit_const(prog, ctx, fc, &Type::int(64, true)); }
                    if total < sz { prog.items.push(AsmItem::Space(sz - total)); }
                    sz.max(total)
                }
            }
        }
    }
}

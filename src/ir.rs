//! SSA IR. Contract file: lowering produces it, optimizer and codegen consume it.
//! Values: params are ValueIds 0..n-1; every emitted instruction gets the next id.
//! Types reuse ast::Type; sizes come from DataModel supplied to passes.

use crate::ast::{BinOp, Type};
use crate::token::Span;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ValueId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BlockId(pub u32);

#[derive(Clone, Debug, PartialEq)]
pub enum IrConst {
    Int(i128),
    Float(f64),
    /// Global symbol plus byte addend (function, variable, string label).
    Global(String, i64),
    /// Address of a label inside a function (computed goto): (function, label).
    BlockAddr(String, String),
    Zero,
    /// Array of constants (element type implied by context).
    Array(Vec<IrConst>),
    /// Struct/union fields in order.
    Struct(Vec<IrConst>),
    Bytes(Vec<u8>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CastKind {
    Trunc,
    ExtS,
    ExtU,
    FPToInt,
    IntToFP,
    FPToFP,
    BitCast,
    PtrToInt,
    IntToPtr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AtomicOrder { Relaxed, Acquire, Release, AcqRel, SeqCst }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AtomicRmwOp { Xchg, Add, Sub, And, Or, Xor, Nand }

#[derive(Clone, Debug, PartialEq)]
pub struct AsmOut {
    pub constraint: String,
    pub name: Option<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum InstrKind {
    ConstInt(i128),
    ConstFloat(f64),
    /// A `long double` literal, kept as its source spelling so each target
    /// can round it to its own extended format (x87 binary80, binary128, ...)
    /// without passing through f64.
    ConstLongDouble(String),
    ConstGlobal(String, i64),
    /// Current value of a register-asm variable (`register T x asm("rsp")`).
    ConstReg(String),
    ConstBlockAddr(String, String),
    Undef,
    BinOp(BinOp, ValueId, ValueId),
    UnOp(crate::ast::UnOp, ValueId),
    Cast(CastKind, ValueId),
    Load { ptr: ValueId },
    Store { ptr: ValueId, val: ValueId },
    /// Byte-offset pointer arithmetic (lowering scales indices).
    PtrAdd(ValueId, ValueId),
    /// `chain`: static-chain value for a GNU nested-function call (loaded
    /// into %r10 by codegen just before the call; None for ordinary calls).
    Call { callee: ValueId, args: Vec<ValueId>, sizes: Vec<Option<ValueId>>, tail: bool, chain: Option<ValueId> },
    Phi { incoming: Vec<(ValueId, BlockId)> },
    Alloca { count: Option<ValueId> },
    Select { cond: ValueId, a: ValueId, b: ValueId },
    VaStart { ap: ValueId, last_param: usize },
    VaCopy { dst: ValueId, src: ValueId },
    VaEnd { ap: ValueId },
    VaArg { ap: ValueId, size: Option<ValueId> },
    /// Copy aggregate bytes from src value's home to *dst (pointer value),
    /// `size` bytes (runtime) or static ins.ty size when None.
    AggCopyFromValue { dst: ValueId, src: ValueId, size: Option<ValueId> },
    /// Save/restore rsp into a slot (VLA scope lifetime management).
    SaveRsp { slot: ValueId },
    RestoreRsp { slot: ValueId },
    AtomicLoad { ptr: ValueId, order: AtomicOrder },
    AtomicStore { ptr: ValueId, val: ValueId, order: AtomicOrder },
    AtomicRmw { op: AtomicRmwOp, ptr: ValueId, val: ValueId, order: AtomicOrder },
    /// If *ptr == *expected_ptr { *ptr = new_val; result=1 } else { *expected_ptr = *ptr; result=0 }
    AtomicCmpXchg { ptr: ValueId, expected_ptr: ValueId, new_val: ValueId, order: AtomicOrder },
    Fence { order: AtomicOrder },
    /// Inline asm. `args` are input values (incl. in/out); outputs have constraint entries
    /// filled by codegen into registers before substitution. Template uses %0..%n and %[name].
    InlineAsm { template: String, outputs: Vec<AsmOut>, inputs: Vec<(String, Option<String>, ValueId)>, clobbers: Vec<String>, volatile_: bool, targets: Vec<(String, BlockId)> },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Instr {
    pub id: ValueId,
    pub kind: InstrKind,
    pub ty: Type,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Terminator {
    Br(BlockId),
    CondBr { cond: ValueId, t: BlockId, f: BlockId },
    Switch { val: ValueId, default: BlockId, cases: Vec<(i128, BlockId)> },
    Ret(Option<ValueId>),
    Unreachable,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Block {
    pub id: BlockId,
    pub label: Option<String>,
    pub instrs: Vec<Instr>,
    pub term: Terminator,
}

#[derive(Clone, Debug, PartialEq)]
pub struct IrParam {
    pub name: String,
    pub ty: Type,
}

#[derive(Clone, Debug, PartialEq)]
pub struct IrFunction {
    pub name: String,
    pub ty: Type,
    pub params: Vec<IrParam>,
    pub blocks: Vec<Block>,
    pub is_static: bool,
    pub is_inline: bool,
    pub plain_inline: bool,
    pub noreturn: bool,
    pub section: Option<String>,
    pub weak: bool,
    pub alias: Option<String>,
    pub used: bool,
    /// `__attribute__((constructor))` / `((destructor))` with optional
    /// priority: the compiler emits a function-pointer entry in
    /// `.init_array` / `.fini_array` (GCC-compatible init/fini registration).
    pub constructor: bool,
    pub destructor: bool,
    pub ctor_priority: Option<i32>,
    pub dtor_priority: Option<i32>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct IrGlobal {
    pub name: String,
    pub ty: Type,
    pub is_static: bool,
    pub weak: bool,
    pub common: bool,
    pub is_thread_local: bool,
    pub section: Option<String>,
    pub init: Option<IrConst>,
    pub alias: Option<String>,
    pub used: bool,
    pub align_override: Option<usize>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct IrModule {
    pub functions: Vec<IrFunction>,
    pub globals: Vec<IrGlobal>,
    /// File-scope `asm("...")` statements (static-call trampolines, symver
    /// aliases, `.weak`/`.set` directives): raw assembler text emitted in
    /// the object ahead of the compiled functions.
    pub top_asm: Vec<String>,
    /// Emitted names of thread-local symbols (definitions and extern
    /// declarations) referenced in this module. Codegen uses this to pick
    /// the TLS address sequence instead of an ordinary symbol reference.
    pub tls_globals: Vec<String>,
    pub hidden_symbols: std::collections::BTreeSet<String>,
}

impl IrModule {
    pub fn new() -> Self { Self::default() }

    // A .hidden directive by itself creates an undefined linker symbol.
    pub fn emit_used_visibility(&mut self) {
        if self.hidden_symbols.is_empty() { return; }
        fn references(c: &IrConst, name: &str) -> bool {
            match c {
                IrConst::Global(n, _) => n == name,
                IrConst::Array(v) | IrConst::Struct(v) => v.iter().any(|c| references(c, name)),
                _ => false,
            }
        }
        for name in &self.hidden_symbols {
            let used = self.globals.iter().any(|g| {
                g.name == *name || g.alias.as_ref() == Some(name)
                    || g.init.as_ref().is_some_and(|c| references(c, name))
            }) || self.functions.iter().any(|f| {
                f.name == *name || f.alias.as_ref() == Some(name)
                    || f.blocks.iter().flat_map(|b| &b.instrs).any(|ins| {
                        matches!(&ins.kind, InstrKind::ConstGlobal(n, _) if n == name)
                    })
            });
            if used { self.top_asm.push(format!(".hidden {}", name)); }
        }
    }
}

/// Builder used by lowering. Params occupy ValueIds 0..params.len()-1.
pub struct IrBuilder {
    pub blocks: Vec<Block>,
    pub cur: BlockId,
    next_value: u32,
    next_block: u32,
}

impl IrBuilder {
    pub fn new(param_count: usize) -> Self {
        let first = Block { id: BlockId(0), label: None, instrs: Vec::new(), term: Terminator::Unreachable };
        Self { blocks: vec![first], cur: BlockId(0), next_value: param_count as u32, next_block: 1 }
    }
    pub fn new_block(&mut self, label: Option<String>) -> BlockId {
        let id = BlockId(self.next_block);
        self.next_block += 1;
        self.blocks.push(Block { id, label, instrs: Vec::new(), term: Terminator::Unreachable });
        id
    }
    pub fn switch_to(&mut self, b: BlockId) {
        self.cur = b;
    }
    fn block_mut(&mut self) -> &mut Block {
        // Block ids are dense and appended in id order: index directly
        // (was a linear search per emit — O(instrs x blocks) blowup).
        let want = self.cur.0 as usize;
        if want < self.blocks.len() && self.blocks[want].id == self.cur {
            return &mut self.blocks[want];
        }
        let idx = self.blocks.iter().position(|b| b.id == self.cur).expect("current block");
        &mut self.blocks[idx]
    }
    pub fn emit(&mut self, kind: InstrKind, ty: Type, span: Span) -> ValueId {
        let id = ValueId(self.next_value);
        self.next_value += 1;
        self.block_mut().instrs.push(Instr { id, kind, ty, span });
        id
    }
    pub fn terminator(&mut self, t: Terminator) {
        self.block_mut().term = t;
    }
    pub fn finish(self) -> Vec<Block> { self.blocks }
}

pub fn dump_module(m: &IrModule) -> String {
    let mut s = String::new();
    for f in &m.functions {
        s.push_str(&format!("fn {} params={:?}\n", f.name, f.params.iter().map(|p| p.name.clone()).collect::<Vec<_>>()));
        for b in &f.blocks {
            s.push_str(&format!(" block {:?} label={:?} term={:?}\n", b.id, b.label, b.term));
            for i in &b.instrs {
                s.push_str(&format!("  %{:?} {:?} : {:?}\n", i.id, i.kind, i.ty.kind));
            }
        }
    }
    for g in &m.globals {
        s.push_str(&format!("global {} static={} init={:?}\n", g.name, g.is_static, g.init));
    }
    s
}


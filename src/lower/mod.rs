//! AST -> SSA IR lowering. Owner: lowering agent.
//! Responsibilities:
//! - Globals: evaluate initializers to IrConst (numbers, strings, &global+off, casts of those,
//!   brace lists with designators -> flattened fields in layout order, zero-fill; tentative
//!   definitions without init -> common (if -fcommon) else .bss global). Static locals get
//!   mangled names `name.<fileid>.<counter>` unique per TU, kept as globals with is_static.
//!   Thread-local -> is_thread_local (codegen: .tbss/.tdata; kernel minimal).
//!   `__attribute__((section("...")))` -> IrGlobal.section / IrFunction.section.
//!   alias attribute -> alias field; asm_name renames the symbol.
//! - Functions: params allocas->values via IR params (ValueIds 0..n-1 are param values);
//!   address-taken locals stay allocas; everything else also allocas initially (mem2reg in opt
//!   promotes scalars). Blocks: entry, loop headers/bodies, switch dispatch, labels.
//!   Switch: collect Case/CaseRange/Default from body (may be nested inside statements inside
//!   the switch compound - Duff-device style nesting must work: flatten by walking body stmts).
//! - Expressions: full evaluation with conversions (promotions, usual arith, casts incl.
//!   float<->int, pointer/int casts, int->pointer for integers, function pointer casts),
//!   lvalue generation (ident global/local, deref, index scaled by elem size, member byte
//!   offsets incl. anonymous flattening via ast::field_byte_offset, bitfield load/store with
//!   masks), assignments incl. compound (load-op-store with correct lvalue single evaluation),
//!   pre/post inc/dec (pointer scaling), comma, ternary (incl. lvalue ternary via Select of
//!   addresses when both arms are lvalues of same type), short-circuit && || with blocks,
//!   calls (direct by name when callee Ident resolves to function/global: ConstGlobal; indirect
//!   otherwise; default arg promotions for variadic calls based on callee prototype when known),
//!   struct assignment/return values passed by pointer-to-temp + memcpy/memmove calls,
//!   compound literals (static at file scope -> global temp; block scope -> alloca+init),
//!   statement expressions, string literals pooled as globals (.rodata.str1.1 or named
//!   ".L.str.<n>" local symbols with Bytes init), VLAs (alloca count dynamic), goto labels and
//!   computed goto (LabelAddr -> ConstBlockAddr; GotoExpr evaluates pointer value then generic
//!   indirect jump: IR has no indirect-br terminator - represent computed goto target values as
//!   ConstBlockAddr globals and for dynamic computed goto use a Switch on the pointer value
//!   against the set of label addresses in this function (collect LabelAddr occurrences) -
//!   implement this fallback).
//!
//! Deviation flagged for the parent: a Switch terminator cannot key on symbolic label
//! addresses (its cases are i128 constants), so the dynamic computed-goto fallback below uses
//! a chain of equality comparisons against ConstBlockAddr values instead, which is equivalent
//! and materializable by codegen. Struct-returning calls are NOT given a lowered hidden
//! pointer argument: codegen owns the ABI hidden-pointer decision from the return type (see
//! codegen header), so struct rvalues are Loads and struct assignment uses memcpy when an
//! address is available.

use crate::ast::{
    align_of, const_eval_float, const_eval_int, field_byte_offset, promote_int, size_of,
    struct_field_info, types_compatible, usual_arith_type, ArrayLen, AssignOp, BinOp, DataModel,
    Decl, Designator, Expr, ExprKind, ExtDecl, Field, FuncDef, Initializer,
    Stmt, StmtKind, Storage, StructTable, TranslationUnit, Type, TypeKind,
    UnOp,
};
use crate::ir::{
    AsmOut, AtomicOrder, AtomicRmwOp, BlockId, CastKind, InstrKind, IrConst, IrFunction, IrGlobal,
    IrModule, IrParam, Terminator, ValueId,
};
use crate::token::{SourceMap, Span};
use std::collections::{HashMap, HashSet};

mod state;
mod value;
mod lvalue;
mod expr;
mod call;
mod builtin;
mod init;
mod function;



// ---------- small type helpers ----------

fn norm_ty(ty: &Type, structs: &StructTable) -> Type {
    match &ty.kind {
        TypeKind::Enum(id) => structs
            .enums
            .get(*id as usize)
            .map(|e| e.underlying.clone())
            .unwrap_or_else(|| Type::int(32, true)),
        _ => ty.clone(),
    }
}

fn ty_bits(ty: &Type, model: &DataModel, structs: &StructTable) -> u32 {
    let t = norm_ty(ty, structs);
    match &t.kind {
        TypeKind::Int { bits, .. } => *bits,
        TypeKind::Bool => 8,
        TypeKind::Float { bits } => *bits,
        TypeKind::Pointer(_) => model.ptr_size as u32 * 8,
        _ => 32,
    }
}

#[derive(Clone, Copy, Debug)]
enum ComplexParts {
    F(f64, f64),
    I(i128, i128),
}

impl ComplexParts {
    fn pair(&self) -> (IrConst, IrConst) {
        match self {
            ComplexParts::F(re, im) => (IrConst::Float(*re), IrConst::Float(*im)),
            ComplexParts::I(re, im) => (IrConst::Int(*re), IrConst::Int(*im)),
        }
    }
    fn neg(&self) -> Self {
        match self {
            ComplexParts::F(re, im) => ComplexParts::F(-re, -im),
            ComplexParts::I(re, im) => ComplexParts::I(-re, -im),
        }
    }
    fn real_only(&self) -> Self {
        match self {
            ComplexParts::F(re, _) => ComplexParts::F(*re, 0.0),
            ComplexParts::I(re, _) => ComplexParts::I(*re, 0),
        }
    }
    fn imag_only(&self) -> Self {
        match self {
            ComplexParts::F(_, im) => ComplexParts::F(*im, 0.0),
            ComplexParts::I(_, im) => ComplexParts::I(*im, 0),
        }
    }
    fn convert_to(&self, elem: &Type) -> Self {
        if elem.is_float() {
            match self {
                ComplexParts::F(re, im) => ComplexParts::F(*re, *im),
                ComplexParts::I(re, im) => ComplexParts::F(*re as f64, *im as f64),
            }
        } else {
            match self {
                ComplexParts::F(re, im) => ComplexParts::I(*re as i128, *im as i128),
                ComplexParts::I(re, im) => ComplexParts::I(*re, *im),
            }
        }
    }
    fn to_f64_pair(&self) -> (f64, f64) {
        match self {
            ComplexParts::F(re, im) => (*re, *im),
            ComplexParts::I(re, im) => (*re as f64, *im as f64),
        }
    }
    fn to_i128_pair(&self) -> (i128, i128) {
        match self {
            ComplexParts::F(re, im) => (*re as i128, *im as i128),
            ComplexParts::I(re, im) => (*re, *im),
        }
    }
}

fn combine_complex_parts(a: &ComplexParts, b: &ComplexParts, op: BinOp) -> ComplexParts {
    if matches!(a, ComplexParts::F(..)) || matches!(b, ComplexParts::F(..)) {
        let (ar, ai) = a.to_f64_pair();
        let (br, bi) = b.to_f64_pair();
        match op {
            BinOp::Add => ComplexParts::F(ar + br, ai + bi),
            BinOp::Sub => ComplexParts::F(ar - br, ai - bi),
            BinOp::Mul => ComplexParts::F(ar * br - ai * bi, ar * bi + ai * br),
            BinOp::Div => {
                let den = br * br + bi * bi;
                ComplexParts::F((ar * br + ai * bi) / den, (ai * br - ar * bi) / den)
            }
            _ => ComplexParts::F(ar, ai),
        }
    } else {
        let (ar, ai) = a.to_i128_pair();
        let (br, bi) = b.to_i128_pair();
        match op {
            BinOp::Add => ComplexParts::I(ar + br, ai + bi),
            BinOp::Sub => ComplexParts::I(ar - br, ai - bi),
            BinOp::Mul => ComplexParts::I(ar * br - ai * bi, ar * bi + ai * br),
            BinOp::Div => {
                let den = br * br + bi * bi;
                if den == 0 {
                    ComplexParts::I(0, 0)
                } else {
                    ComplexParts::I((ar * br + ai * bi) / den, (ai * br - ar * bi) / den)
                }
            }
            _ => ComplexParts::I(ar, ai),
        }
    }
}

fn is_agg(ty: &Type) -> bool {
    matches!(ty.kind, TypeKind::Struct(_) | TypeKind::Union(_)) || ty.is_vector
}

#[derive(Clone, Debug)]
struct FuncSig {
    ret: Type,
    params: Vec<Type>,
    variadic: bool,
    returns_twice: bool,
}

impl FuncSig {
    fn as_type(&self) -> Type {
        let mut ty = Type::func(self.ret.clone(), self.params.clone(), self.variadic);
        ty.returns_twice = self.returns_twice;
        ty
    }
}

fn sig_of(ty: &Type) -> Option<FuncSig> {
    let (ret, params, variadic) = ty.func_parts()?;
    Some(FuncSig { ret: ret.clone(), params: params.to_vec(), variadic, returns_twice: ty.is_returns_twice_func() })
}

#[derive(Clone, Debug)]
struct GlobalSym {
    ty: Type,
    emitted: String,
    is_func: bool,
    sig: Option<FuncSig>,
    /// Function carries `__attribute__((noreturn))` / `_Noreturn` on any
    /// declaration or definition in this TU. Calls to it do not fall through.
    noreturn: bool,
    /// `register T x asm("rsp")` file-scope variables: reads materialize
    /// the register value; no storage is emitted.
    reg_asm: Option<String>,
    /// Thread-local (`__thread`/`_Thread_local`) declaration or definition.
    tls: bool,
}

#[derive(Clone, Debug)]
enum VarKind {
    Local(ValueId, Option<String>),
    Global(String),
    /// Enclosing-function automatic captured by a nested function: slot
    /// index into the static-chain array (pointers to the variables).
    Capture(u32),
}

/// A registered GNU nested function visible at a call site.
#[derive(Clone, Debug)]
struct NestedInfo {
    mangled: String,
    sig: Option<FuncSig>,
    noreturn: bool,
    /// Static-chain array address value in the enclosing IR.
    chain: ValueId,
}

#[derive(Clone, Debug)]
struct VarInfo {
    ty: Type,
    kind: VarKind,
}

#[derive(Clone, Debug)]
struct LValue {
    addr: ValueId,
    ty: Type,
    bf: Option<crate::ast::Bitfield>,
}

#[derive(Clone, Debug, PartialEq)]
enum Step {
    FieldIdx(usize),
    FieldName(String),
    Index(usize),
}

fn designator_steps(path: &[Designator]) -> Vec<Step> {
    path.iter()
        .map(|d| match d {
            Designator::Field(n) => Step::FieldName(n.clone()),
            Designator::Index(i) => Step::Index(*i),
        })
        .collect()
}

fn flatten_leaves(
    ty: &Type,
    structs: &StructTable,
    model: &DataModel,
    base: Vec<Step>,
    out: &mut Vec<(Vec<Step>, Type)>,
    depth: usize,
) {
    if depth > 40 || out.len() > 200_000 {
        return;
    }
    match &ty.kind {
        TypeKind::Array { elem, len } => {
            if let ArrayLen::Const(n) = len {
                for i in 0..*n {
                    let mut p = base.clone();
                    p.push(Step::Index(i));
                    flatten_leaves(elem, structs, model, p, out, depth + 1);
                }
            } else {
                out.push((base, ty.clone()));
            }
        }
        TypeKind::Struct(id) => {
            if let Some(info) = structs.structs.get(*id as usize) {
                if info.is_complex {
                    out.push((base, ty.clone()));
                    return;
                }
                for (idx, f) in info.fields.iter().enumerate() {
                    let mut p = base.clone();
                    p.push(Step::FieldIdx(idx));
                    if f.bitfield.is_some() {
                        // Unnamed bitfields are padding: they take no part in
                        // brace initialization (GCC/C semantics).
                        if f.name.is_some() {
                            out.push((p, f.ty.clone()));
                        }
                    } else if f.name.is_none() && matches!(f.ty.kind, TypeKind::Struct(_)) {
                        flatten_leaves(&f.ty, structs, model, p, out, depth + 1);
                    } else {
                        flatten_leaves(&f.ty, structs, model, p, out, depth + 1);
                    }
                }
            } else {
                out.push((base, ty.clone()));
            }
        }
        TypeKind::Union(_) => {
            out.push((base, ty.clone()));
        }
        _ => {
            let _ = model;
            out.push((base, ty.clone()));
        }
    }
}

fn has_bitfield(ty: &Type, structs: &StructTable, depth: usize) -> bool {
    if depth > 20 {
        return false;
    }
    if let TypeKind::Struct(id) = &ty.kind {
        if let Some(info) = structs.structs.get(*id as usize) {
            for f in &info.fields {
                if f.bitfield.is_some() {
                    return true;
                }
                if f.name.is_none() && has_bitfield(&f.ty, structs, depth + 1) {
                    return true;
                }
                if matches!(f.ty.kind, TypeKind::Struct(_)) && f.name.is_none() && has_bitfield(&f.ty, structs, depth + 1) {
                    return true;
                }
            }
        }
    }
    if let TypeKind::Array { elem, .. } = &ty.kind {
        return has_bitfield(elem, structs, depth + 1);
    }
    false
}

fn contains_global(c: &IrConst) -> bool {
    match c {
        IrConst::Global(..) | IrConst::BlockAddr(..) => true,
        IrConst::Array(v) | IrConst::Struct(v) => v.iter().any(contains_global),
        _ => false,
    }
}

fn int_le_bytes(mut v: u128, size: usize) -> Vec<u8> {
    let mut out = vec![0u8; size];
    for i in 0..size {
        out[i] = (v & 0xff) as u8;
        v >>= 8;
    }
    out
}

fn pack_into(buf: &mut [u8], offset: usize, bytes: &[u8]) {
    for (i, b) in bytes.iter().enumerate() {
        if offset + i < buf.len() {
            buf[offset + i] = *b;
        }
    }
}

// ---------- attr helpers ----------

fn attr_str_arg(attrs: &[crate::ast::Attr], names: &[&str]) -> Option<String> {
    for a in attrs {
        if names.contains(&a.name.as_str()) {
            for arg in &a.args {
                match arg {
                    crate::ast::AttrArg::Str(s) => return Some(s.clone()),
                    crate::ast::AttrArg::Ident(s) => return Some(s.clone()),
                    _ => {}
                }
            }
        }
    }
    None
}

fn attr_int_arg(attrs: &[crate::ast::Attr], names: &[&str]) -> Option<i32> {
    for a in attrs {
        if names.contains(&a.name.as_str()) {
            for arg in &a.args {
                if let crate::ast::AttrArg::Num(n) = arg {
                    return Some(*n as i32);
                }
            }
        }
    }
    None
}

fn has_attr_named(attrs: &[crate::ast::Attr], names: &[&str]) -> bool {
    attrs.iter().any(|a| names.contains(&a.name.as_str()))
}

fn attr_aligned(attrs: &[crate::ast::Attr]) -> Option<usize> {
    for a in attrs {
        if a.name == "aligned" || a.name == "align" {
            for arg in &a.args {
                if let crate::ast::AttrArg::Num(n) = arg {
                    if *n > 0 {
                        return Some(*n as usize);
                    }
                }
            }
        }
    }
    None
}

#[derive(Clone, Copy, Debug)]
pub struct LowerOpts {
    /// Accepted from driver options; lowering leaves position-independent addressing to codegen.
    #[allow(dead_code)]
    pub pic: bool,
    /// Accepted from driver options; lowering has no hosted/freestanding branch.
    #[allow(dead_code)]
    pub freestanding: bool,
    pub common: bool,
    pub arch: crate::target::Arch,
}

struct SwitchCtx {
    blocks: HashMap<usize, BlockId>,
    default_block: BlockId,
}

pub fn lower(tu: &TranslationUnit, map: &SourceMap, model: &DataModel, opts: LowerOpts) -> Result<IrModule, String> {
    let mut lw = Lowerer::new(tu, map, model, opts);
    lw.register_globals(tu)?;
    lw.fill_global_inits()?;
    // File-scope asm("...") statements (GNU asm: static_call trampolines,
    // .weak/.set symbol aliases, etc.) are carried through to codegen.
    for d in &tu.decls {
        if let ExtDecl::AsmTop { template, .. } = d {
            if !template.trim().is_empty() {
                lw.out.top_asm.push(template.clone());
            }
        }
    }
    // functions in decl order (alias-only declarations define a symbol too)
    let mut funcs: Vec<FuncDef> = Vec::new();
    for d in &tu.decls {
        if let ExtDecl::Func(fd) = d {
            if fd.body.is_some() || fd.attrs.iter().any(|a| a.name == "alias") {
                funcs.push(fd.clone());
            }
        }
    }
    for fd in &funcs {
        let f = lw.lower_function(fd, None)?;
        lw.out.functions.push(f);
    }
    // Nested functions queued during enclosing lowering (lowering one may
    // queue its own nested functions).
    while !lw.nested_queue.is_empty() {
        let (nfd, mangled, caps) = lw.nested_queue.remove(0);
        let f = lw.lower_function(&nfd, Some((mangled, caps)))?;
        lw.out.functions.push(f);
    }
    // Collect emitted names of all TLS symbols referenced or defined in this
    // translation unit so codegen can select the TLS address sequence.
    let mut tls_names: Vec<String> = lw
        .out
        .globals
        .iter()
        .filter(|g| g.is_thread_local)
        .map(|g| g.name.clone())
        .collect();
    for sym in lw.symbols.values() {
        if sym.tls && !sym.is_func {
            tls_names.push(sym.emitted.clone());
        }
    }
    tls_names.sort();
    tls_names.dedup();
    lw.out.tls_globals = tls_names;
    Ok(lw.out)
}

#[derive(Clone)]
struct InlineCtx {
    result_addr: ValueId,
    ret_ty: Type,
    after_b: BlockId,
    base_depth: usize,
    snap_len: usize,
    /// Anonymous (variadic) arguments of the inlined call, for
    /// __builtin_va_arg_pack() forwarding.
    va_pack: Option<Vec<(ValueId, Type)>>,
}

enum CallArgItem<'a> {
    Expr(&'a Expr),
    Val(ValueId, Type),
}

fn is_va_arg_pack_call(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Builtin { name, args } => {
            (name == "va_arg_pack" || name == "__builtin_va_arg_pack") && args.is_empty()
        }
        ExprKind::Call { func, args } if args.is_empty() => {
            matches!(&func.kind, ExprKind::Ident(name) if name == "__builtin_va_arg_pack")
        }
        _ => false,
    }
}

struct Lowerer<'a> {
    tu: &'a TranslationUnit,
    map: &'a SourceMap,
    error_attrs: HashMap<String, String>,
    warn_attrs: HashMap<String, String>,
    inline_defs: HashMap<String, FuncDef>,
    inline_sizes: HashMap<String, usize>,
    /// Static functions with a body that have exactly one direct call site
    /// (and no other references) in the TU. Expanded at that call site so
    /// constant arguments can fold and dead branches/calls disappear.
    single_call_static: HashSet<String>,
    cur_instr_count: usize,
    inline_ctxs: Vec<InlineCtx>,
    inline_active: Vec<String>,
    model: DataModel,
    opts: LowerOpts,
    out: IrModule,
    symbols: HashMap<String, GlobalSym>,
    global_index: HashMap<String, usize>,
    string_pool: HashMap<Vec<u8>, String>,
    str_counter: usize,
    static_counter: usize,
    static_keys: HashMap<(String, String, u32, u32, u32), (String, Type)>,
    cleanups: Vec<(usize, ValueId, Type, String)>,
    switch_counter: usize,
    // per-function state
    builder: Option<crate::ir::IrBuilder>,
    force_dead: bool,
    scopes: Vec<HashMap<String, VarInfo>>,
    /// Lowest scope index visible to identifier lookup. Raised while lowering
    /// an inlined function body so its identifiers cannot resolve to caller
    /// locals that shadow file-scope functions.
    scope_floor: usize,
    /// (target block, VLA snapshot depth, cleanup depth to unwind to)
    break_stack: Vec<(BlockId, usize, usize)>,
    continue_stack: Vec<(BlockId, usize, usize)>,
    /// VLA rsp snapshot slots (index 0 = function base when present).
    vla_snaps: Vec<ValueId>,
    vla_bound_cache: HashMap<Span, ValueId>,
    /// Evaluated sizes of VLA-containing struct types, captured at first
    /// declaration/definition use in this function (GCC evaluates VLA
    /// bounds at the point the type is defined, not repeated on sizeof).
    vla_size_cache: HashMap<u32, ValueId>,
    switch_stack: Vec<SwitchCtx>,
    labels: HashMap<String, BlockId>,
    /// Lexical scope depth (`scopes.len()`) of each goto label in the current
    /// function or inline expansion, for cleanups of exited scopes.
    label_depths: HashMap<String, usize>,
    goto_labels: Vec<String>,
    cur_ret: Type,
    cur_fn_name: String,
    cur_param_names: Vec<String>,
    cur_last_param: usize,
    pending_error: Option<String>,
    /// __attribute__((error/warning)) call sites recorded during lowering,
    /// reported after the function if the call block is reachable (GCC does
    /// not diagnose calls in dead branches, e.g. unselected switch cases).
    deferred_attr_diags: Vec<(ValueId, Span, String, bool)>,
    /// Bitfield load results -> (width, signed): GCC carries operations on
    /// bitfields out at the bitfield's precision (results reduced to the
    /// max operand width), implemented by truncating binary-op results.
    bf_precision: HashMap<ValueId, (u32, bool)>,
    /// Per-scope registries of GNU nested functions (parallel to `scopes`).
    nested_scopes: Vec<HashMap<String, NestedInfo>>,
    /// Nested functions awaiting lowering: (def, mangled name, captures as
    /// (name, ty) in chain-slot order).
    nested_queue: Vec<(FuncDef, String, Vec<(String, Type)>)>,
    nested_counter: usize,
    /// Static-chain value (%r10 snapshot) of the nested function currently
    /// being lowered; None in ordinary functions.
    cur_chain: Option<ValueId>,
}

#[derive(Default)]
struct SingleCallUse {
    direct_calls: usize,
    other_uses: usize,
    self_direct_calls: usize,
}

fn single_call_static_decl_attr_ok(fd: &FuncDef) -> bool {
    if fd.asm_name.is_some() {
        return false;
    }
    if has_attr_named(
        &fd.attrs,
        &[
            "inline", "always_inline", "noinline", "used", "weak", "alias",
            "constructor", "destructor",
        ],
    ) {
        return false;
    }
    match &fd.ty.kind {
        TypeKind::Func { variadic, .. } => !*variadic,
        _ => false,
    }
}

fn note_fn_other_use(name: &str, uses: &mut HashMap<String, SingleCallUse>) {
    if let Some(u) = uses.get_mut(name) {
        u.other_uses += 1;
    }
}

fn scan_asm_fn_uses(template: &str, uses: &mut HashMap<String, SingleCallUse>) {
    let bytes = template.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        if c.is_ascii_alphabetic() || c == b'_' || c == b'$' {
            let start = i;
            i += 1;
            while i < bytes.len() {
                let c = bytes[i];
                if c.is_ascii_alphanumeric() || c == b'_' || c == b'$' {
                    i += 1;
                } else {
                    break;
                }
            }
            note_fn_other_use(&template[start..i], uses);
        } else {
            i += 1;
        }
    }
}

fn scan_attr_fn_uses(attrs: &[crate::ast::Attr], uses: &mut HashMap<String, SingleCallUse>) {
    for a in attrs {
        for arg in &a.args {
            match arg {
                crate::ast::AttrArg::Ident(s) | crate::ast::AttrArg::Str(s) => {
                    note_fn_other_use(s, uses);
                }
                crate::ast::AttrArg::Expr(e) => scan_expr_fn_uses(e, None, uses),
                crate::ast::AttrArg::Num(_) => {}
            }
        }
    }
}

fn scan_type_fn_uses(ty: &Type, uses: &mut HashMap<String, SingleCallUse>) {
    match &ty.kind {
        TypeKind::Array { elem, len } => {
            if let ArrayLen::Dynamic(e) = len {
                scan_expr_fn_uses(e, None, uses);
            }
            scan_type_fn_uses(elem, uses);
        }
        TypeKind::Pointer(p) => scan_type_fn_uses(p, uses),
        TypeKind::Func { ret, params, .. } => {
            scan_type_fn_uses(ret, uses);
            for p in params {
                scan_type_fn_uses(p, uses);
            }
        }
        _ => {}
    }
}

fn scan_init_fn_uses(
    init: &Initializer,
    owner: Option<&str>,
    uses: &mut HashMap<String, SingleCallUse>,
) {
    match init {
        Initializer::Expr(e) => scan_expr_fn_uses(e, owner, uses),
        Initializer::List(items) => {
            for it in items {
                scan_init_fn_uses(&it.value, owner, uses);
            }
        }
    }
}

fn scan_expr_fn_uses(
    e: &Expr,
    owner: Option<&str>,
    uses: &mut HashMap<String, SingleCallUse>,
) {
    match &e.kind {
        ExprKind::Ident(name) => note_fn_other_use(name, uses),
        ExprKind::Binary { lhs, rhs, .. } => {
            scan_expr_fn_uses(lhs, owner, uses);
            scan_expr_fn_uses(rhs, owner, uses);
        }
        ExprKind::Unary { expr, .. } => scan_expr_fn_uses(expr, owner, uses),
        ExprKind::Cast { ty, expr } => {
            scan_type_fn_uses(ty, uses);
            scan_expr_fn_uses(expr, owner, uses);
        }
        ExprKind::Call { func, args } => {
            let mut direct_counted = false;
            if let ExprKind::Ident(name) = &func.kind {
                if let Some(u) = uses.get_mut(name) {
                    u.direct_calls += 1;
                    if owner == Some(name.as_str()) {
                        u.self_direct_calls += 1;
                    }
                    direct_counted = true;
                }
            }
            if !direct_counted {
                scan_expr_fn_uses(func, owner, uses);
            }
            for a in args {
                scan_expr_fn_uses(a, owner, uses);
            }
        }
        ExprKind::Member { obj, .. } => scan_expr_fn_uses(obj, owner, uses),
        ExprKind::Index { base, idx } => {
            scan_expr_fn_uses(base, owner, uses);
            scan_expr_fn_uses(idx, owner, uses);
        }
        ExprKind::Ternary { cond, then_e, else_e, .. } => {
            scan_expr_fn_uses(cond, owner, uses);
            scan_expr_fn_uses(then_e, owner, uses);
            scan_expr_fn_uses(else_e, owner, uses);
        }
        ExprKind::Assign { lhs, rhs, .. } => {
            scan_expr_fn_uses(lhs, owner, uses);
            scan_expr_fn_uses(rhs, owner, uses);
        }
        ExprKind::Comma { lhs, rhs } => {
            scan_expr_fn_uses(lhs, owner, uses);
            scan_expr_fn_uses(rhs, owner, uses);
        }
        ExprKind::StmtExpr { body } => {
            for s in body {
                scan_stmt_fn_uses(s, owner, uses);
            }
        }
        ExprKind::CompoundLit { ty, init } => {
            scan_type_fn_uses(ty, uses);
            scan_init_fn_uses(init, owner, uses);
        }
        ExprKind::SizeofType(ty) | ExprKind::AlignofType(ty) => scan_type_fn_uses(ty, uses),
        ExprKind::SizeofExpr(inner) | ExprKind::AlignofExpr(inner) => {
            scan_expr_fn_uses(inner, owner, uses);
        }
        ExprKind::Generic { controlling, assoc, fallback } => {
            scan_expr_fn_uses(controlling, owner, uses);
            for (ty, ex) in assoc {
                if let Some(ty) = ty {
                    scan_type_fn_uses(ty, uses);
                }
                scan_expr_fn_uses(ex, owner, uses);
            }
            scan_expr_fn_uses(fallback, owner, uses);
        }
        ExprKind::VaArg { ap, ty } => {
            scan_expr_fn_uses(ap, owner, uses);
            scan_type_fn_uses(ty, uses);
        }
        ExprKind::Builtin { args, .. } => {
            for a in args {
                scan_expr_fn_uses(a, owner, uses);
            }
        }
        ExprKind::Asm { template, outputs, inputs, .. } => {
            scan_asm_fn_uses(template, uses);
            for o in outputs.iter().chain(inputs.iter()) {
                scan_expr_fn_uses(&o.expr, owner, uses);
            }
        }
        ExprKind::Num { .. } | ExprKind::StrLit { .. } | ExprKind::LabelAddr(_) => {}
    }
}

fn scan_stmt_fn_uses(
    s: &Stmt,
    owner: Option<&str>,
    uses: &mut HashMap<String, SingleCallUse>,
) {
    match &s.kind {
        StmtKind::Expr(Some(e)) => scan_expr_fn_uses(e, owner, uses),
        StmtKind::Expr(None) | StmtKind::Break | StmtKind::Continue | StmtKind::Goto(_) => {}
        StmtKind::Compound(list) => {
            for st in list {
                scan_stmt_fn_uses(st, owner, uses);
            }
        }
        StmtKind::Decl(d) => {
            scan_attr_fn_uses(&d.attrs, uses);
            scan_type_fn_uses(&d.ty, uses);
            if let Some(init) = &d.init {
                scan_init_fn_uses(init, owner, uses);
            }
        }
        StmtKind::If { cond, then_s, else_s } => {
            scan_expr_fn_uses(cond, owner, uses);
            scan_stmt_fn_uses(then_s, owner, uses);
            if let Some(es) = else_s {
                scan_stmt_fn_uses(es, owner, uses);
            }
        }
        StmtKind::While { cond, body } => {
            scan_expr_fn_uses(cond, owner, uses);
            scan_stmt_fn_uses(body, owner, uses);
        }
        StmtKind::DoWhile { body, cond } => {
            scan_stmt_fn_uses(body, owner, uses);
            scan_expr_fn_uses(cond, owner, uses);
        }
        StmtKind::For { init, cond, post, body } => {
            if let Some(i) = init {
                scan_stmt_fn_uses(i, owner, uses);
            }
            if let Some(c) = cond {
                scan_expr_fn_uses(c, owner, uses);
            }
            if let Some(p) = post {
                scan_expr_fn_uses(p, owner, uses);
            }
            scan_stmt_fn_uses(body, owner, uses);
        }
        StmtKind::Switch { cond, body } => {
            scan_expr_fn_uses(cond, owner, uses);
            scan_stmt_fn_uses(body, owner, uses);
        }
        StmtKind::Case { expr, stmt } => {
            scan_expr_fn_uses(expr, owner, uses);
            scan_stmt_fn_uses(stmt, owner, uses);
        }
        StmtKind::CaseRange { lo, hi, stmt } => {
            scan_expr_fn_uses(lo, owner, uses);
            scan_expr_fn_uses(hi, owner, uses);
            scan_stmt_fn_uses(stmt, owner, uses);
        }
        StmtKind::Default(stmt) | StmtKind::Label { stmt, .. } => {
            scan_stmt_fn_uses(stmt, owner, uses);
        }
        StmtKind::Return(Some(e)) => scan_expr_fn_uses(e, owner, uses),
        StmtKind::Return(None) => {}
        StmtKind::GotoExpr(e) => scan_expr_fn_uses(e, owner, uses),
        StmtKind::StaticAssert { cond, .. } => scan_expr_fn_uses(cond, owner, uses),
        StmtKind::NestedFunc(fd) => {
            scan_attr_fn_uses(&fd.attrs, uses);
            scan_type_fn_uses(&fd.ty, uses);
            if let Some(body) = &fd.body {
                for st in body {
                    scan_stmt_fn_uses(st, owner, uses);
                }
            }
        }
    }
}

fn collect_single_call_static_fns(tu: &TranslationUnit) -> HashSet<String> {
    let mut body_defs: HashMap<String, usize> = HashMap::new();
    let mut attr_ok: HashMap<String, bool> = HashMap::new();
    for d in &tu.decls {
        if let ExtDecl::Func(fd) = d {
            if fd.storage == Storage::Static && fd.body.is_some() {
                *body_defs.entry(fd.name.clone()).or_insert(0) += 1;
                let ok = !fd.old_style && single_call_static_decl_attr_ok(fd);
                let entry = attr_ok.entry(fd.name.clone()).or_insert(true);
                *entry &= ok;
            }
        }
    }
    let mut uses: HashMap<String, SingleCallUse> = HashMap::new();
    for (name, count) in &body_defs {
        if *count == 1 && attr_ok.get(name).copied().unwrap_or(false) {
            uses.insert(name.clone(), SingleCallUse::default());
        }
    }
    if uses.is_empty() {
        return HashSet::new();
    }
    // Attributes / asm labels on any declaration of the same function apply
    // to the definition too (e.g. a trailing `static ... noinline;` decl).
    let mut disqualified: Vec<String> = Vec::new();
    for d in &tu.decls {
        if let ExtDecl::Func(fd) = d {
            if uses.contains_key(&fd.name) && !single_call_static_decl_attr_ok(fd) {
                disqualified.push(fd.name.clone());
            }
        }
    }
    for name in disqualified {
        uses.remove(&name);
    }
    if uses.is_empty() {
        return HashSet::new();
    }
    for d in &tu.decls {
        match d {
            ExtDecl::Func(fd) => {
                scan_attr_fn_uses(&fd.attrs, &mut uses);
                scan_type_fn_uses(&fd.ty, &mut uses);
                if let Some(body) = &fd.body {
                    for s in body {
                        scan_stmt_fn_uses(s, Some(fd.name.as_str()), &mut uses);
                    }
                }
            }
            ExtDecl::Var(decl) | ExtDecl::Typedef(decl) => {
                scan_attr_fn_uses(&decl.attrs, &mut uses);
                scan_type_fn_uses(&decl.ty, &mut uses);
                if let Some(init) = &decl.init {
                    scan_init_fn_uses(init, None, &mut uses);
                }
            }
            ExtDecl::StaticAssert { cond, .. } => {
                scan_expr_fn_uses(cond, None, &mut uses);
            }
            ExtDecl::AsmTop { template, .. } => {
                scan_asm_fn_uses(template, &mut uses);
            }
        }
    }
    uses.into_iter()
        .filter(|(_, u)| {
            u.direct_calls == 1 && u.self_direct_calls == 0 && u.other_uses == 0
        })
        .map(|(name, _)| name)
        .collect()
}



fn adjust_param_ty(ty: &Type) -> Type {
    if ty.is_vector {
        return ty.clone();
    }
    match &ty.kind {
        TypeKind::Array { elem, .. } => Type::ptr((**elem).clone()),
        TypeKind::Func { .. } => Type::ptr(ty.clone()),
        _ => ty.clone(),
    }
}

fn is_lvalue_kind(k: &ExprKind) -> bool {
    matches!(
        k,
        ExprKind::Ident(_)
            | ExprKind::Member { .. }
            | ExprKind::Index { .. }
            | ExprKind::Unary { op: UnOp::Deref, .. }
            | ExprKind::StrLit { .. }
            | ExprKind::CompoundLit { .. }
            | ExprKind::Ternary { .. }
            | ExprKind::Comma { .. }
            | ExprKind::StmtExpr { .. }
    )
}

/// Is the block containing `vid` reachable from the entry block? Constant
/// switches contribute only their selected edge.
pub fn block_reachable(blocks: &[crate::ir::Block], vid: ValueId) -> bool {
    let mut owner: HashMap<ValueId, BlockId> = HashMap::new();
    let mut consts: HashMap<ValueId, i128> = HashMap::new();
    for b in blocks {
        for ins in &b.instrs {
            owner.insert(ins.id, b.id);
            if let InstrKind::ConstInt(v) = &ins.kind {
                consts.insert(ins.id, *v);
            }
        }
    }
    let Some(&target) = owner.get(&vid) else { return true };
    let by_id: HashMap<BlockId, &crate::ir::Block> = blocks.iter().map(|b| (b.id, b)).collect();
    let mut seen: std::collections::HashSet<BlockId> = std::collections::HashSet::new();
    let mut stack: Vec<BlockId> = blocks.first().map(|b| vec![b.id]).unwrap_or_default();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        if id == target {
            return true;
        }
        let Some(blk) = by_id.get(&id) else { continue };
        match &blk.term {
            Terminator::Br(t) => stack.push(*t),
            Terminator::CondBr { t, f, .. } => {
                stack.push(*t);
                stack.push(*f);
            }
            Terminator::Switch { val, default, cases } => {
                if let Some(k) = consts.get(val) {
                    let sel = cases.iter().find(|(v, _)| v == k).map(|(_, b)| *b).unwrap_or(*default);
                    stack.push(sel);
                } else {
                    stack.push(*default);
                    for (_, b) in cases {
                        stack.push(*b);
                    }
                }
            }
            Terminator::Ret(_) | Terminator::Unreachable => {}
        }
    }
    false
}

fn is_special_builtin(key: &str) -> bool {
    matches!(
        key,
        "expect"
            | "object_size"
            | "constant_p"
            | "choose_expr"
            | "types_compatible"
            | "types_compatible_p"
            | "launder"
            | "bswap16"
            | "bswap32"
            | "bswap64"
            | "ctz"
            | "clz"
            | "popcount"
            | "parity"
            | "ffs"
            | "ctzl"
            | "clzl"
            | "popcountl"
            | "parityl"
            | "ffsl"
            | "ctzll"
            | "clzll"
            | "popcountll"
            | "parityll"
            | "ffsll"
            | "clrsb"
            | "clrsbl"
            | "clrsbll"
            | "extract_return_addr"
            | "frame_address"
            | "return_address"
            | "alloca"
            | "va_start"
            | "va_end"
            | "va_copy"
            | "va_arg"
            | "stdarg_start"
            | "unreachable"
            | "trap"
            | "abs"
            | "labs"
            | "llabs"
            | "fabs"
            | "fabsf"
            | "fabsl"
            | "copysign"
            | "copysignf"
            | "copysignl"
            | "conj"
            | "conjf"
            | "conjl"
            | "classify_type"
            | "inf"
            | "inff"
            | "infl"
            | "nan"
            | "nanf"
            | "nanl"
            | "huge_val"
            | "huge_valf"
            | "huge_vall"
            | "isfinite"
            | "isinf"
            | "isnan"
            | "isfinitef"
            | "isfinite_l"
            | "isfinitel"
            | "isinff"
            | "isinfl"
            | "isnanf"
            | "isnanl"
            | "signbit"
            | "prefetch"
            | "shuffle"
            | "fpclassify"
            | "isinf_sign"
            | "memcpy"
            | "memmove"
            | "memset"
            | "strlen"
            | "strnlen"
            | "strcpy"
            | "strcat"
            | "strncpy"
            | "strncat"
    ) || key.ends_with("_overflow")
        || key.ends_with("_overflow_p")
}

fn parse_fetch(other: &str) -> Option<(AtomicRmwOp, bool, BinOp)> {
    let map = |s: &str| -> Option<(AtomicRmwOp, BinOp)> {
        Some(match s {
            "add" => (AtomicRmwOp::Add, BinOp::Add),
            "sub" => (AtomicRmwOp::Sub, BinOp::Sub),
            "and" => (AtomicRmwOp::And, BinOp::BitAnd),
            "or" => (AtomicRmwOp::Or, BinOp::BitOr),
            "xor" => (AtomicRmwOp::Xor, BinOp::BitXor),
            "nand" => (AtomicRmwOp::Nand, BinOp::BitAnd),
            _ => return None,
        })
    };
    if let Some(rest) = other.strip_prefix("fetch_") {
        let (o, b) = map(rest)?;
        return Some((o, false, b));
    }
    if let Some(rest) = other.strip_suffix("_fetch") {
        let (o, b) = map(rest)?;
        return Some((o, true, b));
    }
    None
}

fn parse_sync_fetch(other: &str) -> Option<(AtomicRmwOp, bool, BinOp)> {
    // __sync_fetch_and_add / __sync_add_and_fetch etc.
    if let Some(rest) = other.strip_prefix("fetch_and_") {
        let (o, b) = match rest {
            "add" => (AtomicRmwOp::Add, BinOp::Add),
            "sub" => (AtomicRmwOp::Sub, BinOp::Sub),
            "or" => (AtomicRmwOp::Or, BinOp::BitOr),
            "and" => (AtomicRmwOp::And, BinOp::BitAnd),
            "xor" => (AtomicRmwOp::Xor, BinOp::BitXor),
            "nand" => (AtomicRmwOp::Nand, BinOp::BitAnd),
            _ => return None,
        };
        return Some((o, false, b));
    }
    if let Some(rest) = other.strip_suffix("_and_fetch") {
        let (o, b) = match rest {
            "add" => (AtomicRmwOp::Add, BinOp::Add),
            "sub" => (AtomicRmwOp::Sub, BinOp::Sub),
            "or" => (AtomicRmwOp::Or, BinOp::BitOr),
            "and" => (AtomicRmwOp::And, BinOp::BitAnd),
            "xor" => (AtomicRmwOp::Xor, BinOp::BitXor),
            "nand" => (AtomicRmwOp::Nand, BinOp::BitAnd),
            _ => return None,
        };
        return Some((o, true, b));
    }
    None
}

// ---------- AST walkers ----------

fn each_sub_stmt(s: &Stmt, f: &mut dyn FnMut(&Stmt)) {
    match &s.kind {
        StmtKind::Compound(list) => {
            for x in list {
                f(x);
            }
        }
        StmtKind::If { then_s, else_s, .. } => {
            f(then_s);
            if let Some(e) = else_s {
                f(e);
            }
        }
        StmtKind::While { body, .. } => f(body),
        StmtKind::DoWhile { body, .. } => f(body),
        StmtKind::For { init, body, .. } => {
            if let Some(i) = init {
                f(i);
            }
            f(body);
        }
        StmtKind::Switch { body, .. } => f(body),
        StmtKind::Case { stmt, .. } => f(stmt),
        StmtKind::CaseRange { stmt, .. } => f(stmt),
        StmtKind::Default(stmt) => f(stmt),
        StmtKind::Label { stmt, .. } => f(stmt),
        _ => {}
    }
}

fn each_init_expr(init: &Initializer, f: &mut dyn FnMut(&Expr)) {
    match init {
        Initializer::Expr(e) => f(e),
        Initializer::List(items) => {
            for it in items {
                each_init_expr(&it.value, f);
            }
        }
    }
}

fn each_direct_expr(s: &Stmt, f: &mut dyn FnMut(&Expr)) {
    match &s.kind {
        StmtKind::Expr(Some(e)) => f(e),
        StmtKind::Decl(d) => {
            if let Some(init) = &d.init {
                each_init_expr(init, f);
            }
        }
        StmtKind::If { cond, .. } => f(cond),
        StmtKind::While { cond, .. } => f(cond),
        StmtKind::DoWhile { cond, .. } => f(cond),
        StmtKind::For { cond, post, .. } => {
            if let Some(c) = cond {
                f(c);
            }
            if let Some(p) = post {
                f(p);
            }
        }
        StmtKind::Switch { cond, .. } => f(cond),
        StmtKind::Case { expr, .. } => f(expr),
        StmtKind::CaseRange { lo, hi, .. } => {
            f(lo);
            f(hi);
        }
        StmtKind::Return(Some(e)) => f(e),
        StmtKind::GotoExpr(e) => f(e),
        StmtKind::StaticAssert { cond, .. } => f(cond),
        _ => {}
    }
}

fn each_sub_expr(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    match &e.kind {
        ExprKind::Binary { lhs, rhs, .. } => {
            f(lhs);
            f(rhs);
        }
        ExprKind::Unary { expr, .. } => f(expr),
        ExprKind::Cast { expr, .. } => f(expr),
        ExprKind::Call { func, args } => {
            f(func);
            for a in args {
                f(a);
            }
        }
        ExprKind::Member { obj, .. } => f(obj),
        ExprKind::Index { base, idx } => {
            f(base);
            f(idx);
        }
        ExprKind::Ternary { cond, then_e, else_e, .. } => {
            f(cond);
            f(then_e);
            f(else_e);
        }
        ExprKind::Assign { lhs, rhs, .. } => {
            f(lhs);
            f(rhs);
        }
        ExprKind::Comma { lhs, rhs } => {
            f(lhs);
            f(rhs);
        }
        ExprKind::CompoundLit { init, .. } => each_init_expr(init, f),
        ExprKind::SizeofExpr(inner) | ExprKind::AlignofExpr(inner) => f(inner),
        ExprKind::Generic { controlling, assoc, fallback } => {
            f(controlling);
            for (_, ex) in assoc {
                f(ex);
            }
            f(fallback);
        }
        ExprKind::VaArg { ap, .. } => f(ap),
        ExprKind::Builtin { args, .. } => {
            for a in args {
                f(a);
            }
        }
        ExprKind::Asm { outputs, inputs, .. } => {
            for o in outputs.iter().chain(inputs.iter()) {
                f(&o.expr);
            }
        }
        ExprKind::StmtExpr { .. } => {}
        _ => {}
    }
}

fn collect_label_defs_stmt(s: &Stmt, out: &mut Vec<String>) {
    each_direct_expr(s, &mut |e| collect_label_defs_expr(e, out));
    if let StmtKind::Label { name, .. } = &s.kind {
        if !out.contains(name) {
            out.push(name.clone());
        }
    }
    each_sub_stmt(s, &mut |sub| collect_label_defs_stmt(sub, out));
}

fn collect_label_defs_expr(e: &Expr, out: &mut Vec<String>) {
    if let ExprKind::StmtExpr { body } = &e.kind {
        for s in body {
            collect_label_defs_stmt(s, out);
        }
        return;
    }
    each_sub_expr(e, &mut |sub| collect_label_defs_expr(sub, out));
}

fn collect_label_addrs_stmt(s: &Stmt, out: &mut Vec<String>) {
    each_direct_expr(s, &mut |e| collect_label_addrs_expr(e, out));
    each_sub_stmt(s, &mut |sub| collect_label_addrs_stmt(sub, out));
}

fn collect_label_addrs_expr(e: &Expr, out: &mut Vec<String>) {
    match &e.kind {
        ExprKind::LabelAddr(name) => {
            if !out.contains(name) {
                out.push(name.clone());
            }
        }
        ExprKind::StmtExpr { body } => {
            for s in body {
                collect_label_addrs_stmt(s, out);
            }
            return;
        }
        _ => {}
    }
    each_sub_expr(e, &mut |sub| collect_label_addrs_expr(sub, out));
}

/// Record each goto label's lexical scope depth, mirroring the scope pushes
/// in `lower_stmt` (Compound and For push a scope; statement expressions push
/// one inside expressions). Function body top level starts at depth 1.
fn collect_label_depths_stmt(s: &Stmt, depth: usize, out: &mut HashMap<String, usize>) {
    match &s.kind {
        StmtKind::Expr(Some(e)) => collect_label_depths_expr(e, depth, out),
        StmtKind::Expr(None) | StmtKind::Break | StmtKind::Continue | StmtKind::Goto(_) => {}
        StmtKind::Compound(list) => {
            for st in list {
                collect_label_depths_stmt(st, depth + 1, out);
            }
        }
        StmtKind::Decl(d) => {
            if let Some(init) = &d.init {
                collect_label_depths_init(init, depth, out);
            }
        }
        StmtKind::If { cond, then_s, else_s } => {
            collect_label_depths_expr(cond, depth, out);
            collect_label_depths_stmt(then_s, depth, out);
            if let Some(es) = else_s {
                collect_label_depths_stmt(es, depth, out);
            }
        }
        StmtKind::While { cond, body } => {
            collect_label_depths_expr(cond, depth, out);
            collect_label_depths_stmt(body, depth, out);
        }
        StmtKind::DoWhile { body, cond } => {
            collect_label_depths_stmt(body, depth, out);
            collect_label_depths_expr(cond, depth, out);
        }
        StmtKind::For { init, cond, post, body } => {
            let d = depth + 1;
            if let Some(i) = init {
                // Multi-declarator for-init is a synthetic Compound lowered
                // directly in the for scope (no extra scope).
                if let StmtKind::Compound(list) = &i.kind {
                    for st in list {
                        collect_label_depths_stmt(st, d, out);
                    }
                } else {
                    collect_label_depths_stmt(i, d, out);
                }
            }
            if let Some(c) = cond {
                collect_label_depths_expr(c, d, out);
            }
            if let Some(p) = post {
                collect_label_depths_expr(p, d, out);
            }
            collect_label_depths_stmt(body, d, out);
        }
        StmtKind::Switch { cond, body } => {
            collect_label_depths_expr(cond, depth, out);
            collect_label_depths_stmt(body, depth, out);
        }
        StmtKind::Case { expr, stmt } => {
            collect_label_depths_expr(expr, depth, out);
            collect_label_depths_stmt(stmt, depth, out);
        }
        StmtKind::CaseRange { lo, hi, stmt } => {
            collect_label_depths_expr(lo, depth, out);
            collect_label_depths_expr(hi, depth, out);
            collect_label_depths_stmt(stmt, depth, out);
        }
        StmtKind::Default(stmt) => collect_label_depths_stmt(stmt, depth, out),
        StmtKind::Return(Some(e)) => collect_label_depths_expr(e, depth, out),
        StmtKind::Return(None) => {}
        StmtKind::GotoExpr(e) => collect_label_depths_expr(e, depth, out),
        StmtKind::Label { name, stmt } => {
            out.insert(name.clone(), depth);
            collect_label_depths_stmt(stmt, depth, out);
        }
        StmtKind::StaticAssert { cond, .. } => collect_label_depths_expr(cond, depth, out),
        StmtKind::NestedFunc(_) => {}
    }
}

fn collect_label_depths_init(init: &Initializer, depth: usize, out: &mut HashMap<String, usize>) {
    match init {
        Initializer::Expr(e) => collect_label_depths_expr(e, depth, out),
        Initializer::List(items) => {
            for it in items {
                collect_label_depths_init(&it.value, depth, out);
            }
        }
    }
}

fn collect_label_depths_expr(e: &Expr, depth: usize, out: &mut HashMap<String, usize>) {
    match &e.kind {
        ExprKind::StmtExpr { body } => {
            for st in body {
                collect_label_depths_stmt(st, depth + 1, out);
            }
        }
        _ => each_sub_expr(e, &mut |sub| collect_label_depths_expr(sub, depth, out)),
    }
}

#[cfg(test)]
mod tests;

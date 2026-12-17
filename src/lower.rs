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
}

fn sig_of(ty: &Type) -> Option<FuncSig> {
    let (ret, params, variadic) = ty.func_parts()?;
    Some(FuncSig { ret: ret.clone(), params: params.to_vec(), variadic })
}

#[derive(Clone, Debug)]
struct GlobalSym {
    ty: Type,
    emitted: String,
    is_func: bool,
    sig: Option<FuncSig>,
    /// `register T x asm("rsp")` file-scope variables: reads materialize
    /// the register value; no storage is emitted.
    reg_asm: Option<String>,
}

#[derive(Clone, Debug)]
enum VarKind {
    Local(ValueId),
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
    pub pic: bool,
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
    break_stack: Vec<(BlockId, usize)>,
    continue_stack: Vec<(BlockId, usize)>,
    /// VLA rsp snapshot slots (index 0 = function base when present).
    vla_snaps: Vec<ValueId>,
    vla_bound_cache: HashMap<Span, ValueId>,
    /// Evaluated sizes of VLA-containing struct types, captured at first
    /// declaration/definition use in this function (GCC evaluates VLA
    /// bounds at the point the type is defined, not repeated on sizeof).
    vla_size_cache: HashMap<u32, ValueId>,
    switch_stack: Vec<SwitchCtx>,
    labels: HashMap<String, BlockId>,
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

impl<'a> Lowerer<'a> {
    fn new(tu: &'a TranslationUnit, map: &'a SourceMap, model: &DataModel, opts: LowerOpts) -> Self {
        // __attribute__((error("..."))) / ((warning("..."))) on functions:
        // enforced at direct call sites in eval_call_node (GCC semantics).
        let mut error_attrs: HashMap<String, String> = HashMap::new();
        let mut warn_attrs: HashMap<String, String> = HashMap::new();
        for d in &tu.decls {
            if let crate::ast::ExtDecl::Func(fd) = d {
                for a in &fd.attrs {
                    let msg = a.args.first().and_then(|x| match x {
                        crate::ast::AttrArg::Str(s) => Some(s.clone()),
                        _ => None,
                    });
                    let (map_to, _): (&mut HashMap<String, String>, ()) = match a.name.as_str() {
                        "error" => (&mut error_attrs, ()),
                        "warning" => (&mut warn_attrs, ()),
                        _ => continue,
                    };
                    if let Some(m) = msg {
                        map_to.insert(fd.name.clone(), m.clone());
                        if let Some(an) = &fd.asm_name { map_to.insert(an.clone(), m); }
                    }
                }
            }
        }
        // __attribute__((always_inline)) function bodies, expanded at direct
        // call sites during lowering (kernel _static_cpu_has pattern: asm
        // "i"-constraint operands that are only constant after inlining).
        let single_call_static = collect_single_call_static_fns(tu);
        let mut inline_defs: HashMap<String, FuncDef> = HashMap::new();
        for d in &tu.decls {
            if let crate::ast::ExtDecl::Func(fd) = d {
                // always_inline always expands; plain static inline expands
                // too (GCC emits no standalone copy for header inlines at
                // optimized kernel builds, and copies in .text would both
                // mismatch sections and bloat). Size budget still applies
                // to the plain-inline class at call sites.
                let always = has_attr_named(&fd.attrs, &["always_inline"]);
                let plain_static_inline = fd.storage == Storage::Static && has_attr_named(&fd.attrs, &["inline"]);
                if fd.body.is_some() && (always || plain_static_inline) {
                    inline_defs.insert(fd.name.clone(), fd.clone());
                    if let Some(an) = &fd.asm_name { inline_defs.insert(an.clone(), fd.clone()); }
                } else if fd.body.is_some()
                    && fd.storage == Storage::Static
                    && single_call_static.contains(&fd.name)
                {
                    // Single-call-site static function: expand at its one
                    // direct call so constant arguments reach existing
                    // folding/DCE passes; the standalone copy becomes dead.
                    inline_defs.insert(fd.name.clone(), fd.clone());
                }
            }
        }
        let inline_sizes: HashMap<String, usize> = inline_defs.iter()
            .map(|(n, fd)| (n.clone(), format!("{:?}", fd.body).len()))
            .collect();
        Self {
            tu,
            map,
            error_attrs,
            warn_attrs,
            inline_defs,
            inline_sizes,
            single_call_static,
            cur_instr_count: 0,
            inline_ctxs: Vec::new(),
            inline_active: Vec::new(),
            model: *model,
            opts,
            out: IrModule::new(),
            symbols: HashMap::new(),
            global_index: HashMap::new(),
            string_pool: HashMap::new(),
            str_counter: 0,
            static_counter: 0,
            static_keys: HashMap::new(),
            cleanups: Vec::new(),
            switch_counter: 0,
            builder: None,
            force_dead: false,
            scopes: Vec::new(),
            break_stack: Vec::new(),
            continue_stack: Vec::new(),
            vla_snaps: Vec::new(),
            vla_bound_cache: HashMap::new(),
            vla_size_cache: HashMap::new(),
            switch_stack: Vec::new(),
            labels: HashMap::new(),
            goto_labels: Vec::new(),
            cur_ret: Type::void(),
            cur_fn_name: String::new(),
            cur_param_names: Vec::new(),
            cur_last_param: 0,
            pending_error: None,
            deferred_attr_diags: Vec::new(),
            bf_precision: HashMap::new(),
            nested_scopes: Vec::new(),
            nested_queue: Vec::new(),
            nested_counter: 0,
            cur_chain: None,
        }
    }

    fn structs(&self) -> &StructTable {
        &self.tu.structs
    }

    fn err(&self, span: Span, msg: &str) -> String {
        self.map.error(span, msg)
    }

    fn enum_const(&self, name: &str) -> Option<i128> {
        for e in &self.structs().enums {
            for (n, v) in &e.constants {
                if n == name {
                    return Some(*v);
                }
            }
        }
        None
    }

    // ---------- symbol / env ----------

    /// Run `__attribute__((cleanup(f)))` handlers registered at depths
    /// greater than `target_depth`, innermost first.
    fn run_cleanups_to(&mut self, target_depth: usize, span: Span) {
        while let Some((depth, addr, ty, func)) = self.cleanups.last().cloned() {
            if depth <= target_depth { break; }
            self.cleanups.pop();
            let fty = Type::ptr(Type::func(Type::void(), vec![Type::ptr(ty.clone())], false));
            let callee = self.const_global(&func, 0, fty, span);
            self.emit(InstrKind::Call { callee, args: vec![addr], sizes: vec![None], tail: false, chain: None }, Type::void(), span);
        }
    }

    fn lookup_var(&self, name: &str) -> Option<VarInfo> {
        for scope in self.scopes.iter().rev() {
            if let Some(v) = scope.get(name) {
                return Some(v.clone());
            }
        }
        None
    }

    fn lookup_nested(&self, name: &str) -> Option<NestedInfo> {
        for scope in self.nested_scopes.iter().rev() {
            if let Some(v) = scope.get(name) {
                return Some(v.clone());
            }
        }
        None
    }

    /// Load the variable pointer stored in chain slot `idx` of the nested
    /// function currently being lowered (chain snapshot in %r10).
    fn capture_ptr(&mut self, idx: u32, var_ty: &Type, span: Span) -> ValueId {
        let chain = self.cur_chain.expect("capture access outside nested function lowering");
        let chain_ty = Type::ptr(Type::ptr(Type::void()));
        let off = self.const_int(idx as i128 * 8, self.long_ty(), span);
        let slot = self.emit(InstrKind::PtrAdd(chain, off), chain_ty, span);
        self.emit(InstrKind::Load { ptr: slot }, Type::ptr(var_ty.clone()), span)
    }

    /// Address (in the current function) of automatic `name`: its alloca
    /// for a plain local, the chain-loaded pointer for an outer capture.
    fn automatic_addr(&mut self, name: &str, span: Span) -> Option<ValueId> {
        let var = self.lookup_var(name)?;
        match var.kind {
            VarKind::Local(a) => Some(a),
            VarKind::Capture(idx) => Some(self.capture_ptr(idx, &var.ty, span)),
            VarKind::Global(_) => None,
        }
    }

    /// Enclosing automatics visible right now (innermost binding wins).
    fn visible_automatics(&self) -> HashMap<String, Type> {
        let mut out: HashMap<String, Type> = HashMap::new();
        for scope in self.scopes.iter().rev() {
            for (n, v) in scope {
                if matches!(v.kind, VarKind::Local(_) | VarKind::Capture(_)) && !out.contains_key(n) {
                    out.insert(n.clone(), v.ty.clone());
                }
            }
        }
        out
    }

    fn note_capture(name: &str, automatics: &HashMap<String, Type>, bound: &[HashSet<String>], caps: &mut Vec<String>) {
        if automatics.contains_key(name) && !bound.iter().any(|s| s.contains(name)) && !caps.iter().any(|c| c == name) {
            caps.push(name.to_string());
        }
    }

    fn walk_type_sizes(&self, ty: &Type, automatics: &HashMap<String, Type>, bound: &[HashSet<String>], caps: &mut Vec<String>) {
        let mut visited: HashSet<u32> = HashSet::new();
        self.walk_type_sizes_inner(ty, automatics, bound, caps, &mut visited);
    }

    fn walk_type_sizes_inner(&self, ty: &Type, automatics: &HashMap<String, Type>, bound: &[HashSet<String>], caps: &mut Vec<String>, visited: &mut HashSet<u32>) {
        match &ty.kind {
            TypeKind::Array { elem, len } => {
                if let ArrayLen::Dynamic(e) = len {
                    self.walk_expr_captures(e, automatics, bound, caps);
                }
                self.walk_type_sizes_inner(elem, automatics, bound, caps, visited);
            }
            TypeKind::Pointer(p) => self.walk_type_sizes_inner(p, automatics, bound, caps, visited),
            TypeKind::Func { ret, params, .. } => {
                self.walk_type_sizes_inner(ret, automatics, bound, caps, visited);
                for p in params.iter() { self.walk_type_sizes_inner(p, automatics, bound, caps, visited); }
            }
            TypeKind::Struct(id) | TypeKind::Union(id) => {
                if visited.insert(*id) {
                    let structs = self.structs();
                    if let Some(info) = structs.structs.get(*id as usize) {
                        for f in &info.fields {
                            let fty = f.ty.clone();
                            self.walk_type_sizes_inner(&fty, automatics, bound, caps, visited);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn walk_initializer_captures(&self, init: &Initializer, automatics: &HashMap<String, Type>, bound: &[HashSet<String>], caps: &mut Vec<String>) {
        match init {
            Initializer::Expr(e) => self.walk_expr_captures(e, automatics, bound, caps),
            Initializer::List(items) => {
                for it in items {
                    self.walk_initializer_captures(&it.value, automatics, bound, caps);
                }
            }
        }
    }

    fn walk_expr_captures(&self, e: &Expr, automatics: &HashMap<String, Type>, bound: &[HashSet<String>], caps: &mut Vec<String>) {
        match &e.kind {
            ExprKind::Ident(name) => Self::note_capture(name, automatics, bound, caps),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.walk_expr_captures(lhs, automatics, bound, caps);
                self.walk_expr_captures(rhs, automatics, bound, caps);
            }
            ExprKind::Unary { expr, .. } => self.walk_expr_captures(expr, automatics, bound, caps),
            ExprKind::Cast { ty, expr } => {
                self.walk_type_sizes(ty, automatics, bound, caps);
                self.walk_expr_captures(expr, automatics, bound, caps);
            }
            ExprKind::Call { func, args } => {
                self.walk_expr_captures(func, automatics, bound, caps);
                for a in args { self.walk_expr_captures(a, automatics, bound, caps); }
            }
            ExprKind::Member { obj, .. } => self.walk_expr_captures(obj, automatics, bound, caps),
            ExprKind::Index { base, idx } => {
                self.walk_expr_captures(base, automatics, bound, caps);
                self.walk_expr_captures(idx, automatics, bound, caps);
            }
            ExprKind::Ternary { cond, then_e, else_e, .. } => {
                self.walk_expr_captures(cond, automatics, bound, caps);
                self.walk_expr_captures(then_e, automatics, bound, caps);
                self.walk_expr_captures(else_e, automatics, bound, caps);
            }
            ExprKind::Assign { lhs, rhs, .. } => {
                self.walk_expr_captures(lhs, automatics, bound, caps);
                self.walk_expr_captures(rhs, automatics, bound, caps);
            }
            ExprKind::Comma { lhs, rhs } => {
                self.walk_expr_captures(lhs, automatics, bound, caps);
                self.walk_expr_captures(rhs, automatics, bound, caps);
            }
            ExprKind::StmtExpr { body } => {
                let mut bound2: Vec<HashSet<String>> = bound.to_vec();
                bound2.push(HashSet::new());
                for s in body { self.walk_stmt_captures(s, automatics, &mut bound2, caps); }
            }
            ExprKind::CompoundLit { ty, init } => {
                self.walk_type_sizes(ty, automatics, bound, caps);
                self.walk_initializer_captures(init, automatics, bound, caps);
            }
            ExprKind::SizeofExpr(e) | ExprKind::AlignofExpr(e) => {
                self.walk_expr_captures(e, automatics, bound, caps);
            }
            ExprKind::SizeofType(t) | ExprKind::AlignofType(t) => {
                self.walk_type_sizes(t, automatics, bound, caps);
            }
            ExprKind::Generic { controlling, assoc, fallback } => {
                self.walk_expr_captures(controlling, automatics, bound, caps);
                for (t, e) in assoc {
                    if let Some(t) = t { self.walk_type_sizes(t, automatics, bound, caps); }
                    self.walk_expr_captures(e, automatics, bound, caps);
                }
                self.walk_expr_captures(fallback, automatics, bound, caps);
            }
            ExprKind::VaArg { ap, ty } => {
                self.walk_type_sizes(ty, automatics, bound, caps);
                self.walk_expr_captures(ap, automatics, bound, caps);
            }
            ExprKind::Builtin { args, .. } => {
                for a in args { self.walk_expr_captures(a, automatics, bound, caps); }
            }
            ExprKind::Asm { outputs, inputs, .. } => {
                for o in outputs.iter().chain(inputs.iter()) {
                    self.walk_expr_captures(&o.expr, automatics, bound, caps);
                }
            }
            ExprKind::Num { .. } | ExprKind::StrLit { .. } | ExprKind::LabelAddr(_) => {}
        }
    }

    fn walk_stmt_captures(&self, s: &Stmt, automatics: &HashMap<String, Type>, bound: &mut Vec<HashSet<String>>, caps: &mut Vec<String>) {
        match &s.kind {
            StmtKind::Compound(list) => {
                bound.push(HashSet::new());
                for st in list { self.walk_stmt_captures(st, automatics, bound, caps); }
                bound.pop();
            }
            StmtKind::Decl(d) => {
                self.walk_type_sizes(&d.ty, automatics, bound, caps);
                if !d.name.is_empty() {
                    if let Some(top) = bound.last_mut() { top.insert(d.name.clone()); }
                }
                if let Some(init) = &d.init {
                    self.walk_initializer_captures(init, automatics, bound, caps);
                }
            }
            StmtKind::NestedFunc(nfd) => {
                self.walk_nested_def_captures(nfd, automatics, bound, caps);
            }
            StmtKind::Expr(Some(e)) => self.walk_expr_captures(e, automatics, bound, caps),
            StmtKind::If { cond, then_s, else_s } => {
                self.walk_expr_captures(cond, automatics, bound, caps);
                self.walk_stmt_captures(then_s, automatics, bound, caps);
                if let Some(es) = else_s { self.walk_stmt_captures(es, automatics, bound, caps); }
            }
            StmtKind::While { cond, body } => {
                self.walk_expr_captures(cond, automatics, bound, caps);
                self.walk_stmt_captures(body, automatics, bound, caps);
            }
            StmtKind::DoWhile { body, cond } => {
                self.walk_stmt_captures(body, automatics, bound, caps);
                self.walk_expr_captures(cond, automatics, bound, caps);
            }
            StmtKind::For { init, cond, post, body } => {
                bound.push(HashSet::new());
                if let Some(i) = init { self.walk_stmt_captures(i, automatics, bound, caps); }
                if let Some(c) = cond { self.walk_expr_captures(c, automatics, bound, caps); }
                if let Some(p) = post { self.walk_expr_captures(p, automatics, bound, caps); }
                self.walk_stmt_captures(body, automatics, bound, caps);
                bound.pop();
            }
            StmtKind::Switch { cond, body } => {
                self.walk_expr_captures(cond, automatics, bound, caps);
                self.walk_stmt_captures(body, automatics, bound, caps);
            }
            StmtKind::Case { expr, stmt } => {
                self.walk_expr_captures(expr, automatics, bound, caps);
                self.walk_stmt_captures(stmt, automatics, bound, caps);
            }
            StmtKind::CaseRange { lo, hi, stmt } => {
                self.walk_expr_captures(lo, automatics, bound, caps);
                self.walk_expr_captures(hi, automatics, bound, caps);
                self.walk_stmt_captures(stmt, automatics, bound, caps);
            }
            StmtKind::Default(stmt) | StmtKind::Label { stmt, .. } => {
                self.walk_stmt_captures(stmt, automatics, bound, caps);
            }
            StmtKind::Return(Some(e)) => self.walk_expr_captures(e, automatics, bound, caps),
            StmtKind::StaticAssert { cond, .. } => self.walk_expr_captures(cond, automatics, bound, caps),
            StmtKind::Expr(None) | StmtKind::Return(None) | StmtKind::Break | StmtKind::Continue | StmtKind::Goto(_) | StmtKind::GotoExpr(_) => {}
        }
    }

    fn walk_nested_def_captures(&self, fd: &FuncDef, automatics: &HashMap<String, Type>, bound: &mut Vec<HashSet<String>>, caps: &mut Vec<String>) {
        bound.push(HashSet::new());
        if let Some(sig) = sig_of(&fd.ty) {
            for (i, pty) in sig.params.iter().enumerate() {
                let pty_c = pty.clone();
                self.walk_type_sizes(&pty_c, automatics, bound, caps);
                let pname = fd.param_names.get(i).cloned().unwrap_or_default();
                if !pname.is_empty() {
                    if let Some(top) = bound.last_mut() { top.insert(pname); }
                }
            }
        }
        if let Some(body) = &fd.body {
            bound.push(HashSet::new());
            for s in body { self.walk_stmt_captures(s, automatics, bound, caps); }
            bound.pop();
        }
        bound.pop();
    }

    /// Register a nested function definition encountered in the enclosing
    /// function: analyze captures, build the static chain in the enclosing
    /// IR, register the name for call sites, and queue out-of-line lowering.
    fn register_nested(&mut self, fd: &FuncDef) {
        let span = fd.span;
        let automatics = self.visible_automatics();
        let mut bound: Vec<HashSet<String>> = vec![HashSet::new()];
        let mut cap_names: Vec<String> = Vec::new();
        self.walk_nested_def_captures(fd, &automatics, &mut bound, &mut cap_names);
        let captures: Vec<(String, Type)> = cap_names.iter()
            .map(|n| (n.clone(), automatics.get(n).cloned().unwrap_or_else(|| Type::int(32, true))))
            .collect();
        self.nested_counter += 1;
        let mangled = format!("__rcc_nested_{}_{}", self.nested_counter, fd.name);
        // Build the chain: [n]ptr array of addresses of captured variables.
        let elem_ty = Type::ptr(Type::void());
        let n = captures.len().max(1);
        let chain_ty = Type { kind: TypeKind::Array { elem: Box::new(elem_ty.clone()), len: ArrayLen::Const(n) }, quals: Default::default(), align_override: None, is_vector: false };
        let chain = self.alloca_temp(&chain_ty, span);
        for (idx, (cname, _)) in captures.iter().enumerate() {
            if let Some(addr) = self.automatic_addr(cname, span) {
                let off = self.const_int(idx as i128 * 8, self.long_ty(), span);
                let slot = self.emit(InstrKind::PtrAdd(chain, off), Type::ptr(chain_ty.clone()), span);
                self.emit(InstrKind::Store { ptr: slot, val: addr }, elem_ty.clone(), span);
            }
        }
        if let Some(scope) = self.nested_scopes.last_mut() {
            scope.insert(fd.name.clone(), NestedInfo { mangled: mangled.clone(), sig: sig_of(&fd.ty), chain });
        }
        self.nested_queue.push((fd.clone(), mangled, captures));
    }

    fn lookup_type_env(&self, name: &str) -> Option<Type> {
        if let Some(v) = self.lookup_var(name) {
            return Some(v.ty.clone());
        }
        if let Some(s) = self.symbols.get(name) {
            return Some(s.ty.clone());
        }
        None
    }

    fn type_of_expr(&self, e: &Expr) -> Type {
        crate::ast::type_of(
            e,
            &|n: &str| self.lookup_type_env(n),
            &|n: &str| self.enum_const(n),
            self.structs(),
            &self.model,
        )
    }

    fn const_int_of(&self, e: &Expr) -> Option<i128> {
        const_eval_int(
            e,
            &|n: &str| self.lookup_type_env(n),
            &|n: &str| self.enum_const(n),
            self.structs(),
            &self.model,
        )
    }

    fn const_float_of(&self, e: &Expr) -> Option<f64> {
        const_eval_float(
            e,
            &|n: &str| self.lookup_type_env(n),
            &|n: &str| self.enum_const(n),
            self.structs(),
            &self.model,
        )
    }

    // ---------- builder helpers ----------

    fn cur_term(&self) -> Terminator {
        let b = self.builder.as_ref().expect("builder");
        b.blocks.iter().find(|x| x.id == b.cur).map(|x| x.term.clone()).unwrap_or(Terminator::Unreachable)
    }

    fn dead(&self) -> bool {
        self.builder.is_none() || self.force_dead || !matches!(self.cur_term(), Terminator::Unreachable)
    }

    fn ensure_live(&mut self) {
        if self.builder.is_none() {
            return;
        }
        if self.dead() {
            let nb = self.builder.as_mut().unwrap().new_block(None);
            self.builder.as_mut().unwrap().switch_to(nb);
            self.force_dead = false;
        }
    }

    fn new_block(&mut self, label: Option<String>) -> BlockId {
        self.builder.as_mut().expect("builder").new_block(label)
    }

    fn switch_to_block(&mut self, b: BlockId) {
        self.builder.as_mut().expect("builder").switch_to(b);
        self.force_dead = false;
    }

    fn set_label(&mut self, id: BlockId, label: String) {
        let b = self.builder.as_mut().expect("builder");
        if let Some(blk) = b.blocks.iter_mut().find(|x| x.id == id) {
            blk.label = Some(label);
        }
    }

    fn set_term(&mut self, t: Terminator) {
        if self.dead() {
            self.ensure_live();
        }
        self.builder.as_mut().expect("builder").terminator(t);
        self.force_dead = true;
    }

    fn br(&mut self, target: BlockId) {
        if !self.dead() {
            self.set_term(Terminator::Br(target));
        }
    }

    fn emit(&mut self, kind: InstrKind, ty: Type, span: Span) -> ValueId {
        self.ensure_live();
        self.cur_instr_count += 1;
        self.builder.as_mut().expect("builder").emit(kind, ty, span)
    }

    fn const_int(&mut self, v: i128, ty: Type, span: Span) -> ValueId {
        self.emit(InstrKind::ConstInt(v), ty, span)
    }

    fn const_float(&mut self, v: f64, ty: Type, span: Span) -> ValueId {
        self.emit(InstrKind::ConstFloat(v), ty, span)
    }

    fn const_zero(&mut self, ty: &Type, span: Span) -> ValueId {
        if ty.is_float() {
            self.const_float(0.0, ty.clone(), span)
        } else {
            self.const_int(0, ty.clone(), span)
        }
    }

    fn const_global(&mut self, name: &str, off: i64, ty: Type, span: Span) -> ValueId {
        self.emit(InstrKind::ConstGlobal(name.to_string(), off), ty, span)
    }

    fn size_ty(&self) -> Type {
        Type::int(self.model.long_size as u32 * 8, false)
    }

    fn long_ty(&self) -> Type {
        Type::int(self.model.long_size as u32 * 8, true)
    }

    fn ptr_int_ty(&self) -> Type {
        Type::int(self.model.ptr_size as u32 * 8, true)
    }

    fn ptr_uint_ty(&self) -> Type {
        Type::int(self.model.ptr_size as u32 * 8, false)
    }

    // ---------- conversions ----------

    fn norm(&self, ty: &Type) -> Type {
        norm_ty(ty, self.structs())
    }

    fn cast_val(&mut self, v: ValueId, kind: CastKind, to: Type, span: Span) -> ValueId {
        self.emit(InstrKind::Cast(kind, v), to, span)
    }

    fn to_bool(&mut self, v: ValueId, from: &Type, span: Span) -> ValueId {
        let nf = self.norm(from);
        if let Some(elem) = self.complex_elem(&nf) {
            let addr = self.vec_tmp_from_value(v, &nf, span);
            let p0 = self.vec_lane_addr(addr, &elem, 0, span);
            let (re, rt) = self.load_val(p0, &elem, span);
            let p1 = self.vec_lane_addr(addr, &elem, 1, span);
            let (im, it) = self.load_val(p1, &elem, span);
            let b1 = self.to_bool(re, &rt, span);
            let b2 = self.to_bool(im, &it, span);
            return self.emit(InstrKind::BinOp(BinOp::LogOr, b1, b2), Type::int(32, true), span);
        }
        let zero = if nf.is_float() {
            self.const_float(0.0, nf.clone(), span)
        } else {
            self.const_int(0, nf.clone(), span)
        };
        self.emit(InstrKind::BinOp(BinOp::Ne, v, zero), Type::int(32, true), span)
    }

    fn complex_elem(&self, ty: &Type) -> Option<Type> {
        let t = self.norm(ty);
        if let TypeKind::Struct(id) = &t.kind {
            if let Some(info) = self.structs().structs.get(*id as usize) {
                if info.is_complex && info.fields.len() >= 2 {
                    return Some(info.fields[0].ty.clone());
                }
            }
        }
        None
    }

    fn vec_tmp_from_value(&mut self, v: ValueId, ty: &Type, span: Span) -> ValueId {
        let addr = self.alloca_temp(ty, span);
        self.store_val(addr, v, ty, span);
        addr
    }
    fn vec_lane_addr(&mut self, base: ValueId, elem: &Type, i: usize, span: Span) -> ValueId {
        let esz = size_of(elem, &self.model, self.structs()).unwrap_or(0) as i64;
        self.ptr_add_offset(base, (i as i64) * esz, Type::ptr(elem.clone()), span)
    }

    fn convert(&mut self, v: ValueId, from: &Type, to: &Type, span: Span) -> ValueId {
        if to.is_void() {
            return v;
        }
        let nf = self.norm(from);
        let nt = self.norm(to);
        if nf.unqualified() == nt.unqualified() {
            return v;
        }
        // GNU vector conversions: lane-wise convert, scalar splat, lane 0.
        if nf.is_vector && nt.is_vector {
            // Same-size vector casts are bitcasts (VIEW_CONVERT); only
            // size-changing casts convert lane by lane.
            let ssz = size_of(&nf, &self.model, self.structs()).unwrap_or(0);
            let dsz = size_of(&nt, &self.model, self.structs()).unwrap_or(0);
            if ssz > 0 && ssz == dsz {
                let saddr = self.vec_tmp_from_value(v, &nf, span);
                let daddr = self.alloca_temp(&nt, span);
                self.emit_memcpy(daddr, saddr, ssz as i128, span);
                let (rv, _) = self.load_val(daddr, &nt, span);
                return rv;
            }
            let se = nf.vector_elem().unwrap_or_else(|| Type::int(32, true));
            let de = nt.vector_elem().unwrap_or_else(|| Type::int(32, true));
            let saddr = self.vec_tmp_from_value(v, &nf, span);
            let daddr = self.alloca_temp(&nt, span);
            for i in 0..nt.vector_count() {
                let lp = self.vec_lane_addr(saddr, &se, i, span);
                let (lv, lt) = self.load_val(lp, &se, span);
                let cv = self.convert(lv, &lt, &de, span);
                let dp = self.vec_lane_addr(daddr, &de, i, span);
                self.store_val(dp, cv, &de, span);
            }
            let (rv, _) = self.load_val(daddr, &nt, span);
            return rv;
        }
        if nt.is_vector && !nf.is_vector {
            // Equal-size scalar -> vector is a bitcast, not a splat.
            let ssz = size_of(&nf, &self.model, self.structs()).unwrap_or(0);
            let dsz = size_of(&nt, &self.model, self.structs()).unwrap_or(0);
            if ssz > 0 && ssz == dsz {
                let saddr = self.vec_tmp_from_value(v, &nf, span);
                let daddr = self.alloca_temp(&nt, span);
                self.emit_memcpy(daddr, saddr, ssz as i128, span);
                let (rv, _) = self.load_val(daddr, &nt, span);
                return rv;
            }
            let de = nt.vector_elem().unwrap_or_else(|| Type::int(32, true));
            let cv = self.convert(v, &nf, &de, span);
            let daddr = self.alloca_temp(&nt, span);
            for i in 0..nt.vector_count() {
                let dp = self.vec_lane_addr(daddr, &de, i, span);
                self.store_val(dp, cv, &de, span);
            }
            let (rv, _) = self.load_val(daddr, &nt, span);
            return rv;
        }
        if nf.is_vector && !nt.is_vector {
            // Equal-size vector -> scalar is a bitcast; smaller scalars
            // take lane 0 converted.
            let ssz = size_of(&nf, &self.model, self.structs()).unwrap_or(0);
            let dsz = size_of(&nt, &self.model, self.structs()).unwrap_or(0);
            if ssz > 0 && ssz == dsz {
                let saddr = self.vec_tmp_from_value(v, &nf, span);
                let daddr = self.alloca_temp(&nt, span);
                self.emit_memcpy(daddr, saddr, ssz as i128, span);
                let (rv, _) = self.load_val(daddr, &nt, span);
                return rv;
            }
            let se = nf.vector_elem().unwrap_or_else(|| Type::int(32, true));
            let saddr = self.vec_tmp_from_value(v, &nf, span);
            let lp = self.vec_lane_addr(saddr, &se, 0, span);
            let (lv, lt) = self.load_val(lp, &se, span);
            return self.convert(lv, &lt, &nt, span);
        }
        // Complex conversions (synthetic two-field structs).
        {
            let c_from = self.complex_elem(&nf);
            let c_to = self.complex_elem(&nt);
            if let (Some(se), Some(de)) = (&c_from, &c_to) {
                let saddr = self.vec_tmp_from_value(v, &nf, span);
                let daddr = self.alloca_temp(&nt, span);
                for i in 0..2 {
                    let lp = self.vec_lane_addr(saddr, se, i, span);
                    let (lv, lt) = self.load_val(lp, se, span);
                    let cv = self.convert(lv, &lt, de, span);
                    let dp = self.vec_lane_addr(daddr, de, i, span);
                    self.store_val(dp, cv, de, span);
                }
                let (rv, _) = self.load_val(daddr, &nt, span);
                return rv;
            }
            if let Some(de) = &c_to {
                if c_from.is_none() {
                    let sre = self.convert(v, &nf, de, span);
                    let sim = self.const_zero(de, span);
                    let daddr = self.alloca_temp(&nt, span);
                    let dp0 = self.vec_lane_addr(daddr, de, 0, span);
                    self.store_val(dp0, sre, de, span);
                    let dp1 = self.vec_lane_addr(daddr, de, 1, span);
                    self.store_val(dp1, sim, de, span);
                    let (rv, _) = self.load_val(daddr, &nt, span);
                    return rv;
                }
            }
            if let Some(se) = &c_from {
                if c_to.is_none() {
                    let saddr = self.vec_tmp_from_value(v, &nf, span);
                    let lp0 = self.vec_lane_addr(saddr, se, 0, span);
                    let (re, ret) = self.load_val(lp0, se, span);
                    if matches!(nt.kind, TypeKind::Bool) {
                        let b1 = self.to_bool(re, &ret, span);
                        let lp1 = self.vec_lane_addr(saddr, se, 1, span);
                        let (im, imt) = self.load_val(lp1, se, span);
                        let b2 = self.to_bool(im, &imt, span);
                        let r = self.emit(InstrKind::BinOp(BinOp::LogOr, b1, b2), Type::int(32, true), span);
                        return self.cast_val(r, CastKind::Trunc, Type::bool(), span);
                    }
                    return self.convert(re, &ret, &nt, span);
                }
            }
        }
        if matches!(nt.kind, TypeKind::Bool) {
            let b = self.to_bool(v, &nf, span);
            return self.cast_val(b, CastKind::Trunc, Type::bool(), span);
        }
        let nf_float = nf.is_float();
        let nt_float = nt.is_float();
        let nf_int = nf.is_integer();
        let nt_int = nt.is_integer();
        let nf_ptr = nf.is_pointer();
        let nt_ptr = nt.is_pointer();
        if nf_float && nt_float {
            return self.cast_val(v, CastKind::FPToFP, nt, span);
        }
        if nf_float && nt_int {
            return self.cast_val(v, CastKind::FPToInt, nt, span);
        }
        if nf_float && nt_ptr {
            let t = self.cast_val(v, CastKind::FPToInt, self.ptr_uint_ty(), span);
            return self.cast_val(t, CastKind::IntToPtr, nt, span);
        }
        if nf_int && nt_float {
            return self.cast_val(v, CastKind::IntToFP, nt, span);
        }
        if nf_int && nt_int {
            let fb = ty_bits(&nf, &self.model, self.structs());
            let tb = ty_bits(&nt, &self.model, self.structs());
            let kind = if tb < fb {
                CastKind::Trunc
            } else if tb > fb {
                if nf.is_signed_int() {
                    CastKind::ExtS
                } else {
                    CastKind::ExtU
                }
            } else {
                CastKind::BitCast
            };
            return self.cast_val(v, kind, nt, span);
        }
        if nf_int && nt_ptr {
            return self.cast_val(v, CastKind::IntToPtr, nt, span);
        }
        if nf_ptr && nt_int {
            return self.cast_val(v, CastKind::PtrToInt, nt, span);
        }
        if nf_ptr && nt_float {
            let t = self.cast_val(v, CastKind::PtrToInt, self.ptr_uint_ty(), span);
            return self.cast_val(t, CastKind::IntToFP, nt, span);
        }
        if nf_ptr && nt_ptr {
            return self.cast_val(v, CastKind::BitCast, nt, span);
        }
        // aggregate<->aggregate (union punning / struct cast) and anything else odd
        self.cast_val(v, CastKind::BitCast, nt, span)
    }

    fn promote(&mut self, v: ValueId, from: &Type, span: Span) -> (ValueId, Type) {
        let nf = self.norm(from);
        let pt = promote_int(&nf, &self.model);
        if pt.unqualified() == nf.unqualified() {
            return (v, from.clone());
        }
        let r = self.convert(v, from, &pt, span);
        (r, pt)
    }

    // ---------- load/store ----------

    fn load_val(&mut self, addr: ValueId, ty: &Type, span: Span) -> (ValueId, Type) {
        if ty.is_void() {
            let z = self.const_int(0, Type::int(32, true), span);
            return (z, ty.clone());
        }
        if ty.is_func() {
            return (addr, Type::ptr(ty.clone()));
        }
        let v = self.emit(InstrKind::Load { ptr: addr }, ty.clone(), span);
        (v, ty.clone())
    }

    fn store_val(&mut self, addr: ValueId, val: ValueId, ty: &Type, span: Span) {
        self.emit(InstrKind::Store { ptr: addr, val }, ty.clone(), span);
    }

    fn load_bitfield(&mut self, addr: ValueId, bf: &crate::ast::Bitfield, field_ty: &Type, span: Span) -> (ValueId, Type) {
        // Byte-wise little-endian extraction relative to the container base
        // (addr points at container_offset). Safe for fields crossing bytes
        // and for units extending past the struct's last byte.
        let width = bf.width.max(1) as usize;
        let bit_in_byte = (bf.bit_offset % 8) as usize;
        let byte_start = (bf.bit_offset / 8) as usize;
        let nbytes = (bit_in_byte + width + 7) / 8;
        let u64ty = Type::int(64, false);
        let u8ty = Type::int(8, false);
        let mask128: u128 = if width >= 128 { u128::MAX } else { (1u128 << width) - 1 };
        let mask_c = self.const_int(mask128 as i128, u64ty.clone(), span);
        let mut masked = if bf.sso_reversed {
            // Load the whole unit, byte-reverse it (big-endian storage),
            // then extract at the logical LSB bit offset.
            let unit_bytes = bf.container_size.min(8);
            let mut acc = self.const_int(0, u64ty.clone(), span);
            for i in 0..unit_bytes {
                let baddr = self.ptr_add_offset(addr, (bf.container_offset + i) as i64, Type::ptr(Type::void()), span);
                let byte = self.emit(InstrKind::Load { ptr: baddr }, u8ty.clone(), span);
                let bv = self.convert(byte, &u8ty, &u64ty, span);
                let shifted = if i == 0 {
                    bv
                } else {
                    let c = self.const_int((8 * i) as i128, u64ty.clone(), span);
                    self.emit(InstrKind::BinOp(BinOp::Shl, bv, c), u64ty.clone(), span)
                };
                acc = self.emit(InstrKind::BinOp(BinOp::BitOr, acc, shifted), u64ty.clone(), span);
            }
            let mut rev = self.const_int(0, u64ty.clone(), span);
            if unit_bytes > 1 {
                for i in 0..unit_bytes {
                    let by = if i == 0 { acc } else {
                        let c = self.const_int((8 * i) as i128, u64ty.clone(), span);
                        self.emit(InstrKind::BinOp(BinOp::Shr, acc, c), u64ty.clone(), span)
                    };
                    let bym_c = self.const_int(0xFF, u64ty.clone(), span);
                    let bym = self.emit(InstrKind::BinOp(BinOp::BitAnd, by, bym_c), u64ty.clone(), span);
                    let shamt = 8 * (unit_bytes - 1 - i);
                    let placed = if shamt == 0 { bym } else {
                        let c = self.const_int(shamt as i128, u64ty.clone(), span);
                        self.emit(InstrKind::BinOp(BinOp::Shl, bym, c), u64ty.clone(), span)
                    };
                    rev = self.emit(InstrKind::BinOp(BinOp::BitOr, rev, placed), u64ty.clone(), span);
                }
            } else {
                rev = acc;
            }
            let shc = self.const_int(bf.bit_offset as i128, u64ty.clone(), span);
            let s1 = self.emit(InstrKind::BinOp(BinOp::Shr, rev, shc), u64ty.clone(), span);
            self.emit(InstrKind::BinOp(BinOp::BitAnd, s1, mask_c), u64ty.clone(), span)
        } else {
            let mut acc = self.const_int(0, u64ty.clone(), span);
            for i in 0..nbytes {
                let baddr = self.ptr_add_offset(addr, (byte_start + i) as i64, Type::ptr(Type::void()), span);
                let byte = self.emit(InstrKind::Load { ptr: baddr }, u8ty.clone(), span);
                let bv = self.convert(byte, &u8ty, &u64ty, span);
                let shifted = if i == 0 {
                    bv
                } else {
                    let c = self.const_int((8 * i) as i128, u64ty.clone(), span);
                    self.emit(InstrKind::BinOp(BinOp::Shl, bv, c), u64ty.clone(), span)
                };
                acc = self.emit(InstrKind::BinOp(BinOp::BitOr, acc, shifted), u64ty.clone(), span);
            }
            let mut m = acc;
            if bit_in_byte > 0 {
                let c = self.const_int(bit_in_byte as i128, u64ty.clone(), span);
                m = self.emit(InstrKind::BinOp(BinOp::Shr, m, c), u64ty.clone(), span);
            }
            self.emit(InstrKind::BinOp(BinOp::BitAnd, m, mask_c), u64ty.clone(), span)
        };
        let fty = self.norm(field_ty);
        // Enum bitfields zero-extend when every enumerator is >= 0
        // (GCC rule); otherwise they follow the underlying signedness.
        let signed_bf = if let TypeKind::Enum(id) = &field_ty.kind {
            self.structs().enums.get(*id as usize)
                .map(|e| e.constants.iter().any(|(_, v)| *v < 0))
                .unwrap_or_else(|| fty.is_signed_int())
        } else {
            fty.is_signed_int()
        };
        if signed_bf && width < 64 {
            let sty = Type::int(64, true);
            let sv = self.convert(masked, &u64ty, &sty, span);
            let sh = self.const_int((64 - width) as i128, sty.clone(), span);
            let shifted = self.emit(InstrKind::BinOp(BinOp::Shl, sv, sh), sty.clone(), span);
            let ext = self.emit(InstrKind::BinOp(BinOp::Shr, shifted, sh), sty.clone(), span);
            let r = self.convert(ext, &sty, &fty, span);
            (r, fty)
        } else {
            let r = self.convert(masked, &u64ty, &fty, span);
            (r, fty)
        }
    }

    fn emit_bswap(&mut self, acc: ValueId, nbytes: usize, u64ty: &Type, span: Span) -> ValueId {
        let mut rev = self.const_int(0, u64ty.clone(), span);
        if nbytes <= 1 {
            return acc;
        }
        for i in 0..nbytes {
            let by = if i == 0 { acc } else {
                let c = self.const_int((8 * i) as i128, u64ty.clone(), span);
                self.emit(InstrKind::BinOp(BinOp::Shr, acc, c), u64ty.clone(), span)
            };
            let bym_c = self.const_int(0xFF, u64ty.clone(), span);
            let bym = self.emit(InstrKind::BinOp(BinOp::BitAnd, by, bym_c), u64ty.clone(), span);
            let shamt = 8 * (nbytes - 1 - i);
            let placed = if shamt == 0 { bym } else {
                let c = self.const_int(shamt as i128, u64ty.clone(), span);
                self.emit(InstrKind::BinOp(BinOp::Shl, bym, c), u64ty.clone(), span)
            };
            rev = self.emit(InstrKind::BinOp(BinOp::BitOr, rev, placed), u64ty.clone(), span);
        }
        rev
    }

    fn store_bitfield(&mut self, addr: ValueId, val: ValueId, val_ty: &Type, bf: &crate::ast::Bitfield, span: Span) {
        // Byte-wise read-modify-write relative to the container base.
        let width = bf.width.max(1) as usize;
        let bit_in_byte = (bf.bit_offset % 8) as usize;
        let byte_start = (bf.bit_offset / 8) as usize;
        let nbytes = (bit_in_byte + width + 7) / 8;
        let u64ty = Type::int(64, false);
        let u8ty = Type::int(8, false);
        let v = self.convert(val, val_ty, &u64ty, span);
        if bf.sso_reversed {
            // Read unit, byte-reverse to logical order, replace field bits,
            // byte-reverse back, write unit bytes.
            let unit_bytes = bf.container_size.min(8);
            let mut acc = self.const_int(0, u64ty.clone(), span);
            for i in 0..unit_bytes {
                let baddr = self.ptr_add_offset(addr, (bf.container_offset + i) as i64, Type::ptr(Type::void()), span);
                let byte = self.emit(InstrKind::Load { ptr: baddr }, u8ty.clone(), span);
                let bv = self.convert(byte, &u8ty, &u64ty, span);
                let shifted_b = if i == 0 { bv } else {
                    let c = self.const_int((8 * i) as i128, u64ty.clone(), span);
                    self.emit(InstrKind::BinOp(BinOp::Shl, bv, c), u64ty.clone(), span)
                };
                acc = self.emit(InstrKind::BinOp(BinOp::BitOr, acc, shifted_b), u64ty.clone(), span);
            }
            let logical = self.emit_bswap(acc, unit_bytes, &u64ty, span);
            let mask128: u128 = if width >= 64 { u64::MAX as u128 } else { (1u128 << width) - 1 };
            let mc = self.const_int(mask128 as i128, u64ty.clone(), span);
            let v_masked = self.emit(InstrKind::BinOp(BinOp::BitAnd, v, mc), u64ty.clone(), span);
            let shc = self.const_int(bf.bit_offset as i128, u64ty.clone(), span);
            let ins = self.emit(InstrKind::BinOp(BinOp::Shl, v_masked, shc), u64ty.clone(), span);
            let fmask = self.emit(InstrKind::BinOp(BinOp::Shl, mc, shc), u64ty.clone(), span);
            let not_fmask = self.emit(InstrKind::UnOp(UnOp::BitNot, fmask), u64ty.clone(), span);
            let cleared = self.emit(InstrKind::BinOp(BinOp::BitAnd, logical, not_fmask), u64ty.clone(), span);
            let updated = self.emit(InstrKind::BinOp(BinOp::BitOr, cleared, ins), u64ty.clone(), span);
            let stored = self.emit_bswap(updated, unit_bytes, &u64ty, span);
            for i in 0..unit_bytes {
                let by = if i == 0 { stored } else {
                    let c = self.const_int((8 * i) as i128, u64ty.clone(), span);
                    self.emit(InstrKind::BinOp(BinOp::Shr, stored, c), u64ty.clone(), span)
                };
                let bym_c = self.const_int(0xFF, u64ty.clone(), span);
                let bym = self.emit(InstrKind::BinOp(BinOp::BitAnd, by, bym_c), u64ty.clone(), span);
                let byte_v = self.convert(bym, &u64ty, &u8ty, span);
                let baddr = self.ptr_add_offset(addr, (bf.container_offset + i) as i64, Type::ptr(Type::void()), span);
                self.store_val(baddr, byte_v, &u8ty, span);
            }
            return;
        }
        let shifted = if bf.bit_offset > 0 {
            let c = self.const_int(bf.bit_offset as i128, u64ty.clone(), span);
            // Shift within the field's byte window: use container-relative shift
            // modulo the accumulator window (byte_start bytes are handled per-byte).
            let _ = c;
            let c2 = self.const_int(bit_in_byte as i128, u64ty.clone(), span);
            self.emit(InstrKind::BinOp(BinOp::Shl, v, c2), u64ty.clone(), span)
        } else {
            v
        };
        for i in 0..nbytes {
            let acc_lo = 8 * i;
            let f_lo = bit_in_byte;
            let f_hi = bit_in_byte + width;
            let o_lo = acc_lo.max(f_lo);
            let o_hi = (acc_lo + 8).min(f_hi);
            if o_lo >= o_hi { continue; }
            let mask8v: u64 = (((1u128 << (o_hi - o_lo)) - 1) << (o_lo - acc_lo)) as u64;
            let byte_addr = self.ptr_add_offset(addr, (byte_start + i) as i64, Type::ptr(Type::void()), span);
            let old = self.emit(InstrKind::Load { ptr: byte_addr }, u8ty.clone(), span);
            let old64 = self.convert(old, &u8ty, &u64ty, span);
            let ins = if acc_lo == 0 {
                shifted
            } else {
                let c = self.const_int(acc_lo as i128, u64ty.clone(), span);
                self.emit(InstrKind::BinOp(BinOp::Shr, shifted, c), u64ty.clone(), span)
            };
            let mask_c = self.const_int(mask8v as i128, u64ty.clone(), span);
            let not_mask_c = self.const_int(!(mask8v as i128), u64ty.clone(), span);
            let cleared = self.emit(InstrKind::BinOp(BinOp::BitAnd, old64, not_mask_c), u64ty.clone(), span);
            let insm = self.emit(InstrKind::BinOp(BinOp::BitAnd, ins, mask_c), u64ty.clone(), span);
            let newb = self.emit(InstrKind::BinOp(BinOp::BitOr, cleared, insm), u64ty.clone(), span);
            // Convert to u8 so codegen stores exactly one byte (it sizes stores
            // from the value type, not the Store instr type).
            let nb8 = self.convert(newb, &u64ty, &u8ty, span);
            self.store_val(byte_addr, nb8, &u8ty, span);
        }
    }

    /// Reduce `v` (typed `ty`) to `width` bits, sign-extending if signed.
    fn bf_truncate(&mut self, v: ValueId, ty: &Type, width: u32, signed: bool, span: Span) -> ValueId {
        if width == 0 || width >= 64 {
            return v;
        }
        let u64ty = Type::int(64, false);
        let uv = self.convert(v, ty, &u64ty, span);
        let shifted = if signed {
            let sty = Type::int(64, true);
            let sv = self.convert(uv, &u64ty, &sty, span);
            let sh = self.const_int((64 - width) as i128, sty.clone(), span);
            let l = self.emit(InstrKind::BinOp(BinOp::Shl, sv, sh), sty.clone(), span);
            let r = self.emit(InstrKind::BinOp(BinOp::Shr, l, sh), sty.clone(), span);
            self.convert(r, &sty, &u64ty, span)
        } else {
            let mask: i128 = ((1u128 << width) - 1) as i128;
            let mc = self.const_int(mask, u64ty.clone(), span);
            self.emit(InstrKind::BinOp(BinOp::BitAnd, uv, mc), u64ty.clone(), span)
        };
        self.convert(shifted, &u64ty, ty, span)
    }

    fn load_lvalue(&mut self, lv: &LValue, span: Span) -> (ValueId, Type) {
        if let Some(bf) = &lv.bf {
            let (v, t) = self.load_bitfield(lv.addr, bf, &lv.ty, span);
            // Integer promotion for bitfields (C11 6.3.1.8): if int can
            // represent all values of the (width-restricted) bitfield, the
            // loaded value has type int regardless of declared signedness.
            let signed_decl = if let TypeKind::Enum(id) = &lv.ty.kind {
                self.structs().enums.get(*id as usize)
                    .map(|e| e.constants.iter().any(|(_, cv)| *cv < 0))
                    .unwrap_or(false)
            } else {
                t.is_signed_int()
            };
            let w = bf.width;
            let fits_int = w > 0 && if signed_decl { w <= 32 } else { w <= 31 };
            let (v, t) = if fits_int && (t.is_integer() || matches!(t.kind, TypeKind::Enum(_))) {
                let ity = Type::int(32, true);
                if t.kind != ity.kind {
                    let cv = self.convert(v, &t, &ity, span);
                    (cv, ity)
                } else {
                    (v, t)
                }
            } else {
                (v, t)
            };
            // Precision truncation applies only when the bitfield does not
            // fit in int (smaller bitfields promote to int precision).
            if w > 0 && !fits_int {
                self.bf_precision.insert(v, (w, signed_decl));
            }
            (v, t)
        } else {
            self.load_val(lv.addr, &lv.ty, span)
        }
    }

    fn store_lvalue(&mut self, lv: &LValue, val: ValueId, val_ty: &Type, span: Span) {
        if let Some(bf) = &lv.bf {
            self.store_bitfield(lv.addr, val, val_ty, bf, span);
        } else {
            self.store_val(lv.addr, val, &lv.ty, span);
        }
    }

    fn ptr_add_offset(&mut self, base: ValueId, off: i64, ptr_ty: Type, span: Span) -> ValueId {
        if off == 0 {
            return base;
        }
        let c = self.const_int(off as i128, self.long_ty(), span);
        self.emit(InstrKind::PtrAdd(base, c), ptr_ty, span)
    }

    // ---------- misc eval helpers ----------

    fn pointee_size(&self, ty: &Type) -> Option<usize> {
        match &ty.kind {
            TypeKind::Pointer(p) => size_of(p, &self.model, self.structs()),
            TypeKind::Array { elem, .. } => size_of(elem, &self.model, self.structs()),
            _ => None,
        }
    }

    fn scale_index(&mut self, v: ValueId, from_ty: &Type, elem_ty: &Type, span: Span) -> ValueId {
        let lt = self.long_ty();
        let vv = self.convert(v, from_ty, &lt, span);
        match size_of(elem_ty, &self.model, self.structs()) {
            Some(esz) => {
                if esz > 1 {
                    let c = self.const_int(esz as i128, lt.clone(), span);
                    self.emit(InstrKind::BinOp(BinOp::Mul, vv, c), lt, span)
                } else {
                    vv
                }
            }
            None => {
                // VLA row/parameter element: runtime stride from dimension expressions.
                match self.eval_runtime_size(elem_ty, span) {
                    Some(szval) => {
                        let s2 = self.convert(szval, &self.size_ty(), &lt, span);
                        self.emit(InstrKind::BinOp(BinOp::Mul, vv, s2), lt, span)
                    }
                    None => vv,
                }
            }
        }
    }

    fn string_label(&mut self, bytes: &[u8], ty: &Type) -> String {
        if let Some(l) = self.string_pool.get(bytes) {
            return l.clone();
        }
        let name = format!(".L.str.{}", self.str_counter);
        self.str_counter += 1;
        self.string_pool.insert(bytes.to_vec(), name.clone());
        self.out.globals.push(IrGlobal {
            name: name.clone(),
            ty: ty.clone(),
            is_static: true,
            weak: false,
            common: false,
            is_thread_local: false,
            section: Some(".rodata.str1.1".to_string()),
            init: Some(IrConst::Bytes(bytes.to_vec())),
            alias: None,
            used: false,
            align_override: None,
        });
        name
    }

    fn call_simple(&mut self, symbol: &str, args: Vec<ValueId>, ret_ty: Type, span: Span) -> ValueId {
        // Internal memcpy/memset helpers have fixed-arity libc prototypes;
        // keep them non-variadic so -mregparm=3 uses the register ABI.
        let callee_ty = Type::ptr(Type::func(ret_ty.clone(), vec![], false));
        let callee = self.const_global(symbol, 0, callee_ty, span);
        let sizes = vec![None; args.len()];
        self.emit(InstrKind::Call { callee, args, sizes, tail: false, chain: None }, ret_ty, span)
    }

    fn emit_memcpy(&mut self, dst: ValueId, src: ValueId, size: i128, span: Span) {
        if size <= 0 {
            return;
        }
        // Inline small copies as load/store chunks (avoids lib calls in
        // freestanding/minimal links, matching GCC's small-size expansion).
        if size <= 64 {
            let mut off: i128 = 0;
            while off < size {
                let rem = size - off;
                let w: i128 = if rem >= 8 { 8 } else if rem >= 4 { 4 } else if rem >= 2 { 2 } else { 1 };
                let cty = Type::int((w * 8) as u32, false);
                let saddr = self.ptr_add_offset(src, off as i64, Type::ptr(Type::void()), span);
                let v = self.emit(InstrKind::Load { ptr: saddr }, cty.clone(), span);
                let daddr = self.ptr_add_offset(dst, off as i64, Type::ptr(Type::void()), span);
                self.store_val(daddr, v, &cty, span);
                off += w;
            }
            return;
        }
        let sz = self.const_int(size, self.size_ty(), span);
        let _ = self.call_simple("memcpy", vec![dst, src, sz], Type::ptr(Type::void()), span);
    }

    fn emit_memset(&mut self, dst: ValueId, size: i128, span: Span) {
        if size <= 0 {
            return;
        }
        if size <= 64 {
            let mut off: i128 = 0;
            while off < size {
                let rem = size - off;
                let w: i128 = if rem >= 8 { 8 } else if rem >= 4 { 4 } else if rem >= 2 { 2 } else { 1 };
                let cty = Type::int((w * 8) as u32, false);
                let zero = self.const_int(0, cty.clone(), span);
                let daddr = self.ptr_add_offset(dst, off as i64, Type::ptr(Type::void()), span);
                self.store_val(daddr, zero, &cty, span);
                off += w;
            }
            return;
        }
        let zero = self.const_int(0, Type::int(32, true), span);
        let sz = self.const_int(size, self.size_ty(), span);
        let _ = self.call_simple("memset", vec![dst, zero, sz], Type::ptr(Type::void()), span);
    }

    fn alloca_temp(&mut self, ty: &Type, span: Span) -> ValueId {
        self.emit(InstrKind::Alloca { count: None }, Type::ptr(ty.clone()), span)
    }

    fn stmt_contains_vla(&self, s: &Stmt) -> bool {
        match &s.kind {
            StmtKind::Decl(d) => self.type_has_dynamic(&d.ty, 0),
            StmtKind::Compound(list) => list.iter().any(|x| self.stmt_contains_vla(x)),
            _ => {
                let mut found = false;
                each_sub_stmt(s, &mut |sub| {
                    if !found && self.stmt_contains_vla(sub) {
                        found = true;
                    }
                });
                found
            }
        }
    }

    fn emit_save_rsp(&mut self, span: Span) -> ValueId {
        let slot = self.alloca_temp(&Type::int(64, false), span);
        self.emit(InstrKind::SaveRsp { slot }, Type::void(), span);
        self.vla_snaps.push(slot);
        slot
    }

    /// Restore rsp snapshots down to `depth` (pops them).
    fn restore_snaps_to(&mut self, depth: usize, span: Span) {
        while self.vla_snaps.len() > depth {
            let slot = *self.vla_snaps.last().unwrap();
            self.emit(InstrKind::RestoreRsp { slot }, Type::void(), span);
            self.vla_snaps.pop();
        }
    }

    /// Restore all snapshots without popping (goto: target depth unknown).
    fn emit_restore_all_snaps(&mut self, span: Span) {
        for i in (0..self.vla_snaps.len()).rev() {
            let slot = self.vla_snaps[i];
            self.emit(InstrKind::RestoreRsp { slot }, Type::void(), span);
        }
    }

    // ---------- binary ops on values ----------

    fn binary_values(&mut self, op: BinOp, lv: ValueId, lt: &Type, rv: ValueId, rt: &Type, span: Span) -> (ValueId, Type) {
        let ltd = lt.decay();
        let rtd = rt.decay();
        let is_cmp = matches!(op, BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne);
        // pointer arithmetic
        if matches!(op, BinOp::Add | BinOp::Sub) {
            if ltd.is_pointer() && rtd.is_integer() {
                let elem = ltd.pointee().cloned().unwrap_or_else(Type::void);
                let scaled = self.scale_index(rv, &rtd, &elem, span);
                let scaled = if matches!(op, BinOp::Sub) {
                    let zero = self.const_int(0, self.long_ty(), span);
                    self.emit(InstrKind::BinOp(BinOp::Sub, zero, scaled), self.long_ty(), span)
                } else {
                    scaled
                };
                let r = self.emit(InstrKind::PtrAdd(lv, scaled), ltd.clone(), span);
                return (r, ltd);
            }
            if matches!(op, BinOp::Add) && rtd.is_pointer() && ltd.is_integer() {
                let elem = rtd.pointee().cloned().unwrap_or_else(Type::void);
                let scaled = self.scale_index(lv, &ltd, &elem, span);
                let r = self.emit(InstrKind::PtrAdd(rv, scaled), rtd.clone(), span);
                return (r, rtd);
            }
            if matches!(op, BinOp::Sub) && ltd.is_pointer() && rtd.is_pointer() {
                let lt64 = self.ptr_int_ty();
                let a = self.convert(lv, &ltd, &lt64, span);
                let b = self.convert(rv, &rtd, &lt64, span);
                let diff = self.emit(InstrKind::BinOp(BinOp::Sub, a, b), lt64.clone(), span);
                let elem = ltd.pointee().cloned().unwrap_or_else(Type::void);
                let esz = size_of(&elem, &self.model, self.structs()).unwrap_or(1);
                if esz > 1 {
                    let c = self.const_int(esz as i128, lt64.clone(), span);
                    let q = self.emit(InstrKind::BinOp(BinOp::Div, diff, c), lt64.clone(), span);
                    return (q, lt64);
                }
                return (diff, lt64);
            }
        }
        if matches!(op, BinOp::Shl | BinOp::Shr) {
            let prec = self.bf_precision.get(&lv).copied();
            let (lp, lpt) = self.promote(lv, &ltd, span);
            let (rp, _) = self.promote(rv, &rtd, span);
            let r = self.emit(InstrKind::BinOp(op, lp, rp), lpt.clone(), span);
            let r = match prec {
                Some((w, sgn)) => self.bf_truncate(r, &lpt, w, sgn, span),
                None => r,
            };
            return (r, lpt);
        }
        if is_cmp {
            let result_ty = Type::int(32, true);
            if ltd.is_float() || rtd.is_float() {
                let common = usual_arith_type(&ltd, &rtd, &self.model);
                let a = self.convert(lv, &ltd, &common, span);
                let b = self.convert(rv, &rtd, &common, span);
                let r = self.emit(InstrKind::BinOp(op, a, b), result_ty.clone(), span);
                return (r, result_ty);
            }
            if ltd.is_pointer() || rtd.is_pointer() {
                let ut = self.ptr_uint_ty();
                let a = self.convert(lv, &ltd, &ut, span);
                let b = self.convert(rv, &rtd, &ut, span);
                let r = self.emit(InstrKind::BinOp(op, a, b), result_ty.clone(), span);
                return (r, result_ty);
            }
            let common = usual_arith_type(&ltd, &rtd, &self.model);
            let a = self.convert(lv, &ltd, &common, span);
            let b = self.convert(rv, &rtd, &common, span);
            let r = self.emit(InstrKind::BinOp(op, a, b), result_ty.clone(), span);
            return (r, result_ty);
        }
        // arithmetic / bitwise
        if ltd.is_float() || rtd.is_float() {
            let common = usual_arith_type(&ltd, &rtd, &self.model);
            let a = self.convert(lv, &ltd, &common, span);
            let b = self.convert(rv, &rtd, &common, span);
            let r = self.emit(InstrKind::BinOp(op, a, b), common.clone(), span);
            return (r, common);
        }
        if ltd.is_pointer() || rtd.is_pointer() {
            // pointer + pointer etc: bitcast int ops on pointer values
            let a = self.convert(lv, &ltd, &ltd, span);
            let b = self.convert(rv, &rtd, &rtd, span);
            let _ = (a, b);
            let r = self.emit(InstrKind::BinOp(op, lv, rv), ltd.clone(), span);
            return (r, ltd);
        }
        let common = usual_arith_type(&ltd, &rtd, &self.model);
        let a = self.convert(lv, &ltd, &common, span);
        let b = self.convert(rv, &rtd, &common, span);
        let r = self.emit(InstrKind::BinOp(op, a, b), common.clone(), span);
        // GCC bitfield precision: reduce the result to the widest bitfield
        // operand width (loads are already masked to their own widths).
        let lp = self.bf_precision.get(&lv).copied();
        let rp = self.bf_precision.get(&rv).copied();
        let prec = match (lp, rp) {
            (Some((lw, ls)), Some((rw, rs))) => {
                if lw >= rw { Some((lw, ls)) } else { Some((rw, rs)) }
            }
            (a, None) => a,
            (None, b) => b,
        };
        let r = match prec {
            Some((w, sgn)) => self.bf_truncate(r, &common, w, sgn, span),
            None => r,
        };
        (r, common)
    }

    // ---------- lvalues ----------

    fn align_up_val(&mut self, v: ValueId, ty: &Type, al: usize, span: Span) -> ValueId {
        if al <= 1 {
            return v;
        }
        let sty = self.size_ty();
        let c = self.const_int((al - 1) as i128, sty.clone(), span);
        let added = self.emit(InstrKind::BinOp(BinOp::Add, v, c), sty.clone(), span);
        let mask = self.const_int(-(al as i128), sty.clone(), span);
        let _ = ty;
        self.emit(InstrKind::BinOp(BinOp::BitAnd, added, mask), sty, span)
    }

    /// Runtime byte offset of a field path in a (possibly VLA-containing)
    /// struct: fields after a VLA member sit at runtime offsets.
    fn dyn_field_offset(&mut self, ty: &Type, path: &[usize], span: Span) -> ValueId {
        let sty = self.size_ty();
        let mut off = self.const_int(0, sty.clone(), span);
        if path.is_empty() {
            return off;
        }
        let info = match &ty.kind {
            TypeKind::Struct(id) | TypeKind::Union(id) => match self.structs().structs.get(*id as usize) {
                Some(i) => i.clone(),
                None => return off,
            },
            _ => return off,
        };
        let is_union = matches!(ty.kind, TypeKind::Union(_));
        for (fi, f) in info.fields.iter().enumerate() {
            if fi == path[0] {
                if !is_union {
                    let al = align_of(&f.ty, &self.model, self.structs());
                    off = self.align_up_val(off, &f.ty, al, span);
                }
                if path.len() > 1 {
                    let sub = self.dyn_field_offset(&f.ty, &path[1..], span);
                    off = self.emit(InstrKind::BinOp(BinOp::Add, off, sub), sty, span);
                }
                return off;
            }
            if is_union {
                continue;
            }
            let al = align_of(&f.ty, &self.model, self.structs());
            off = self.align_up_val(off, &f.ty, al, span);
            if let Some(fsz) = self.runtime_size_or_const(&f.ty, span) {
                let fszv = self.convert(fsz, &self.size_ty(), &sty, span);
                off = self.emit(InstrKind::BinOp(BinOp::Add, off, fszv), sty.clone(), span);
            }
        }
        off
    }

    fn member_addr(&mut self, base_addr: ValueId, base_ty: &Type, field: &str, span: Span) -> (ValueId, Type, Option<crate::ast::Bitfield>) {
        let (off, fty, bf) = field_byte_offset(base_ty, field, self.structs())
            .unwrap_or((0, Type::int(32, true), None));
        if bf.is_none() && self.type_has_dynamic(base_ty, 0) {
            if let Some((_, path)) = struct_field_info(base_ty, field, self.structs()) {
                if !path.is_empty() {
                    let ov = self.dyn_field_offset(base_ty, &path, span);
                    let addr = self.emit(InstrKind::PtrAdd(base_addr, ov), Type::ptr(fty.clone()), span);
                    return (addr, fty, bf);
                }
            }
        }
        let addr = self.ptr_add_offset(base_addr, off as i64, Type::ptr(fty.clone()), span);
        (addr, fty, bf)
    }

    fn eval_lvalue(&mut self, e: &Expr) -> LValue {
        let span = e.span;
        match &e.kind {
            ExprKind::Ident(name) => {
                if let Some(var) = self.lookup_var(name) {
                    return match var.kind {
                        VarKind::Local(a) => LValue { addr: a, ty: var.ty, bf: None },
                        VarKind::Capture(idx) => {
                            let ty = var.ty.clone();
                            let a = self.capture_ptr(idx, &ty, span);
                            LValue { addr: a, ty, bf: None }
                        }
                        VarKind::Global(emitted) => {
                            let ty = var.ty.clone();
                            let a = self.const_global(&emitted, 0, Type::ptr(ty.clone()), span);
                            LValue { addr: a, ty, bf: None }
                        }
                    };
                }
                if let Some(sym) = self.symbols.get(name).cloned() {
                    if let Some(regname) = &sym.reg_asm {
                        // Register-asm variable: snapshot the register into
                        // a temp (reads are current; writes discarded).
                        let ty = sym.ty.clone();
                        let tmp = self.alloca_temp(&ty, span);
                        let v = self.emit(InstrKind::ConstReg(regname.clone()), ty.clone(), span);
                        self.store_val(tmp, v, &ty, span);
                        return LValue { addr: tmp, ty, bf: None };
                    }
                    let a = self.const_global(&sym.emitted, 0, Type::ptr(sym.ty.clone()), span);
                    return LValue { addr: a, ty: sym.ty, bf: None };
                }
                if self.enum_const(name).is_some() {
                    let a = self.const_int(0, Type::ptr(Type::int(32, true)), span);
                    return LValue { addr: a, ty: Type::int(32, true), bf: None };
                }
                if let Some(info) = self.lookup_nested(name) {
                    // Address of a nested function taken as a value. Calls
                    // through it cannot set the static chain (no trampoline
                    // yet); direct calls by name are handled in eval_call_node.
                    let fty = match &info.sig {
                        Some(sg) => Type::func(sg.ret.clone(), sg.params.clone(), sg.variadic),
                        None => Type::func(Type::int(32, true), vec![], true),
                    };
                    let a = self.const_global(&info.mangled, 0, Type::ptr(fty.clone()), span);
                    return LValue { addr: a, ty: fty, bf: None };
                }
                // Undeclared identifier used as a value: diagnose like GCC
                // (configure probes rely on the failure). Keep the implicit
                // extern fallback so codegen can continue for the message.
                if self.pending_error.is_none() {
                    self.pending_error = Some(self.err(span, &format!("\u{2018}{}\u{2019} undeclared (first use in this function)", name)));
                }
                self.symbols.insert(
                    name.clone(),
                    GlobalSym { ty: Type::int(32, true), emitted: name.clone(), is_func: false, sig: None, reg_asm: None },
                );
                let a = self.const_global(name, 0, Type::ptr(Type::int(32, true)), span);
                LValue { addr: a, ty: Type::int(32, true), bf: None }
            }
            ExprKind::StrLit { bytes, ty } => {
                let label = self.string_label(bytes, ty);
                let a = self.const_global(&label, 0, Type::ptr(ty.clone()), span);
                LValue { addr: a, ty: ty.clone(), bf: None }
            }
            ExprKind::Unary { op: UnOp::Deref, expr } => {
                let (v, vt) = self.eval_expr(expr);
                let pointee = vt.pointee().cloned().unwrap_or_else(|| {
                    match &vt.kind {
                        TypeKind::Array { elem, .. } => (**elem).clone(),
                        _ => Type::void(),
                    }
                });
                LValue { addr: v, ty: pointee, bf: None }
            }
            ExprKind::Member { obj, field, arrow } => {
                if *arrow {
                    let (pv, pt) = self.eval_expr(obj);
                    let base_ty = match &pt.kind {
                        TypeKind::Pointer(p) => (**p).clone(),
                        TypeKind::Array { elem, .. } => (**elem).clone(),
                        _ => Type::int(32, true),
                    };
                    let (addr, fty, bf) = self.member_addr(pv, &base_ty, field, span);
                    LValue { addr, ty: fty, bf }
                } else {
                    let lv = self.eval_lvalue(obj);
                    let base_ty = lv.ty.clone();
                    let (addr, fty, bf) = self.member_addr(lv.addr, &base_ty, field, span);
                    LValue { addr, ty: fty, bf }
                }
            }
            ExprKind::Index { base, idx } => {
                let bt = self.type_of_expr(base);
                let it = self.type_of_expr(idx);
                let (ptr_e, idx_e) = if bt.is_integer() && (it.is_pointer() || it.is_array()) {
                    (idx, base)
                } else {
                    (base, idx)
                };
                let pt = self.type_of_expr(ptr_e);
                let (pval, elem_ty) = if pt.is_array() {
                    let lv = self.eval_lvalue(ptr_e);
                    let elem = match &lv.ty.kind {
                        TypeKind::Array { elem, .. } => (**elem).clone(),
                        _ => Type::int(32, true),
                    };
                    (lv.addr, elem)
                } else {
                    let (v, vt) = self.eval_expr(ptr_e);
                    let elem = vt.pointee().cloned().unwrap_or_else(|| Type::int(32, true));
                    (v, elem)
                };
                let (iv, ity) = self.eval_expr(idx_e);
                let scaled = self.scale_index(iv, &ity, &elem_ty, span);
                let addr = self.emit(InstrKind::PtrAdd(pval, scaled), Type::ptr(elem_ty.clone()), span);
                LValue { addr, ty: elem_ty, bf: None }
            }
            ExprKind::Ternary { cond, then_e, else_e, .. } => {
                let (cv, ct) = self.eval_expr(cond);
                let cb = self.to_bool(cv, &ct, span);
                let lv1 = self.eval_lvalue(then_e);
                let lv2 = self.eval_lvalue(else_e);
                let addr = self.emit(
                    InstrKind::Select { cond: cb, a: lv1.addr, b: lv2.addr },
                    Type::ptr(lv1.ty.clone()),
                    span,
                );
                let bf = if lv1.bf.is_some() { lv1.bf.clone() } else { lv2.bf.clone() };
                LValue { addr, ty: lv1.ty, bf }
            }
            ExprKind::Comma { lhs, rhs } => {
                let _ = self.eval_expr(lhs);
                self.eval_lvalue(rhs)
            }
            ExprKind::StmtExpr { body } => self.eval_stmt_expr_lvalue(body, span),
            ExprKind::CompoundLit { ty, init } => {
                let ty = ty.clone();
                let addr = self.alloca_temp(&ty, span);
                self.init_store(addr, &ty, init, span);
                LValue { addr, ty, bf: None }
            }
            ExprKind::Cast { ty, expr } => {
                let lv = self.eval_lvalue(expr);
                LValue { addr: lv.addr, ty: ty.clone(), bf: None }
            }
            ExprKind::Assign { lhs, .. } => {
                // GNU statement-expression ending in an assignment: the
                // result lvalue is the assignment's LHS (evaluated again
                // for its address; assignment itself evaluated once here).
                let ec = e.clone();
                let _ = self.eval_expr(&ec);
                self.eval_lvalue(lhs)
            }
            _ => {
                let (v, vt) = self.eval_expr(e);
                if is_agg(&vt) && self.type_has_dynamic(&vt, 0) {
                    if let Some(sv) = self.eval_runtime_size(&vt, span) {
                        let addr = self.emit(InstrKind::Alloca { count: Some(sv) }, Type::ptr(vt.clone()), span);
                        self.emit(InstrKind::AggCopyFromValue { dst: addr, src: v, size: Some(sv) }, vt.clone(), span);
                        return LValue { addr, ty: vt, bf: None };
                    }
                }
                let addr = self.alloca_temp(&vt, span);
                self.store_val(addr, v, &vt, span);
                LValue { addr, ty: vt, bf: None }
            }
        }
    }

    fn eval_stmt_expr_lvalue(&mut self, body: &[Stmt], span: Span) -> LValue {
        self.scopes.push(HashMap::new()); self.nested_scopes.push(HashMap::new());
        let mut result: Option<LValue> = None;
        let n = body.len();
        for (idx, s) in body.iter().enumerate() {
            if idx + 1 == n && Self::stmt_expr_tail_starts_expr(s) {
                result = Some(self.lower_stmt_expr_tail_lvalue(s));
                continue;
            }
            self.lower_stmt(s);
        }
        self.scopes.pop(); self.nested_scopes.pop();
        match result {
            Some(lv) => lv,
            None => {
                let a = self.const_int(0, Type::ptr(Type::void()), span);
                LValue { addr: a, ty: Type::void(), bf: None }
            }
        }
    }

    // ---------- expressions ----------

    /// Runtime size for VLA types (product of dimension expressions times base
    /// element size). Returns None when the type has a compile-time size or an
    /// incomplete dimension.
    fn type_has_dynamic(&self, ty: &Type, depth: usize) -> bool {
        if depth > 40 { return false; }
        match &ty.kind {
            TypeKind::Array { elem, len } => {
                matches!(len, crate::ast::ArrayLen::Dynamic(_)) || self.type_has_dynamic(elem, depth + 1)
            }
            TypeKind::Struct(id) | TypeKind::Union(id) => {
                self.structs().structs.get(*id as usize)
                    .map(|info| info.fields.iter().any(|f| self.type_has_dynamic(&f.ty, depth + 1)))
                    .unwrap_or(false)
            }
            _ => false,
        }
    }

    fn eval_runtime_size(&mut self, ty: &Type, span: Span) -> Option<ValueId> {
        if !self.type_has_dynamic(ty, 0) {
            return None;
        }
        let struct_id = match &ty.kind {
            TypeKind::Struct(id) | TypeKind::Union(id) => Some(*id),
            _ => None,
        };
        if let Some(id) = struct_id {
            if let Some(&v) = self.vla_size_cache.get(&id) {
                return Some(v);
            }
        }
        let r = self.runtime_size_rec(ty, span)?;
        if let Some(id) = struct_id {
            self.vla_size_cache.insert(id, r);
        }
        Some(r)
    }

    /// Evaluate a VLA dimension expression once and cache the size_t value
    /// keyed by its source span. Clones of the declared type reuse the cached
    /// IR value for sizeof/pointer arithmetic instead of re-evaluating the
    /// side-effecting bound expression later.
    fn eval_vla_len(&mut self, e: &Expr, span: Span) -> ValueId {
        if let Some(&v) = self.vla_bound_cache.get(&e.span) {
            return v;
        }
        let (v, t) = self.eval_expr(e);
        let sty = self.size_ty();
        let cv = self.convert(v, &t, &sty, span);
        self.vla_bound_cache.insert(e.span, cv);
        cv
    }

    fn eval_param_vla_bounds(&mut self, ty: &Type, span: Span) {
        match &ty.kind {
            TypeKind::Array { elem, len } => {
                if let ArrayLen::Dynamic(e) = len {
                    let ec = (**e).clone();
                    let _ = self.eval_vla_len(&ec, span);
                }
                let et = (**elem).clone();
                self.eval_param_vla_bounds(&et, span);
            }
            TypeKind::Pointer(inner) => {
                let it = (**inner).clone();
                if !it.is_func() {
                    self.eval_param_vla_bounds(&it, span);
                }
            }
            _ => {}
        }
    }

    /// Evaluate and cache sizes of VLA-containing struct types in `ty`
    /// at their declaration point.
    fn cache_vla_struct_sizes(&mut self, ty: &Type, span: Span, depth: usize) {
        if depth > 40 {
            return;
        }
        match &ty.kind {
            TypeKind::Array { elem, .. } => {
                let e = (**elem).clone();
                self.cache_vla_struct_sizes(&e, span, depth + 1);
            }
            TypeKind::Struct(id) | TypeKind::Union(id) => {
                let id = *id;
                if self.type_has_dynamic(ty, 0) && !self.vla_size_cache.contains_key(&id) {
                    let tyc = ty.clone();
                    let _ = self.eval_runtime_size(&tyc, span);
                }
                let fields: Vec<Type> = self.structs().structs.get(id as usize)
                    .map(|s| s.fields.iter().map(|f| f.ty.clone()).collect())
                    .unwrap_or_default();
                for ft in &fields {
                    self.cache_vla_struct_sizes(ft, span, depth + 1);
                }
            }
            _ => {}
        }
    }

    fn runtime_size_or_const(&mut self, ty: &Type, span: Span) -> Option<ValueId> {
        if !self.type_has_dynamic(ty, 0) {
            if let Some(sz) = size_of(ty, &self.model, self.structs()) {
                let sty = self.size_ty();
                return Some(self.const_int(sz as i128, sty, span));
            }
        }
        self.runtime_size_rec(ty, span)
    }

    fn runtime_size_rec(&mut self, ty: &Type, span: Span) -> Option<ValueId> {
        use crate::ast::ArrayLen;
        let sty = self.size_ty();
        match &ty.kind {
            TypeKind::Array { elem, len } => {
                let es = self.runtime_size_or_const(elem, span)?;
                let nv = match len {
                    ArrayLen::Const(n) => self.const_int(*n as i128, sty.clone(), span),
                    ArrayLen::Dynamic(e) => self.eval_vla_len(e, span),
                    ArrayLen::Incomplete => return None,
                };
                Some(self.emit(InstrKind::BinOp(BinOp::Mul, es, nv), sty, span))
            }
            TypeKind::Struct(id) => {
                let info = self.structs().structs.get(*id as usize)?.clone();
                let mut acc = self.const_int(0, sty.clone(), span);
                // Running aligned cursor: static field offsets are wrong
                // after VLA members (layout assigns them size 0).
                let mut cursor = self.const_int(0, sty.clone(), span);
                for f in &info.fields {
                    let end = if let Some(bf) = &f.bitfield {
                        self.const_int((bf.container_offset + bf.container_size) as i128, sty.clone(), span)
                    } else {
                        let fsz = self.runtime_size_or_const(&f.ty, span)?;
                        let al = align_of(&f.ty, &self.model, self.structs());
                        cursor = self.align_up_val(cursor, &f.ty, al, span);
                        let e = self.emit(InstrKind::BinOp(BinOp::Add, cursor, fsz), sty.clone(), span);
                        cursor = e;
                        e
                    };
                    let gt = self.emit(InstrKind::BinOp(BinOp::Gt, end, acc), Type::int(32, true), span);
                    acc = self.emit(InstrKind::Select { cond: gt, a: end, b: acc }, sty.clone(), span);
                }
                let al = align_of(ty, &self.model, self.structs()).max(1) as i128;
                if al > 1 {
                    let c = self.const_int(al - 1, sty.clone(), span);
                    let added = self.emit(InstrKind::BinOp(BinOp::Add, acc, c), sty.clone(), span);
                    let neg_mask = self.const_int(-al, sty.clone(), span);
                    acc = self.emit(InstrKind::BinOp(BinOp::BitAnd, added, neg_mask), sty.clone(), span);
                }
                Some(acc)
            }
            TypeKind::Union(id) => {
                let info = self.structs().structs.get(*id as usize)?.clone();
                let mut acc = self.const_int(0, sty.clone(), span);
                for f in &info.fields {
                    let fsz = self.runtime_size_or_const(&f.ty, span)?;
                    let gt = self.emit(InstrKind::BinOp(BinOp::Gt, fsz, acc), Type::int(32, true), span);
                    acc = self.emit(InstrKind::Select { cond: gt, a: fsz, b: acc }, sty.clone(), span);
                }
                let al = align_of(ty, &self.model, self.structs()).max(1) as i128;
                if al > 1 {
                    let c = self.const_int(al - 1, sty.clone(), span);
                    let added = self.emit(InstrKind::BinOp(BinOp::Add, acc, c), sty.clone(), span);
                    let neg_mask = self.const_int(-al, sty.clone(), span);
                    acc = self.emit(InstrKind::BinOp(BinOp::BitAnd, added, neg_mask), sty.clone(), span);
                }
                Some(acc)
            }
            _ => None,
        }
    }

    fn find_complex_type(&self, elem: &Type) -> Option<Type> {
        for (i, s) in self.structs().structs.iter().enumerate() {
            if s.is_complex && s.fields.len() >= 2 && s.fields[0].ty == *elem {
                return Some(Type { kind: TypeKind::Struct(i as u32), quals: crate::ast::Quals::default(), align_override: None, is_vector: false });
            }
        }
        None
    }

    fn eval_complex_binop(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, span: Span) -> (ValueId, Type) {
        let lty = self.type_of_expr(lhs);
        let rty = self.type_of_expr(rhs);
        let lelem0 = self.complex_elem(&lty).unwrap_or_else(|| lty.clone());
        let relem0 = self.complex_elem(&rty).unwrap_or_else(|| rty.clone());
        let elem = usual_arith_type(&lelem0, &relem0, &self.model);
        let cty = self.find_complex_type(&elem)
            .or_else(|| self.complex_elem(&lty).map(|_| lty.clone()))
            .unwrap_or_else(|| rty.clone());
        let is_cmp = matches!(op, BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne);
        // Returns (re, im) converted to the common element type.
        fn load_parts(lw: &mut Lowerer<'_>, e: &Expr, ty: &Type, src_elem: &Type, dst_elem: &Type, span: Span) -> (ValueId, ValueId) {
            if lw.complex_elem(ty).is_some() {
                let addr = lw.eval_lvalue(e).addr;
                let p0 = lw.vec_lane_addr(addr, src_elem, 0, span);
                let (re0, rt0) = lw.load_val(p0, src_elem, span);
                let p1 = lw.vec_lane_addr(addr, src_elem, 1, span);
                let (im0, it0) = lw.load_val(p1, src_elem, span);
                let re = lw.convert(re0, &rt0, dst_elem, span);
                let im = lw.convert(im0, &it0, dst_elem, span);
                (re, im)
            } else {
                let (v, t) = lw.eval_expr(e);
                let re = lw.convert(v, &t, dst_elem, span);
                let im = lw.const_zero(dst_elem, span);
                (re, im)
            }
        }
        let (lre, lim) = load_parts(self, lhs, &lty, &lelem0, &elem, span);
        let (rre, rim) = load_parts(self, rhs, &rty, &relem0, &elem, span);
        let ety = elem.clone();
        if is_cmp {
            let (cre, _) = self.binary_values(BinOp::Eq, lre, &ety, rre, &elem, span);
            let (cim, _) = self.binary_values(BinOp::Eq, lim, &ety, rim, &elem, span);
            let both = self.emit(InstrKind::BinOp(BinOp::LogAnd, cre, cim), Type::int(32, true), span);
            let r = if matches!(op, BinOp::Ne) {
                self.emit(InstrKind::UnOp(UnOp::Not, both), Type::int(32, true), span)
            } else {
                both
            };
            return (r, Type::int(32, true));
        }
        let bop2 = |lw: &mut Self, o: BinOp, a: ValueId, b: ValueId, span: Span| -> ValueId {
            let (nv, nt) = lw.binary_values(o, a, &elem, b, &elem, span);
            lw.convert(nv, &nt, &elem, span)
        };
        let (re, im) = match op {
            BinOp::Add | BinOp::Sub => {
                let ro = if matches!(op, BinOp::Add) { BinOp::Add } else { BinOp::Sub };
                (bop2(self, ro, lre, rre, span), bop2(self, ro, lim, rim, span))
            }
            BinOp::Mul => {
                let ac = bop2(self, BinOp::Mul, lre, rre, span);
                let bd = bop2(self, BinOp::Mul, lim, rim, span);
                let re = bop2(self, BinOp::Sub, ac, bd, span);
                let ad = bop2(self, BinOp::Mul, lre, rim, span);
                let bc = bop2(self, BinOp::Mul, lim, rre, span);
                let im = bop2(self, BinOp::Add, ad, bc, span);
                (re, im)
            }
            BinOp::Div => {
                let ac = bop2(self, BinOp::Mul, lre, rre, span);
                let bd = bop2(self, BinOp::Mul, lim, rim, span);
                let num_re = bop2(self, BinOp::Add, ac, bd, span);
                let bc = bop2(self, BinOp::Mul, lim, rre, span);
                let ad = bop2(self, BinOp::Mul, lre, rim, span);
                let num_im = bop2(self, BinOp::Sub, bc, ad, span);
                let cc = bop2(self, BinOp::Mul, rre, rre, span);
                let dd = bop2(self, BinOp::Mul, rim, rim, span);
                let den = bop2(self, BinOp::Add, cc, dd, span);
                (bop2(self, BinOp::Div, num_re, den, span), bop2(self, BinOp::Div, num_im, den, span))
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                (bop2(self, op, lre, rre, span), bop2(self, op, lim, rim, span))
            }
            _ => (lre, lim),
        };
        let daddr = self.alloca_temp(&cty, span);
        let dp0 = self.vec_lane_addr(daddr, &elem, 0, span);
        self.store_val(dp0, re, &elem, span);
        let dp1 = self.vec_lane_addr(daddr, &elem, 1, span);
        self.store_val(dp1, im, &elem, span);
        self.load_val(daddr, &cty, span)
    }

    fn eval_vector_binop(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, span: Span) -> (ValueId, Type) {
        let lty0 = self.type_of_expr(lhs);
        let rty0 = self.type_of_expr(rhs);
        let vty = if self.norm(&lty0).is_vector { lty0.clone() } else { rty0.clone() };
        let elem = vty.vector_elem().unwrap_or_else(|| Type::int(32, true));
        let count = vty.vector_count();
        let is_cmp = matches!(op, BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne);
        let is_shift = matches!(op, BinOp::Shl | BinOp::Shr);
        let laddr = if lty0.is_vector { Some(self.eval_lvalue(lhs).addr) } else { None };
        let raddr = if rty0.is_vector { Some(self.eval_lvalue(rhs).addr) } else { None };
        let lscalar = if laddr.is_none() {
            let (v, t) = self.eval_expr(lhs);
            Some(self.convert(v, &t, &elem, span))
        } else { None };
        let rscalar: Option<(ValueId, Type)> = if raddr.is_none() {
            let (v, t) = self.eval_expr(rhs);
            if is_shift { Some((v, t)) } else { Some((self.convert(v, &t, &elem, span), elem.clone())) }
        } else { None };
        let daddr = self.alloca_temp(&vty, span);
        for i in 0..count {
            let lv = match (laddr, lscalar) {
                (Some(a), _) => {
                    let lp = self.vec_lane_addr(a, &elem, i, span);
                    self.load_val(lp, &elem, span).0
                }
                (None, Some(sv)) => sv,
                _ => unreachable!(),
            };
            let (rv, rt_ty): (ValueId, Type) = match (raddr, &rscalar) {
                (Some(a), _) => {
                    let lp = self.vec_lane_addr(a, &elem, i, span);
                    (self.load_val(lp, &elem, span).0, elem.clone())
                }
                (None, Some((sv, st))) => (*sv, st.clone()),
                _ => unreachable!(),
            };
            let lane = if is_cmp {
                let (cv, ct) = self.binary_values(op, lv, &elem, rv, &rt_ty, span);
                // GNU vector compare: lane is all-ones when true, else 0.
                let ct_ty = match &elem.kind {
                    TypeKind::Float { bits } => Type::int(*bits, false),
                    TypeKind::Int { bits, signed, .. } => Type::int(*bits, *signed),
                    _ => Type::int(32, true),
                };
                let t1 = self.convert(cv, &ct, &ct_ty, span);
                let z = self.const_int(0, ct_ty.clone(), span);
                let neg = self.emit(InstrKind::BinOp(BinOp::Sub, z, t1), ct_ty.clone(), span);
                if elem.is_float() {
                    self.cast_val(neg, CastKind::BitCast, elem.clone(), span)
                } else {
                    neg
                }
            } else {
                let (nv, nt) = self.binary_values(op, lv, &elem, rv, &rt_ty, span);
                self.convert(nv, &nt, &elem, span)
            };
            let dp = self.vec_lane_addr(daddr, &elem, i, span);
            self.store_val(dp, lane, &elem, span);
        }
        self.load_val(daddr, &vty, span)
    }

    fn eval_vector_unop(&mut self, op: UnOp, expr: &Expr, span: Span) -> (ValueId, Type) {
        let vty = self.type_of_expr(expr);
        let elem = vty.vector_elem().unwrap_or_else(|| Type::int(32, true));
        let addr = self.eval_lvalue(expr).addr;
        let daddr = self.alloca_temp(&vty, span);
        for i in 0..vty.vector_count() {
            let lp = self.vec_lane_addr(addr, &elem, i, span);
            let (lv, _) = self.load_val(lp, &elem, span);
            let r = self.emit(InstrKind::UnOp(op, lv), elem.clone(), span);
            let dp = self.vec_lane_addr(daddr, &elem, i, span);
            self.store_val(dp, r, &elem, span);
        }
        self.load_val(daddr, &vty, span)
    }

    fn eval_expr(&mut self, e: &Expr) -> (ValueId, Type) {
        let span = e.span;
        let ty0 = self.type_of_expr(e);
        if ty0.is_array() && !ty0.is_vector
            && matches!(e.kind, ExprKind::Ident(_) | ExprKind::Member { .. } | ExprKind::Index { .. }
                | ExprKind::Unary { op: UnOp::Deref, .. } | ExprKind::StmtExpr { .. }
                | ExprKind::CompoundLit { .. } | ExprKind::Ternary { .. } | ExprKind::Comma { .. })
        {
            let lv = self.eval_lvalue(e);
            let elem = match &lv.ty.kind {
                TypeKind::Array { elem, .. } => (**elem).clone(),
                _ => Type::int(32, true),
            };
            return (lv.addr, Type::ptr(elem));
        }
        if ty0.is_func() {
            let lv = self.eval_lvalue(e);
            return (lv.addr, Type::ptr(ty0.clone()));
        }
        match &e.kind {
            ExprKind::Num { ty, uval, fval } => {
                if ty.is_float() {
                    let v = self.const_float(*fval, ty.clone(), span);
                    (v, ty.clone())
                } else {
                    let bits = ty_bits(ty, &self.model, self.structs());
                    let signed = self.norm(ty).is_signed_int();
                    let v = crate::ast::truncate_int(*uval, bits, signed) as i128;
                    let id = self.const_int(v, ty.clone(), span);
                    (id, ty.clone())
                }
            }
            ExprKind::StrLit { bytes, ty } => {
                let label = self.string_label(bytes, ty);
                let elem = match &ty.kind {
                    TypeKind::Array { elem, .. } => (**elem).clone(),
                    _ => Type::int(8, true),
                };
                let v = self.const_global(&label, 0, Type::ptr(elem.clone()), span);
                (v, Type::ptr(elem))
            }
            ExprKind::Ident(name) => {
                if self.lookup_var(name).is_none() && self.symbols.get(name).map(|s| !s.is_func).unwrap_or(false) == false {
                    if let Some(sym) = self.symbols.get(name).cloned() {
                        if sym.is_func {
                            let v = self.const_global(&sym.emitted, 0, Type::ptr(sym.ty.clone()), span);
                            return (v, Type::ptr(sym.ty.clone()));
                        }
                    }
                }
                if self.lookup_var(name).is_none() && !self.symbols.contains_key(name) {
                    if let Some(ev) = self.enum_const(name) {
                        let v = self.const_int(ev, Type::int(32, true), span);
                        return (v, Type::int(32, true));
                    }
                }
                let lv = self.eval_lvalue(e);
                self.load_lvalue(&lv, span)
            }
            ExprKind::Binary { op, lhs, rhs } => {
                if matches!(op, BinOp::LogAnd | BinOp::LogOr) {
                    return self.eval_logical(*op, lhs, rhs, span);
                }
                if self.complex_elem(&self.type_of_expr(lhs)).is_some() || self.complex_elem(&self.type_of_expr(rhs)).is_some() {
                    return self.eval_complex_binop(*op, lhs, rhs, span);
                }
                if self.norm(&self.type_of_expr(lhs)).is_vector || self.norm(&self.type_of_expr(rhs)).is_vector {
                    return self.eval_vector_binop(*op, lhs, rhs, span);
                }
                let (lvv, lt) = self.eval_expr(lhs);
                let (rvv, rt) = self.eval_expr(rhs);
                self.binary_values(*op, lvv, &lt, rvv, &rt, span)
            }
            ExprKind::Unary { op, expr } => match op {
                UnOp::Deref => {
                    let pointee = match &ty0.kind {
                        _ => ty0.clone(),
                    };
                    if pointee.is_void() {
                        let _ = self.eval_expr(expr);
                        let v = self.const_int(0, Type::int(32, true), span);
                        return (v, pointee);
                    }
                    let (pv, _) = self.eval_expr(expr);
                    self.load_val(pv, &pointee, span)
                }
                UnOp::Addr => {
                    let lv = self.eval_lvalue(expr);
                    let ity = self.type_of_expr(expr);
                    (lv.addr, Type::ptr(ity))
                }
                UnOp::PreInc | UnOp::PreDec | UnOp::PostInc | UnOp::PostDec => self.eval_incdec(*op, expr, span),
                UnOp::Neg | UnOp::BitNot => {
                    if self.complex_elem(&self.type_of_expr(expr)).is_some() {
                        // Neg: negate both parts. BitNot on complex is
                        // conjugation in GNU C (re unchanged, im negated).
                        let vty = self.type_of_expr(expr);
                        let elem = self.complex_elem(&vty).unwrap();
                        let addr = self.eval_lvalue(expr).addr;
                        let daddr = self.alloca_temp(&vty, span);
                        for i in 0..2 {
                            let lp = self.vec_lane_addr(addr, &elem, i, span);
                            let (lv, _) = self.load_val(lp, &elem, span);
                            let r = if matches!(op, UnOp::BitNot) && i == 0 {
                                lv
                            } else {
                                self.emit(InstrKind::UnOp(UnOp::Neg, lv), elem.clone(), span)
                            };
                            let dp = self.vec_lane_addr(daddr, &elem, i, span);
                            self.store_val(dp, r, &elem, span);
                        }
                        return self.load_val(daddr, &vty, span);
                    }
                    if self.norm(&self.type_of_expr(expr)).is_vector {
                        return self.eval_vector_unop(*op, expr, span);
                    }
                    let (v, t) = self.eval_expr(expr);
                    if self.norm(&t).is_float() {
                        let nt = self.norm(&t);
                        let uop = if matches!(op, UnOp::Neg) { UnOp::Neg } else { UnOp::BitNot };
                        let r = self.emit(InstrKind::UnOp(uop, v), nt.clone(), span);
                        (r, nt)
                    } else {
                        let prec = self.bf_precision.get(&v).copied();
                        let (pv, pt) = self.promote(v, &t, span);
                        let uop = if matches!(op, UnOp::Neg) { UnOp::Neg } else { UnOp::BitNot };
                        let r = self.emit(InstrKind::UnOp(uop, pv), pt.clone(), span);
                        let r = match prec {
                            Some((w, sgn)) => self.bf_truncate(r, &pt, w, sgn, span),
                            None => r,
                        };
                        (r, pt)
                    }
                }
                UnOp::Pos => {
                    let (v, t) = self.eval_expr(expr);
                    self.promote(v, &t, span)
                }
                UnOp::Not => {
                    let (v, t) = self.eval_expr(expr);
                    let b = self.to_bool(v, &t, span);
                    let r = self.emit(InstrKind::UnOp(UnOp::Not, b), Type::int(32, true), span);
                    (r, Type::int(32, true))
                }
            },
            ExprKind::Cast { ty, expr } => {
                let (v, t) = self.eval_expr(expr);
                if ty.is_void() {
                    let z = self.const_int(0, ty.clone(), span);
                    return (z, ty.clone());
                }
                let r = self.convert(v, &t, ty, span);
                (r, ty.clone())
            }
            ExprKind::Call { .. } => self.eval_call_node(e, false),
            ExprKind::Member { .. } | ExprKind::Index { .. } => {
                let lv = self.eval_lvalue(e);
                self.load_lvalue(&lv, span)
            }
            ExprKind::Ternary { cond, then_e, else_e, omit_middle } => self.eval_ternary(cond, then_e, else_e, *omit_middle, span),
            ExprKind::Assign { op, lhs, rhs } => self.eval_assign(*op, lhs, rhs, span),
            ExprKind::Comma { lhs, rhs } => {
                let _ = self.eval_expr(lhs);
                self.eval_expr(rhs)
            }
            ExprKind::StmtExpr { body } => self.eval_stmt_expr(body, span),
            ExprKind::CompoundLit { .. } => {
                let lv = self.eval_lvalue(e);
                self.load_lvalue(&lv, span)
            }
            ExprKind::SizeofType(t) => {
                if let Some(v) = self.eval_runtime_size(t, span) {
                    (v, self.size_ty())
                } else {
                    let sz = size_of(t, &self.model, self.structs()).unwrap_or(1) as i128;
                    let v = self.const_int(sz, self.size_ty(), span);
                    (v, self.size_ty())
                }
            }
            ExprKind::AlignofType(t) => {
                let a = align_of(t, &self.model, self.structs()) as i128;
                let v = self.const_int(a, self.size_ty(), span);
                (v, self.size_ty())
            }
            ExprKind::SizeofExpr(inner) => {
                let t = self.type_of_expr(inner);
                if let Some(v) = self.eval_runtime_size(&t, span) {
                    (v, self.size_ty())
                } else {
                    let sz = size_of(&t, &self.model, self.structs()).unwrap_or(1) as i128;
                    let v = self.const_int(sz, self.size_ty(), span);
                    (v, self.size_ty())
                }
            }
            ExprKind::AlignofExpr(inner) => {
                let t = self.type_of_expr(inner);
                let a = align_of(&t, &self.model, self.structs()) as i128;
                let v = self.const_int(a, self.size_ty(), span);
                (v, self.size_ty())
            }
            ExprKind::Generic { controlling, assoc, fallback } => {
                let chosen = self.generic_chosen_expr(controlling, assoc, fallback);
                self.eval_expr(chosen)
            }
            ExprKind::LabelAddr(name) => {
                let blk = self.label_block(name);
                let _ = blk;
                if !self.goto_labels.contains(name) {
                    self.goto_labels.push(name.clone());
                }
                let ty = Type::ptr(Type::void());
                let v = self.emit(
                    InstrKind::ConstBlockAddr(self.cur_fn_name.clone(), name.clone()),
                    ty.clone(),
                    span,
                );
                (v, ty)
            }
            ExprKind::VaArg { ap, ty } => {
                let ty = ty.clone();
                let lv = self.eval_lvalue(ap);
                let apv = self.va_list_ptr(&lv, span);
                let size = if self.type_has_dynamic(&ty, 0) { self.eval_runtime_size(&ty, span) } else { None };
                let v = self.emit(InstrKind::VaArg { ap: apv, size }, ty.clone(), span);
                (v, ty)
            }
            ExprKind::Builtin { name, args } => self.eval_builtin(name, args, span),
            ExprKind::Asm { .. } => self.eval_asm(e, span),
        }
    }

    fn generic_chosen_expr<'b>(&self, controlling: &Expr, assoc: &'b [(Option<Type>, Expr)], fallback: &'b Expr) -> &'b Expr {
        // _Generic controlling type: decay + lvalue conversion (strip top quals).
        let mut ct = self.type_of_expr(controlling).decay();
        ct.quals = crate::ast::Quals::default();
        for (ot, ex) in assoc {
            if let Some(ot) = ot {
                if crate::ast::types_compatible_qualified(&ct, ot, self.structs(), &self.model) {
                    return ex;
                }
            }
        }
        for (ot, ex) in assoc {
            if ot.is_none() {
                return ex;
            }
        }
        fallback
    }

    fn label_block(&mut self, name: &str) -> BlockId {
        if let Some(&b) = self.labels.get(name) {
            return b;
        }
        let b = self.new_block(Some(name.to_string()));
        self.labels.insert(name.to_string(), b);
        b
    }

    fn eval_logical(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, span: Span) -> (ValueId, Type) {
        // Constant short-circuit: do not evaluate/reference the RHS when the
        // LHS alone decides the result (`0 && dead()` / `1 || dead()`), which
        // kernel IS_ENABLED()/lockdep macros rely on at every opt level.
        if let Some(k) = self.const_int_of(lhs) {
            if matches!(op, BinOp::LogAnd) && k == 0 {
                let z = self.const_int(0, Type::int(32, true), span);
                return (z, Type::int(32, true));
            }
            if matches!(op, BinOp::LogOr) && k != 0 {
                let o = self.const_int(1, Type::int(32, true), span);
                return (o, Type::int(32, true));
            }
            // LHS decides nothing: result is the truth value of the RHS.
            let _ = self.eval_expr(lhs);
            let (rv, rt) = self.eval_expr(rhs);
            let rb = self.to_bool(rv, &rt, span);
            return (rb, Type::int(32, true));
        }
        let (lv, lt) = self.eval_expr(lhs);
        let lb = self.to_bool(lv, &lt, span);
        let pre = self.builder.as_ref().unwrap().cur;
        let zero_id = self.const_int(0, Type::int(32, true), span);
        let one_id = self.const_int(1, Type::int(32, true), span);
        let rhs_b = self.new_block(None);
        let merge_b = self.new_block(None);
        if matches!(op, BinOp::LogAnd) {
            self.set_term(Terminator::CondBr { cond: lb, t: rhs_b, f: merge_b });
            self.switch_to_block(rhs_b);
            let (rv, rt) = self.eval_expr(rhs);
            let rb = self.to_bool(rv, &rt, span);
            let rhs_end = self.builder.as_ref().unwrap().cur;
            self.br(merge_b);
            self.switch_to_block(merge_b);
            let phi = self.emit(
                InstrKind::Phi { incoming: vec![(zero_id, pre), (rb, rhs_end)] },
                Type::int(32, true),
                span,
            );
            let _ = one_id;
            (phi, Type::int(32, true))
        } else {
            self.set_term(Terminator::CondBr { cond: lb, t: merge_b, f: rhs_b });
            self.switch_to_block(rhs_b);
            let (rv, rt) = self.eval_expr(rhs);
            let rb = self.to_bool(rv, &rt, span);
            let rhs_end = self.builder.as_ref().unwrap().cur;
            self.br(merge_b);
            self.switch_to_block(merge_b);
            let phi = self.emit(
                InstrKind::Phi { incoming: vec![(one_id, pre), (rb, rhs_end)] },
                Type::int(32, true),
                span,
            );
            let _ = zero_id;
            (phi, Type::int(32, true))
        }
    }

    /// Lower a condition directly into branches. Handles `&&`, `||` and `!`
    /// without materializing intermediate 0/1 values and phis, so conditions
    /// become straight-line compare/test + conditional branches.
    fn eval_cond_branch(&mut self, cond: &Expr, t: BlockId, f: BlockId, span: Span) {
        if let Some(k) = self.const_int_of(cond) {
            if k != 0 { self.br(t); } else { self.br(f); }
            return;
        }
        match &cond.kind {
            ExprKind::Binary { op: BinOp::LogAnd, lhs, rhs } => {
                if let Some(k) = self.const_int_of(lhs) {
                    if k == 0 {
                        self.br(f);
                    } else {
                        self.eval_cond_branch(rhs, t, f, span);
                    }
                    return;
                }
                let rhs_b = self.new_block(None);
                self.eval_cond_branch(lhs, rhs_b, f, span);
                self.switch_to_block(rhs_b);
                self.eval_cond_branch(rhs, t, f, span);
            }
            ExprKind::Binary { op: BinOp::LogOr, lhs, rhs } => {
                if let Some(k) = self.const_int_of(lhs) {
                    if k != 0 {
                        self.br(t);
                    } else {
                        self.eval_cond_branch(rhs, t, f, span);
                    }
                    return;
                }
                let rhs_b = self.new_block(None);
                self.eval_cond_branch(lhs, t, rhs_b, span);
                self.switch_to_block(rhs_b);
                self.eval_cond_branch(rhs, t, f, span);
            }
            ExprKind::Unary { op: UnOp::Not, expr } => {
                self.eval_cond_branch(expr, f, t, span);
            }
            _ => {
                let (cv, ct) = self.eval_expr(cond);
                let cb = self.to_bool(cv, &ct, span);
                self.set_term(Terminator::CondBr { cond: cb, t, f });
            }
        }
    }

    fn eval_ternary(&mut self, cond: &Expr, then_e: &Expr, else_e: &Expr, omit_middle: bool, span: Span) -> (ValueId, Type) {
        let result_ty = self.type_of_expr(&Expr::new(
            ExprKind::Ternary { cond: Box::new(cond.clone()), then_e: Box::new(then_e.clone()), else_e: Box::new(else_e.clone()), omit_middle },
            span,
        ));
        let (cv, ct) = self.eval_expr(cond);
        let cb = self.to_bool(cv, &ct, span);
        if is_agg(&result_ty) {
            let tmp = self.alloca_temp(&result_ty, span);
            let then_b = self.new_block(None);
            let else_b = self.new_block(None);
            let merge_b = self.new_block(None);
            self.set_term(Terminator::CondBr { cond: cb, t: then_b, f: else_b });
            self.switch_to_block(then_b);
            let src = self.eval_lvalue(then_e).addr;
            if let Some(sz) = size_of(&result_ty, &self.model, self.structs()) {
                self.emit_memcpy(tmp, src, sz as i128, span);
            }
            self.br(merge_b);
            self.switch_to_block(else_b);
            let src2 = self.eval_lvalue(else_e).addr;
            if let Some(sz) = size_of(&result_ty, &self.model, self.structs()) {
                self.emit_memcpy(tmp, src2, sz as i128, span);
            }
            self.br(merge_b);
            self.switch_to_block(merge_b);
            let v = self.load_val(tmp, &result_ty, span).0;
            return (v, result_ty);
        }
        if result_ty.is_void() {
            let then_b = self.new_block(None);
            let else_b = self.new_block(None);
            let merge_b = self.new_block(None);
            self.set_term(Terminator::CondBr { cond: cb, t: then_b, f: else_b });
            self.switch_to_block(then_b);
            let _ = self.eval_expr(then_e);
            self.br(merge_b);
            self.switch_to_block(else_b);
            let _ = self.eval_expr(else_e);
            self.br(merge_b);
            self.switch_to_block(merge_b);
            let z = self.const_int(0, Type::void(), span);
            return (z, Type::void());
        }
        let then_b = self.new_block(None);
        let else_b = self.new_block(None);
        let merge_b = self.new_block(None);
        self.set_term(Terminator::CondBr { cond: cb, t: then_b, f: else_b });
        self.switch_to_block(then_b);
        // GNU omitted-middle ternary (a ?: b): the condition must be evaluated
        // exactly once; reuse its already-computed value for the then branch.
        let (tv, tt) = if omit_middle { (cv, ct.clone()) } else { self.eval_expr(then_e) };
        let tv = self.convert(tv, &tt, &result_ty, span);
        let then_end = self.builder.as_ref().unwrap().cur;
        let then_dead = self.dead();
        self.br(merge_b);
        self.switch_to_block(else_b);
        let (ev, et) = self.eval_expr(else_e);
        let ev = self.convert(ev, &et, &result_ty, span);
        let else_end = self.builder.as_ref().unwrap().cur;
        let else_dead = self.dead();
        self.br(merge_b);
        self.switch_to_block(merge_b);
        let mut incoming: Vec<(ValueId, BlockId)> = Vec::new();
        if !then_dead {
            incoming.push((tv, then_end));
        }
        if !else_dead {
            incoming.push((ev, else_end));
        }
        if incoming.is_empty() {
            let z = self.const_zero(&result_ty, span);
            return (z, result_ty);
        }
        if incoming.len() == 1 {
            return (incoming[0].0, result_ty);
        }
        let phi = self.emit(InstrKind::Phi { incoming }, result_ty.clone(), span);
        (phi, result_ty)
    }

    fn stmt_expr_tail_starts_expr(s: &Stmt) -> bool {
        match &s.kind {
            StmtKind::Expr(Some(_)) => true,
            StmtKind::Label { stmt, .. } => Self::stmt_expr_tail_starts_expr(stmt),
            _ => false,
        }
    }

    fn lower_stmt_expr_tail_value(&mut self, s: &Stmt) -> (ValueId, Type) {
        match &s.kind {
            StmtKind::Expr(Some(e)) => self.eval_expr(e),
            StmtKind::Label { name, stmt } => {
                // A label on the final expression statement (common in GNU
                // statement-expression macros such as FIND_NEXT_BIT) is still
                // the statement expression's value on every incoming path.
                let b = self.label_block_for(name);
                let name_c = name.clone();
                self.br(b);
                self.switch_to_block(b);
                self.set_label(b, name_c);
                self.lower_stmt_expr_tail_value(stmt)
            }
            _ => unreachable!(),
        }
    }

    fn lower_stmt_expr_tail_lvalue(&mut self, s: &Stmt) -> LValue {
        match &s.kind {
            StmtKind::Expr(Some(e)) => self.eval_lvalue(e),
            StmtKind::Label { name, stmt } => {
                let b = self.label_block_for(name);
                let name_c = name.clone();
                self.br(b);
                self.switch_to_block(b);
                self.set_label(b, name_c);
                self.lower_stmt_expr_tail_lvalue(stmt)
            }
            _ => unreachable!(),
        }
    }

    fn eval_stmt_expr(&mut self, body: &[Stmt], span: Span) -> (ValueId, Type) {
        self.scopes.push(HashMap::new()); self.nested_scopes.push(HashMap::new());
        let mut result: Option<(ValueId, Type)> = None;
        let n = body.len();
        for (idx, s) in body.iter().enumerate() {
            if idx + 1 == n && Self::stmt_expr_tail_starts_expr(s) {
                result = Some(self.lower_stmt_expr_tail_value(s));
                continue;
            }
            self.lower_stmt(s);
        }
        self.scopes.pop(); self.nested_scopes.pop();
        match result {
            Some(r) => r,
            None => {
                let z = self.const_int(0, Type::void(), span);
                (z, Type::void())
            }
        }
    }

    fn eval_incdec(&mut self, op: UnOp, inner: &Expr, span: Span) -> (ValueId, Type) {
        let lv = self.eval_lvalue(inner);
        let (old, old_ty) = self.load_lvalue(&lv, span);
        let inc = matches!(op, UnOp::PreInc | UnOp::PostInc);
        let is_post = matches!(op, UnOp::PostInc | UnOp::PostDec);
        let new_val = if lv.ty.is_pointer() {
            let elem = lv.ty.pointee().cloned().unwrap_or_else(Type::void);
            let esz = size_of(&elem, &self.model, self.structs()).unwrap_or(1) as i128;
            let delta = if inc { esz } else { -esz };
            let c = self.const_int(delta, self.long_ty(), span);
            let r = self.emit(InstrKind::PtrAdd(old, c), lv.ty.clone(), span);
            self.store_lvalue(&lv, r, &lv.ty, span);
            r
        } else if lv.ty.is_float() {
            let one = self.const_float(1.0, lv.ty.clone(), span);
            let bop = if inc { BinOp::Add } else { BinOp::Sub };
            let r = self.emit(InstrKind::BinOp(bop, old, one), lv.ty.clone(), span);
            self.store_lvalue(&lv, r, &lv.ty, span);
            r
        } else {
            let (pv, pt) = self.promote(old, &old_ty, span);
            let one = self.const_int(1, pt.clone(), span);
            let bop = if inc { BinOp::Add } else { BinOp::Sub };
            let nv = self.emit(InstrKind::BinOp(bop, pv, one), pt.clone(), span);
            let cv = self.convert(nv, &pt, &lv.ty, span);
            self.store_lvalue(&lv, cv, &lv.ty, span);
            if lv.bf.is_some() {
                // Pre-inc result is the stored (width-truncated) value.
                let (rv2, rt2) = self.load_lvalue(&lv, span);
                self.convert(rv2, &rt2, &lv.ty, span)
            } else {
                cv
            }
        };
        if is_post {
            (old, lv.ty.clone())
        } else {
            (new_val, lv.ty.clone())
        }
    }

    fn eval_assign(&mut self, op: AssignOp, lhs: &Expr, rhs: &Expr, span: Span) -> (ValueId, Type) {
        let lv = self.eval_lvalue(lhs);
        if is_agg(&lv.ty) && matches!(op, AssignOp::Eq) {
            let et = self.type_of_expr(rhs);
            if et.unqualified() != lv.ty.unqualified() {
                let (rv, rt) = self.eval_expr(rhs);
                let cv = self.convert(rv, &rt, &lv.ty, span);
                self.store_val(lv.addr, cv, &lv.ty, span);
                let (v, t) = self.load_val(lv.addr, &lv.ty, span);
                return (v, t);
            }
            let src = self.eval_lvalue(rhs).addr;
            if self.type_has_dynamic(&lv.ty, 0) {
                if let Some(sv) = self.eval_runtime_size(&lv.ty, span) {
                    let szv = self.convert(sv, &self.size_ty(), &self.size_ty(), span);
                    let _ = self.call_simple("memcpy", vec![lv.addr, src, szv], Type::ptr(Type::void()), span);
                }
            } else if let Some(sz) = size_of(&lv.ty, &self.model, self.structs()) {
                self.emit_memcpy(lv.addr, src, sz as i128, span);
            }
            let (v, t) = self.load_val(lv.addr, &lv.ty, span);
            return (v, t);
        }
        if !matches!(op, AssignOp::Eq) && self.complex_elem(&lv.ty).is_some() {
            let lelem = self.complex_elem(&lv.ty).unwrap();
            let rty = self.type_of_expr(rhs);
            let relem0 = self.complex_elem(&rty).unwrap_or_else(|| rty.clone());
            let elem = usual_arith_type(&lelem, &relem0, &self.model);
            let p0 = self.vec_lane_addr(lv.addr, &lelem, 0, span);
            let (lre0, lret) = self.load_val(p0, &lelem, span);
            let p1 = self.vec_lane_addr(lv.addr, &lelem, 1, span);
            let (lim0, limt) = self.load_val(p1, &lelem, span);
            let lre = self.convert(lre0, &lret, &elem, span);
            let lim = self.convert(lim0, &limt, &elem, span);
            let (rv, rt) = self.eval_expr(rhs);
            let (rre, rim) = if let Some(relem) = self.complex_elem(&rt) {
                let raddr = self.vec_tmp_from_value(rv, &rt, span);
                let rp0 = self.vec_lane_addr(raddr, &relem, 0, span);
                let (re0, ret) = self.load_val(rp0, &relem, span);
                let rp1 = self.vec_lane_addr(raddr, &relem, 1, span);
                let (im0, imt) = self.load_val(rp1, &relem, span);
                (self.convert(re0, &ret, &elem, span), self.convert(im0, &imt, &elem, span))
            } else {
                let re = self.convert(rv, &rt, &elem, span);
                let im = self.const_zero(&elem, span);
                (re, im)
            };
            let bop = match op {
                AssignOp::Add => BinOp::Add,
                AssignOp::Sub => BinOp::Sub,
                AssignOp::Mul => BinOp::Mul,
                AssignOp::Div => BinOp::Div,
                AssignOp::Mod => BinOp::Mod,
                AssignOp::Shl => BinOp::Shl,
                AssignOp::Shr => BinOp::Shr,
                AssignOp::BitAnd => BinOp::BitAnd,
                AssignOp::BitOr => BinOp::BitOr,
                AssignOp::BitXor => BinOp::BitXor,
                AssignOp::Eq => unreachable!(),
            };
            let bop2 = |lw: &mut Self, o: BinOp, a: ValueId, b: ValueId, span: Span| -> ValueId {
                let (nv, nt) = lw.binary_values(o, a, &elem, b, &elem, span);
                lw.convert(nv, &nt, &elem, span)
            };
            let (re, im) = match bop {
                BinOp::Add | BinOp::Sub => {
                    let ro = if matches!(bop, BinOp::Add) { BinOp::Add } else { BinOp::Sub };
                    (bop2(self, ro, lre, rre, span), bop2(self, ro, lim, rim, span))
                }
                BinOp::Mul => {
                    let ac = bop2(self, BinOp::Mul, lre, rre, span);
                    let bd = bop2(self, BinOp::Mul, lim, rim, span);
                    let re = bop2(self, BinOp::Sub, ac, bd, span);
                    let ad = bop2(self, BinOp::Mul, lre, rim, span);
                    let bc = bop2(self, BinOp::Mul, lim, rre, span);
                    let im = bop2(self, BinOp::Add, ad, bc, span);
                    (re, im)
                }
                BinOp::Div => {
                    let ac = bop2(self, BinOp::Mul, lre, rre, span);
                    let bd = bop2(self, BinOp::Mul, lim, rim, span);
                    let num_re = bop2(self, BinOp::Add, ac, bd, span);
                    let bc = bop2(self, BinOp::Mul, lim, rre, span);
                    let ad = bop2(self, BinOp::Mul, lre, rim, span);
                    let num_im = bop2(self, BinOp::Sub, bc, ad, span);
                    let cc = bop2(self, BinOp::Mul, rre, rre, span);
                    let dd = bop2(self, BinOp::Mul, rim, rim, span);
                    let den = bop2(self, BinOp::Add, cc, dd, span);
                    (bop2(self, BinOp::Div, num_re, den, span), bop2(self, BinOp::Div, num_im, den, span))
                }
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                    (bop2(self, bop, lre, rre, span), bop2(self, bop, lim, rim, span))
                }
                _ => (lre, lim),
            };
            let re_t = self.convert(re, &elem, &lelem, span);
            let im_t = self.convert(im, &elem, &lelem, span);
            let dp0 = self.vec_lane_addr(lv.addr, &lelem, 0, span);
            self.store_val(dp0, re_t, &lelem, span);
            let dp1 = self.vec_lane_addr(lv.addr, &lelem, 1, span);
            self.store_val(dp1, im_t, &lelem, span);
            let (v, t) = self.load_val(lv.addr, &lv.ty, span);
            return (v, t);
        }
        if self.norm(&lv.ty).is_vector && !matches!(op, AssignOp::Eq) {
            let bop = match op {
                AssignOp::Add => BinOp::Add,
                AssignOp::Sub => BinOp::Sub,
                AssignOp::Mul => BinOp::Mul,
                AssignOp::Div => BinOp::Div,
                AssignOp::Mod => BinOp::Mod,
                AssignOp::Shl => BinOp::Shl,
                AssignOp::Shr => BinOp::Shr,
                AssignOp::BitAnd => BinOp::BitAnd,
                AssignOp::BitOr => BinOp::BitOr,
                AssignOp::BitXor => BinOp::BitXor,
                AssignOp::Eq => unreachable!(),
            };
            let vty = lv.ty.clone();
            let elem = vty.vector_elem().unwrap_or_else(|| Type::int(32, true));
            let r_is_vec = self.norm(&self.type_of_expr(rhs)).is_vector;
            let raddr = if r_is_vec { Some(self.eval_lvalue(rhs).addr) } else { None };
            let rscalar = if r_is_vec { None } else { Some(self.eval_expr(rhs)) };
            for i in 0..vty.vector_count() {
                let lp = self.vec_lane_addr(lv.addr, &elem, i, span);
                let (old, ot) = self.load_val(lp, &elem, span);
                let (rv2, rt2): (ValueId, Type) = match (raddr, &rscalar) {
                    (Some(a), _) => {
                        let rp = self.vec_lane_addr(a, &elem, i, span);
                        (self.load_val(rp, &elem, span).0, elem.clone())
                    }
                    (None, Some((sv, st))) => (*sv, st.clone()),
                    _ => unreachable!(),
                };
                let (nv, nt) = self.binary_values(bop, old, &ot, rv2, &rt2, span);
                let cv = self.convert(nv, &nt, &elem, span);
                self.store_val(lp, cv, &elem, span);
            }
            let (v, t) = self.load_val(lv.addr, &lv.ty, span);
            return (v, t);
        }
        let (rv, rt) = self.eval_expr(rhs);
        if matches!(op, AssignOp::Eq) {
            let cv = self.convert(rv, &rt, &lv.ty, span);
            self.store_lvalue(&lv, cv, &lv.ty, span);
            if lv.bf.is_some() {
                // Assignment to a bitfield yields the stored (truncated) value.
                let (lv2, lt2) = self.load_lvalue(&lv, span);
                let cv2 = self.convert(lv2, &lt2, &lv.ty, span);
                return (cv2, lv.ty.clone());
            }
            return (cv, lv.ty.clone());
        }
        let (old, old_ty) = self.load_lvalue(&lv, span);
        let bop = match op {
            AssignOp::Add => BinOp::Add,
            AssignOp::Sub => BinOp::Sub,
            AssignOp::Mul => BinOp::Mul,
            AssignOp::Div => BinOp::Div,
            AssignOp::Mod => BinOp::Mod,
            AssignOp::Shl => BinOp::Shl,
            AssignOp::Shr => BinOp::Shr,
            AssignOp::BitAnd => BinOp::BitAnd,
            AssignOp::BitOr => BinOp::BitOr,
            AssignOp::BitXor => BinOp::BitXor,
            AssignOp::Eq => unreachable!(),
        };
        let (nv, nt) = self.binary_values(bop, old, &old_ty, rv, &rt, span);
        let cv = self.convert(nv, &nt, &lv.ty, span);
        self.store_lvalue(&lv, cv, &lv.ty, span);
        if lv.bf.is_some() {
            let (lv2, lt2) = self.load_lvalue(&lv, span);
            let cv2 = self.convert(lv2, &lt2, &lv.ty, span);
            return (cv2, lv.ty.clone());
        }
        (cv, lv.ty.clone())
    }

    // ---------- calls ----------

    fn default_promote(&mut self, v: ValueId, t: &Type, span: Span) -> (ValueId, Type) {
        let nt = self.norm(t);
        if matches!(&nt.kind, TypeKind::Float { bits: 32 }) {
            let r = self.convert(v, t, &Type::float_ty(64), span);
            return (r, Type::float_ty(64));
        }
        if nt.is_integer() {
            let bits = ty_bits(&nt, &self.model, self.structs());
            if bits < 32 || matches!(nt.kind, TypeKind::Bool) {
                return self.promote(v, t, span);
            }
        }
        (v, t.clone())
    }

    /// Map a va_list lvalue to the va_list struct pointer: address-of for a
    /// local va_list array object (x86-64), loaded pointer value when the
    /// va_list was passed by value (decayed array parameter) or is a native
    /// pointer type (i386 char*).
    fn va_list_ptr(&mut self, lv: &LValue, span: Span) -> ValueId {
        // RISC-V `va_list` is a native void * lvalue: pass the address of the
        // va_list variable so the backend can update the pointer in place.
        if self.opts.arch == crate::target::Arch::Riscv64 {
            return lv.addr;
        }
        if lv.ty.is_pointer() {
            self.load_val(lv.addr, &lv.ty, span).0
        } else {
            lv.addr
        }
    }

    fn eval_inline_call(&mut self, fd: &FuncDef, args: &[Expr], span: Span) -> (ValueId, Type) {
        let (ret_ty, param_tys, is_variadic): (Type, Vec<Type>, bool) = match &fd.ty.kind {
            TypeKind::Func { ret, params, variadic } => ((**ret).clone(), params.clone(), *variadic),
            _ => (Type::void(), Vec::new(), false),
        };
        // Evaluate arguments in the caller environment.
        let mut arg_vals: Vec<(ValueId, Type)> = Vec::new();
        for a in args {
            arg_vals.push(self.eval_expr(a));
        }
        let mut va_pack: Option<Vec<(ValueId, Type)>> = None;
        if is_variadic {
            for idx in param_tys.len()..arg_vals.len() {
                let (v, t) = arg_vals[idx].clone();
                let (pv, pt) = self.default_promote(v, &t, span);
                arg_vals[idx] = (pv, pt);
            }
            va_pack = Some(arg_vals[param_tys.len()..].to_vec());
        }
        let result_addr = if ret_ty.is_void() {
            self.const_int(0, Type::int(32, true), span)
        } else {
            self.alloca_temp(&ret_ty, span)
        };
        let after_b = self.new_block(None);
        let body: Vec<Stmt> = fd.body.clone().unwrap_or_default();
        // Save/restore caller label bindings shadowed by inlinee labels.
        let mut label_names: Vec<String> = Vec::new();
        for s in &body {
            collect_label_defs_stmt(s, &mut label_names);
        }
        let mut saved_labels: Vec<(String, Option<BlockId>)> = Vec::new();
        for name in &label_names {
            saved_labels.push((name.clone(), self.labels.remove(name)));
            let b = self.new_block(Some(name.clone()));
            self.labels.insert(name.clone(), b);
        }
        let saved_goto_len = self.goto_labels.len();
        {
            let mut gn: Vec<String> = Vec::new();
            for s in &body {
                collect_label_addrs_stmt(s, &mut gn);
            }
            for n in gn {
                if !self.goto_labels.contains(&n) { self.goto_labels.push(n); }
            }
        }
        self.scopes.push(HashMap::new()); self.nested_scopes.push(HashMap::new());
        for (i, pty_raw) in param_tys.iter().enumerate() {
            let pty = adjust_param_ty(pty_raw);
            let addr = self.alloca_temp(&pty, span);
            if let Some((v, t)) = arg_vals.get(i) {
                let cv = self.convert(*v, t, &pty, span);
                self.store_val(addr, cv, &pty, span);
            }
            let pname = fd.param_names.get(i).cloned().unwrap_or_default();
            if !pname.is_empty() {
                self.scopes.last_mut().unwrap().insert(pname, VarInfo { ty: pty, kind: VarKind::Local(addr) });
            }
        }
        let saved_ret = std::mem::replace(&mut self.cur_ret, ret_ty.clone());
        let saved_last = self.cur_last_param;
        self.cur_last_param = if param_tys.is_empty() { 0 } else { param_tys.len() - 1 };
        let base_depth = self.scopes.len() - 1;
        let snap_len = self.vla_snaps.len();
        self.inline_ctxs.push(InlineCtx { result_addr, ret_ty: ret_ty.clone(), after_b, base_depth, snap_len, va_pack });
        self.inline_active.push(fd.name.clone());
        for s in &body {
            self.lower_stmt(s);
        }
        self.run_cleanups_to(base_depth, span);
        self.inline_active.pop();
        self.inline_ctxs.pop();
        // Terminate the inlinee's fallthrough block (e.g. an if-merge with
        // no terminator yet) into after_b; no-op if already terminated.
        self.br(after_b);
        self.cur_ret = saved_ret;
        self.cur_last_param = saved_last;
        self.scopes.pop(); self.nested_scopes.pop();
        for (name, old) in saved_labels {
            match old {
                Some(b) => { self.labels.insert(name, b); }
                None => { self.labels.remove(&name); }
            }
        }
        self.goto_labels.truncate(saved_goto_len);
        self.switch_to_block(after_b);
        if ret_ty.is_void() {
            (self.const_int(0, Type::int(32, true), span), Type::void())
        } else {
            self.load_val(result_addr, &ret_ty, span)
        }
    }

    fn eval_call_node(&mut self, e: &Expr, tail_hint: bool) -> (ValueId, Type) {
        let span = e.span;
        let (func, args) = match &e.kind {
            ExprKind::Call { func, args } => (func.as_ref(), args.as_slice()),
            _ => unreachable!(),
        };
        if let ExprKind::Ident(name) = &func.kind {
            if name == "__builtin_va_arg_pack_len" && args.is_empty() {
                let n: i128 = self.inline_ctxs.iter().rev()
                    .find_map(|c| c.va_pack.as_ref())
                    .map(|p| p.len() as i128)
                    .unwrap_or(-1);
                let z = self.const_int(n, Type::int(32, true), span);
                return (z, Type::int(32, true));
            }
        }
        // GNU nested function direct call: resolve to the mangled
        // out-of-line copy and pass the static chain (codegen loads it
        // into %r10 just before the call).
        let mut pending_chain: Option<ValueId> = None;
        let mut nested_direct: Option<(String, Option<FuncSig>)> = None;
        if let ExprKind::Ident(name) = &func.kind {
            if self.lookup_var(name).is_none() {
                if let Some(info) = self.lookup_nested(name) {
                    pending_chain = Some(info.chain);
                    nested_direct = Some((info.mangled.clone(), info.sig.clone()));
                }
            }
        }
        // atomic / builtin routing for direct calls
        let mut attr_diag: Option<(String, bool)> = None;
        if let ExprKind::Ident(name) = &func.kind {
            if self.lookup_var(name).is_none() && nested_direct.is_none() {
                if let Some(msg) = self.error_attrs.get(name).cloned() {
                    attr_diag = Some((msg, true));
                } else if let Some(msg) = self.warn_attrs.get(name).cloned() {
                    attr_diag = Some((msg, false));
                }
                if let Some(fd) = self.inline_defs.get(name).cloned() {
                    if !self.inline_active.contains(name) {
                        // Budget: expanding a large static always-inline body
                        // into an already-large caller multiplies optimizer/
                        // codegen costs superlinearly; keep the out-of-line
                        // local copy instead (DCE reachability retains it).
                        let over_budget = !has_attr_named(&fd.attrs, &["always_inline"])
                            && !self.single_call_static.contains(&fd.name)
                            && fd.storage == Storage::Static
                            && self.inline_sizes.get(name).copied().unwrap_or(0) > 8000
                            && self.cur_instr_count > 2000;
                        if !over_budget {
                            return self.eval_inline_call(&fd, args, span);
                        }
                    }
                }
                if name.starts_with("__atomic_") || name.starts_with("__sync_") {
                    if let Some(r) = self.atomic_builtin(name, args, span) {
                        return r;
                    }
                }
                if let Some(stripped) = name.strip_prefix("__builtin_") {
                    if is_special_builtin(stripped) {
                        return self.eval_builtin(name, args, span);
                    }
                }
                // GCC folds plain fabs/fabsf/fabsl/abs/labs/llabs/signbit as
                // builtins too (no libm call); honor a user definition of
                // fabs in this TU (abs-family folding matches GCC even
                // against a later definition).
                if matches!(name.as_str(), "abs" | "labs" | "llabs") {
                    return self.eval_builtin(name, args, span);
                }
                // Plain alloca() with no user definition in this TU folds to
                // the builtin (GCC does this even undeclared, gnu89 style).
                if name.as_str() == "alloca" {
                    let user_defined = self.tu.decls.iter().any(|d| matches!(d, crate::ast::ExtDecl::Func(fd) if fd.name == *name && fd.body.is_some()));
                    if !user_defined {
                        return self.eval_builtin(name, args, span);
                    }
                }
                if matches!(name.as_str(), "fabs" | "fabsf" | "fabsl" | "signbit") {
                    let user_defined = self.tu.decls.iter().any(|d| matches!(d, crate::ast::ExtDecl::Func(fd) if fd.name == *name && fd.body.is_some()));
                    if !user_defined {
                        return self.eval_builtin(name, args, span);
                    }
                }
            }
        }
        // resolve callee
        let mut direct: Option<(String, Option<FuncSig>)> = None;
        let mut callee_val: Option<(ValueId, Type)> = None;
        let mut sig: Option<FuncSig> = None;
        if let ExprKind::Ident(name) = &func.kind {
            if self.lookup_var(name).is_none() {
                if let Some(nd) = &nested_direct {
                    direct = Some(nd.clone());
                    sig = nd.1.clone();
                } else if let Some(sym) = self.symbols.get(name).cloned() {
                    if sym.is_func {
                        direct = Some((sym.emitted.clone(), sym.sig.clone()));
                        sig = sym.sig.clone();
                    } else if sym.ty.is_pointer() {
                        // function pointer variable
                        let (v, t) = self.eval_expr(func);
                        sig = sig_of(&t).or_else(|| t.pointee().and_then(sig_of));
                        callee_val = Some((v, t));
                    } else {
                        direct = Some((sym.emitted.clone(), sym.sig.clone()));
                        sig = sym.sig.clone();
                    }
                } else {
                    let emitted = name.strip_prefix("__builtin_").unwrap_or(name.as_str()).to_string();
                    direct = Some((emitted, None));
                }
            }
        }
        if direct.is_none() && callee_val.is_none() {
            let (v, t) = self.eval_expr(func);
            let td = t.decay();
            sig = sig_of(&td).or_else(|| td.pointee().and_then(sig_of));
            callee_val = Some((v, t));
        }
        if sig.is_none() {
            if let Some((_, Some(s))) = &direct {
                sig = Some(s.clone());
            }
        }
        let ret_ty = sig.as_ref().map(|s| s.ret.clone()).unwrap_or_else(|| self.type_of_expr(e));
        // evaluate args (expanding __builtin_va_arg_pack in the enclosing
        // always_inline variadic expansion)
        let mut call_items: Vec<CallArgItem> = Vec::new();
        for arg in args {
            if is_va_arg_pack_call(arg) {
                if let Some(pack) = self.inline_ctxs.iter().rev().find_map(|c| c.va_pack.as_ref()).cloned() {
                    for (v, t) in pack {
                        call_items.push(CallArgItem::Val(v, t));
                    }
                    continue;
                }
            }
            call_items.push(CallArgItem::Expr(arg));
        }
        let mut arg_vals: Vec<ValueId> = Vec::new();
        let mut arg_sizes: Vec<Option<ValueId>> = Vec::new();
        for (i, item) in call_items.iter().enumerate() {
            if let CallArgItem::Val(v, t) = item {
                let mut handled = false;
                if let Some(s) = &sig {
                    if i < s.params.len() {
                        let pty = adjust_param_ty(&s.params[i]);
                        let cv = if is_agg(&pty) { *v } else { self.convert(*v, t, &pty, span) };
                        arg_vals.push(cv);
                        arg_sizes.push(None);
                        handled = true;
                    }
                }
                if !handled {
                    arg_vals.push(*v);
                    arg_sizes.push(None);
                }
                continue;
            }
            let arg = match item { CallArgItem::Expr(e) => *e, _ => unreachable!() };
            let mut handled = false;
            if let Some(s) = &sig {
                if i < s.params.len() {
                    let pty = adjust_param_ty(&s.params[i]);
                    // Dynamic-size aggregate args travel by address: the
                    // loaded value's home would hold zero static bytes, so
                    // hand gen_call the lvalue address + runtime size.
                    let dyn_agg = is_agg(&pty) && self.type_has_dynamic(&pty, 0);
                    let cv = if dyn_agg {
                        self.eval_lvalue(arg).addr
                    } else {
                        let (v, t) = self.eval_expr(arg);
                        if is_agg(&pty) { v } else { self.convert(v, &t, &pty, span) }
                    };
                    arg_vals.push(cv);
                    let sz = if dyn_agg {
                        self.eval_runtime_size(&pty, span)
                    } else { None };
                    arg_sizes.push(sz);
                    handled = true;
                }
            }
            if !handled {
                let aty = self.type_of_expr(arg);
                let dyn_agg = is_agg(&aty) && self.type_has_dynamic(&aty, 0);
                let pv = if dyn_agg {
                    self.eval_lvalue(arg).addr
                } else {
                    let (v, t) = self.eval_expr(arg);
                    let (pv, _) = self.default_promote(v, &t, span);
                    pv
                };
                arg_vals.push(pv);
                let sz = if dyn_agg {
                    self.eval_runtime_size(&aty, span)
                } else { None };
                arg_sizes.push(sz);
            }
        }
        let callee = if let Some((v, _)) = callee_val {
            v
        } else if let Some((emitted, s)) = &direct {
            let fty = match s {
                Some(sg) => Type::func(sg.ret.clone(), sg.params.clone(), sg.variadic),
                None => Type::func(Type::int(32, true), vec![], true),
            };
            self.const_global(emitted, 0, Type::ptr(fty), span)
        } else {
            self.const_int(0, Type::ptr(Type::void()), span)
        };
        let tail = tail_hint
            && sig.as_ref().map(|s| self.norm(&s.ret).unqualified() == self.norm(&self.cur_ret).unqualified()).unwrap_or(false);
        let call = self.emit(InstrKind::Call { callee, args: arg_vals, sizes: arg_sizes, tail, chain: pending_chain }, ret_ty.clone(), span);
        if let Some((msg, is_error)) = attr_diag {
            self.deferred_attr_diags.push((call, span, msg, is_error));
        }
        (call, ret_ty)
    }

    // ---------- builtins ----------

    fn pseudo_call(&mut self, key: &str, arg: ValueId, ret_ty: Type, span: Span) -> (ValueId, Type) {
        let callee = self.const_global(&format!("@builtin.{}", key), 0, Type::ptr(Type::func(Type::void(), vec![], true)), span);
        let ty = ret_ty.clone();
        let c = self.emit(InstrKind::Call { callee, args: vec![arg], sizes: vec![None], tail: false, chain: None }, ty, span);
        (c, ret_ty)
    }

    fn eval_builtin(&mut self, name: &str, args: &[Expr], span: Span) -> (ValueId, Type) {
        // atomic forms arriving as __builtin_atomic_*
        let atomic_name: Option<String> = if let Some(rest) = name.strip_prefix("__builtin_atomic_") {
            Some(format!("__atomic_{}", rest))
        } else if name.starts_with("__atomic_") || name.starts_with("__sync_") {
            Some(name.to_string())
        } else {
            None
        };
        if let Some(an) = atomic_name {
            if let Some(r) = self.atomic_builtin(&an, args, span) {
                return r;
            }
        }
        let key: &str = name.strip_prefix("__builtin_").unwrap_or(name);
        match key {
            "expect" => {
                if args.is_empty() {
                    let z = self.const_int(0, self.long_ty(), span);
                    return (z, self.long_ty());
                }
                let (v, t) = self.eval_expr(&args[0]);
                // The likelihood hint is evaluated for side effects too.
                if args.len() > 1 {
                    let _ = self.eval_expr(&args[1]);
                }
                let lt = self.long_ty();
                let r = self.convert(v, &t, &lt, span);
                (r, lt)
            }
            "constant_p" => {
                let v = if !args.is_empty() && crate::ast::is_compile_time_constant(&args[0], &|n: &str| self.lookup_type_env(n), &|n: &str| self.enum_const(n), self.structs(), &self.model) { 1 } else { 0 };
                let id = self.const_int(v, Type::int(32, true), span);
                (id, Type::int(32, true))
            }
            "object_size" => {
                // Known-size cases only (whole object); unknown remains (size_t)-1,
                // the conservative answer fortified-code checks are built around.
                fn obj_size(lw: &Lowerer, e: &Expr) -> Option<i128> {
                    match &e.kind {
                        ExprKind::Ident(name) => {
                            if let Some(v) = lw.lookup_var(name) {
                                if v.ty.is_pointer() { return None; }
                                return size_of(&v.ty, &lw.model, lw.structs()).map(|s| s as i128);
                            }
                            if let Some(s) = lw.symbols.get(name) {
                                if s.ty.is_pointer() { return None; }
                                return size_of(&s.ty, &lw.model, lw.structs()).map(|x| x as i128);
                            }
                            None
                        }
                        ExprKind::Unary { op: crate::ast::UnOp::Addr, expr } => obj_size(lw, expr),
                        ExprKind::StrLit { ty, .. } => size_of(ty, &lw.model, lw.structs()).map(|s| s as i128),
                        ExprKind::Member { .. } | ExprKind::Index { .. } => {
                            let t = lw.type_of_expr(e);
                            size_of(&t, &lw.model, lw.structs()).map(|s| s as i128)
                        }
                        _ => None,
                    }
                }
                let sz: i128 = args.get(0).and_then(|a0| obj_size(self, a0)).unwrap_or(-1);
                let id = self.const_int(sz, self.size_ty(), span);
                (id, self.size_ty())
            }
            "choose_expr" => {
                if args.len() >= 3 {
                    if let Some(c) = self.const_int_of(&args[0]) {
                        let chosen = if c != 0 { &args[1] } else { &args[2] };
                        return self.eval_expr(chosen);
                    }
                    let (cv, ct) = self.eval_expr(&args[0]);
                    let cb = self.to_bool(cv, &ct, span);
                    let (av, at) = self.eval_expr(&args[1]);
                    let (bv, bt) = self.eval_expr(&args[2]);
                    let rt = if at.is_pointer() { at.clone() } else { usual_arith_type(&at, &bt, &self.model) };
                    let a2 = self.convert(av, &at, &rt, span);
                    let b2 = self.convert(bv, &bt, &rt, span);
                    let s = self.emit(InstrKind::Select { cond: cb, a: a2, b: b2 }, rt.clone(), span);
                    return (s, rt);
                }
                let z = self.const_int(0, Type::int(32, true), span);
                (z, Type::int(32, true))
            }
            "types_compatible" | "types_compatible_p" => {
                // parser usually folds; fall back to evaluating second arg
                if args.len() >= 2 {
                    self.eval_expr(&args[1])
                } else {
                    let z = self.const_int(0, Type::int(32, true), span);
                    (z, Type::int(32, true))
                }
            }
            "launder" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    (z, Type::int(32, true))
                } else {
                    self.eval_expr(&args[0])
                }
            }
            "bswap16" | "bswap32" | "bswap64" => {
                let bits: u32 = match key {
                    "bswap16" => 16,
                    "bswap32" => 32,
                    _ => 64,
                };
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(bits, false), span);
                    return (z, Type::int(bits, false));
                }
                let (v, t) = self.eval_expr(&args[0]);
                let uty = Type::int(bits, false);
                let mut acc = self.convert(v, &t, &uty, span);
                let nbytes = bits / 8;
                for i in 0..nbytes {
                    let sh = self.const_int((i * 8) as i128, uty.clone(), span);
                    let byte = self.emit(InstrKind::BinOp(BinOp::Shr, acc, sh), uty.clone(), span);
                    let _ = byte;
                }
                // recompute properly from the converted input
                let input = acc;
                let zero = self.const_int(0, uty.clone(), span);
                let mut result = zero;
                for i in 0..nbytes {
                    let sh = self.const_int((i * 8) as i128, uty.clone(), span);
                    let byte = self.emit(InstrKind::BinOp(BinOp::Shr, input, sh), uty.clone(), span);
                    let mask = self.const_int(0xff, uty.clone(), span);
                    let byte = self.emit(InstrKind::BinOp(BinOp::BitAnd, byte, mask), uty.clone(), span);
                    let tsh = ((nbytes - 1 - i) * 8) as i128;
                    let shifted = if tsh == 0 {
                        byte
                    } else {
                        let c = self.const_int(tsh, uty.clone(), span);
                        self.emit(InstrKind::BinOp(BinOp::Shl, byte, c), uty.clone(), span)
                    };
                    result = self.emit(InstrKind::BinOp(BinOp::BitOr, result, shifted), uty.clone(), span);
                }
                (result, uty)
            }
            "ctz" | "clz" | "popcount" | "parity" | "ffs" | "ctzl" | "clzl" | "popcountl" | "parityl" | "ffsl"
            | "ctzll" | "clzll" | "popcountll" | "parityll" | "ffsll"
            | "clrsb" | "clrsbl" | "clrsbll" => {
                let width: u32 = if key.ends_with("ll") {
                    64
                } else if key.ends_with('l') && key.len() > 3 {
                    self.model.long_size as u32 * 8
                } else {
                    32
                };
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let (v, t) = self.eval_expr(&args[0]);
                let uty = Type::int(width, false);
                let cv = self.convert(v, &t, &uty, span);
                if key.starts_with("clrsb") {
                    // clrsb(x) = clz(x ^ (x >>arith (width-1))) - 1
                    let sty = Type::int(width, true);
                    let sv = self.convert(cv, &uty, &sty, span);
                    let shc = self.const_int((width - 1) as i128, sty.clone(), span);
                    let shifted = self.emit(InstrKind::BinOp(BinOp::Shr, sv, shc), sty.clone(), span);
                    let shifted_u = self.convert(shifted, &sty, &uty, span);
                    let xored = self.emit(InstrKind::BinOp(BinOp::BitXor, cv, shifted_u), uty.clone(), span);
                    let clzkey = if width == 64 { "clzll" } else { "clz" };
                    let (lz, lt) = self.pseudo_call(clzkey, xored, Type::int(32, true), span);
                    let one = self.const_int(1, lt.clone(), span);
                    let r = self.emit(InstrKind::BinOp(BinOp::Sub, lz, one), lt.clone(), span);
                    return (r, lt);
                }
                self.pseudo_call(key, cv, Type::int(32, true), span)
            }
            "extract_return_addr" => {
                // x86 stores call return addresses unmodified (unlike s390
                // which clears the top bit); the builtin is the identity.
                if args.is_empty() {
                    let z = self.const_int(0, Type::ptr(Type::void()), span);
                    (z, Type::ptr(Type::void()))
                } else {
                    let (v, t) = self.eval_expr(&args[0]);
                    let rty = if t.is_pointer() { t } else { Type::ptr(Type::void()) };
                    (v, rty)
                }
            }
            "frame_address" | "return_address" => {
                let a = if args.is_empty() {
                    self.const_int(0, Type::int(32, true), span)
                } else {
                    let (v, t) = self.eval_expr(&args[0]);
                    self.convert(v, &t, &Type::int(32, true), span)
                };
                self.pseudo_call(key, a, Type::ptr(Type::void()), span)
            }
            "alloca" => {
                let (v, t) = if args.is_empty() {
                    (self.const_int(0, self.size_ty(), span), self.size_ty())
                } else {
                    self.eval_expr(&args[0])
                };
                let cv = self.convert(v, &t, &self.size_ty(), span);
                let a = self.emit(InstrKind::Alloca { count: Some(cv) }, Type::ptr(Type::void()), span);
                (a, Type::ptr(Type::void()))
            }
            "va_start" | "stdarg_start" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::void(), span);
                    return (z, Type::void());
                }
                let lv = self.eval_lvalue(&args[0]);
                let mut last = self.cur_last_param;
                if args.len() > 1 {
                    if let ExprKind::Ident(n) = &args[1].kind {
                        if let Some(pos) = self.cur_param_names.iter().position(|x| x == n) {
                            last = pos;
                        } else if let Some(c) = self.const_int_of(&args[1]) {
                            last = c.max(0) as usize;
                        }
                    } else if let Some(c) = self.const_int_of(&args[1]) {
                        last = c.max(0) as usize;
                    }
                }
                let apv = self.va_list_ptr(&lv, span);
                let v = self.emit(InstrKind::VaStart { ap: apv, last_param: last }, Type::void(), span);
                (v, Type::void())
            }
            "va_end" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::void(), span);
                    return (z, Type::void());
                }
                let lv = self.eval_lvalue(&args[0]);
                let v = self.emit(InstrKind::VaEnd { ap: lv.addr }, Type::void(), span);
                (v, Type::void())
            }
            "va_copy" => {
                if args.len() < 2 {
                    let z = self.const_int(0, Type::void(), span);
                    return (z, Type::void());
                }
                let d = self.eval_lvalue(&args[0]);
                let s = self.eval_lvalue(&args[1]);
                let dv = self.va_list_ptr(&d, span);
                let sv = self.va_list_ptr(&s, span);
                let v = self.emit(InstrKind::VaCopy { dst: dv, src: sv }, Type::void(), span);
                (v, Type::void())
            }
            "va_arg" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let lv = self.eval_lvalue(&args[0]);
                let ty = if args.len() > 1 {
                    match &args[1].kind {
                        ExprKind::Cast { ty, .. } => ty.clone(),
                        _ => self.type_of_expr(&args[1]),
                    }
                } else {
                    Type::int(32, true)
                };
                let apv = self.va_list_ptr(&lv, span);
                let size = if self.type_has_dynamic(&ty, 0) { self.eval_runtime_size(&ty, span) } else { None };
                let v = self.emit(InstrKind::VaArg { ap: apv, size }, ty.clone(), span);
                (v, ty)
            }
            "unreachable" => {
                let z = self.const_int(0, Type::void(), span);
                self.set_term(Terminator::Unreachable);
                (z, Type::void())
            }
            "trap" => {
                let v = self.emit(
                    InstrKind::InlineAsm {
                        template: "ud2".to_string(),
                        outputs: Vec::new(),
                        inputs: Vec::new(),
                        clobbers: Vec::new(),
                        volatile_: true,
                        targets: Vec::new(),
                    },
                    Type::void(),
                    span,
                );
                (v, Type::void())
            }
            "abs" | "labs" | "llabs" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let (v, t) = self.eval_expr(&args[0]);
                let nt = self.norm(&t);
                let zero = self.const_int(0, nt.clone(), span);
                let neg = self.emit(InstrKind::BinOp(BinOp::Sub, zero, v), nt.clone(), span);
                let z2 = self.const_int(0, nt.clone(), span);
                let isneg_c = self.emit(InstrKind::BinOp(BinOp::Lt, v, z2), Type::int(32, true), span);
                let s = self.emit(InstrKind::Select { cond: isneg_c, a: neg, b: v }, nt.clone(), span);
                (s, nt)
            }
            "classify_type" => {
                // GCC codes (probed against gcc): 0 void, 1 integer (all
                // widths/signs incl. _Bool/enum), 5 pointer, 8 float (all
                // widths), 12 struct/union aggregates.
                let code: i128 = if args.is_empty() {
                    0
                } else {
                    let t = self.type_of_expr(&args[0]);
                    match &t.kind {
                        TypeKind::Void => 0,
                        TypeKind::Bool | TypeKind::Int { .. } | TypeKind::Enum(_) => 1,
                        TypeKind::Float { .. } => 8,
                        TypeKind::Pointer(_) | TypeKind::Func { .. } => 5,
                        TypeKind::Struct(_) | TypeKind::Union(_) => 12,
                        TypeKind::Array { .. } => 5,
                    }
                };
                let z = self.const_int(code, Type::int(32, true), span);
                (z, Type::int(32, true))
            }
            "inf" | "inff" | "infl" => {
                let ty = match key { "inff" => Type::float_ty(32), "infl" => Type::float_ty(80), _ => Type::float_ty(64) };
                let z = self.const_float(f64::INFINITY, ty.clone(), span);
                (z, ty)
            }
            "nan" | "nanf" | "nanl" => {
                let ty = match key { "nanf" => Type::float_ty(32), "nanl" => Type::float_ty(80), _ => Type::float_ty(64) };
                let z = self.const_float(f64::NAN, ty.clone(), span);
                (z, ty)
            }
            "huge_val" | "huge_valf" | "huge_vall" => {
                // HUGE_VAL is an infinite value on IEEE targets (glibc).
                let ty = match key { "huge_valf" => Type::float_ty(32), "huge_vall" => Type::float_ty(80), _ => Type::float_ty(64) };
                let z = self.const_float(f64::INFINITY, ty.clone(), span);
                (z, ty)
            }
            "isfinite" | "isinf" | "isnan" | "isfinitef" | "isfinitel" | "isinff" | "isinfl" | "isnanf" | "isnanl" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                if let Some(cf) = self.const_float_of(&args[0]) {
                    let r = if key.starts_with("isnan") {
                        cf.is_nan()
                    } else if key.starts_with("isinf") {
                        cf.is_infinite()
                    } else {
                        cf.is_finite()
                    } as i128;
                    let z = self.const_int(r, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let (v, t) = self.eval_expr(&args[0]);
                // Compare in double (float32 inf/nan preserved), but keep
                // long double in its own precision (finite LD can exceed
                // DBL_MAX). Note: __builtin_isinff/isinfl reach here too.
                let dt = if matches!(self.norm(&t).kind, TypeKind::Float { bits: 80 }) { t.clone() } else { Type::float_ty(64) };
                let x = self.convert(v, &t, &dt, span);
                let inf = self.const_float(f64::INFINITY, dt.clone(), span);
                let ninf = self.const_float(f64::NEG_INFINITY, dt.clone(), span);
                let ity = Type::int(32, true);
                let r = if key.starts_with("isnan") {
                    self.emit(InstrKind::BinOp(BinOp::Ne, x, x), ity.clone(), span)
                } else if key.starts_with("isinf") {
                        let a = self.emit(InstrKind::BinOp(BinOp::Eq, x, inf), ity.clone(), span);
                        let b = self.emit(InstrKind::BinOp(BinOp::Eq, x, ninf), ity.clone(), span);
                        self.emit(InstrKind::BinOp(BinOp::BitOr, a, b), ity.clone(), span)
                    } else {
                        let a = self.emit(InstrKind::BinOp(BinOp::Eq, x, x), ity.clone(), span);
                        let b = self.emit(InstrKind::BinOp(BinOp::Ne, x, inf), ity.clone(), span);
                        let c = self.emit(InstrKind::BinOp(BinOp::Ne, x, ninf), ity.clone(), span);
                        let ab = self.emit(InstrKind::BinOp(BinOp::BitAnd, a, b), ity.clone(), span);
                        self.emit(InstrKind::BinOp(BinOp::BitAnd, ab, c), ity.clone(), span)
                    };
                (r, ity)
            }
            "isinf_sign" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                if let Some(cf) = self.const_float_of(&args[0]) {
                    let v: i128 = if cf == f64::INFINITY { 1 } else if cf == f64::NEG_INFINITY { -1 } else { 0 };
                    let z = self.const_int(v, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let (v, t) = self.eval_expr(&args[0]);
                let dt = Type::float_ty(64);
                let x = self.convert(v, &t, &dt, span);
                let ity = Type::int(32, true);
                let inf = self.const_float(f64::INFINITY, dt.clone(), span);
                let ninf = self.const_float(f64::NEG_INFINITY, dt.clone(), span);
                let is_pos = self.emit(InstrKind::BinOp(BinOp::Eq, x, inf), ity.clone(), span);
                let is_neg = self.emit(InstrKind::BinOp(BinOp::Eq, x, ninf), ity.clone(), span);
                let one = self.const_int(1, ity.clone(), span);
                let mone = self.const_int(-1, ity.clone(), span);
                let zero = self.const_int(0, ity.clone(), span);
                let a = self.emit(InstrKind::Select { cond: is_pos, a: one, b: zero }, ity.clone(), span);
                let r = self.emit(InstrKind::Select { cond: is_neg, a: mone, b: a }, ity.clone(), span);
                (r, ity)
            }
            "fpclassify" => {
                // glibc macro form: __builtin_fpclassify(FP_NAN, FP_INFINITE,
                // FP_ZERO, FP_SUBNORMAL, FP_NORMAL, x); plain form: (x).
                // Category order matches glibc codes 0..4.
                let ity = Type::int(32, true);
                let xarg: &Expr = match args.len() {
                    0 => {
                        let z = self.const_int(0, ity.clone(), span);
                        return (z, ity);
                    }
                    n if n >= 6 => &args[5],
                    n => &args[n - 1],
                };
                let cat_of = |cf: f64, is_float32: bool| -> i128 {
                    if cf.is_nan() { return 0; }
                    if cf.is_infinite() { return 1; }
                    if cf == 0.0 { return 2; }
                    let min_normal = if is_float32 { 1.17549435e-38f64 } else { 2.2250738585072014e-308 };
                    if cf.abs() < min_normal { 3 } else { 4 }
                };
                // GNUC __builtin_fpclassify order: (nan, infinite, normal,
                // subnormal, zero, x) -- verified against gcc.
                let arg_for_cat = |cat: i128| -> usize {
                    match cat { 0 => 0, 1 => 1, 2 => 4, 3 => 3, _ => 2 }
                };
                if let Some(cf) = self.const_float_of(xarg) {
                    let xt = self.type_of_expr(xarg);
                    let is32 = matches!(xt.kind, TypeKind::Float { bits: 32 });
                    let cat = cat_of(cf, is32);
                    let v: i128 = if args.len() >= 6 {
                        self.const_int_of(&args[arg_for_cat(cat)]).unwrap_or(cat)
                    } else { cat };
                    let z = self.const_int(v, ity.clone(), span);
                    return (z, ity);
                }
                let (v, t) = self.eval_expr(xarg);
                let dt = Type::float_ty(64);
                let x = self.convert(v, &t, &dt, span);
                let inf = self.const_float(f64::INFINITY, dt.clone(), span);
                let ninf = self.const_float(f64::NEG_INFINITY, dt.clone(), span);
                let is_nan_c = self.emit(InstrKind::BinOp(BinOp::Ne, x, x), ity.clone(), span);
                let is_inf_c = {
                    let a = self.emit(InstrKind::BinOp(BinOp::Eq, x, inf), ity.clone(), span);
                    let b = self.emit(InstrKind::BinOp(BinOp::Eq, x, ninf), ity.clone(), span);
                    self.emit(InstrKind::BinOp(BinOp::BitOr, a, b), ity.clone(), span)
                };
                let zero_c = self.const_int(0, ity.clone(), span);
                let is_zero_c = {
                    let zc = self.const_float(0.0, dt.clone(), span);
                    self.emit(InstrKind::BinOp(BinOp::Eq, x, zc), ity.clone(), span)
                };
                let is32 = matches!(t.kind, TypeKind::Float { bits: 32 });
                let min_normal = if is32 { 1.17549435e-38f64 } else { 2.2250738585072014e-308 };
                let absx = {
                    // fabs via bitcast mask on the double value
                    let iv = self.emit(InstrKind::Cast(CastKind::BitCast, x), Type::int(64, false), span);
                    let mask = self.const_int(0x7fff_ffff_ffff_ffffi128, Type::int(64, false), span);
                    let av = self.emit(InstrKind::BinOp(BinOp::BitAnd, iv, mask), Type::int(64, false), span);
                    self.emit(InstrKind::Cast(CastKind::BitCast, av), dt.clone(), span)
                };
                let minc = self.const_float(min_normal, dt.clone(), span);
                let is_sub_c = self.emit(InstrKind::BinOp(BinOp::Lt, absx, minc), ity.clone(), span);
                let consts: Vec<i128> = (0..5i128).map(|cat| {
                    if args.len() >= 6 { self.const_int_of(&args[arg_for_cat(cat)]).unwrap_or(cat) } else { cat }
                }).collect();
                let c0 = self.const_int(consts[0], ity.clone(), span);
                let c1 = self.const_int(consts[1], ity.clone(), span);
                let c2 = self.const_int(consts[2], ity.clone(), span);
                let c3 = self.const_int(consts[3], ity.clone(), span);
                let c4 = self.const_int(consts[4], ity.clone(), span);
                let r3 = self.emit(InstrKind::Select { cond: is_sub_c, a: c3, b: c4 }, ity.clone(), span);
                let r2 = self.emit(InstrKind::Select { cond: is_zero_c, a: c2, b: r3 }, ity.clone(), span);
                let r1 = self.emit(InstrKind::Select { cond: is_inf_c, a: c1, b: r2 }, ity.clone(), span);
                let r0 = self.emit(InstrKind::Select { cond: is_nan_c, a: c0, b: r1 }, ity.clone(), span);
                let _ = zero_c;
                (r0, ity)
            }
            "signbit" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                if let Some(cf) = self.const_float_of(&args[0]) {
                    let z = self.const_int(cf.is_sign_negative() as i128, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let (v, t) = self.eval_expr(&args[0]);
                let ity = Type::int(32, true);
                if matches!(t.kind, TypeKind::Float { bits: 80 }) {
                    let dt = Type::float_ty(64);
                    let dv = self.convert(v, &t, &dt, span);
                    let iv = self.emit(InstrKind::Cast(CastKind::BitCast, dv), Type::int(64, false), span);
                    let sh = self.const_int(63, Type::int(64, false), span);
                    let top = self.emit(InstrKind::BinOp(BinOp::Shr, iv, sh), Type::int(64, false), span);
                    let r = self.convert(top, &Type::int(64, false), &ity, span);
                    return (r, ity);
                }
                let fb = if matches!(t.kind, TypeKind::Float { bits: 32 }) { 32 } else { 64 };
                let fty = Type::float_ty(fb);
                let fv = self.convert(v, &t, &fty, span);
                let iut = Type::int(fb, false);
                let iv = self.emit(InstrKind::Cast(CastKind::BitCast, fv), iut.clone(), span);
                let sh = self.const_int((fb - 1) as i128, iut.clone(), span);
                let top = self.emit(InstrKind::BinOp(BinOp::Shr, iv, sh), iut.clone(), span);
                let r = self.convert(top, &iut, &ity, span);
                (r, ity)
            }
            "shuffle" => {
                // __builtin_shuffle(v1, v2?, mask): lane indices from mask.
                if args.len() < 2 {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let (has_v2, mask_idx) = if args.len() >= 3 { (true, 2) } else { (false, 1) };
                let v1ty = self.type_of_expr(&args[0]);
                let elem = v1ty.vector_elem().unwrap_or_else(|| Type::int(32, true));
                let c1 = v1ty.vector_count().max(1);
                let v1addr = self.eval_lvalue(&args[0]).addr;
                let v2addr = if has_v2 { Some(self.eval_lvalue(&args[1]).addr) } else { None };
                let mask_ty = self.type_of_expr(&args[mask_idx]);
                let mask_elem = mask_ty.vector_elem().unwrap_or_else(|| Type::int(32, true));
                let mcount = mask_ty.vector_count().max(1);
                let mask_addr = self.eval_lvalue(&args[mask_idx]).addr;
                let esz = size_of(&elem, &self.model, self.structs()).unwrap_or(4);
                let rty = Type::vector(elem.clone(), mcount, mcount * esz);
                let daddr = self.alloca_temp(&rty, span);
                let ity = Type::int(64, true);
                for i in 0..mcount {
                    let mp = self.vec_lane_addr(mask_addr, &mask_elem, i, span);
                    let (mv0, mt) = self.load_val(mp, &mask_elem, span);
                    let mv = self.convert(mv0, &mt, &ity, span);
                    // addr1 = v1 + mv*esz ; addr2 = v2 + (mv-c1)*esz
                    let c_es = self.const_int(esz as i128, ity.clone(), span);
                    let off1 = self.emit(InstrKind::BinOp(BinOp::Mul, mv, c_es), ity.clone(), span);
                    let a1 = self.emit(InstrKind::PtrAdd(v1addr, off1), Type::ptr(elem.clone()), span);
                    let lane_ptr = match v2addr {
                        Some(a2base) => {
                            let c1v = self.const_int(c1 as i128, ity.clone(), span);
                            let rel = self.emit(InstrKind::BinOp(BinOp::Sub, mv, c1v), ity.clone(), span);
                            let off2 = self.emit(InstrKind::BinOp(BinOp::Mul, rel, c_es), ity.clone(), span);
                            let a2 = self.emit(InstrKind::PtrAdd(a2base, off2), Type::ptr(elem.clone()), span);
                            let c1c = self.const_int(c1 as i128, ity.clone(), span);
                            let cond = self.emit(InstrKind::BinOp(BinOp::Lt, mv, c1c), Type::int(32, true), span);
                            self.emit(InstrKind::Select { cond, a: a1, b: a2 }, Type::ptr(elem.clone()), span)
                        }
                        None => a1,
                    };
                    let (lv, _) = self.load_val(lane_ptr, &elem, span);
                    let dp = self.vec_lane_addr(daddr, &elem, i, span);
                    self.store_val(dp, lv, &elem, span);
                }
                let (rv, _) = self.load_val(daddr, &rty, span);
                (rv, rty)
            }
            "prefetch" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::void(), span);
                    return (z, Type::void());
                }
                let (v, t) = self.eval_expr(&args[0]);
                let pv = self.convert(v, &t, &Type::ptr(Type::void()), span);
                let rw = args.get(1).and_then(|a| self.const_int_of(a)).unwrap_or(0);
                let loc = args.get(2).and_then(|a| self.const_int_of(a)).unwrap_or(3);
                let tmpl = match (rw != 0, loc) {
                    (true, _) => "prefetchw (%0)",
                    (false, 0) => "prefetchnta (%0)",
                    (false, 1) => "prefetcht1 (%0)",
                    (false, 2) => "prefetcht2 (%0)",
                    _ => "prefetcht0 (%0)",
                };
                let v = self.emit(
                    InstrKind::InlineAsm {
                        template: tmpl.to_string(),
                        outputs: Vec::new(),
                        inputs: vec![("r".to_string(), None, pv)],
                        clobbers: Vec::new(),
                        volatile_: true,
                        targets: Vec::new(),
                    },
                    Type::void(),
                    span,
                );
                (v, Type::void())
            }
            "conj" | "conjf" | "conjl" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let (v, t) = self.eval_expr(&args[0]);
                match self.complex_elem(&t) {
                    Some(elem) => {
                        let addr = self.vec_tmp_from_value(v, &t, span);
                        let p0 = self.vec_lane_addr(addr, &elem, 0, span);
                        let (re, _) = self.load_val(p0, &elem, span);
                        let p1 = self.vec_lane_addr(addr, &elem, 1, span);
                        let (im, _) = self.load_val(p1, &elem, span);
                        let neg_im = self.emit(InstrKind::UnOp(UnOp::Neg, im), elem.clone(), span);
                        let daddr = self.alloca_temp(&t, span);
                        let dp0 = self.vec_lane_addr(daddr, &elem, 0, span);
                        self.store_val(dp0, re, &elem, span);
                        let dp1 = self.vec_lane_addr(daddr, &elem, 1, span);
                        self.store_val(dp1, neg_im, &elem, span);
                        self.load_val(daddr, &t, span)
                    }
                    None => (v, t),
                }
            }
            "copysign" | "copysignf" | "copysignl" => {
                let rty = match key { "copysignf" => Type::float_ty(32), "copysignl" => Type::float_ty(80), _ => Type::float_ty(64) };
                if args.len() < 2 {
                    let z = self.const_float(0.0, rty.clone(), span);
                    return (z, rty);
                }
                if matches!(rty.kind, TypeKind::Float { bits: 32 } | TypeKind::Float { bits: 64 }) {
                    if let (Some(ca), Some(cb)) = (self.const_float_of(&args[0]), self.const_float_of(&args[1])) {
                        let z = self.const_float(ca.copysign(cb), rty.clone(), span);
                        return (z, rty);
                    }
                }
                let (av, at) = self.eval_expr(&args[0]);
                let (bv, bt) = self.eval_expr(&args[1]);
                let bits = match rty.kind { TypeKind::Float { bits } => bits, _ => 64 };
                if bits == 80 {
                    let dt = Type::float_ty(64);
                    let da = self.convert(av, &at, &dt, span);
                    let db = self.convert(bv, &bt, &dt, span);
                    let ia = self.emit(InstrKind::Cast(CastKind::BitCast, da), Type::int(64, false), span);
                    let ib = self.emit(InstrKind::Cast(CastKind::BitCast, db), Type::int(64, false), span);
                    let mag_mask = self.const_int(0x7fff_ffff_ffff_ffffi128, Type::int(64, false), span);
                    let mag = self.emit(InstrKind::BinOp(BinOp::BitAnd, ia, mag_mask), Type::int(64, false), span);
                    let sign_c = self.const_int(i64::MIN as i128, Type::int(64, false), span);
                    let sign = self.emit(InstrKind::BinOp(BinOp::BitAnd, ib, sign_c), Type::int(64, false), span);
                    let bits_v = self.emit(InstrKind::BinOp(BinOp::BitOr, mag, sign), Type::int(64, false), span);
                    let back = self.emit(InstrKind::Cast(CastKind::BitCast, bits_v), dt.clone(), span);
                    let r = self.convert(back, &dt, &rty, span);
                    return (r, rty);
                }
                let fa = self.convert(av, &at, &rty, span);
                let fb = self.convert(bv, &bt, &rty, span);
                let ity = Type::int(bits, false);
                let ia = self.emit(InstrKind::Cast(CastKind::BitCast, fa), ity.clone(), span);
                let ib = self.emit(InstrKind::Cast(CastKind::BitCast, fb), ity.clone(), span);
                let sign_bit: i128 = if bits == 32 { 0x8000_0000 } else { i64::MIN as i128 };
                let sign_c = self.const_int(sign_bit, ity.clone(), span);
                let sgn = self.emit(InstrKind::BinOp(BinOp::BitAnd, ib, sign_c), ity.clone(), span);
                let mag_mask: i128 = if bits == 32 { 0x7fff_ffff } else { 0x7fff_ffff_ffff_ffff };
                let mag_c = self.const_int(mag_mask, ity.clone(), span);
                let mag = self.emit(InstrKind::BinOp(BinOp::BitAnd, ia, mag_c), ity.clone(), span);
                let bits_v = self.emit(InstrKind::BinOp(BinOp::BitOr, mag, sgn), ity.clone(), span);
                let r = self.emit(InstrKind::Cast(CastKind::BitCast, bits_v), rty.clone(), span);
                (r, rty)
            }
            "fabs" | "fabsf" | "fabsl" => {
                let rty = match key { "fabsf" => Type::float_ty(32), "fabsl" => Type::float_ty(80), _ => Type::float_ty(64) };
                if args.is_empty() {
                    let z = self.const_float(0.0, rty.clone(), span);
                    return (z, rty);
                }
                if let Some(cf) = self.const_float_of(&args[0]) {
                    let z = self.const_float(cf.abs(), rty.clone(), span);
                    return (z, rty);
                }
                let (v, t) = self.eval_expr(&args[0]);
                let fv = self.convert(v, &t, &rty, span);
                let bits = match rty.kind { TypeKind::Float { bits } => bits, _ => 64 };
                if bits == 80 {
                    // No direct bitcast for x87 80-bit; go via double.
                    let dt = Type::float_ty(64);
                    let dv = self.convert(fv, &rty, &dt, span);
                    let iv = self.emit(InstrKind::Cast(CastKind::BitCast, dv), Type::int(64, false), span);
                    let mask = self.const_int(0x7fff_ffff_ffff_ffffi128, Type::int(64, false), span);
                    let av = self.emit(InstrKind::BinOp(BinOp::BitAnd, iv, mask), Type::int(64, false), span);
                    let back = self.emit(InstrKind::Cast(CastKind::BitCast, av), dt.clone(), span);
                    let r = self.convert(back, &dt, &rty, span);
                    return (r, rty);
                }
                let ity = Type::int(bits, false);
                let iv = self.emit(InstrKind::Cast(CastKind::BitCast, fv), ity.clone(), span);
                let maskv: i128 = if bits == 32 { 0x7fff_ffff } else { 0x7fff_ffff_ffff_ffff };
                let mask = self.const_int(maskv, ity.clone(), span);
                let av = self.emit(InstrKind::BinOp(BinOp::BitAnd, iv, mask), ity.clone(), span);
                let r = self.emit(InstrKind::Cast(CastKind::BitCast, av), rty.clone(), span);
                (r, rty)
            }
            "va_arg_pack_len" => {
                let n: i128 = self.inline_ctxs.iter().rev()
                    .find_map(|c| c.va_pack.as_ref())
                    .map(|p| p.len() as i128)
                    .unwrap_or(-1);
                let z = self.const_int(n, Type::int(32, true), span);
                (z, Type::int(32, true))
            }
            "va_arg_pack" => {
                let z = self.const_int(0, Type::int(32, true), span);
                (z, Type::int(32, true))
            }
            k if k.ends_with("_overflow") || k.ends_with("_overflow_p") => self.eval_overflow(k, args, span),
            _ => {
                // ordinary libcall under the stripped name
                let ret_ty = match key {
                    "memcpy" | "memmove" | "memset" | "strcpy" | "strcat" | "strncpy" | "strncat" => Type::ptr(Type::void()),
                    "strlen" | "strnlen" => self.size_ty(),
                    _ => Type::int(32, true),
                };
                let mut vals = Vec::new();
                for a in args {
                    let (v, t) = self.eval_expr(a);
                    let (pv, _) = self.default_promote(v, &t, span);
                    vals.push(pv);
                }
                // These libcalls are fixed-arity builtins. Marking the callee
                // variadic would force stack arguments under -mregparm=3.
                let callee = self.const_global(key, 0, Type::ptr(Type::func(ret_ty.clone(), vec![], false)), span);
                let sizes = vec![None; vals.len()];
                let c = self.emit(InstrKind::Call { callee, args: vals, sizes, tail: false, chain: None }, ret_ty.clone(), span);
                (c, ret_ty)
            }
        }
    }

    fn eval_overflow(&mut self, key: &str, args: &[Expr], span: Span) -> (ValueId, Type) {
        let p_variant = key.ends_with("_p");
        let base = key.trim_end_matches("_p").trim_end_matches("_overflow");
        if args.len() < 3 {
            let z = self.const_int(0, Type::int(32, true), span);
            return (z, Type::int(32, true));
        }
        let (av, at) = self.eval_expr(&args[0]);
        let (bv, bt) = self.eval_expr(&args[1]);
        let result_ty: Type = if p_variant {
            match &args[2].kind {
                ExprKind::Cast { ty, .. } => ty.clone(),
                _ => self.type_of_expr(&args[2]),
            }
        } else {
            let dt = self.type_of_expr(&args[2]).decay();
            dt.pointee().cloned().unwrap_or_else(|| usual_arith_type(&at, &bt, &self.model))
        };
        let rt = self.norm(&result_ty);
        let signed = rt.is_signed_int();
        let rt_bits = ty_bits(&rt, &self.model, self.structs());
        // GCC semantics: the mathematical result of the usual-converted
        // operands (computed exactly in a widened accumulator) overflows
        // iff it does not fit in the result type.
        let use_acc = rt.is_integer() && rt_bits < 128 && at.is_integer() && bt.is_integer();
        let aw;
        let bw;
        let wrapped;
        let mut precomputed: Option<ValueId> = None;
        if use_acc {
            // Widen each operand preserving its own signedness (mathematical
            // value), so mixed signed/unsigned operands like 2u * INT_MIN/2
            // do not get converted to unsigned before the overflow check.
            let acc_ty = Type::int(128, at.is_signed_int() || bt.is_signed_int());
            let a_acc = self.convert(av, &at, &acc_ty, span);
            let b_acc = self.convert(bv, &bt, &acc_ty, span);
            let res_acc = match base {
                "sub" => self.emit(InstrKind::BinOp(BinOp::Sub, a_acc, b_acc), acc_ty.clone(), span),
                "mul" => self.emit(InstrKind::BinOp(BinOp::Mul, a_acc, b_acc), acc_ty.clone(), span),
                _ => self.emit(InstrKind::BinOp(BinOp::Add, a_acc, b_acc), acc_ty.clone(), span),
            };
            wrapped = self.convert(res_acc, &acc_ty, &rt, span);
            let back = self.convert(wrapped, &rt, &acc_ty, span);
            precomputed = Some(self.emit(InstrKind::BinOp(BinOp::Ne, res_acc, back), Type::int(32, true), span));
            aw = wrapped;
            bw = wrapped;
        } else {
            aw = self.convert(av, &at, &rt, span);
            bw = self.convert(bv, &bt, &rt, span);
            wrapped = match base {
                "sub" => self.emit(InstrKind::BinOp(BinOp::Sub, aw, bw), rt.clone(), span),
                "mul" => self.emit(InstrKind::BinOp(BinOp::Mul, aw, bw), rt.clone(), span),
                _ => self.emit(InstrKind::BinOp(BinOp::Add, aw, bw), rt.clone(), span),
            };
        }
        let overflow: ValueId = if let Some(ov) = precomputed { ov } else if base == "mul" {
            let bits = ty_bits(&rt, &self.model, self.structs());
            if bits <= 32 {
                let wty = Type::int(64, signed);
                let a64 = self.convert(aw, &rt, &wty, span);
                let b64 = self.convert(bw, &rt, &wty, span);
                let prod = self.emit(InstrKind::BinOp(BinOp::Mul, a64, b64), wty.clone(), span);
                let wext = self.convert(wrapped, &rt, &wty, span);
                self.emit(InstrKind::BinOp(BinOp::Ne, prod, wext), Type::int(32, true), span)
            } else {
                // guarded div check in blocks
                let zero = self.const_int(0, rt.clone(), span);
                let anez = self.emit(InstrKind::BinOp(BinOp::Ne, aw, zero), Type::int(32, true), span);
                let check_b = self.new_block(None);
                let zero_b = self.new_block(None);
                let merge_b = self.new_block(None);
                self.set_term(Terminator::CondBr { cond: anez, t: check_b, f: zero_b });
                self.switch_to_block(zero_b);
                let z0 = self.const_int(0, Type::int(32, true), span);
                let zend = self.builder.as_ref().unwrap().cur;
                self.br(merge_b);
                self.switch_to_block(check_b);
                let q = self.emit(InstrKind::BinOp(BinOp::Div, wrapped, aw), rt.clone(), span);
                let ov = self.emit(InstrKind::BinOp(BinOp::Ne, q, bw), Type::int(32, true), span);
                let cend = self.builder.as_ref().unwrap().cur;
                self.br(merge_b);
                self.switch_to_block(merge_b);
                self.emit(InstrKind::Phi { incoming: vec![(z0, zend), (ov, cend)] }, Type::int(32, true), span)
            }
        } else if signed {
            let zero = self.const_int(0, rt.clone(), span);
            let la = self.emit(InstrKind::BinOp(BinOp::Lt, aw, zero), Type::int(32, true), span);
            let zero2 = self.const_int(0, rt.clone(), span);
            let lb = self.emit(InstrKind::BinOp(BinOp::Lt, bw, zero2), Type::int(32, true), span);
            let zero3 = self.const_int(0, rt.clone(), span);
            let lr = self.emit(InstrKind::BinOp(BinOp::Lt, wrapped, zero3), Type::int(32, true), span);
            if base == "sub" {
                let d1 = self.emit(InstrKind::BinOp(BinOp::Ne, la, lb), Type::int(32, true), span);
                let d2 = self.emit(InstrKind::BinOp(BinOp::Ne, lr, la), Type::int(32, true), span);
                self.emit(InstrKind::BinOp(BinOp::BitAnd, d1, d2), Type::int(32, true), span)
            } else {
                let d1 = self.emit(InstrKind::BinOp(BinOp::Eq, la, lb), Type::int(32, true), span);
                let d2 = self.emit(InstrKind::BinOp(BinOp::Ne, lr, la), Type::int(32, true), span);
                self.emit(InstrKind::BinOp(BinOp::BitAnd, d1, d2), Type::int(32, true), span)
            }
        } else {
            let zero = self.const_int(0, rt.clone(), span);
            let _ = zero;
            if base == "sub" {
                self.emit(InstrKind::BinOp(BinOp::Lt, aw, bw), Type::int(32, true), span)
            } else {
                self.emit(InstrKind::BinOp(BinOp::Lt, wrapped, aw), Type::int(32, true), span)
            }
        };
        if !p_variant {
            // Third arg is the resultpointer expression (usually `&var`):
            // evaluate it as a value and store through it (eval_lvalue on
            // an Addr expr would alloca a throwaway temp instead).
            let (pv, pt) = self.eval_expr(&args[2]);
            let pointee = pt.pointee().cloned().unwrap_or_else(|| rt.clone());
            let cv = self.convert(wrapped, &rt, &pointee, span);
            self.store_val(pv, cv, &pointee, span);
        }
        (overflow, Type::int(32, true))
    }

    // ---------- atomics ----------

    fn order_from(&self, e: &Expr) -> AtomicOrder {
        match self.const_int_of(e) {
            Some(0) => AtomicOrder::Relaxed,
            Some(1) | Some(2) => AtomicOrder::Acquire,
            Some(3) => AtomicOrder::Release,
            Some(4) => AtomicOrder::AcqRel,
            _ => AtomicOrder::SeqCst,
        }
    }

    fn atomic_ptr_arg(&mut self, e: &Expr, span: Span) -> (ValueId, Type) {
        let (v, t) = self.eval_expr(e);
        let td = t.decay();
        let pointee = td.pointee().cloned().unwrap_or_else(|| Type::int(32, true));
        (v, pointee)
    }

    fn atomic_val_arg(&mut self, e: &Expr, pointee: &Type, span: Span) -> ValueId {
        let (v, t) = self.eval_expr(e);
        self.convert(v, &t, pointee, span)
    }

    fn atomic_builtin(&mut self, name: &str, args: &[Expr], span: Span) -> Option<(ValueId, Type)> {
        let is_sync = name.starts_with("__sync_");
        let base_full = if is_sync {
            name.strip_prefix("__sync_").unwrap_or(name)
        } else {
            name.strip_prefix("__atomic_").unwrap_or(name)
        };
        let order_of = |lw: &Self, idx: usize, default_seq: bool| -> AtomicOrder {
            let _ = default_seq;
            args.get(idx).map(|e| lw.order_from(e)).unwrap_or(AtomicOrder::SeqCst)
        };
        if is_sync {
            return self.sync_builtin_impl(base_full, args, span);
        }
        // __atomic_*
        let (base_name, is_n) = if let Some(b) = base_full.strip_suffix("_n") {
            (b, true)
        } else {
            (base_full, false)
        };
        match base_name {
            "load" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let order = if is_n { order_of(self, 1, true) } else { order_of(self, 2, true) };
                let loaded = self.emit(InstrKind::AtomicLoad { ptr: pv, order }, pt.clone(), span);
                if is_n {
                    Some((loaded, pt))
                } else {
                    let a1 = args.get(1)?;
                    let (rv, _) = self.eval_expr(a1);
                    self.store_val(rv, loaded, &pt, span);
                    Some((loaded, Type::void()))
                }
            }
            "store" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let order = if is_n { order_of(self, 2, true) } else { order_of(self, 2, true) };
                let val = if is_n {
                    self.atomic_val_arg(args.get(1)?, &pt, span)
                } else {
                    let (vv, _) = self.eval_expr(args.get(1)?);
                    self.load_val(vv, &pt, span).0
                };
                let v = self.emit(InstrKind::AtomicStore { ptr: pv, val, order }, pt.clone(), span);
                Some((v, Type::void()))
            }
            "exchange" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let order = if is_n { order_of(self, 2, true) } else { order_of(self, 2, true) };
                let val = if is_n {
                    self.atomic_val_arg(args.get(1)?, &pt, span)
                } else {
                    let (vv, _) = self.eval_expr(args.get(1)?);
                    self.load_val(vv, &pt, span).0
                };
                let v = self.emit(InstrKind::AtomicRmw { op: AtomicRmwOp::Xchg, ptr: pv, val, order }, pt.clone(), span);
                Some((v, pt))
            }
            "compare_exchange" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let (ev, _) = self.eval_expr(args.get(1)?);
                let desired = self.atomic_val_arg(args.get(2)?, &pt, span);
                let order = if args.len() > 4 {
                    order_of(self, 4, true)
                } else if args.len() > 2 {
                    order_of(self, 2, true)
                } else {
                    AtomicOrder::SeqCst
                };
                let v = self.emit(
                    InstrKind::AtomicCmpXchg { ptr: pv, expected_ptr: ev, new_val: desired, order },
                    Type::int(32, true),
                    span,
                );
                Some((v, Type::int(32, true)))
            }
            "thread_fence" | "signal_fence" => {
                let order = args.get(0).map(|e| self.order_from(e)).unwrap_or(AtomicOrder::SeqCst);
                let v = self.emit(InstrKind::Fence { order }, Type::void(), span);
                Some((v, Type::void()))
            }
            "always_lock_free" | "is_lock_free" => {
                let v = self.const_int(1, Type::int(32, true), span);
                Some((v, Type::int(32, true)))
            }
            "test_and_set" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let order = order_of(self, 1, true);
                let oc = self.const_int(1, Type::int(32, true), span);
                let one = self.convert(oc, &Type::int(32, true), &pt, span);
                let old = self.emit(InstrKind::AtomicRmw { op: AtomicRmwOp::Xchg, ptr: pv, val: one, order }, pt.clone(), span);
                Some((old, pt))
            }
            other => {
                // fetch forms
                let (rmw_op, new_val, bop) = parse_fetch(other)?;
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let order_idx = if is_n { 2 } else { 2 };
                let order = order_of(self, order_idx, true);
                // Both __atomic_fetch_op and __atomic_op_fetch (and _n forms) take
                // the operand by value; load_val here would dereference it.
                let mut val = self.atomic_val_arg(args.get(1)?, &pt, span);
                if pt.is_pointer() && matches!(rmw_op, AtomicRmwOp::Add | AtomicRmwOp::Sub) {
                    let elem = pt.pointee().cloned().unwrap_or_else(Type::void);
                    let vt = self.type_of_expr(args.get(1)?);
                    val = self.scale_index(val, &vt, &elem, span);
                }
                let old = self.emit(InstrKind::AtomicRmw { op: rmw_op, ptr: pv, val, order }, pt.clone(), span);
                if new_val {
                    if pt.is_pointer() && matches!(bop, BinOp::Add | BinOp::Sub) {
                        let r = self.emit(InstrKind::PtrAdd(old, val), pt.clone(), span);
                        // for Sub, val was scaled positive; adjust by negate via BinOp on ptr ints is wrong for ptr+neg handled below
                        if matches!(bop, BinOp::Sub) {
                            // old - val: ptrdiff via PtrAdd with negative
                            let zero = self.const_int(0, self.long_ty(), span);
                            let neg = self.emit(InstrKind::BinOp(BinOp::Sub, zero, val), self.long_ty(), span);
                            let r2 = self.emit(InstrKind::PtrAdd(old, neg), pt.clone(), span);
                            let _ = r;
                            Some((r2, pt))
                        } else {
                            Some((r, pt))
                        }
                    } else {
                        let r = self.emit(InstrKind::BinOp(bop, old, val), pt.clone(), span);
                        Some((r, pt))
                    }
                } else {
                    Some((old, pt))
                }
            }
        }
    }

    fn sync_builtin_impl(&mut self, base: &str, args: &[Expr], span: Span) -> Option<(ValueId, Type)> {
        match base {
            "synchronize" => {
                let v = self.emit(InstrKind::Fence { order: AtomicOrder::SeqCst }, Type::void(), span);
                Some((v, Type::void()))
            }
            "lock_release" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let zc = self.const_int(0, Type::int(32, true), span);
                let zero = self.convert(zc, &Type::int(32, true), &pt, span);
                let v = self.emit(InstrKind::AtomicStore { ptr: pv, val: zero, order: AtomicOrder::Release }, pt.clone(), span);
                Some((v, Type::void()))
            }
            "lock_test_and_set" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let val = self.atomic_val_arg(args.get(1)?, &pt, span);
                let v = self.emit(InstrKind::AtomicRmw { op: AtomicRmwOp::Xchg, ptr: pv, val, order: AtomicOrder::SeqCst }, pt.clone(), span);
                Some((v, pt))
            }
            "bool_compare_and_swap" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let expected = self.atomic_val_arg(args.get(1)?, &pt, span);
                let desired = self.atomic_val_arg(args.get(2)?, &pt, span);
                let tmp = self.alloca_temp(&pt, span);
                self.store_val(tmp, expected, &pt, span);
                let v = self.emit(
                    InstrKind::AtomicCmpXchg { ptr: pv, expected_ptr: tmp, new_val: desired, order: AtomicOrder::SeqCst },
                    Type::int(32, true),
                    span,
                );
                Some((v, Type::int(32, true)))
            }
            "val_compare_and_swap" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let expected = self.atomic_val_arg(args.get(1)?, &pt, span);
                let desired = self.atomic_val_arg(args.get(2)?, &pt, span);
                let tmp = self.alloca_temp(&pt, span);
                self.store_val(tmp, expected, &pt, span);
                let ok = self.emit(
                    InstrKind::AtomicCmpXchg { ptr: pv, expected_ptr: tmp, new_val: desired, order: AtomicOrder::SeqCst },
                    Type::int(32, true),
                    span,
                );
                let cur = self.load_val(tmp, &pt, span).0;
                let sel = self.emit(InstrKind::Select { cond: ok, a: expected, b: cur }, pt.clone(), span);
                Some((sel, pt))
            }
            other => {
                let (rmw_op, new_val, bop) = parse_sync_fetch(other)?;
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let mut val = self.atomic_val_arg(args.get(1)?, &pt, span);
                if pt.is_pointer() && matches!(rmw_op, AtomicRmwOp::Add | AtomicRmwOp::Sub) {
                    let elem = pt.pointee().cloned().unwrap_or_else(Type::void);
                    let vt = self.type_of_expr(args.get(1)?);
                    val = self.scale_index(val, &vt, &elem, span);
                }
                let old = self.emit(InstrKind::AtomicRmw { op: rmw_op, ptr: pv, val, order: AtomicOrder::SeqCst }, pt.clone(), span);
                if new_val {
                    if pt.is_pointer() && matches!(bop, BinOp::Add) {
                        let r = self.emit(InstrKind::PtrAdd(old, val), pt.clone(), span);
                        Some((r, pt))
                    } else if pt.is_pointer() && matches!(bop, BinOp::Sub) {
                        let zero = self.const_int(0, self.long_ty(), span);
                        let neg = self.emit(InstrKind::BinOp(BinOp::Sub, zero, val), self.long_ty(), span);
                        let r = self.emit(InstrKind::PtrAdd(old, neg), pt.clone(), span);
                        Some((r, pt))
                    } else {
                        let r = self.emit(InstrKind::BinOp(bop, old, val), pt.clone(), span);
                        Some((r, pt))
                    }
                } else {
                    Some((old, pt))
                }
            }
        }
    }

    // ---------- inline asm ----------

    fn eval_asm(&mut self, e: &Expr, span: Span) -> (ValueId, Type) {
        let (volatile_, goto_, template, outputs, inputs, clobbers, labels) = match &e.kind {
            ExprKind::Asm { volatile_, goto_, template, outputs, inputs, clobbers, labels } => {
                (*volatile_, *goto_, template.clone(), outputs.clone(), inputs.clone(), clobbers.clone(), labels.clone())
            }
            _ => unreachable!(),
        };
        // evaluate inputs (address for memory constraints, value otherwise)
        let mut input_entries: Vec<(String, Option<String>, ValueId)> = Vec::new();
        for inp in inputs.iter() {
            let c = &inp.constraint;
            // Codegen picks the first supported class in its priority order
            // (specific/float/xmm/gp before memory). A multi-alternative
            // constraint like "rm" therefore becomes a register operand and
            // needs the value, not the lvalue's address.
            let has_mem = c.chars().any(|ch| matches!(ch, 'm' | 'o' | 'V' | 's'));
            let has_other_class = c.chars().any(|ch| matches!(ch,
                'a' | 'b' | 'c' | 'd' | 'S' | 'D'
                | 'f' | 't' | 'u'
                | 'x' | 'v' | 'w'
                | 'r' | 'q' | 'l'
                | 'i' | 'n'
            ));
            let wants_addr = has_mem && !has_other_class;
            let v = if wants_addr && is_lvalue_kind(&inp.expr.kind) {
                self.eval_lvalue(&inp.expr).addr
            } else {
                self.eval_expr(&inp.expr).0
            };
            input_entries.push((inp.constraint.clone(), inp.name.clone(), v));
        }
        // output lvalues and temps
        let mut out_addrs: Vec<ValueId> = Vec::new();
        let mut out_tys: Vec<Type> = Vec::new();
        let mut temps: Vec<ValueId> = Vec::new();
        let mut augmented: Vec<(String, Option<String>, ValueId)> = Vec::new();
        for out in outputs.iter() {
            let oty = self.type_of_expr(&out.expr);
            let lv = self.eval_lvalue(&out.expr);
            // Pure memory outputs ("=m" etc.) address the lvalue directly,
            // like GCC: no temp copy-back (an empty asm must leave the
            // variable untouched, not overwrite it with temp garbage).
            let pure_mem = out.constraint.chars().all(|c| matches!(c, 'm' | 'o' | 'V' | 's' | '=' | '&' | '+'))
                && out.constraint.chars().any(|c| c == 'm' || c == 'o' || c == 'V');
            let tmp = if pure_mem { lv.addr } else { self.alloca_temp(&oty, span) };
            if out.constraint.contains('+') {
                let (cur, _) = self.load_lvalue(&lv, span);
                self.store_val(tmp, cur, &oty, span);
            }
            let mut cons = out.constraint.clone();
            if !cons.contains('m') {
                cons.push('m');
            }
            augmented.push((cons, None, tmp));
            out_addrs.push(lv.addr);
            out_tys.push(oty);
            temps.push(tmp);
        }
        let mut all_inputs = augmented;
        all_inputs.extend(input_entries);
        let outs: Vec<AsmOut> = outputs.iter().map(|o| AsmOut { constraint: o.constraint.clone(), name: o.name.clone() }).collect();
        // asm goto targets: resolve label names to blocks (pre-created at fn entry).
        let targets: Vec<(String, crate::ir::BlockId)> = labels.iter().map(|name| {
            let b = if let Some(&b) = self.labels.get(name) {
                b
            } else {
                let b = self.new_block(Some(name.clone()));
                self.labels.insert(name.clone(), b);
                b
            };
            (name.clone(), b)
        }).collect();
        let asm_id = self.emit(
            InstrKind::InlineAsm { template, outputs: outs, inputs: all_inputs, clobbers: clobbers.clone(), volatile_, targets },
            Type::void(),
            span,
        );
        for (i, oty) in out_tys.iter().enumerate() {
            if oty.is_array() || oty.is_void() || temps[i] == out_addrs[i] {
                continue;
            }
            let (v, _) = self.load_val(temps[i], oty, span);
            self.store_val(out_addrs[i], v, oty, span);
        }
        if goto_ {
            // asm goto never falls through in GCC semantics: the template jumps
            // to one of the %l targets. Terminate this block with a branch to a
            // fresh continuation block (reached only if the template falls
            // through); subsequent code is lowered there. Codegen emits the
            // template (with %l[i] substituted by target block labels) followed
            // by this branch, which is unreachable when the template jumps.
            let after_b = self.new_block(None);
            self.br(after_b);
            self.switch_to_block(after_b);
        }
        (asm_id, Type::void())
    }

    // ---------- runtime initializer stores ----------

    fn init_store(&mut self, addr: ValueId, ty: &Type, init: &Initializer, span: Span) {
        match init {
            Initializer::Expr(e) => {
                // integer array from string literal (char or wide/UTF)
                if let TypeKind::Array { elem, len } = &ty.kind {
                    let ne = norm_ty(elem, self.structs());
                    if ne.is_integer() || matches!(ne.kind, TypeKind::Enum(_)) {
                        if let ExprKind::StrLit { bytes, ty: sty } = &e.kind {
                            let label = self.string_label(bytes, sty);
                            let src = self.const_global(&label, 0, Type::ptr(Type::int(8, true)), span);
                            let esz = size_of(elem, &self.model, self.structs()).unwrap_or(1);
                            let total = match len {
                                ArrayLen::Const(n) => *n * esz,
                                _ => bytes.len(),
                            };
                            let total = size_of(ty, &self.model, self.structs()).unwrap_or(total);
                            if total > 0 {
                                self.emit_memset(addr, total as i128, span);
                            }
                            let n = total.min(bytes.len());
                            if n > 0 {
                                self.emit_memcpy(addr, src, n as i128, span);
                            }
                            return;
                        }
                    }
                }
                if let ExprKind::CompoundLit { ty: cty, init: cinit } = &e.kind {
                    if cty.unqualified() == ty.unqualified() {
                        self.init_store(addr, ty, cinit, span);
                        return;
                    }
                }
                if is_agg(ty) {
                    let et = self.type_of_expr(e);
                    if et.unqualified() != ty.unqualified() {
                        // Differently-typed aggregate/complex initializer:
                        // convert value-wise (e.g. double complex -> float complex).
                        let (v, vt) = self.eval_expr(e);
                        let cv = self.convert(v, &vt, ty, span);
                        self.store_val(addr, cv, ty, span);
                        return;
                    }
                    let src = self.eval_lvalue(e).addr;
                    if let Some(sz) = size_of(ty, &self.model, self.structs()) {
                        self.emit_memcpy(addr, src, sz as i128, span);
                    }
                    return;
                }
                if ty.is_array() {
                    if let Some(sz) = size_of(ty, &self.model, self.structs()) {
                        self.emit_memset(addr, sz as i128, span);
                    }
                    return;
                }
                let (v, t) = self.eval_expr(e);
                let cv = self.convert(v, &t, ty, span);
                self.store_val(addr, cv, ty, span);
            }
            Initializer::List(items) => {
                if !is_agg(ty) && !ty.is_array() {
                    if let Some(first) = items.iter().find(|it| it.path.is_empty()) {
                        self.init_store(addr, ty, &first.value, span);
                    }
                    return;
                }
                if let Some(sz) = size_of(ty, &self.model, self.structs()) {
                    if sz > 0 {
                        self.emit_memset(addr, sz as i128, span);
                    }
                }
                self.store_fill(addr, ty, items, span);
            }
        }
    }

    fn store_fill(&mut self, addr: ValueId, ty: &Type, items: &[crate::ast::InitItem], span: Span) {
        if self.complex_elem(ty).is_some() {
            let elem = self.complex_elem(ty).unwrap();
            let esz = size_of(&elem, &self.model, self.structs()).unwrap_or(0) as i64;
            let mut idx = 0usize;
            for item in items {
                if !item.path.is_empty() || idx >= 2 { continue; }
                let taddr = self.ptr_add_offset(addr, (idx as i64) * esz, Type::ptr(elem.clone()), span);
                self.init_store(taddr, &elem, &item.value, span);
                idx += 1;
            }
            return;
        }
        match &ty.kind {
            TypeKind::Array { elem, len } => {
                let elem = (**elem).clone();
                let esz = size_of(&elem, &self.model, self.structs()).unwrap_or(1);
                let known_n = match len {
                    ArrayLen::Const(n) => Some(*n),
                    _ => None,
                };
                let mut leaves: Vec<(Vec<Step>, Type)> = Vec::new();
                flatten_leaves(&elem, self.structs(), &self.model, Vec::new(), &mut leaves, 0);
                let elem_scalar = leaves.len() <= 1;
                let mut cursor = 0usize;
                let mut elide_elem: Option<usize> = None;
                let mut elide_leaf = 0usize;
                for item in items {
                    if !item.path.is_empty() {
                        if let Designator::Index(i) = item.path[0] {
                            let taddr = self.ptr_add_offset(addr, (i * esz) as i64, Type::ptr(elem.clone()), span);
                            let rest = designator_steps(&item.path[1..]);
                            self.store_at_path(taddr, &elem, &rest, &item.value, span);
                            cursor = i + 1;
                            elide_elem = None;
                            elide_leaf = 0;
                        }
                        continue;
                    }
                    match &item.value {
                        Initializer::List(_) => {
                            if known_n.map(|n| cursor < n).unwrap_or(true) {
                                let taddr = self.ptr_add_offset(addr, (cursor * esz) as i64, Type::ptr(elem.clone()), span);
                                self.init_store(taddr, &elem, &item.value, span);
                            }
                            cursor += 1;
                            elide_elem = None;
                            elide_leaf = 0;
                        }
                        Initializer::Expr(e) if matches!(elem.kind, TypeKind::Array { .. })
                            && matches!(e.kind, ExprKind::StrLit { .. } | ExprKind::CompoundLit { .. }) => {
                            // String/compound-literal initializes the whole subarray element.
                            if known_n.map(|n| cursor < n).unwrap_or(true) {
                                let taddr = self.ptr_add_offset(addr, (cursor * esz) as i64, Type::ptr(elem.clone()), span);
                                self.init_store(taddr, &elem, &item.value, span);
                            }
                            cursor += 1;
                            elide_elem = None;
                            elide_leaf = 0;
                        }
                        Initializer::Expr(e) if is_agg(&elem) && self.type_of_expr(e).unqualified() == elem.unqualified() => {
                            // Whole-element struct initializer (no brace elision).
                            if known_n.map(|n| cursor < n).unwrap_or(true) {
                                let taddr = self.ptr_add_offset(addr, (cursor * esz) as i64, Type::ptr(elem.clone()), span);
                                self.init_store(taddr, &elem, &item.value, span);
                            }
                            cursor += 1;
                            elide_elem = None;
                            elide_leaf = 0;
                        }
                        Initializer::Expr(_) => {
                            if elem_scalar {
                                if known_n.map(|n| cursor < n).unwrap_or(true) {
                                    let taddr = self.ptr_add_offset(addr, (cursor * esz) as i64, Type::ptr(elem.clone()), span);
                                    self.init_store(taddr, &elem, &item.value, span);
                                }
                                cursor += 1;
                            } else {
                                let idx = *elide_elem.get_or_insert(cursor);
                                if known_n.map(|n| idx < n).unwrap_or(true) {
                                    let base = self.ptr_add_offset(addr, (idx * esz) as i64, Type::ptr(elem.clone()), span);
                                    if elide_leaf < leaves.len() {
                                        let leaf_path = leaves[elide_leaf].0.clone();
                                        self.store_at_path(base, &elem, &leaf_path, &item.value, span);
                                        elide_leaf += 1;
                                        if let Initializer::Expr(e) = &item.value {
                                            if matches!(e.kind, ExprKind::StrLit { .. }) {
                                                if let Some(pl) = self.str_array_prefix_len(&elem, &leaf_path) {
                                                    let prefix: Vec<Step> = leaf_path[..pl].to_vec();
                                                    while elide_leaf < leaves.len() && leaves[elide_leaf].0.len() >= pl && leaves[elide_leaf].0[..pl] == prefix[..] {
                                                        elide_leaf += 1;
                                                    }
                                                }
                                            }
                                        }
                                    } else {
                                        elide_leaf += 1;
                                    }
                                }
                                if elide_leaf >= leaves.len() {
                                    cursor = idx + 1;
                                    elide_elem = None;
                                    elide_leaf = 0;
                                }
                            }
                        }
                    }
                }
            }
            TypeKind::Struct(id) => {
                let info = self.structs().structs.get(*id as usize).cloned();
                let fields = match info {
                    Some(inf) => inf.fields,
                    None => Vec::new(),
                };
                let mut leaves: Vec<(Vec<Step>, Type)> = Vec::new();
                flatten_leaves(ty, self.structs(), &self.model, Vec::new(), &mut leaves, 0);
                let mut leaf_cursor = 0usize;
                let mut field_cursor = 0usize;
                for item in items {
                    if !item.path.is_empty() {
                        let steps = designator_steps(&item.path);
                        self.store_at_path(addr, ty, &steps, &item.value, span);
                        if let Designator::Field(name) = &item.path[0] {
                            if let Some((_, path)) = struct_field_info(ty, name, self.structs()) {
                                let top = path[0];
                                // advance leaf cursor past this field's leaves
                                leaf_cursor = leaves
                                    .iter()
                                    .rposition(|(p, _)| p.first() == Some(&Step::FieldIdx(top)))
                                    .map(|x| x + 1)
                                    .unwrap_or(leaf_cursor);
                                field_cursor = top + 1;
                            }
                        }
                        continue;
                    }
                    match &item.value {
                        Initializer::List(_) => {
                            if field_cursor < fields.len() {
                                let f = &fields[field_cursor];
                                let taddr = self.ptr_add_offset(addr, f.offset as i64, Type::ptr(f.ty.clone()), span);
                                if f.bitfield.is_some() {
                                    // list for a bitfield field: store first scalar-ish via init_store on container is wrong; use store_at_path
                                    self.store_at_path(addr, ty, &[Step::FieldIdx(field_cursor)], &item.value, span);
                                } else {
                                    self.init_store(taddr, &f.ty, &item.value, span);
                                }
                                field_cursor += 1;
                                leaf_cursor = leaves
                                    .iter()
                                    .position(|(p, _)| p.first().map(|s| matches!(s, Step::FieldIdx(i) if *i >= field_cursor)).unwrap_or(false))
                                    .unwrap_or(leaves.len());
                            }
                        }
                        Initializer::Expr(e) => {
                            // A struct/union-valued item initializes the whole
                            // subobject at the current field (brace elision
                            // stops there), not a single scalar leaf.
                            let whole_field = if leaf_cursor < leaves.len() {
                                match &leaves[leaf_cursor].0.first() {
                                    Some(Step::FieldIdx(fi)) if *fi < fields.len() => {
                                        let fty = &fields[*fi].ty;
                                        let ety = self.type_of_expr(e);
                                        if is_agg(fty) && ety.unqualified() == fty.unqualified() {
                                            Some(*fi)
                                        } else { None }
                                    }
                                    _ => None,
                                }
                            } else { None };
                            if let Some(fi) = whole_field {
                                let f = &fields[fi];
                                let taddr = self.ptr_add_offset(addr, f.offset as i64, Type::ptr(f.ty.clone()), span);
                                if f.bitfield.is_some() {
                                    self.store_at_path(addr, ty, &[Step::FieldIdx(fi)], &item.value, span);
                                } else {
                                    self.init_store(taddr, &f.ty, &item.value, span);
                                }
                                leaf_cursor = leaves
                                    .iter()
                                    .position(|(p, _)| p.first().map(|s| matches!(s, Step::FieldIdx(i) if *i > fi)).unwrap_or(false))
                                    .unwrap_or(leaves.len());
                                field_cursor = fi + 1;
                                continue;
                            }
                            if leaf_cursor < leaves.len() {
                                let leaf_path = leaves[leaf_cursor].0.clone();
                                self.store_at_path(addr, ty, &leaf_path, &item.value, span);
                                leaf_cursor += 1;
                                if let Initializer::Expr(e) = &item.value {
                                    if matches!(e.kind, ExprKind::StrLit { .. }) {
                                        if let Some(pl) = self.str_array_prefix_len(ty, &leaf_path) {
                                            let prefix: Vec<Step> = leaf_path[..pl].to_vec();
                                            while leaf_cursor < leaves.len() && leaves[leaf_cursor].0.len() >= pl && leaves[leaf_cursor].0[..pl] == prefix[..] {
                                                leaf_cursor += 1;
                                            }
                                        }
                                    }
                                }
                                if let Some(Step::FieldIdx(fi)) = leaves.get(leaf_cursor).and_then(|l| l.0.first()) {
                                    field_cursor = *fi;
                                } else if leaf_cursor >= leaves.len() {
                                    field_cursor = fields.len();
                                } else if let Some(Step::FieldIdx(fi)) = leaf_path.first() {
                                    field_cursor = fi + 1;
                                }
                            }
                        }
                    }
                }
            }
            TypeKind::Union(id) => {
                let fields = self.structs().structs.get(*id as usize).map(|s| s.fields.clone()).unwrap_or_default();
                for item in items {
                    if !item.path.is_empty() {
                        let steps = designator_steps(&item.path);
                        self.store_at_path(addr, ty, &steps, &item.value, span);
                        break;
                    } else if let Some(f0) = fields.first() {
                        self.init_store(addr, &f0.ty, &item.value, span);
                        break;
                    }
                }
            }
            _ => {
                if let Some(first) = items.iter().find(|it| it.path.is_empty()) {
                    self.init_store(addr, ty, &first.value, span);
                }
            }
        }
    }

    /// Length of the path prefix naming a character array (the part a
    /// string literal initializes whole), if any along `path`.
    fn str_array_prefix_len(&self, root: &Type, path: &[Step]) -> Option<usize> {
        let mut cur_ty = root.clone();
        for (si, step) in path.iter().enumerate() {
            match step {
                Step::FieldIdx(fi) => {
                    if let TypeKind::Struct(id) | TypeKind::Union(id) = &cur_ty.kind {
                        if let Some(f) = self.structs().structs.get(*id as usize).and_then(|s| s.fields.get(*fi)) {
                            cur_ty = f.ty.clone();
                        }
                    }
                }
                Step::Index(_) => {
                    if let TypeKind::Array { elem, .. } = &cur_ty.kind {
                        cur_ty = (**elem).clone();
                    }
                }
                _ => {}
            }
            if let TypeKind::Array { elem, .. } = &cur_ty.kind {
                let ne = self.norm(elem);
                if ne.is_integer() {
                    return Some(si + 1);
                }
            }
        }
        None
    }

    fn store_at_path(&mut self, addr: ValueId, ty: &Type, steps: &[Step], init: &Initializer, span: Span) {
        // A string literal initializes a whole character array, not one leaf.
        if let Initializer::Expr(e) = init {
            if matches!(e.kind, ExprKind::StrLit { .. }) {
                if let TypeKind::Array { elem, .. } = &ty.kind {
                    let ne = self.norm(elem);
                    if ne.is_integer() {
                        self.init_store(addr, ty, init, span);
                        return;
                    }
                }
            }
        }
        if steps.is_empty() {
            self.init_store(addr, ty, init, span);
            return;
        }
        match &steps[0] {
            Step::Index(i) => {
                let elem = match &ty.kind {
                    TypeKind::Array { elem, .. } => (**elem).clone(),
                    _ => Type::int(32, true),
                };
                let esz = size_of(&elem, &self.model, self.structs()).unwrap_or(1);
                let taddr = self.ptr_add_offset(addr, (*i * esz) as i64, Type::ptr(elem.clone()), span);
                self.store_at_path(taddr, &elem, &steps[1..], init, span);
            }
            Step::FieldName(name) => {
                let (off, fty, bf) = field_byte_offset(ty, name, self.structs()).unwrap_or((0, Type::int(32, true), None));
                let taddr = self.ptr_add_offset(addr, off as i64, Type::ptr(fty.clone()), span);
                if steps.len() == 1 {
                    if let Some(bf) = bf {
                        match init {
                            Initializer::Expr(e) => {
                                let (v, t) = self.eval_expr(e);
                                self.store_bitfield(taddr, v, &t, &bf, span);
                            }
                            Initializer::List(items) => {
                                if let Some(first) = items.iter().find(|it| it.path.is_empty()) {
                                    if let Initializer::Expr(e) = &first.value {
                                        let (v, t) = self.eval_expr(e);
                                        self.store_bitfield(taddr, v, &t, &bf, span);
                                    }
                                }
                            }
                        }
                        return;
                    }
                }
                self.store_at_path(taddr, &fty, &steps[1..], init, span);
            }
            Step::FieldIdx(fi) => {
                let id = match &ty.kind {
                    TypeKind::Struct(id) | TypeKind::Union(id) => *id as usize,
                    _ => usize::MAX,
                };
                let field = self.structs().structs.get(id).and_then(|s| s.fields.get(*fi)).cloned();
                if let Some(f) = field {
                    let taddr = self.ptr_add_offset(addr, f.offset as i64, Type::ptr(f.ty.clone()), span);
                    if steps.len() == 1 {
                        if let Some(bf) = &f.bitfield {
                            match init {
                                Initializer::Expr(e) => {
                                    let (v, t) = self.eval_expr(e);
                                    self.store_bitfield(taddr, v, &t, bf, span);
                                }
                                Initializer::List(items) => {
                                    if let Some(first) = items.iter().find(|it| it.path.is_empty()) {
                                        if let Initializer::Expr(e) = &first.value {
                                            let (v, t) = self.eval_expr(e);
                                            self.store_bitfield(taddr, v, &t, bf, span);
                                        }
                                    }
                                }
                            }
                            return;
                        }
                    }
                    self.store_at_path(taddr, &f.ty, &steps[1..], init, span);
                }
            }
        }
    }

    // ---------- const evaluation for globals ----------

    fn zero_for(&self, ty: &Type) -> IrConst {
        match &ty.kind {
            TypeKind::Struct(id) => {
                if let Some(info) = self.structs().structs.get(*id as usize) {
                    IrConst::Struct(info.fields.iter().map(|f| self.zero_for(&f.ty)).collect())
                } else {
                    IrConst::Zero
                }
            }
            TypeKind::Union(id) => {
                // Struct form (like union_init_to_const returns) so that
                // set_path_into can place address constants (relocations)
                // into members instead of dropping them into Bytes zeros.
                if let Some(info) = self.structs().structs.get(*id as usize) {
                    IrConst::Struct(info.fields.iter().map(|f| self.zero_for(&f.ty)).collect())
                } else {
                    IrConst::Zero
                }
            }
            TypeKind::Array { elem, len } => {
                if let ArrayLen::Const(n) = len {
                    let total = size_of(ty, &self.model, self.structs()).unwrap_or(0);
                    if total > 16_000_000 {
                        return IrConst::Bytes(vec![0u8; total]);
                    }
                    IrConst::Array((0..*n).map(|_| self.zero_for(elem)).collect())
                } else {
                    IrConst::Array(Vec::new())
                }
            }
            _ => IrConst::Zero,
        }
    }

    fn const_to_bytes(&self, ty: &Type, c: &IrConst) -> Vec<u8> {
        let size = size_of(ty, &self.model, self.structs()).unwrap_or(0);
        match c {
            IrConst::Zero => vec![0u8; size],
            IrConst::Int(v) => int_le_bytes(*v as u128, size),
            IrConst::Float(f) => {
                let mut b = match &self.norm(ty).kind {
                    TypeKind::Float { bits: 32 } => (*f as f32).to_le_bytes().to_vec(),
                    TypeKind::Float { bits: 80 } => crate::codegen::f64_to_x80(*f).to_vec(),
                    _ => f.to_le_bytes().to_vec(),
                };
                b.resize(size, 0);
                b.truncate(size);
                b
            }
            IrConst::Bytes(b) => {
                let mut v = b.clone();
                v.resize(size, 0);
                v.truncate(size);
                v
            }
            IrConst::Global(..) | IrConst::BlockAddr(..) => vec![0u8; size],
            IrConst::Array(elems) => {
                let mut buf = vec![0u8; size];
                if let TypeKind::Array { elem, .. } = &ty.kind {
                    let esz = size_of(elem, &self.model, self.structs()).unwrap_or(0);
                    for (i, e) in elems.iter().enumerate() {
                        let b = self.const_to_bytes(elem, e);
                        pack_into(&mut buf, i * esz, &b);
                    }
                }
                buf
            }
            IrConst::Struct(vals) => {
                let mut buf = vec![0u8; size];
                let id = match &ty.kind {
                    TypeKind::Struct(id) | TypeKind::Union(id) => *id as usize,
                    _ => return buf,
                };
                // Union: only the chosen (first nonzero) field's bytes count;
                // packing every field at offset 0 would let zero fields
                // clobber the chosen one.
                if matches!(ty.kind, TypeKind::Union(_)) {
                    if let Some(info) = self.structs().structs.get(id) {
                        fn is_zero_c(c: &IrConst) -> bool {
                            match c {
                                IrConst::Zero => true,
                                IrConst::Int(v) => *v == 0,
                                IrConst::Float(f) => *f == 0.0,
                                IrConst::Bytes(b) => b.iter().all(|x| *x == 0),
                                IrConst::Array(a) => a.iter().all(is_zero_c),
                                IrConst::Struct(a) => a.iter().all(is_zero_c),
                                _ => false,
                            }
                        }
                        for (f, v) in info.fields.iter().zip(vals.iter()) {
                            if !is_zero_c(v) {
                                let b = self.const_to_bytes(&f.ty, v);
                                pack_into(&mut buf, 0, &b);
                                break;
                            }
                        }
                    }
                    return buf;
                }
                if let Some(info) = self.structs().structs.get(id) {
                    for (f, v) in info.fields.iter().zip(vals.iter()) {
                        if let Some(bf) = &f.bitfield {
                            let iv = match v {
                                IrConst::Int(x) => *x as u128,
                                _ => 0,
                            };
                            let width = bf.width;
                            let masked = if width >= 128 { iv } else { iv & ((1u128 << width) - 1) };
                            let shifted = masked << bf.bit_offset;
                            for k in 0..bf.container_size {
                                let byte = ((shifted >> (8 * k)) & 0xff) as u8;
                                if bf.container_offset + k < buf.len() {
                                    buf[bf.container_offset + k] |= byte;
                                }
                            }
                        } else {
                            let b = self.const_to_bytes(&f.ty, v);
                            pack_into(&mut buf, f.offset, &b);
                        }
                    }
                }
                buf
            }
        }
    }

    fn set_path_into(&mut self, node: &mut IrConst, ty: &Type, steps: &[Step], init: &Initializer) {
        // A string literal initializes a whole character array, not one leaf.
        if let Initializer::Expr(e) = init {
            if matches!(e.kind, ExprKind::StrLit { .. }) {
                if let TypeKind::Array { elem, .. } = &ty.kind {
                    let ne = self.norm(elem);
                    if ne.is_integer() {
                        *node = self.init_to_const(ty, init);
                        return;
                    }
                }
            }
        }
        if steps.is_empty() {
            *node = self.init_to_const(ty, init);
            return;
        }
        match &steps[0] {
            Step::FieldName(name) => {
                if let Some((_, path)) = struct_field_info(ty, name, self.structs()) {
                    let mut new_steps: Vec<Step> = path.iter().map(|i| Step::FieldIdx(*i)).collect();
                    new_steps.extend(steps[1..].iter().cloned());
                    self.set_path_into(node, ty, &new_steps, init);
                }
            }
            Step::FieldIdx(fi) => {
                let id = match &ty.kind {
                    TypeKind::Struct(id) | TypeKind::Union(id) => *id as usize,
                    _ => return,
                };
                let field = match self.structs().structs.get(id).and_then(|s| s.fields.get(*fi)) {
                    Some(f) => f.clone(),
                    None => return,
                };
                match node {
                    IrConst::Struct(vals) => {
                        while vals.len() <= *fi {
                            vals.push(self.zero_for(&field.ty));
                        }
                        let sub_ty = field.ty.clone();
                        self.set_path_into(&mut vals[*fi], &sub_ty, &steps[1..], init);
                    }
                    IrConst::Bytes(buf) => {
                        if steps.len() == 1 {
                            let c = self.init_to_const(&field.ty, init);
                            if let Some(bf) = &field.bitfield {
                                let iv = match &c {
                                    IrConst::Int(x) => *x as u128,
                                    _ => 0,
                                };
                                let masked = if bf.width >= 128 { iv } else { iv & ((1u128 << bf.width) - 1) };
                                let shifted = masked << bf.bit_offset;
                                for k in 0..bf.container_size {
                                    let byte = ((shifted >> (8 * k)) & 0xff) as u8;
                                    if bf.container_offset + k < buf.len() {
                                        buf[bf.container_offset + k] |= byte;
                                    }
                                }
                            } else {
                                let b = self.const_to_bytes(&field.ty, &c);
                                pack_into(buf, field.offset, &b);
                            }
                        } else {
                            let mut sub = self.zero_for(&field.ty);
                            let sub_ty = field.ty.clone();
                            self.set_path_into(&mut sub, &sub_ty, &steps[1..], init);
                            let b = self.const_to_bytes(&field.ty, &sub);
                            pack_into(buf, field.offset, &b);
                        }
                    }
                    IrConst::Zero => {
                        let mut sub = self.zero_for(ty);
                        let tyc = ty.clone();
                        self.set_path_into(&mut sub, &tyc, steps, init);
                        *node = sub;
                    }
                    _ => {}
                }
            }
            Step::Index(i) => {
                let elem_ty = match &ty.kind {
                    TypeKind::Array { elem, .. } => (**elem).clone(),
                    _ => Type::int(32, true),
                };
                match node {
                    IrConst::Array(vals) => {
                        while vals.len() <= *i {
                            vals.push(self.zero_for(&elem_ty));
                        }
                        self.set_path_into(&mut vals[*i], &elem_ty, &steps[1..], init);
                    }
                    IrConst::Bytes(buf) => {
                        let esz = size_of(&elem_ty, &self.model, self.structs()).unwrap_or(1);
                        if steps.len() == 1 {
                            let c = self.init_to_const(&elem_ty, init);
                            let b = self.const_to_bytes(&elem_ty, &c);
                            pack_into(buf, i * esz, &b);
                        } else {
                            let mut sub = self.zero_for(&elem_ty);
                            self.set_path_into(&mut sub, &elem_ty, &steps[1..], init);
                            let b = self.const_to_bytes(&elem_ty, &sub);
                            pack_into(buf, i * esz, &b);
                        }
                    }
                    IrConst::Zero => {
                        let mut sub = self.zero_for(ty);
                        let tyc = ty.clone();
                        self.set_path_into(&mut sub, &tyc, steps, init);
                        *node = sub;
                    }
                    _ => {}
                }
            }
        }
    }

    fn trunc_to(&self, v: i128, ty: &Type) -> i128 {
        let nt = self.norm(ty);
        if matches!(nt.kind, TypeKind::Bool) {
            return if v != 0 { 1 } else { 0 };
        }
        let bits = ty_bits(&nt, &self.model, self.structs());
        crate::ast::truncate_int(v as u128, bits, nt.is_signed_int()) as i128
    }

    fn convert_const(&self, c: IrConst, to: &Type) -> IrConst {
        let nt = self.norm(to);
        match c {
            IrConst::Int(v) => {
                if nt.is_float() {
                    IrConst::Float(v as f64)
                } else if nt.is_integer() {
                    IrConst::Int(self.trunc_to(v, &nt))
                } else {
                    IrConst::Int(v)
                }
            }
            IrConst::Float(f) => {
                if nt.is_float() {
                    IrConst::Float(f)
                } else if nt.is_integer() {
                    IrConst::Int(self.trunc_to(f as i128, &nt))
                } else {
                    IrConst::Float(f)
                }
            }
            IrConst::Zero => {
                if nt.is_float() {
                    IrConst::Float(0.0)
                } else {
                    IrConst::Int(0)
                }
            }
            IrConst::Struct(vals) if !matches!(nt.kind, TypeKind::Struct(_) | TypeKind::Union(_) | TypeKind::Array { .. }) => {
                // Complex (or aggregate) constant cast to scalar: real part.
                match vals.into_iter().next() {
                    Some(first) => self.convert_const(first, to),
                    None => IrConst::Zero,
                }
            }
            other => other,
        }
    }

    fn addr_const(&mut self, e: &Expr) -> Option<(String, i64)> {
        match &e.kind {
            ExprKind::Ident(name) => {
                if let Some(sym) = self.symbols.get(name) {
                    return Some((sym.emitted.clone(), 0));
                }
                None
            }
            ExprKind::StrLit { bytes, ty } => {
                let label = self.string_label(bytes, ty);
                Some((label, 0))
            }
            ExprKind::Unary { op: UnOp::Addr, expr } => self.addr_const(expr),
            ExprKind::Unary { op: UnOp::Deref, expr } => self.addr_const(expr),
            ExprKind::Cast { expr, .. } => self.addr_const(expr),
            ExprKind::Index { base, idx } => {
                let (sym, off) = self.addr_const(base)?;
                let iv = self.const_int_of(idx)?;
                let bt = self.type_of_expr(base);
                let elem = match &self.type_of_expr(base).decay().kind {
                    TypeKind::Pointer(p) => (**p).clone(),
                    _ => match &bt.kind {
                        TypeKind::Array { elem, .. } => (**elem).clone(),
                        _ => Type::int(32, true),
                    },
                };
                let esz = size_of(&elem, &self.model, self.structs()).unwrap_or(1) as i64;
                Some((sym, off + iv as i64 * esz))
            }
            ExprKind::Member { obj, field, arrow } => {
                let (sym, off) = self.addr_const(obj)?;
                let bt = self.type_of_expr(obj);
                let base_ty = if *arrow {
                    match &bt.kind {
                        TypeKind::Pointer(_) => bt.pointee().cloned().unwrap_or_else(|| Type::int(32, true)),
                        TypeKind::Array { elem, .. } => (**elem).clone(),
                        _ => bt.clone(),
                    }
                } else {
                    bt.clone()
                };
                let (foff, _, _) = field_byte_offset(&base_ty, field, self.structs())?;
                Some((sym, off + foff as i64))
            }
            ExprKind::CompoundLit { ty, init } => {
                // Static-context compound literal: materialize as a static
                // global (its storage duration here is static).
                let label = format!(".L.comp.{}.{}", e.span.file, self.static_counter);
                self.static_counter += 1;
                let c = self.init_to_const(ty, init);
                self.out.globals.push(IrGlobal {
                    name: label.clone(),
                    ty: ty.clone(),
                    is_static: true,
                    weak: false,
                    common: false,
                    is_thread_local: false,
                    section: None,
                    init: Some(c),
                    alias: None,
                    used: false,
                    align_override: ty.align_override,
                });
                Some((label, 0))
            }
            ExprKind::Binary { op, lhs, rhs } => match op {
                BinOp::Add => {
                    if let Some((sym, off)) = self.addr_const(lhs) {
                        let iv = self.const_int_of(rhs)?;
                        let lt = self.type_of_expr(lhs);
                        let esz = match &lt.decay().kind {
                            TypeKind::Pointer(p) => size_of(p, &self.model, self.structs()).unwrap_or(1) as i64,
                            TypeKind::Array { elem, .. } => size_of(elem, &self.model, self.structs()).unwrap_or(1) as i64,
                            _ => 1,
                        };
                        return Some((sym, off + iv as i64 * esz));
                    }
                    if let Some((sym, off)) = self.addr_const(rhs) {
                        let iv = self.const_int_of(lhs)?;
                        let rt = self.type_of_expr(rhs);
                        let esz = match &rt.decay().kind {
                            TypeKind::Pointer(p) => size_of(p, &self.model, self.structs()).unwrap_or(1) as i64,
                            TypeKind::Array { elem, .. } => size_of(elem, &self.model, self.structs()).unwrap_or(1) as i64,
                            _ => 1,
                        };
                        return Some((sym, off + iv as i64 * esz));
                    }
                    None
                }
                BinOp::Sub => {
                    let (sym, off) = self.addr_const(lhs)?;
                    let iv = self.const_int_of(rhs)?;
                    let lt = self.type_of_expr(lhs);
                    let esz = match &lt.decay().kind {
                        TypeKind::Pointer(p) => size_of(p, &self.model, self.structs()).unwrap_or(1) as i64,
                        TypeKind::Array { elem, .. } => size_of(elem, &self.model, self.structs()).unwrap_or(1) as i64,
                        _ => 1,
                    };
                    Some((sym, off - iv as i64 * esz))
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn const_complex_parts(&mut self, e: &Expr) -> Option<ComplexParts> {
        match &e.kind {
            ExprKind::Binary { op, lhs, rhs } => {
                let lp = self.const_complex_parts(lhs)?;
                let rp = self.const_complex_parts(rhs)?;
                Some(combine_complex_parts(&lp, &rp, *op))
            }
            ExprKind::Unary { op: UnOp::Neg, expr } => {
                let p = self.const_complex_parts(expr)?;
                Some(p.neg())
            }
            ExprKind::Unary { op: UnOp::Pos, expr } => self.const_complex_parts(expr),
            ExprKind::Cast { ty, expr } => {
                let inner_ty = self.type_of_expr(expr);
                if self.complex_elem(&inner_ty).is_some() {
                    let p = self.const_complex_parts(expr)?;
                    let target_elem = self.complex_elem(ty).or_else(|| if ty.is_scalar() { Some(ty.clone()) } else { None })?;
                    Some(p.convert_to(&target_elem))
                } else {
                    // scalar -> complex (imag 0) or scalar value
                    let elem = self.complex_elem(ty).unwrap_or_else(|| ty.clone());
                    if elem.is_float() {
                        let v = self.const_float_of(expr)?;
                        Some(ComplexParts::F(v, 0.0))
                    } else {
                        let v = self.const_int_of(expr)?;
                        Some(ComplexParts::I(v, 0))
                    }
                }
            }
            ExprKind::CompoundLit { ty, init } => {
                self.complex_elem(ty)?;
                let c = self.init_to_const(ty, init);
                if let IrConst::Struct(vals) = &c {
                    if vals.len() >= 2 {
                        let tof = |v: &IrConst| -> Option<ComplexParts> {
                            match v {
                                IrConst::Float(f) => Some(ComplexParts::F(*f, 0.0)),
                                IrConst::Int(i) => Some(ComplexParts::I(*i, 0)),
                                _ => None,
                            }
                        };
                        let a = tof(&vals[0])?;
                        let b = tof(&vals[1])?;
                        return Some(match (a, b) {
                            (ComplexParts::F(x, _), ComplexParts::F(y, _)) => ComplexParts::F(x, y),
                            (ComplexParts::I(x, _), ComplexParts::I(y, _)) => ComplexParts::I(x, y),
                            (ComplexParts::F(x, _), ComplexParts::I(y, _)) => ComplexParts::F(x, y as f64),
                            (ComplexParts::I(x, _), ComplexParts::F(y, _)) => ComplexParts::F(x as f64, y),
                        });
                    }
                }
                None
            }
            ExprKind::Member { obj, field, .. } => {
                if field == "__rcc_real" || field == "__rcc_imag" {
                    let p = self.const_complex_parts(obj)?;
                    Some(if field == "__rcc_real" { p.real_only() } else { p.imag_only() })
                } else {
                    None
                }
            }
            ExprKind::Ternary { cond, then_e, else_e, .. } => {
                let c = self.const_int_of(cond)?;
                if c != 0 { self.const_complex_parts(then_e) } else { self.const_complex_parts(else_e) }
            }
            _ => {
                if let Some(f) = self.const_float_of(e) {
                    Some(ComplexParts::F(f, 0.0))
                } else if let Some(i) = self.const_int_of(e) {
                    Some(ComplexParts::I(i, 0))
                } else {
                    None
                }
            }
        }
    }

    fn complex_parts_to_const(&mut self, p: &ComplexParts, elem: &Type) -> IrConst {
        let (re_c, im_c) = p.pair();
        let re = self.convert_const(re_c, elem);
        let im = self.convert_const(im_c, elem);
        IrConst::Struct(vec![re, im])
    }

    fn const_eval_expr(&mut self, e: &Expr, expected: Option<&Type>) -> IrConst {
        // Constant complex arithmetic (static initializers).
        if let Some(elem) = self.complex_elem(&self.type_of_expr(e)) {
            if let Some(parts) = self.const_complex_parts(e) {
                return self.complex_parts_to_const(&parts, &elem);
            }
        }
        // pointer-valued address constants first (also integer casts of
        // addresses, e.g. `.address = (unsigned long)idt_table`).
        let allow_addr = expected.map(|t| t.is_pointer() || t.is_integer()).unwrap_or(true);
        if allow_addr {
            if let ExprKind::StrLit { bytes, ty } = &e.kind {
                let label = self.string_label(bytes, ty);
                return IrConst::Global(label, 0);
            }
            if let Some((sym, off)) = self.addr_const(e) {
                // only treat as address-of when the expr is an address form, not a plain variable value;
                // array/function identifiers decay to their address and are address constants.
                let ident_addr = match &e.kind {
                    ExprKind::Ident(n) => {
                        self.symbols.get(n).map(|s| s.is_func).unwrap_or(false)
                            || matches!(self.type_of_expr(e).kind, TypeKind::Array { .. } | TypeKind::Func { .. })
                    }
                    _ => false,
                };
                if !matches!(e.kind, ExprKind::Ident(_)) || ident_addr {
                    return IrConst::Global(sym, off);
                }
            }
        }
        match &e.kind {
            ExprKind::Num { ty, uval, fval } => {
                let exp_float = expected.map(|t| t.is_float()).unwrap_or(false);
                if ty.is_float() || exp_float {
                    if ty.is_float() {
                        let v = if matches!(ty.kind, TypeKind::Float { bits: 32 }) { (*fval as f32) as f64 } else { *fval };
                        return IrConst::Float(v);
                    }
                    return IrConst::Float(*uval as i128 as f64);
                }
                let v = *uval as i128;
                match expected {
                    Some(et) => IrConst::Int(self.trunc_to(v, et)),
                    None => IrConst::Int(v),
                }
            }
            ExprKind::StrLit { bytes, .. } => IrConst::Bytes(bytes.clone()),
            ExprKind::LabelAddr(name) => {
                if !self.cur_fn_name.is_empty() {
                    if !self.goto_labels.contains(name) {
                        self.goto_labels.push(name.clone());
                    }
                    IrConst::BlockAddr(self.cur_fn_name.clone(), name.clone())
                } else {
                    IrConst::Zero
                }
            }
            ExprKind::Ident(name) => {
                if let Some(ev) = self.enum_const(name) {
                    return match expected {
                        Some(et) => IrConst::Int(self.trunc_to(ev, et)),
                        None => IrConst::Int(ev),
                    };
                }
                if let Some(sym) = self.symbols.get(name) {
                    if sym.is_func {
                        return IrConst::Global(sym.emitted.clone(), 0);
                    }
                }
                IrConst::Zero
            }
            ExprKind::Cast { ty, expr } => {
                let inner = self.const_eval_expr(expr, Some(ty));
                self.convert_const(inner, ty)
            }
            ExprKind::Unary { op: UnOp::Addr, .. } => match self.addr_const(e) {
                Some((sym, off)) => IrConst::Global(sym, off),
                None => IrConst::Zero,
            },
            ExprKind::CompoundLit { ty, init } => self.init_to_const(ty, init),
            ExprKind::Ternary { cond, then_e, else_e, .. } => {
                if let Some(c) = self.const_int_of(cond) {
                    let chosen = if c != 0 { then_e } else { else_e };
                    return self.const_eval_expr(chosen, expected);
                }
                IrConst::Zero
            }
            ExprKind::Comma { rhs, .. } => self.const_eval_expr(rhs, expected),
            ExprKind::Generic { controlling, assoc, fallback } => {
                let chosen = {
                    let ct = self.type_of_expr(controlling).decay();
                    let mut found: Option<&Expr> = None;
                    for (ot, ex) in assoc {
                        if let Some(ot) = ot {
                            if types_compatible(&ct, ot, self.structs(), &self.model) {
                                found = Some(ex);
                                break;
                            }
                        }
                    }
                    if found.is_none() {
                        for (ot, ex) in assoc {
                            if ot.is_none() {
                                found = Some(ex);
                                break;
                            }
                        }
                    }
                    found.unwrap_or(fallback)
                };
                let chosen = chosen.clone();
                self.const_eval_expr(&chosen, expected)
            }
            ExprKind::Binary { op, .. } => {
                // pointer arithmetic on address constants
                if matches!(op, BinOp::Add | BinOp::Sub) {
                    if let ExprKind::Binary { lhs, rhs, .. } = &e.kind {
                        if let Some((sym, off)) = self.addr_const(lhs) {
                            if let Some(iv) = self.const_int_of(rhs) {
                                let allow = expected.map(|t| t.is_pointer() || t.is_integer()).unwrap_or(true);
                                if allow {
                                    let lt = self.type_of_expr(lhs);
                                    let esz = match &lt.decay().kind {
                                        TypeKind::Pointer(p) => size_of(p, &self.model, self.structs()).unwrap_or(1) as i64,
                                        TypeKind::Array { elem, .. } => size_of(elem, &self.model, self.structs()).unwrap_or(1) as i64,
                                        _ => 1,
                                    };
                                    let d = iv as i64 * esz;
                                    return IrConst::Global(sym, if matches!(op, BinOp::Add) { off + d } else { off - d });
                                }
                            }
                        }
                    }
                }
                // Float-typed expressions must fold as floats, never via the
                // integer evaluator (which would truncate operands to i128).
                if self.type_of_expr(e).is_float() {
                    return match self.const_float_of(e) {
                        Some(f) => IrConst::Float(f),
                        None => IrConst::Zero,
                    };
                }
                if let Some(v) = self.const_int_of(e) {
                    if expected.map(|t| t.is_float()).unwrap_or(false) {
                        return IrConst::Float(v as f64);
                    }
                    return match expected {
                        Some(et) => IrConst::Int(self.trunc_to(v, et)),
                        None => IrConst::Int(v),
                    };
                }
                if let Some(f) = self.const_float_of(e) {
                    return IrConst::Float(f);
                }
                IrConst::Zero
            }
            _ => {
                if self.type_of_expr(e).is_float() {
                    if let Some(f) = self.const_float_of(e) {
                        return IrConst::Float(f);
                    }
                    if !matches!(e.kind, ExprKind::Unary { op: UnOp::Addr, .. }) {
                        return IrConst::Zero;
                    }
                }
                if let Some(v) = self.const_int_of(e) {
                    if expected.map(|t| t.is_float()).unwrap_or(false) {
                        return IrConst::Float(v as f64);
                    }
                    return match expected {
                        Some(et) => IrConst::Int(self.trunc_to(v, et)),
                        None => IrConst::Int(v),
                    };
                }
                if let Some(f) = self.const_float_of(e) {
                    return IrConst::Float(f);
                }
                if matches!(e.kind, ExprKind::Unary { op: UnOp::Addr, .. }) {
                    if let Some((sym, off)) = self.addr_const(e) {
                        return IrConst::Global(sym, off);
                    }
                }
                IrConst::Zero
            }
        }
    }

    fn init_to_const(&mut self, ty: &Type, init: &Initializer) -> IrConst {
        // integer array from string literal (char or wide/UTF strings)
        if let TypeKind::Array { elem, len } = &ty.kind {
            let ne = self.norm(elem);
            if ne.is_integer() || matches!(ne.kind, TypeKind::Enum(_)) {
                if let Initializer::Expr(e) = init {
                    if let ExprKind::StrLit { bytes, .. } = &e.kind {
                        let esz = size_of(elem, &self.model, self.structs()).unwrap_or(1);
                        let total = match len {
                            ArrayLen::Const(n) => *n * esz,
                            _ => bytes.len(),
                        };
                        let mut b = vec![0u8; total];
                        let take = total.min(bytes.len());
                        b[..take].copy_from_slice(&bytes[..take]);
                        return IrConst::Bytes(b);
                    }
                }
            }
        }
        match &ty.kind {
            TypeKind::Union(id) => self.union_init_to_const(ty, *id, init),
            TypeKind::Struct(_) => {
                let c = self.fill_struct_const(ty, init);
                if has_bitfield(ty, self.structs(), 0) && !contains_global(&c) {
                    IrConst::Bytes(self.const_to_bytes(ty, &c))
                } else {
                    c
                }
            }
            TypeKind::Array { elem, len } => self.fill_array_const(ty, elem, len.clone(), init),
            _ => match init {
                Initializer::Expr(e) => self.const_eval_expr(e, Some(ty)),
                Initializer::List(items) => {
                    for it in items {
                        if it.path.is_empty() {
                            return self.init_to_const(ty, &it.value);
                        }
                    }
                    IrConst::Zero
                }
            },
        }
    }

    fn union_init_to_const(&mut self, ty: &Type, id: u32, init: &Initializer) -> IrConst {
        let fields: Vec<Field> = self
            .structs()
            .structs
            .get(id as usize)
            .map(|s| s.fields.clone())
            .unwrap_or_default();
        let size = size_of(ty, &self.model, self.structs()).unwrap_or(0);
        match init {
            Initializer::Expr(e) => {
                if let ExprKind::CompoundLit { ty: cty, init: cinit } = &e.kind {
                    if cty.unqualified() == ty.unqualified() {
                        return self.init_to_const(ty, cinit);
                    }
                }
                let f0 = fields.first().map(|f| f.ty.clone()).unwrap_or_else(|| Type::int(32, true));
                let c = self.init_to_const(&f0, init);
                if contains_global(&c) {
                    let mut vals: Vec<IrConst> = fields.iter().map(|f| self.zero_for(&f.ty)).collect();
                    if !vals.is_empty() {
                        vals[0] = c;
                    }
                    return IrConst::Struct(vals);
                }
                let mut buf = vec![0u8; size];
                let b = self.const_to_bytes(&f0, &c);
                pack_into(&mut buf, 0, &b);
                IrConst::Bytes(buf)
            }
            Initializer::List(items) => {
                // designated?
                let mut result: Option<IrConst> = None;
                for it in items {
                    if !it.path.is_empty() {
                        let steps = designator_steps(&it.path);
                        // Build a Struct form first so relocation-bearing values
                        // (function/global addresses) survive set_path_into; a
                        // Bytes buffer would silently turn them into zeros.
                        let mut snode = self.zero_for(ty);
                        self.set_path_into(&mut snode, ty, &steps, &it.value);
                        if contains_global(&snode) {
                            result = Some(snode);
                        } else {
                            result = Some(IrConst::Bytes(self.const_to_bytes(ty, &snode)));
                        }
                        break;
                    }
                }
                if let Some(r) = result {
                    return r;
                }
                if let Some(first) = items.first() {
                    let f0 = fields.first().map(|f| f.ty.clone()).unwrap_or_else(|| Type::int(32, true));
                    let c = self.init_to_const(&f0, &first.value);
                    if contains_global(&c) {
                        let mut vals: Vec<IrConst> = fields.iter().map(|f| self.zero_for(&f.ty)).collect();
                        if !vals.is_empty() {
                            vals[0] = c;
                        }
                        return IrConst::Struct(vals);
                    }
                    let mut buf = vec![0u8; size];
                    let b = self.const_to_bytes(&f0, &c);
                    pack_into(&mut buf, 0, &b);
                    return IrConst::Bytes(buf);
                }
                IrConst::Bytes(vec![0u8; size])
            }
        }
    }

    fn field_index_of(&self, ty: &Type, name: &str) -> Option<(usize, Vec<usize>)> {
        let (f, path) = struct_field_info(ty, name, self.structs())?;
        let _ = f;
        Some((path[0], path))
    }

    fn fill_array_const(&mut self, ty: &Type, elem: &Type, len: ArrayLen, init: &Initializer) -> IrConst {
        let known_n = match &len {
            ArrayLen::Const(n) => Some(*n),
            _ => None,
        };
        match init {
            Initializer::Expr(e) => {
                if let ExprKind::CompoundLit { init: cinit, .. } = &e.kind {
                    return self.fill_array_const(ty, elem, len, cinit);
                }
                let n = known_n.unwrap_or(0);
                IrConst::Array((0..n).map(|_| self.zero_for(elem)).collect())
            }
            Initializer::List(items) => {
                let mut leaves: Vec<(Vec<Step>, Type)> = Vec::new();
                flatten_leaves(elem, self.structs(), &self.model, Vec::new(), &mut leaves, 0);
                let elem_scalar = leaves.len() <= 1 && !is_agg(elem);
                let mut elems: Vec<IrConst> = Vec::new();
                let mut ensure = |elems: &mut Vec<IrConst>, i: usize, lw: &Lowerer| {
                    while elems.len() <= i {
                        elems.push(lw.zero_for(elem));
                    }
                };
                let mut cursor = 0usize;
                let mut elide_elem: Option<usize> = None;
                let mut elide_leaf = 0usize;
                for item in items {
                    if !item.path.is_empty() {
                        if let Designator::Index(i) = item.path[0] {
                            ensure(&mut elems, i, self);
                            let rest = designator_steps(&item.path[1..]);
                            let et = elem.clone();
                            self.set_path_into(&mut elems[i], &et, &rest, &item.value);
                            cursor = i + 1;
                            elide_elem = None;
                            elide_leaf = 0;
                        }
                        continue;
                    }
                    match &item.value {
                        Initializer::List(_) => {
                            ensure(&mut elems, cursor, self);
                            let et = elem.clone();
                            elems[cursor] = self.init_to_const(&et, &item.value);
                            cursor += 1;
                            elide_elem = None;
                            elide_leaf = 0;
                        }
                        Initializer::Expr(e) if matches!(elem.kind, TypeKind::Array { .. })
                            && matches!(e.kind, ExprKind::StrLit { .. } | ExprKind::CompoundLit { .. }) => {
                            // String/compound-literal initializes the whole subarray element.
                            ensure(&mut elems, cursor, self);
                            let et = elem.clone();
                            elems[cursor] = self.init_to_const(&et, &item.value);
                            cursor += 1;
                            elide_elem = None;
                            elide_leaf = 0;
                        }
                        Initializer::Expr(_) => {
                            if elem_scalar {
                                ensure(&mut elems, cursor, self);
                                let et = elem.clone();
                                elems[cursor] = self.init_to_const(&et, &item.value);
                                cursor += 1;
                            } else {
                                let idx = *elide_elem.get_or_insert(cursor);
                                ensure(&mut elems, idx, self);
                                if elide_leaf < leaves.len() {
                                    let lp = leaves[elide_leaf].0.clone();
                                    let et = elem.clone();
                                    self.set_path_into(&mut elems[idx], &et, &lp, &item.value);
                                    elide_leaf += 1;
                                    // String literal consumed a whole char array.
                                    if let Initializer::Expr(e) = &item.value {
                                        if matches!(e.kind, ExprKind::StrLit { .. }) {
                                            if let Some(pl) = self.str_array_prefix_len(&elem, &lp) {
                                                let prefix: Vec<Step> = lp[..pl].to_vec();
                                                while elide_leaf < leaves.len() && leaves[elide_leaf].0.len() >= pl && leaves[elide_leaf].0[..pl] == prefix[..] {
                                                    elide_leaf += 1;
                                                }
                                            }
                                        }
                                    }
                                } else {
                                    elide_leaf += 1;
                                }
                                if elide_leaf >= leaves.len() {
                                    cursor = idx + 1;
                                    elide_elem = None;
                                    elide_leaf = 0;
                                }
                            }
                        }
                    }
                }
                if let Some(n) = known_n {
                    while elems.len() < n {
                        elems.push(self.zero_for(elem));
                    }
                    elems.truncate(n);
                }
                IrConst::Array(elems)
            }
        }
    }

    fn fill_struct_const(&mut self, ty: &Type, init: &Initializer) -> IrConst {
        if let Initializer::List(items) = init {
            if self.complex_elem(ty).is_some() {
                let mut node = self.zero_for(ty);
                let mut idx = 0usize;
                for item in items {
                    if !item.path.is_empty() || idx >= 2 { continue; }
                    self.set_path_into(&mut node, ty, &[Step::FieldIdx(idx)], &item.value);
                    idx += 1;
                }
                return node;
            }
        }
        match init {
            Initializer::Expr(e) => {
                if let ExprKind::CompoundLit { ty: cty, init: cinit } = &e.kind {
                    if cty.unqualified() == ty.unqualified() {
                        return self.fill_struct_const(ty, cinit);
                    }
                }
                if let Some(elem) = self.complex_elem(ty) {
                    if let Some(parts) = self.const_complex_parts(e) {
                        return self.complex_parts_to_const(&parts, &elem);
                    }
                }
                self.zero_for(ty)
            }
            Initializer::List(items) => {
                let mut node = self.zero_for(ty);
                let id = match &ty.kind {
                    TypeKind::Struct(id) => *id as usize,
                    _ => return node,
                };
                let fields: Vec<Field> = self.structs().structs.get(id).map(|s| s.fields.clone()).unwrap_or_default();
                let mut leaves: Vec<(Vec<Step>, Type)> = Vec::new();
                flatten_leaves(ty, self.structs(), &self.model, Vec::new(), &mut leaves, 0);
                let mut leaf_cursor = 0usize;
                let mut field_cursor = 0usize;
                for item in items {
                    if !item.path.is_empty() {
                        let steps = designator_steps(&item.path);
                        self.set_path_into(&mut node, ty, &steps, &item.value);
                        if let Designator::Field(name) = &item.path[0] {
                            if let Some((top, _)) = self.field_index_of(ty, name) {
                                leaf_cursor = leaves
                                    .iter()
                                    .rposition(|(p, _)| p.first() == Some(&Step::FieldIdx(top)))
                                    .map(|x| x + 1)
                                    .unwrap_or(leaf_cursor);
                                field_cursor = top + 1;
                            }
                        }
                        continue;
                    }
                    match &item.value {
                        Initializer::List(_) => {
                            if field_cursor < fields.len() {
                                let tyc = ty.clone();
                                self.set_path_into(&mut node, &tyc, &[Step::FieldIdx(field_cursor)], &item.value);
                                field_cursor += 1;
                                leaf_cursor = leaves
                                    .iter()
                                    .position(|(p, _)| p.first().map(|s| matches!(s, Step::FieldIdx(i) if *i >= field_cursor)).unwrap_or(false))
                                    .unwrap_or(leaves.len());
                            }
                        }
                        Initializer::Expr(_) => {
                            if leaf_cursor < leaves.len() {
                                let lp = leaves[leaf_cursor].0.clone();
                                let tyc = ty.clone();
                                self.set_path_into(&mut node, &tyc, &lp, &item.value);
                                leaf_cursor += 1;
                                // A string literal consumed a whole char array:
                                // skip its remaining leaves.
                                if let Initializer::Expr(e) = &item.value {
                                    if matches!(e.kind, ExprKind::StrLit { .. }) {
                                        let mut cur_ty = ty.clone();
                                        let mut plen: Option<usize> = None;
                                        for (si, step) in lp.iter().enumerate() {
                                            match step {
                                                Step::FieldIdx(fi) => {
                                                    if let TypeKind::Struct(id) | TypeKind::Union(id) = &cur_ty.kind {
                                                        if let Some(f) = self.structs().structs.get(*id as usize).and_then(|s| s.fields.get(*fi)) {
                                                            cur_ty = f.ty.clone();
                                                        }
                                                    }
                                                }
                                                Step::Index(_) => {
                                                    if let TypeKind::Array { elem, .. } = &cur_ty.kind {
                                                        cur_ty = (**elem).clone();
                                                    }
                                                }
                                                _ => {}
                                            }
                                            if let TypeKind::Array { elem, .. } = &cur_ty.kind {
                                                let ne = self.norm(elem);
                                                if ne.is_integer() { plen = Some(si + 1); break; }
                                            }
                                        }
                                        if let Some(pl) = plen {
                                            let prefix: Vec<Step> = lp[..pl].to_vec();
                                            while leaf_cursor < leaves.len() && leaves[leaf_cursor].0.len() >= pl && leaves[leaf_cursor].0[..pl] == prefix[..] {
                                                leaf_cursor += 1;
                                            }
                                        }
                                    }
                                }
                                if leaf_cursor < leaves.len() {
                                    if let Some(Step::FieldIdx(fi)) = leaves[leaf_cursor].0.first() {
                                        field_cursor = *fi;
                                    }
                                }
                            }
                        }
                    }
                }
                node
            }
        }
    }

    fn infer_array_ty(&self, ty: &Type, init: &Initializer) -> Type {
        if let TypeKind::Array { elem, len: ArrayLen::Incomplete } = &ty.kind {
            let elem = (**elem).clone();
            let n = self.estimate_incomplete(init, &elem);
            return Type::array(elem, ArrayLen::Const(n));
        }
        ty.clone()
    }

    fn estimate_incomplete(&self, init: &Initializer, elem: &Type) -> usize {
        let mut leaves: Vec<(Vec<Step>, Type)> = Vec::new();
        flatten_leaves(elem, self.structs(), &self.model, Vec::new(), &mut leaves, 0);
        let per = leaves.len().max(1);
        match init {
            Initializer::Expr(e) => {
                if let ExprKind::StrLit { bytes, .. } = &e.kind {
                    return bytes.len();
                }
                1
            }
            Initializer::List(items) => {
                let mut total_leaves = 0usize;
                let mut max_idx = 0usize;
                let mut direct_elems = 0usize;
                for it in items {
                    if let Some(Designator::Index(i)) = it.path.first() {
                        max_idx = max_idx.max(i + 1);
                        continue;
                    }
                    if !it.path.is_empty() {
                        continue;
                    }
                    match &it.value {
                        Initializer::List(_) => {
                            direct_elems += 1;
                        }
                        Initializer::Expr(_) => {
                            total_leaves += 1;
                        }
                    }
                }
                let by_leaves = (total_leaves + per - 1) / per;
                max_idx.max(by_leaves).max(direct_elems)
            }
        }
    }

    // ---------- global registration ----------

    fn register_globals(&mut self, _tu: &TranslationUnit) -> Result<(), String> {
        let decls: Vec<ExtDecl> = self.tu.decls.clone();
        for d in &decls {
            match d {
                ExtDecl::Func(fd) => {
                    let sig = sig_of(&fd.ty);
                    let emitted = fd.asm_name.clone().unwrap_or_else(|| fd.name.clone());
                    self.symbols.insert(
                        fd.name.clone(),
                        GlobalSym { ty: fd.ty.clone(), emitted, is_func: true, sig, reg_asm: None },
                    );
                }
                ExtDecl::Var(decl) => {
                    if decl.storage == Storage::Typedef {
                        continue;
                    }
                    if decl.ty.is_func() {
                        let sig = sig_of(&decl.ty);
                        let emitted = decl.asm_name.clone().unwrap_or_else(|| decl.name.clone());
                        self.symbols.insert(
                            decl.name.clone(),
                            GlobalSym { ty: decl.ty.clone(), emitted, is_func: true, sig, reg_asm: None },
                        );
                        continue;
                    }
                    // File-scope `register T x asm("reg")`: no storage is
                    // emitted (the variable lives in the register); reads
                    // materialize via ConstReg. The asm name must NOT become
                    // the emitted symbol name.
                    let reg_asm = if decl.storage == Storage::Register { decl.asm_name.clone() } else { None };
                    let emitted = if reg_asm.is_some() { decl.name.clone() } else { decl.asm_name.clone().unwrap_or_else(|| decl.name.clone()) };
                    self.symbols.insert(
                        decl.name.clone(),
                        GlobalSym { ty: decl.ty.clone(), emitted: emitted.clone(), is_func: false, sig: None, reg_asm },
                    );
                    let is_extern = ((decl.storage == Storage::Extern
                        || decl.storage == Storage::ExternThreadLocal)
                        && decl.init.is_none()
                        && attr_str_arg(&decl.attrs, &["alias"]).is_none())
                        || decl.storage == Storage::Register;
                    if is_extern {
                        continue;
                    }
                    if !self.global_index.contains_key(&decl.name) {
                        let idx = self.out.globals.len();
                        let is_static_storage = decl.storage == Storage::Static
                            || decl.storage == Storage::StaticThreadLocal;
                        let is_tls = decl.storage == Storage::ThreadLocal
                            || decl.storage == Storage::StaticThreadLocal
                            || decl.storage == Storage::ExternThreadLocal;
                        let common = decl.init.is_none()
                            && self.opts.common
                            && !is_static_storage
                            && !is_tls;
                        self.out.globals.push(IrGlobal {
                            name: emitted,
                            ty: decl.ty.clone(),
                            is_static: is_static_storage,
                            weak: has_attr_named(&decl.attrs, &["weak"]),
                            common,
                            is_thread_local: is_tls,
                            section: attr_str_arg(&decl.attrs, &["section"]),
                            init: None,
                            alias: attr_str_arg(&decl.attrs, &["alias"]),
                            used: has_attr_named(&decl.attrs, &["used"]),
                            align_override: decl.ty.align_override.or_else(|| attr_aligned(&decl.attrs)),
                        });
                        self.global_index.insert(decl.name.clone(), idx);
                    }
                }
                ExtDecl::Typedef(_) | ExtDecl::AsmTop { .. } => {}
                ExtDecl::StaticAssert { .. } => {}
            }
        }
        Ok(())
    }

    fn fill_global_inits(&mut self) -> Result<(), String> {
        let decls: Vec<ExtDecl> = self.tu.decls.clone();
        for d in &decls {
            match d {
                ExtDecl::StaticAssert { cond, msg, span } => {
                    if let Some(v) = self.const_int_of(cond) {
                        if v == 0 {
                            let m = msg.clone().unwrap_or_else(|| "static assertion failed".to_string());
                            return Err(self.err(*span, &m));
                        }
                    }
                }
                ExtDecl::Var(decl) => {
                    if let Some(init) = &decl.init {
                        if decl.storage == Storage::Typedef {
                            continue;
                        }
                        if let Some(&idx) = self.global_index.get(&decl.name) {
                            let eff_ty = self.infer_array_ty(&decl.ty, init);
                            let init2 = init.clone();
                            let c = self.init_to_const(&eff_ty, &init2);
                            let g = &mut self.out.globals[idx];
                            g.init = Some(c);
                            g.common = false;
                            g.ty = eff_ty.clone();
                            // A prior tentative definition (e.g. fair.c's
                            // `const struct sched_class fair_sched_class;`)
                            // created the global without the real definition's
                            // attributes; carry them over now.
                            if let Some(sec) = attr_str_arg(&decl.attrs, &["section"]) {
                                g.section = Some(sec);
                            }
                            if let Some(alias) = attr_str_arg(&decl.attrs, &["alias"]) {
                                g.alias = Some(alias);
                            }
                            if has_attr_named(&decl.attrs, &["weak"]) { g.weak = true; }
                            if has_attr_named(&decl.attrs, &["used"]) { g.used = true; }
                            if let Some(al) = decl.ty.align_override.or_else(|| attr_aligned(&decl.attrs)) {
                                g.align_override = Some(al);
                            }
                            if let Some(sym) = self.symbols.get_mut(&decl.name) {
                                sym.ty = eff_ty;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn ensure_static_global(&mut self, decl: &Decl) -> (String, Type) {
        // Same declaration site reached again (inlined instances of the same
        // function) must share one storage object; distinct functions whose
        // statics share a macro-expansion span must not.
        let fn_key = self.inline_active.last().cloned().unwrap_or_else(|| self.cur_fn_name.clone());
        let key = (decl.name.clone(), fn_key, decl.span.file, decl.span.line, decl.span.col);
        if let Some(existing) = self.static_keys.get(&key) {
            return existing.clone();
        }
        let mangled = format!("{}.{}.{}", decl.name, decl.span.file, self.static_counter);
        self.static_counter += 1;
        let eff_ty = match &decl.init {
            Some(init) => self.infer_array_ty(&decl.ty, init),
            None => decl.ty.clone(),
        };
        let init_c = decl.init.as_ref().map(|init| self.init_to_const(&eff_ty, init));
        self.symbols.insert(
            mangled.clone(),
            GlobalSym { ty: eff_ty.clone(), emitted: mangled.clone(), is_func: false, sig: None, reg_asm: None },
        );
        let idx = self.out.globals.len();
        self.out.globals.push(IrGlobal {
            name: mangled.clone(),
            ty: eff_ty.clone(),
            is_static: true,
            weak: has_attr_named(&decl.attrs, &["weak"]),
            common: false,
            is_thread_local: decl.storage == Storage::ThreadLocal
                || decl.storage == Storage::StaticThreadLocal
                || decl.storage == Storage::ExternThreadLocal,
            section: attr_str_arg(&decl.attrs, &["section"]),
            init: init_c,
            alias: None,
            used: has_attr_named(&decl.attrs, &["used"]),
            align_override: decl.ty.align_override.or_else(|| attr_aligned(&decl.attrs)),
        });
        self.global_index.insert(mangled.clone(), idx);
        self.static_keys.insert(key, (mangled.clone(), eff_ty.clone()));
        (mangled, eff_ty)
    }

    // ---------- function lowering ----------

    fn lower_function(&mut self, fd: &FuncDef, nested_ctx: Option<(String, Vec<(String, Type)>)>) -> Result<IrFunction, String> {
        // (reachability helper is the free fn block_reachable below)
        let sig = sig_of(&fd.ty).unwrap_or(FuncSig { ret: Type::void(), params: Vec::new(), variadic: false });
        let ret_ty = sig.ret.clone();
        let param_count = sig.params.len();
        self.builder = Some(crate::ir::IrBuilder::new(param_count));
        self.deferred_attr_diags.clear();
        self.bf_precision.clear();
        self.force_dead = false;
        self.scopes = vec![HashMap::new()];
        self.nested_scopes = vec![HashMap::new()];
        self.break_stack.clear();
        self.continue_stack.clear();
        self.vla_snaps.clear();
        self.vla_size_cache.clear();
        self.switch_stack.clear();
        self.labels.clear();
        self.goto_labels.clear();
        self.cleanups.clear();
        self.cur_ret = ret_ty.clone();
        self.cur_instr_count = 0;
        let emitted = match &nested_ctx {
            Some((mangled, _)) => mangled.clone(),
            None => fd.asm_name.clone().unwrap_or_else(|| fd.name.clone()),
        };
        self.cur_fn_name = emitted.clone();
        self.vla_bound_cache.clear();
        self.cur_param_names = fd.param_names.clone();
        self.cur_last_param = if param_count > 0 { param_count - 1 } else { 0 };

        let body = fd.body.clone().unwrap_or_default();
        // pre-create label blocks
        let mut label_names: Vec<String> = Vec::new();
        for s in &body {
            collect_label_defs_stmt(s, &mut label_names);
        }
        for name in &label_names {
            let b = self.new_block(Some(name.clone()));
            self.labels.insert(name.clone(), b);
        }
        let mut goto_names: Vec<String> = Vec::new();
        for s in &body {
            collect_label_addrs_stmt(s, &mut goto_names);
        }
        self.goto_labels = goto_names;

        let span = fd.span;
        // Nested function: snapshot the static chain from %r10 (set by
        // callers), seed captured variables, and register self-calls.
        let saved_chain = self.cur_chain.take();
        if let Some((mangled, captures)) = &nested_ctx {
            let chain_ty = Type::ptr(Type::ptr(Type::void()));
            let chain_val = self.emit(InstrKind::ConstReg("r10".to_string()), chain_ty, span);
            self.cur_chain = Some(chain_val);
            for (idx, (cname, cty)) in captures.iter().enumerate() {
                self.scopes[0].insert(cname.clone(), VarInfo { ty: cty.clone(), kind: VarKind::Capture(idx as u32) });
            }
            if let Some(scope) = self.nested_scopes.first_mut() {
                scope.insert(fd.name.clone(), NestedInfo { mangled: mangled.clone(), sig: sig_of(&fd.ty), chain: chain_val });
            }
        }
        let mut ir_params: Vec<IrParam> = Vec::new();
        for i in 0..param_count {
            let pty = adjust_param_ty(&sig.params[i]);
            let pname = fd.param_names.get(i).cloned().unwrap_or_default();
            // K&R definitions receive float parameters promoted to double.
            let recv_ty = if fd.old_style && matches!(pty.kind, TypeKind::Float { bits: 32 }) {
                Type::float_ty(64)
            } else {
                pty.clone()
            };
            ir_params.push(IrParam { name: pname.clone(), ty: recv_ty.clone() });
            let addr = self.emit(InstrKind::Alloca { count: None }, Type::ptr(pty.clone()), span);
            if recv_ty.unqualified() == pty.unqualified() {
                self.emit(InstrKind::Store { ptr: addr, val: ValueId(i as u32) }, pty.clone(), span);
            } else {
                let cv = self.convert(ValueId(i as u32), &recv_ty, &pty, span);
                self.emit(InstrKind::Store { ptr: addr, val: cv }, pty.clone(), span);
            }
            if !pname.is_empty() {
                self.scopes[0].insert(pname, VarInfo { ty: pty, kind: VarKind::Local(addr) });
            }
        }
        // VLA parameter size expressions are evaluated at entry, in order
        // (pr77767: int b[a++] increments the already-stored parameter a).
        for pty_raw in &sig.params {
            let pt = pty_raw.clone();
            self.eval_param_vla_bounds(&pt, span);
        }
        if body.iter().any(|s| self.stmt_contains_vla(s)) {
            self.emit_save_rsp(span);
        }
        for s in &body {
            self.lower_stmt(s);
        }
        if let Some(e) = self.pending_error.take() {
            return Err(e);
        }
        if !self.dead() {
            self.run_cleanups_to(0, span);
            if ret_ty.is_void() {
                self.set_term(Terminator::Ret(None));
            } else {
                let z = self.const_zero(&ret_ty, span);
                self.set_term(Terminator::Ret(Some(z)));
            }
        }
        let blocks = self.builder.take().unwrap().finish();
        self.cur_chain = saved_chain;
        self.scopes.clear();
        self.nested_scopes.clear();
        // error/warning attribute diagnostics are reported by the driver
        // after optimization (calls the optimizer proves dead, e.g. kernel
        // FIELD_PREP bad-mask guards, must not diagnose).
        Ok(IrFunction {
            name: emitted,
            ty: fd.ty.clone(),
            params: ir_params,
            blocks,
            is_static: fd.storage == Storage::Static || nested_ctx.is_some(),
            is_inline: has_attr_named(&fd.attrs, &["inline", "always_inline"]),
            plain_inline: has_attr_named(&fd.attrs, &["__rcc_plain_inline"]),
            noreturn: has_attr_named(&fd.attrs, &["noreturn"]),
            section: attr_str_arg(&fd.attrs, &["section"]),
            weak: has_attr_named(&fd.attrs, &["weak"]),
            alias: attr_str_arg(&fd.attrs, &["alias"]),
            used: has_attr_named(&fd.attrs, &["used"]),
        })
    }

    fn label_block_for(&mut self, name: &str) -> BlockId {
        self.label_block(name)
    }

    // ---------- statements ----------

    fn lower_stmt(&mut self, s: &Stmt) {
        let span = s.span;
        match &s.kind {
            StmtKind::Label { name, stmt } => {
                let b = self.label_block_for(name);
                let name_c = name.clone();
                self.br(b);
                self.switch_to_block(b);
                self.set_label(b, name_c);
                self.lower_stmt(stmt);
            }
            StmtKind::Case { stmt, .. } | StmtKind::CaseRange { stmt, .. } => {
                let target = self
                    .switch_stack
                    .last()
                    .and_then(|ctx| ctx.blocks.get(&(s as *const Stmt as usize)).copied());
                match target {
                    Some(b) => {
                        self.br(b);
                        self.switch_to_block(b);
                        self.lower_stmt(stmt);
                    }
                    None => self.lower_stmt(stmt),
                }
            }
            StmtKind::Default(inner) => {
                let target = self.switch_stack.last().map(|ctx| ctx.default_block);
                match target {
                    Some(b) => {
                        self.br(b);
                        self.switch_to_block(b);
                        self.lower_stmt(inner);
                    }
                    None => self.lower_stmt(inner),
                }
            }
            _ => {
                self.ensure_live();
                match &s.kind {
                    StmtKind::Expr(e) => {
                        if let Some(e) = e {
                            let _ = self.eval_expr(e);
                        }
                    }
                    StmtKind::Compound(list) => {
                        self.scopes.push(HashMap::new()); self.nested_scopes.push(HashMap::new());
                        let snap_depth = self.vla_snaps.len();
                        if list.iter().any(|x| self.stmt_contains_vla(x)) {
                            self.emit_save_rsp(span);
                        }
                        for st in list.iter() {
                            self.lower_stmt(st);
                        }
                        self.run_cleanups_to(self.scopes.len() - 1, span);
                        self.restore_snaps_to(snap_depth, span);
                        self.scopes.pop(); self.nested_scopes.pop();
                    }
                    StmtKind::Decl(decl) => self.lower_decl_stmt(decl),
                    StmtKind::NestedFunc(nfd) => self.register_nested(nfd),
                    StmtKind::If { cond, then_s, else_s } => {
                        // Constant condition: lower only the taken branch so
                        // dead calls/refs in the other branch never materialize
                        // (matches GCC at all -O levels for `if (0)` et al).
                        if let Some(k) = self.const_int_of(cond) {
                            let merge_b = self.new_block(None);
                            if k != 0 {
                                self.lower_stmt(then_s);
                                self.br(merge_b);
                                if let Some(es) = else_s {
                                    self.lower_dead_labels(es, Some(merge_b));
                                }
                            } else {
                                if let Some(es) = else_s {
                                    self.lower_stmt(es);
                                }
                                self.br(merge_b);
                                self.lower_dead_labels(then_s, Some(merge_b));
                            }
                            self.switch_to_block(merge_b);
                            return;
                        }
                        let then_b = self.new_block(None);
                        let else_b = self.new_block(None);
                        let merge_b = self.new_block(None);
                        let false_target = if else_s.is_some() { else_b } else { merge_b };
                        self.eval_cond_branch(cond, then_b, false_target, span);
                        self.switch_to_block(then_b);
                        self.lower_stmt(then_s);
                        self.br(merge_b);
                        if let Some(else_s) = else_s {
                            self.switch_to_block(else_b);
                            self.lower_stmt(else_s);
                            self.br(merge_b);
                        }
                        self.switch_to_block(merge_b);
                    }
                    StmtKind::While { cond, body } => {
                        if let Some(k) = self.const_int_of(cond) {
                            if k == 0 {
                                let merge_b = self.new_block(None);
                                self.br(merge_b);
                                self.lower_dead_labels(body, Some(merge_b));
                                self.switch_to_block(merge_b);
                                return;
                            }
                        }
                        let cond_b = self.new_block(None);
                        let body_b = self.new_block(None);
                        let exit_b = self.new_block(None);
                        self.br(cond_b);
                        self.switch_to_block(cond_b);
                        self.eval_cond_branch(cond, body_b, exit_b, span);
                        self.switch_to_block(body_b);
                        self.break_stack.push((exit_b, self.vla_snaps.len()));
                        self.continue_stack.push((cond_b, self.vla_snaps.len()));
                        self.lower_stmt(body);
                        self.break_stack.pop();
                        self.continue_stack.pop();
                        self.br(cond_b);
                        self.switch_to_block(exit_b);
                    }
                    StmtKind::DoWhile { body, cond } => {
                        let body_b = self.new_block(None);
                        let cond_b = self.new_block(None);
                        let exit_b = self.new_block(None);
                        self.br(body_b);
                        self.switch_to_block(body_b);
                        self.break_stack.push((exit_b, self.vla_snaps.len()));
                        self.continue_stack.push((cond_b, self.vla_snaps.len()));
                        self.lower_stmt(body);
                        self.break_stack.pop();
                        self.continue_stack.pop();
                        self.br(cond_b);
                        self.switch_to_block(cond_b);
                        self.eval_cond_branch(cond, body_b, exit_b, span);
                        self.switch_to_block(exit_b);
                    }
                    StmtKind::For { init, cond, post, body } => {
                        self.scopes.push(HashMap::new()); self.nested_scopes.push(HashMap::new());
                        if let Some(init_s) = init.as_deref() {
                            // Synthetic Compound from multi-declarator for-init:
                            // its declarations belong to the for scope, not a
                            // nested compound scope (which would pop them
                            // before cond/body lowering).
                            if let StmtKind::Compound(list) = &init_s.kind {
                                for st in list.iter() {
                                    self.lower_stmt(st);
                                }
                            } else {
                                self.lower_stmt(init_s);
                            }
                        }
                        if let Some(cond_e) = cond.as_ref() {
                            if let Some(k) = self.const_int_of(cond_e) {
                                if k == 0 {
                                    let merge_b = self.new_block(None);
                                    self.br(merge_b);
                                    self.lower_dead_labels(body, Some(merge_b));
                                    self.switch_to_block(merge_b);
                                    self.scopes.pop(); self.nested_scopes.pop();
                                    return;
                                }
                            }
                        }
                        let cond_b = self.new_block(None);
                        let post_b = if post.is_some() { Some(self.new_block(None)) } else { None };
                        let body_b = self.new_block(None);
                        let exit_b = self.new_block(None);
                        self.br(cond_b);
                        self.switch_to_block(cond_b);
                        if let Some(cond_e) = cond.as_ref() {
                            self.eval_cond_branch(cond_e, body_b, exit_b, span);
                        } else {
                            self.set_term(Terminator::Br(body_b));
                        }
                        self.switch_to_block(body_b);
                        self.break_stack.push((exit_b, self.vla_snaps.len()));
                        self.continue_stack.push((post_b.unwrap_or(cond_b), self.vla_snaps.len()));
                        self.lower_stmt(body);
                        self.break_stack.pop();
                        self.continue_stack.pop();
                        self.br(post_b.unwrap_or(cond_b));
                        if post.is_some() {
                            self.switch_to_block(post_b.unwrap());
                            let _ = self.eval_expr(post.as_ref().unwrap());
                            self.br(cond_b);
                        }
                        self.switch_to_block(exit_b);
                        self.scopes.pop(); self.nested_scopes.pop();
                    }
                    StmtKind::Switch { cond, body } => {
                        self.lower_switch(cond, body, span);
                    }
                    StmtKind::Return(e) => {
                        let e_c = e.clone();
                        if let Some(ctx) = self.inline_ctxs.last().cloned() {
                            if ctx.ret_ty.is_void() {
                                if let Some(ex) = &e_c {
                                    let _ = self.eval_expr(ex);
                                }
                            } else if let Some(ex) = &e_c {
                                let (v, t) = self.eval_expr(ex);
                                let cv = if is_agg(&ctx.ret_ty) { v } else { self.convert(v, &t, &ctx.ret_ty, span) };
                                self.store_val(ctx.result_addr, cv, &ctx.ret_ty, span);
                            } else {
                                let z = self.const_zero(&ctx.ret_ty, span);
                                self.store_val(ctx.result_addr, z, &ctx.ret_ty, span);
                            }
                            self.run_cleanups_to(ctx.base_depth, span);
                            self.restore_snaps_to(ctx.snap_len, span);
                            let after = ctx.after_b;
                            self.br(after);
                            return;
                        }
                        let ret_ty = self.cur_ret.clone();
                        if ret_ty.is_void() {
                            if let Some(ex) = &e_c {
                                let _ = self.eval_expr(ex);
                            }
                            self.run_cleanups_to(0, span);
                            self.set_term(Terminator::Ret(None));
                        } else if let Some(ex) = &e_c {
                            let (v, t) = if matches!(ex.kind, ExprKind::Call { .. }) {
                                self.eval_call_node(ex, true)
                            } else {
                                self.eval_expr(ex)
                            };
                            let cv = if is_agg(&ret_ty) { v } else { self.convert(v, &t, &ret_ty, span) };
                            self.run_cleanups_to(0, span);
                            self.set_term(Terminator::Ret(Some(cv)));
                        } else {
                            let z = self.const_zero(&ret_ty, span);
                            self.run_cleanups_to(0, span);
                            self.set_term(Terminator::Ret(Some(z)));
                        }
                    }
                    StmtKind::Break => {
                        if let Some(&(t, depth)) = self.break_stack.last() {
                            self.restore_snaps_to(depth, span);
                            self.br(t);
                        } else {
                            self.set_term(Terminator::Unreachable);
                        }
                    }
                    StmtKind::Continue => {
                        if let Some(&(t, depth)) = self.continue_stack.last() {
                            self.restore_snaps_to(depth, span);
                            self.br(t);
                        } else {
                            self.set_term(Terminator::Unreachable);
                        }
                    }
                    StmtKind::Goto(name) => {
                        let b = self.label_block_for(name);
                        self.emit_restore_all_snaps(span);
                        self.br(b);
                    }
                    StmtKind::GotoExpr(e) => {
                        let e_c = (**e).clone();
                        self.lower_goto_expr(&e_c, span);
                    }
                    StmtKind::StaticAssert { cond, msg } => {
                        if let Some(v) = self.const_int_of(cond) {
                            if v == 0 {
                                let m = format!("static assertion failed{}", msg.as_ref().map(|x| format!(": {}", x)).unwrap_or_default());
                                if self.pending_error.is_none() {
                                    self.pending_error = Some(self.err(span, &m));
                                }
                                self.set_term(Terminator::Unreachable);
                            }
                        }
                    }
                    StmtKind::Label { .. } | StmtKind::Case { .. } | StmtKind::CaseRange { .. } | StmtKind::Default(_) => {
                        unreachable!()
                    }
                }
            }
        }
    }

    fn lower_decl_stmt(&mut self, decl: &Decl) {
        let span = decl.span;
        self.cache_vla_struct_sizes(&decl.ty.clone(), span, 0);
        if decl.name.is_empty() {
            return;
        }
        if decl.storage == Storage::Typedef {
            if self.type_has_dynamic(&decl.ty, 0) {
                let dt = decl.ty.clone();
                self.eval_param_vla_bounds(&dt, span);
            }
            return;
        }
        if decl.ty.is_func() {
            let sig = sig_of(&decl.ty);
            let emitted = decl.asm_name.clone().unwrap_or_else(|| decl.name.clone());
            self.symbols.insert(
                decl.name.clone(),
                GlobalSym { ty: decl.ty.clone(), emitted, is_func: true, sig, reg_asm: None },
            );
            return;
        }
        if decl.storage == Storage::Extern || decl.storage == Storage::ExternThreadLocal {
            let emitted = decl.asm_name.clone().unwrap_or_else(|| decl.name.clone());
            self.symbols.entry(decl.name.clone()).or_insert(GlobalSym {
                ty: decl.ty.clone(),
                emitted: emitted.clone(),
                is_func: false,
                sig: None,
                reg_asm: None,
            });
            if let Some(scope) = self.scopes.last_mut() {
                scope.insert(decl.name.clone(), VarInfo { ty: decl.ty.clone(), kind: VarKind::Global(emitted) });
            }
            return;
        }
        if decl.storage == Storage::Static
            || decl.storage == Storage::StaticThreadLocal
            || decl.storage == Storage::ThreadLocal
        {
            let (mangled, eff_ty) = self.ensure_static_global(decl);
            if let Some(scope) = self.scopes.last_mut() {
                scope.insert(decl.name.clone(), VarInfo { ty: eff_ty, kind: VarKind::Global(mangled) });
            }
            return;
        }
        // automatic local
        let mut eff_ty = decl.ty.clone();
        let mut count_val: Option<ValueId> = None;
        let mut alloca_ty = decl.ty.clone();
        if matches!(&decl.ty.kind, TypeKind::Array { .. }) {
            // VLA (possibly multi-dimensional): allocate total element count
            // times the innermost element type.
            let mut dims: Vec<ArrayLen> = Vec::new();
            let mut cur = decl.ty.clone();
            let mut is_vla = false;
            while let TypeKind::Array { elem, len } = &cur.kind {
                if matches!(len, ArrayLen::Dynamic(_)) { is_vla = true; }
                dims.push(len.clone());
                cur = (**elem).clone();
            }
            if is_vla {
                let sty = self.size_ty();
                let mut acc = self.const_int(1, sty.clone(), span);
                for d in &dims {
                    match d {
                        ArrayLen::Const(n) => {
                            let c = self.const_int(*n as i128, sty.clone(), span);
                            acc = self.emit(InstrKind::BinOp(BinOp::Mul, acc, c), sty.clone(), span);
                        }
                        ArrayLen::Dynamic(e) => {
                            let cv = self.eval_vla_len(e, span);
                            acc = self.emit(InstrKind::BinOp(BinOp::Mul, acc, cv), sty.clone(), span);
                        }
                        ArrayLen::Incomplete => {}
                    }
                }
                count_val = Some(acc);
                alloca_ty = cur;
            } else if let Some(init) = &decl.init {
                eff_ty = self.infer_array_ty(&decl.ty, init);
                alloca_ty = eff_ty.clone();
            }
        } else if self.type_has_dynamic(&decl.ty, 0) {
            // Struct/union with VLA members: allocate runtime byte size.
            if let Some(sz) = self.eval_runtime_size(&decl.ty.clone(), span) {
                count_val = Some(sz);
                alloca_ty = Type::int(8, false);
            }
            if let Some(init) = &decl.init {
                eff_ty = self.infer_array_ty(&decl.ty, init);
            }
        } else if let Some(init) = &decl.init {
            eff_ty = self.infer_array_ty(&decl.ty, init);
            alloca_ty = eff_ty.clone();
        }
        let addr = self.emit(InstrKind::Alloca { count: count_val }, Type::ptr(alloca_ty), span);
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(decl.name.clone(), VarInfo { ty: eff_ty.clone(), kind: VarKind::Local(addr) });
        }
        if let Some(init) = decl.init.clone() {
            self.init_store(addr, &eff_ty, &init, span);
        }
        if let Some(cattr) = decl.attrs.iter().find(|a| a.name == "cleanup") {
            let func = cattr.args.first().and_then(|a| match a {
                crate::ast::AttrArg::Ident(s) => Some(s.clone()),
                crate::ast::AttrArg::Expr(e) => match &e.kind {
                    ExprKind::Ident(n) => Some(n.clone()),
                    _ => None,
                },
                _ => None,
            });
            if let Some(func) = func {
                let depth = self.scopes.len();
                self.cleanups.push((depth, addr, eff_ty.clone(), func));
            }
        }
    }

    /// Lower only the parts of a dead (constant-folded away) region that
    /// remain reachable from outside it: `case`/`default` labels of an
    /// enclosing switch (Duff's device, medce-1.c) and goto labels. Code
    /// from such a label onward lowers normally.
    fn lower_dead_labels(&mut self, s: &Stmt, merge: Option<BlockId>) {
        match &s.kind {
            StmtKind::Compound(list) => {
                for st in list.iter() {
                    self.lower_dead_labels(st, merge);
                }
            }
            StmtKind::Case { stmt, .. } | StmtKind::CaseRange { stmt, .. } | StmtKind::Default(stmt) => {
                // NOTE: case blocks are keyed by AST node pointer, so this
                // must traverse the original tree by reference (no clones).
                let key = s as *const Stmt as usize;
                let target = self.switch_stack.last().and_then(|ctx| ctx.blocks.get(&key).copied());
                match target {
                    Some(b) => {
                        self.switch_to_block(b);
                        self.lower_stmt(stmt);
                        if let Some(m) = merge { self.br(m); }
                    }
                    None => self.lower_dead_labels(stmt, merge),
                }
            }
            StmtKind::Label { name, stmt } => {
                let target = self.labels.get(name).copied();
                match target {
                    Some(b) => {
                        self.switch_to_block(b);
                        self.lower_stmt(stmt);
                        if let Some(m) = merge { self.br(m); }
                    }
                    None => self.lower_dead_labels(stmt, merge),
                }
            }
            StmtKind::If { then_s, else_s, .. } => {
                self.lower_dead_labels(then_s, merge);
                if let Some(es) = else_s {
                    self.lower_dead_labels(es, merge);
                }
            }
            StmtKind::While { body, .. } | StmtKind::DoWhile { body, .. } => {
                self.lower_dead_labels(body, merge);
            }
            StmtKind::For { init, body, .. } => {
                if let Some(i) = init {
                    self.lower_dead_labels(i, merge);
                }
                self.lower_dead_labels(body, merge);
            }
            // Nested switch: its cases bind to it, unreachable here. Other
            // statements in dead regions are not lowered.
            _ => {}
        }
    }

    fn lower_switch(&mut self, cond: &Expr, body: &Stmt, span: Span) {
        let (cv, ct) = self.eval_expr(cond);
        let switch_val = if ct.is_integer() { self.convert(cv, &ct, &promote_int(&self.norm(&ct), &self.model), span) } else { cv };
        // collect cases
        let mut recs: Vec<(usize, Vec<i128>)> = Vec::new();
        let mut default_key: Option<usize> = None;
        self.collect_cases(body, &mut recs, &mut default_key);
        let sw_id = self.switch_counter;
        self.switch_counter += 1;
        let entry_b = self.new_block(None);
        let exit_b = self.new_block(None);
        let mut blocks_map: HashMap<usize, BlockId> = HashMap::new();
        let mut cases_term: Vec<(i128, BlockId)> = Vec::new();
        for (idx, (key, values)) in recs.iter().enumerate() {
            let b = self.new_block(Some(format!("__rcc_sw{}_case{}", sw_id, idx)));
            blocks_map.insert(*key, b);
            for v in values {
                cases_term.push((*v, b));
            }
        }
        let default_block = if let Some(dk) = default_key {
            let b = self.new_block(Some(format!("__rcc_sw{}_default", sw_id)));
            blocks_map.insert(dk, b);
            b
        } else {
            // No default: unmatched values exit the switch entirely.
            exit_b
        };
        // Constant controlling expression (e.g. switch(sizeof(*p))): branch
        // straight to the selected case so unselected branches (including
        // compiletime_error defaults) are dead IR.
        let const_key = self.const_int_of(cond);
        if let Some(k) = const_key {
            let sel = cases_term.iter().find(|(v, _)| *v == k).map(|(_, b)| *b).unwrap_or(default_block);
            self.set_term(Terminator::Br(sel));
        } else {
            self.set_term(Terminator::Switch { val: switch_val, default: default_block, cases: cases_term });
        }
        self.break_stack.push((exit_b, self.vla_snaps.len()));
        self.switch_stack.push(SwitchCtx { blocks: blocks_map, default_block });
        self.switch_to_block(entry_b);
        self.lower_stmt(body);
        self.switch_stack.pop();
        self.break_stack.pop();
        self.br(exit_b);
        self.switch_to_block(exit_b);
    }

    fn collect_cases(&self, s: &Stmt, recs: &mut Vec<(usize, Vec<i128>)>, default_key: &mut Option<usize>) {
        match &s.kind {
            StmtKind::Switch { .. } => {}
            StmtKind::Case { expr, stmt } => {
                let v = self.const_int_of(expr).unwrap_or(0);
                recs.push((s as *const Stmt as usize, vec![v]));
                self.collect_cases(stmt, recs, default_key);
            }
            StmtKind::CaseRange { lo, hi, stmt } => {
                let lov = self.const_int_of(lo).unwrap_or(0);
                let hiv = self.const_int_of(hi).unwrap_or(0);
                let mut vals = Vec::new();
                if lov <= hiv && hiv - lov < 65536 {
                    let mut x = lov;
                    loop {
                        vals.push(x);
                        if x == hiv {
                            break;
                        }
                        x += 1;
                    }
                } else {
                    vals.push(lov);
                }
                recs.push((s as *const Stmt as usize, vals));
                self.collect_cases(stmt, recs, default_key);
            }
            StmtKind::Default(stmt) => {
                *default_key = Some(s as *const Stmt as usize);
                self.collect_cases(stmt, recs, default_key);
            }
            _ => {
                each_sub_stmt(s, &mut |sub| self.collect_cases(sub, recs, default_key));
            }
        }
    }

    fn lower_goto_expr(&mut self, e: &Expr, span: Span) {
        let (v, vt) = self.eval_expr(e);
        // direct const block address?
        let direct_label: Option<String> = {
            // find the defining instr by scanning builder blocks in current function
            let b = self.builder.as_ref().unwrap();
            let mut found = None;
            'outer: for blk in &b.blocks {
                for ins in &blk.instrs {
                    if ins.id == v {
                        if let InstrKind::ConstBlockAddr(_, l) = &ins.kind {
                            found = Some(l.clone());
                        }
                        break 'outer;
                    }
                }
            }
            found
        };
        if let Some(l) = direct_label {
            let b = self.label_block_for(&l);
            self.br(b);
            return;
        }
        let _ = vt;
        if self.goto_labels.is_empty() {
            self.set_term(Terminator::Unreachable);
            return;
        }
        // compare chain against each collected label address
        let labels = self.goto_labels.clone();
        let mut remaining: Vec<String> = labels;
        loop {
            if remaining.is_empty() {
                self.set_term(Terminator::Unreachable);
                return;
            }
            let lab = remaining[0].clone();
            let target = self.label_block_for(&lab);
            let ptr_ty = Type::ptr(Type::void());
            let cand = self.emit(InstrKind::ConstBlockAddr(self.cur_fn_name.clone(), lab.clone()), ptr_ty, span);
            let eq = self.emit(InstrKind::BinOp(BinOp::Eq, v, cand), Type::int(32, true), span);
            if remaining.len() == 1 {
                self.set_term(Terminator::CondBr { cond: eq, t: target, f: target });
                return;
            }
            let next_b = self.new_block(None);
            self.set_term(Terminator::CondBr { cond: eq, t: target, f: next_b });
            self.switch_to_block(next_b);
            remaining.remove(0);
        }
    }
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

//! AST and C type system. Contract file: parser, lowering and codegen depend on these shapes.
//! Types are target-parameterized through DataModel sizes (long/pointer width, char signedness).

use crate::token::Span;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DataModel {
    pub ptr_size: usize,
    pub long_size: usize,
    pub int_size: usize,
    pub short_size: usize,
    pub char_signed: bool,
    pub wchar_size: usize,
    /// Storage size of long double (16 on x86-64 SysV, 12 on i386 SysV 80-bit).
    pub long_double_size: usize,
    pub long_double_align: usize,
}

impl DataModel {
    pub fn x86_64() -> Self {
        Self { ptr_size: 8, long_size: 8, int_size: 4, short_size: 2, char_signed: true, wchar_size: 4, long_double_size: 16, long_double_align: 16 }
    }
    pub fn i686() -> Self {
        Self { ptr_size: 4, long_size: 4, int_size: 4, short_size: 2, char_signed: true, wchar_size: 4, long_double_size: 12, long_double_align: 4 }
    }
    pub fn aarch64() -> Self {
        // AAPCS64 / aarch64-linux-gnu defaults `char` to unsigned.
        Self { ptr_size: 8, long_size: 8, int_size: 4, short_size: 2, char_signed: false, wchar_size: 4, long_double_size: 16, long_double_align: 16 }
    }
    pub fn riscv64() -> Self {
        Self { ptr_size: 8, long_size: 8, int_size: 4, short_size: 2, char_signed: true, wchar_size: 4, long_double_size: 16, long_double_align: 16 }
    }
    pub fn is64(&self) -> bool { self.ptr_size == 8 }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Quals {
    pub segment: Option<&'static str>,
    pub is_const: bool,
    pub is_volatile: bool,
    pub is_atomic: bool,
    pub is_restrict: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ArrayLen {
    Const(usize),
    Incomplete,
    Dynamic(Box<Expr>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum TypeKind {
    Void,
    Bool,
    /// bits: 8 char, 16 short, 32 int, 64 long/long long, 128 __int128.
    /// rank distinguishes types of equal width: 1 char, 2 short, 3 int,
    /// 4 long, 5 long long, 6 __int128 (matters for _Generic / compatible).
    Int { bits: u32, signed: bool, rank: u32 },
    /// bits: 32 float, 64 double, 80 long double (x87).
    Float { bits: u32 },
    Pointer(Box<Type>),
    Array { elem: Box<Type>, len: ArrayLen },
    Func { ret: Box<Type>, params: Vec<Type>, variadic: bool },
    Struct(u32),
    Union(u32),
    Enum(u32),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Type {
    pub kind: TypeKind,
    pub quals: Quals,
    /// Explicit alignment from __attribute__((aligned(N))) / _Alignas.
    pub align_override: Option<usize>,
    /// GNU vector type (__attribute__((vector_size(N)))): kind is Array,
    /// but values pass/return like aggregates in SSE/GP registers and do
    /// not decay to pointers.
    pub is_vector: bool,
    /// Function attributes propagated through pointers and typedefs.
    pub noreturn: bool,
    pub returns_twice: bool,
}

fn t(kind: TypeKind) -> Type { Type { kind, quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false } }

impl Type {
    pub fn void() -> Self { t(TypeKind::Void) }
    pub fn bool() -> Self { t(TypeKind::Bool) }
    pub fn int(bits: u32, signed: bool) -> Self {
        let rank = match bits { 8 => 1, 16 => 2, 32 => 3, 64 => 4, _ => 6 };
        t(TypeKind::Int { bits, signed, rank })
    }
    pub fn int_r(bits: u32, signed: bool, rank: u32) -> Self {
        t(TypeKind::Int { bits, signed, rank })
    }
    pub fn float_ty(bits: u32) -> Self { t(TypeKind::Float { bits }) }
    pub fn ptr(pointee: Type) -> Self { t(TypeKind::Pointer(Box::new(pointee))) }
    pub fn array(elem: Type, len: ArrayLen) -> Self { t(TypeKind::Array { elem: Box::new(elem), len }) }
    pub fn func(ret: Type, params: Vec<Type>, variadic: bool) -> Self {
        t(TypeKind::Func { ret: Box::new(ret), params, variadic })
    }

    pub fn vector(elem: Type, count: usize, bytes: usize) -> Self {
        let mut ty = t(TypeKind::Array { elem: Box::new(elem), len: ArrayLen::Const(count) });
        ty.is_vector = true;
        ty.align_override = Some(bytes);
        ty
    }
    pub fn vector_elem(&self) -> Option<Type> {
        if self.is_vector {
            if let TypeKind::Array { elem, .. } = &self.kind {
                return Some((**elem).clone());
            }
        }
        None
    }
    pub fn vector_count(&self) -> usize {
        if let TypeKind::Array { len: ArrayLen::Const(n), .. } = &self.kind { *n } else { 0 }
    }
    pub fn is_integer(&self) -> bool { matches!(self.kind, TypeKind::Int { .. } | TypeKind::Bool | TypeKind::Enum(_)) }
    pub fn is_float(&self) -> bool { matches!(self.kind, TypeKind::Float { .. }) }
    pub fn is_pointer(&self) -> bool { matches!(self.kind, TypeKind::Pointer(_)) }
    pub fn is_array(&self) -> bool { matches!(self.kind, TypeKind::Array { .. }) }
    pub fn is_func(&self) -> bool { matches!(self.kind, TypeKind::Func { .. }) }
    pub fn is_void(&self) -> bool { matches!(self.kind, TypeKind::Void) }
    pub fn is_scalar(&self) -> bool { self.is_integer() || self.is_float() || self.is_pointer() }
    pub fn is_signed_int(&self) -> bool {
        match &self.kind {
            TypeKind::Int { signed, .. } => *signed,
            TypeKind::Bool => false,
            _ => false,
        }
    }
    pub fn func_parts(&self) -> Option<(&Type, &[Type], bool)> {
        match &self.kind {
            TypeKind::Func { ret, params, variadic } => Some((ret, params, *variadic)),
            _ => None,
        }
    }
    pub fn pointee(&self) -> Option<&Type> {
        match &self.kind {
            TypeKind::Pointer(p) => Some(p),
            _ => None,
        }
    }
    /// Strip quals for comparisons.
    pub fn unqualified(&self) -> Type {
        let mut c = self.clone();
        c.quals = Quals::default();
        c.noreturn = false;
        c.returns_twice = false;
        c
    }
    /// Compare types after dropping top-level qualifiers/noreturn and
    /// declaration-level alignment overrides (`aligned(N)` / `_Alignas`)
    /// at every nesting level. Alignment overrides affect object placement,
    /// not type identity for conversion, assignment, or initializer matching.
    pub fn same_unqualified(&self, other: &Type) -> bool {
        fn clear_align(t: &mut Type) {
            t.align_override = None;
            match &mut t.kind {
                TypeKind::Pointer(p) => clear_align(p),
                TypeKind::Array { elem, .. } => clear_align(elem),
                TypeKind::Func { ret, params, .. } => {
                    clear_align(ret);
                    for p in params {
                        clear_align(p);
                    }
                }
                _ => {}
            }
        }
        let mut a = self.unqualified();
        let mut b = other.unqualified();
        clear_align(&mut a);
        clear_align(&mut b);
        a == b
    }
    /// Function, or pointer chain to function, declared noreturn.
    pub fn is_noreturn_func(&self) -> bool {
        match &self.kind {
            TypeKind::Func { .. } => self.noreturn,
            TypeKind::Pointer(p) => self.noreturn || p.is_noreturn_func(),
            _ => false,
        }
    }
    /// Function, or pointer chain to function, declared returns_twice.
    pub fn is_returns_twice_func(&self) -> bool {
        match &self.kind {
            TypeKind::Func { .. } => self.returns_twice,
            TypeKind::Pointer(p) => self.returns_twice || p.is_returns_twice_func(),
            _ => self.returns_twice,
        }
    }
    /// Function-to-pointer / array-to-pointer decay (returns new type).
    /// Vector types do not decay.
    pub fn decay(&self) -> Type {
        if self.is_vector {
            return self.clone();
        }
        match &self.kind {
            TypeKind::Array { elem, .. } => Type::ptr((**elem).clone()),
            TypeKind::Func { .. } => Type::ptr(self.clone()),
            _ => self.clone(),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Bitfield {
    pub width: u32,
    /// Byte offset of the allocation unit holding this bitfield.
    pub container_offset: usize,
    pub container_size: usize,
    pub bit_offset: u32,
    pub container_ty: Type,
    /// scalar_storage_order reversed (big-endian on little-endian target):
    /// unit bytes are stored byte-reversed; bit_offset is from unit LSB.
    pub sso_reversed: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Field {
    pub name: Option<String>,
    pub ty: Type,
    pub offset: usize,
    pub bitfield: Option<Bitfield>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct StructInfo {
    pub name: Option<String>,
    pub fields: Vec<Field>,
    pub size: usize,
    pub align: usize,
    pub packed: bool,
    pub incomplete: bool,
    pub is_union: bool,
    /// Synthetic _Complex type: fields are {__rcc_real, __rcc_imag}.
    pub is_complex: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct EnumInfo {
    pub name: Option<String>,
    pub constants: Vec<(String, i128)>,
    pub underlying: Type,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct StructTable {
    pub structs: Vec<StructInfo>,
    pub enums: Vec<EnumInfo>,
}

impl StructTable {
    pub fn new() -> Self { Self::default() }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp { Add, Sub, Mul, Div, Mod, Shl, Shr, Lt, Gt, Le, Ge, Eq, Ne, BitAnd, BitOr, BitXor, LogAnd, LogOr }

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnOp { Neg, Pos, Not, BitNot, Deref, Addr, PreInc, PreDec, PostInc, PostDec }

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AssignOp { Eq, Add, Sub, Mul, Div, Mod, Shl, Shr, BitAnd, BitOr, BitXor }

#[derive(Clone, Debug, PartialEq)]
pub enum Designator {
    Field(String),
    Index(usize),
}

#[derive(Clone, Debug, PartialEq)]
pub struct InitItem {
    pub path: Vec<Designator>,
    pub value: Initializer,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Initializer {
    List(Vec<InitItem>),
    Expr(Expr),
}

#[derive(Clone, Debug, PartialEq)]
pub struct AsmOperand {
    pub constraint: String,
    pub name: Option<String>,
    pub expr: Expr,
}

#[derive(Clone, Debug, PartialEq)]
pub enum AttrArg {
    Str(String),
    Ident(String),
    Num(i128),
    Expr(Expr),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Attr {
    pub name: String,
    pub args: Vec<AttrArg>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    /// Numeric literal fully resolved by parser (type chosen per C rules).
    /// `text` keeps the literal's spelling for `long double`, whose value
    /// cannot be represented exactly in `fval`.
    Num { ty: Type, uval: u128, fval: f64, text: Option<String> },
    StrLit { bytes: Vec<u8>, ty: Type },
    Ident(String),
    Binary { op: BinOp, lhs: Box<Expr>, rhs: Box<Expr> },
    Unary { op: UnOp, expr: Box<Expr> },
    Cast { ty: Type, expr: Box<Expr> },
    Call { func: Box<Expr>, args: Vec<Expr> },
    Member { obj: Box<Expr>, field: String, arrow: bool },
    Index { base: Box<Expr>, idx: Box<Expr> },
    Ternary { cond: Box<Expr>, then_e: Box<Expr>, else_e: Box<Expr>, omit_middle: bool },
    Assign { op: AssignOp, lhs: Box<Expr>, rhs: Box<Expr> },
    Comma { lhs: Box<Expr>, rhs: Box<Expr> },
    StmtExpr { body: Vec<Stmt> },
    CompoundLit { ty: Type, init: Box<Initializer> },
    SizeofType(Type),
    SizeofExpr(Box<Expr>),
    AlignofType(Type),
    AlignofExpr(Box<Expr>),
    Generic { controlling: Box<Expr>, assoc: Vec<(Option<Type>, Expr)>, fallback: Box<Expr> },
    LabelAddr(String),
    VaArg { ap: Box<Expr>, ty: Type },
    /// __builtin_* call recognized by parser (name without prefix handling in lowering).
    Builtin { name: String, args: Vec<Expr> },
    Asm { volatile_: bool, goto_: bool, template: String, outputs: Vec<AsmOperand>, inputs: Vec<AsmOperand>, clobbers: Vec<String>, labels: Vec<String> },
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Self { Self { kind, span } }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Storage {
    Auto,
    Extern,
    Static,
    Register,
    Typedef,
    ThreadLocal,
    /// `extern __thread` / `__thread extern` declaration: a thread-local
    /// object that is only declared in this TU (no storage emitted).
    ExternThreadLocal,
    /// `static __thread` / `__thread static`: internal-linkage TLS object.
    StaticThreadLocal,
    /// File-scope declaration with no storage keyword and no initializer:
    /// a tentative definition (emitted as common/BSS, unlike `extern`).
    Tentative,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Decl {
    pub name: String,
    pub ty: Type,
    pub init: Option<Initializer>,
    pub storage: Storage,
    pub asm_name: Option<String>,
    pub attrs: Vec<Attr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FuncDef {
    pub name: String,
    pub ty: Type,
    pub param_names: Vec<String>,
    pub body: Option<Vec<Stmt>>,
    pub storage: Storage,
    pub attrs: Vec<Attr>,
    pub asm_name: Option<String>,
    pub span: Span,
    /// K&R old-style definition: float params arrive promoted to double.
    pub old_style: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum StmtKind {
    Expr(Option<Expr>),
    Compound(Vec<Stmt>),
    Decl(Decl),
    If { cond: Expr, then_s: Box<Stmt>, else_s: Option<Box<Stmt>> },
    While { cond: Expr, body: Box<Stmt> },
    DoWhile { body: Box<Stmt>, cond: Expr },
    For { init: Option<Box<Stmt>>, cond: Option<Expr>, post: Option<Expr>, body: Box<Stmt> },
    Switch { cond: Expr, body: Box<Stmt> },
    Case { expr: Expr, stmt: Box<Stmt> },
    CaseRange { lo: Expr, hi: Expr, stmt: Box<Stmt> },
    Default(Box<Stmt>),
    Return(Option<Expr>),
    Break,
    Continue,
    Goto(String),
    GotoExpr(Box<Expr>),
    Label { name: String, stmt: Box<Stmt> },
    StaticAssert { cond: Expr, msg: Option<String> },
    /// GNU nested function definition (block-scope function with body).
    NestedFunc(Box<FuncDef>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExtDecl {
    Func(FuncDef),
    Var(Decl),
    Typedef(Decl),
    StaticAssert { cond: Expr, msg: Option<String>, span: Span },
    AsmTop { template: String, span: Span },
}

#[derive(Clone, Debug, PartialEq)]
pub struct TranslationUnit {
    pub decls: Vec<ExtDecl>,
    pub structs: StructTable,
}

// ---------- layout / size helpers ----------

pub fn align_up(x: usize, a: usize) -> usize {
    if a == 0 { return x; }
    (x + a - 1) / a * a
}

pub fn size_of(ty: &Type, model: &DataModel, structs: &StructTable) -> Option<usize> {
    if let Some(a) = ty.align_override {
        let _ = a;
    }
    match &ty.kind {
        TypeKind::Void => Some(1),
        TypeKind::Bool => Some(1),
        TypeKind::Int { bits, .. } => Some((*bits as usize) / 8),
        TypeKind::Float { bits } => match bits {
            32 => Some(4),
            64 => Some(8),
            80 => Some(model.long_double_size),
            _ => Some(8),
        },
        TypeKind::Pointer(_) => Some(model.ptr_size),
        TypeKind::Array { elem, len } => {
            let n = match len {
                ArrayLen::Const(n) => *n,
                _ => return None,
            };
            Some(size_of(elem, model, structs)? * n)
        }
        TypeKind::Func { .. } => Some(model.ptr_size),
        TypeKind::Struct(id) | TypeKind::Union(id) => structs.structs.get(*id as usize).and_then(|s| {
            // Structures containing VLA members have no static size.
            fn has_dynamic_len(t: &Type, structs: &StructTable, depth: usize) -> bool {
                if depth > 40 { return false; }
                match &t.kind {
                    TypeKind::Array { elem, len } => {
                        matches!(len, ArrayLen::Dynamic(_)) || has_dynamic_len(elem, structs, depth + 1)
                    }
                    TypeKind::Struct(id) | TypeKind::Union(id) => {
                        structs.structs.get(*id as usize)
                            .map(|info| info.fields.iter().any(|f| has_dynamic_len(&f.ty, structs, depth + 1)))
                            .unwrap_or(false)
                    }
                    _ => false,
                }
            }
            if s.fields.iter().any(|f| has_dynamic_len(&f.ty, structs, 0)) {
                return None;
            }
            Some(match ty.align_override {
                Some(a) if a > 0 => align_up(s.size, a),
                _ => s.size,
            })
        }),
        TypeKind::Enum(id) => structs.enums.get(*id as usize).and_then(|e| size_of(&e.underlying, model, structs)),
    }
}

pub fn align_of(ty: &Type, model: &DataModel, structs: &StructTable) -> usize {
    if let Some(a) = ty.align_override {
        return a;
    }
    match &ty.kind {
        TypeKind::Void => 1,
        TypeKind::Bool => 1,
        TypeKind::Int { bits, .. } => {
            if *bits == 128 && model.is64() {
                16
            } else {
                ((*bits as usize) / 8).min(model.ptr_size.max(1))
            }
        }
        TypeKind::Float { bits } => match bits {
            32 => 4,
            64 => if model.is64() { 8 } else { 4 },
            80 => model.long_double_align,
            _ => 8,
        },
        TypeKind::Pointer(_) => model.ptr_size,
        TypeKind::Array { elem, .. } => align_of(elem, model, structs),
        TypeKind::Func { .. } => model.ptr_size,
        TypeKind::Struct(id) | TypeKind::Union(id) => structs.structs.get(*id as usize).map(|s| s.align).unwrap_or(1),
        TypeKind::Enum(id) => structs.enums.get(*id as usize).and_then(|e| Some(align_of(&e.underlying, model, structs))).unwrap_or(4),
    }
}

/// Integer promotion: types narrower than int promote to int (or unsigned int if needed).
pub fn promote_int(ty: &Type, model: &DataModel) -> Type {
    match &ty.kind {
        TypeKind::Int { bits, signed, .. } => {
            if *bits < 32 {
                if *bits < 32 && !signed && *bits == 32 { return Type::int(32, false); }
                // value-preserving: int can hold all values of types < int rank except
                // unsigned short on 32-bit-int platforms still fits signed int (max 65535).
                let _ = model;
                Type::int(32, true)
            } else {
                ty.clone()
            }
        }
        TypeKind::Bool => Type::int(32, true),
        TypeKind::Enum(id) => {
            let _ = id;
            Type::int(32, true)
        }
        _ => ty.clone(),
    }
}

/// Usual arithmetic conversions (simplified but correct for standard types).
pub fn usual_arith_type(a: &Type, b: &Type, model: &DataModel) -> Type {
    let a = promote_int(a, model);
    let b = promote_int(b, model);
    if a.is_float() || b.is_float() {
        // C11 6.3.1.8: long double > double > float; integers convert to
        // the chosen float type (so `long + float` yields float).
        let rank = |t: &Type| match &t.kind { TypeKind::Float { bits } => *bits, _ => 0 };
        let bits = rank(&a).max(rank(&b));
        return Type::float_ty(bits);
    }
    if a.is_integer() && b.is_integer() {
        // Result rank: highest rank among operands whose width equals the result width.
        let finish = |t: Type| -> Type {
            if let TypeKind::Int { bits, rank, .. } = &t.kind {
                let bits = *bits;
                let mut r = *rank;
                for o in [&a, &b] {
                    if let TypeKind::Int { bits: ob, rank: or_, .. } = &o.kind {
                        if *ob == bits && *or_ > r { r = *or_; }
                    }
                }
                return Type::int_r(bits, t.is_signed_int(), r);
            }
            t
        };
        let abits = match a.kind { TypeKind::Int { bits, .. } => bits, _ => 32 };
        let bbits = match b.kind { TypeKind::Int { bits, .. } => bits, _ => 32 };
        let asigned = a.is_signed_int();
        let bsigned = b.is_signed_int();
        let maxbits = abits.max(bbits);
        if asigned == bsigned {
            return finish(Type::int(maxbits, asigned));
        }
        // mixed: unsigned wins if its rank >= signed rank; else signed if it can hold all unsigned values.
        let (ubits, sbits) = if asigned { (bbits, abits) } else { (abits, bbits) };
        if ubits >= sbits {
            return finish(Type::int(ubits, false));
        }
        if sbits > ubits && sbits > 32 || (sbits == 64 && ubits < 64) {
            return finish(Type::int(sbits, true));
        }
        // signed bits > unsigned bits but unsigned is 32 and signed 32 handled above; fallthrough:
        if sbits > ubits {
            return finish(Type::int(sbits, true));
        }
        return finish(Type::int(maxbits, false));
    }
    a
}

/// Layout members into a struct/union. `members`: (name, type, bitfield width).
/// Returns (fields, total size, alignment). Anonymous struct/union members are kept as
/// fields with name None; parser may flatten them (lowering handles both).
/// `unnamed_bitfields_align` selects the AArch64 AAPCS64 rule where unnamed
/// bit-fields contribute their declared type's alignment; x86-64/RISC-V SysV
/// rules leave struct alignment unaffected by unnamed bit-fields.
pub fn layout_members(
    members: Vec<(Option<String>, Type, Option<u32>)>,
    packed: bool,
    is_union: bool,
    sso_reversed: bool,
    model: &DataModel,
    structs: &StructTable,
    unnamed_bitfields_align: bool,
) -> (Vec<Field>, usize, usize) {
    let natural_align = |t: &Type| -> usize {
        if packed { 1 } else { align_of(t, model, structs) }
    };
    let mut fields: Vec<Field> = Vec::new();
    let mut max_align: usize = 1;
    let mut union_size: u128 = 0;
    let align_up128 = |x: u128, a: u128| -> u128 {
        if a <= 1 { x } else { (x + a - 1) / a * a }
    };

    // Bit-cursor layout matching GCC on x86-64 SysV (verified against gcc
    // byte-pattern oracle): fields pack bit-tight in declaration order; a
    // field must not cross the boundary of an allocation unit of its declared
    // type's size (units aligned to that size from struct start) — pad to the
    // next unit boundary when it would. Struct alignment is the max member
    // alignment (bitfield declared types included).
    let mut cursor_bits: u128 = 0;
    let mut unit_bits: usize = 0;
    // scalar_storage_order (reversed) unit tracking: units are filled
    // from the most-significant bit down; unit size is the declared type
    // size of the field that starts the unit.
    let mut sso_unit_start: u128 = 0;
    let mut sso_unit_bits: u128 = 0;
    let mut sso_used: u128 = 0;

    for (name, ty, bf_width) in members {
        let m_align = natural_align(&ty);
        if let Some(width) = bf_width {
            let unnamed = name.is_none();
            if is_union {
                let csize = size_of(&ty, model, structs).unwrap_or(4);
                if unnamed && width == 0 {
                    if unnamed_bitfields_align {
                        max_align = max_align.max(align_of(&ty, model, structs));
                    }
                    continue;
                }
                let bf_off = if sso_reversed && width > 0 { (csize * 8 - width as usize) as u32 } else { 0 };
                let f = Field {
                    name,
                    ty: ty.clone(),
                    offset: 0,
                    bitfield: Some(Bitfield { width, container_offset: 0, container_size: csize, bit_offset: bf_off, container_ty: ty.clone(), sso_reversed }),
                };
                fields.push(f);
                if unnamed && !unnamed_bitfields_align {
                    union_size = union_size.max(((width as u128) + 7) / 8);
                } else {
                    union_size = union_size.max(csize as u128);
                    max_align = max_align.max(m_align);
                }
                continue;
            }
            let csize = size_of(&ty, model, structs).unwrap_or(4);
            let tbits = csize * 8;
            if width == 0 {
                // Zero-width bitfield: pad to the next unit boundary of its
                // type (even in packed structs, matching GCC).
                cursor_bits = align_up128(cursor_bits, tbits.max(8) as u128);
                if unnamed {
                    if unnamed_bitfields_align {
                        max_align = max_align.max(align_of(&ty, model, structs));
                    }
                } else {
                    max_align = max_align.max(m_align);
                }
                unit_bits = 0;
                sso_unit_bits = 0;
                sso_used = 0;
                continue;
            }
            if sso_reversed {
                let tbits128 = tbits as u128;
                if sso_unit_bits == 0 || sso_used + width as u128 > sso_unit_bits {
                    if sso_unit_bits > 0 {
                        cursor_bits = sso_unit_start + sso_unit_bits;
                    }
                    cursor_bits = align_up128(cursor_bits, tbits128);
                    sso_unit_start = cursor_bits;
                    sso_unit_bits = tbits128;
                    sso_used = 0;
                }
                let bit_off = (sso_unit_bits - sso_used - width as u128) as u32;
                fields.push(Field {
                    name,
                    ty: ty.clone(),
                    offset: (sso_unit_start / 8) as usize,
                    bitfield: Some(Bitfield { width, container_offset: (sso_unit_start / 8) as usize, container_size: (sso_unit_bits / 8) as usize, bit_offset: bit_off, container_ty: ty, sso_reversed: true }),
                });
                sso_used += width as u128;
                cursor_bits = sso_unit_start + sso_unit_bits;
                if !(unnamed && !unnamed_bitfields_align) {
                    max_align = max_align.max(m_align);
                }
                continue;
            }
            let _ = unit_bits;
            let tbits128 = tbits as u128;
            if !(unnamed && packed) && (cursor_bits % tbits128) + width as u128 > tbits128 {
                cursor_bits = align_up128(cursor_bits, tbits128);
            }
            let abs_bit = cursor_bits;
            let bit_offset = (abs_bit % 8) as u32;
            let cont_size = ((abs_bit % 8 + width as u128 + 7) / 8) as usize;
            fields.push(Field {
                name,
                ty: ty.clone(),
                offset: (abs_bit / 8) as usize,
                bitfield: Some(Bitfield { width, container_offset: (abs_bit / 8) as usize, container_size: cont_size, bit_offset, container_ty: ty, sso_reversed: false }),
            });
            cursor_bits += width as u128;
            if !(unnamed && !unnamed_bitfields_align) {
                max_align = max_align.max(m_align);
            }
            continue;
        }

        unit_bits = 0;
        sso_unit_bits = 0;
        sso_used = 0;
        if is_union {
            let sz = size_of(&ty, model, structs).unwrap_or(0);
            union_size = union_size.max(sz as u128);
            max_align = max_align.max(m_align);
            fields.push(Field { name, ty, offset: 0, bitfield: None });
        } else {
            let off_bits = align_up128(cursor_bits, (m_align * 8) as u128);
            let sz = size_of(&ty, model, structs).unwrap_or(0);
            fields.push(Field { name, ty, offset: (off_bits / 8) as usize, bitfield: None });
            cursor_bits = off_bits + sz as u128 * 8;
            max_align = max_align.max(m_align);
        }
    }

    if is_union {
        let size = align_up128(union_size, if packed { 1 } else { max_align as u128 }) as usize;
        (fields, size, if packed { 1 } else { max_align })
    } else {
        let nbytes = (cursor_bits + 7) / 8;
        let size = align_up128(nbytes, if packed { 1 } else { max_align as u128 }) as usize;
        (fields, size, if packed { 1 } else { max_align })
    }
}

// ---------- type_of / const_eval (shared by parser and lowering) ----------

fn is_null_pointer_constant(
    e: &Expr,
    env: &dyn Fn(&str) -> Option<Type>,
    enum_const: &dyn Fn(&str) -> Option<i128>,
    structs: &StructTable,
    model: &DataModel,
) -> bool {
    let t = type_of(e, env, enum_const, structs, model);
    if t.is_pointer() {
        // C 6.3.2.3p3: only an integer constant expression 0 cast to void *.
        if !matches!(&t.kind, TypeKind::Pointer(p) if p.is_void()) {
            return false;
        }
    } else if !t.is_integer() {
        return false;
    }
    const_eval_int(e, env, enum_const, structs, model) == Some(0)
}

/// Local variable declarations visible to the final expression of a GNU
/// statement expression. The parser pops the inner scope before callers ask
/// for the expression's type, so type_of must recover these bindings from the
/// retained statement AST.
fn stmt_expr_local_decls(body: &[Stmt]) -> Vec<(String, Type)> {
    let mut locals: Vec<(String, Type)> = Vec::new();
    for s in body {
        if let StmtKind::Decl(d) = &s.kind {
            if d.name.is_empty() {
                continue;
            }
            if let Some(existing) = locals.iter_mut().find(|(n, _)| n == &d.name) {
                existing.1 = d.ty.clone();
            } else {
                locals.push((d.name.clone(), d.ty.clone()));
            }
        }
    }
    locals
}

pub fn type_of(
    e: &Expr,
    env: &dyn Fn(&str) -> Option<Type>,
    enum_const: &dyn Fn(&str) -> Option<i128>,
    structs: &StructTable,
    model: &DataModel,
) -> Type {
    match &e.kind {
        ExprKind::Num { ty, .. } => ty.clone(),
        ExprKind::StrLit { ty, .. } => ty.clone(),
        ExprKind::Ident(name) => {
            if let Some(t) = env(name) { return t; }
            if enum_const(name).is_some() { return Type::int(32, true); }
            Type::int(32, true)
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let lt = type_of(lhs, env, enum_const, structs, model);
            let rt = type_of(rhs, env, enum_const, structs, model);
            // Vector arithmetic/comparison results keep the vector type.
            if !matches!(op, BinOp::LogAnd | BinOp::LogOr) {
                let ld = lt.decay();
                let rd = rt.decay();
                if ld.is_vector || rd.is_vector {
                    return if matches!(op, BinOp::Shl | BinOp::Shr) {
                        promote_int(&lt, model)
                    } else if ld.is_vector {
                        ld
                    } else {
                        rd
                    };
                }
                // Complex results: usual arithmetic conversion of elements.
                // (Comparisons yield int.)
                let ce = |t: &Type| -> Option<Type> {
                    if let TypeKind::Struct(id) = &t.kind {
                        if let Some(info) = structs.structs.get(*id as usize) {
                            if info.is_complex && !info.fields.is_empty() {
                                return Some(info.fields[0].ty.clone());
                            }
                        }
                    }
                    None
                };
                if (ce(&ld).is_some() || ce(&rd).is_some()) && matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge) {
                    return Type::int(32, true);
                }
                if let (Some(le), Some(re)) = (ce(&ld), ce(&rd)) {
                    let common = usual_arith_type(&le, &re, model);
                    for (i, s) in structs.structs.iter().enumerate() {
                        if s.is_complex && !s.fields.is_empty() && s.fields[0].ty == common {
                            return Type { kind: TypeKind::Struct(i as u32), quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false };
                        }
                    }
                    return ld;
                }
                if let Some(le) = ce(&ld) {
                    let common = if matches!(op, BinOp::Shl | BinOp::Shr) { promote_int(&le, model) } else { usual_arith_type(&le, &rd, model) };
                    for (i, s) in structs.structs.iter().enumerate() {
                        if s.is_complex && !s.fields.is_empty() && s.fields[0].ty == common {
                            return Type { kind: TypeKind::Struct(i as u32), quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false };
                        }
                    }
                    return ld;
                }
                if let Some(re) = ce(&rd) {
                    let common = usual_arith_type(&ld, &re, model);
                    for (i, s) in structs.structs.iter().enumerate() {
                        if s.is_complex && !s.fields.is_empty() && s.fields[0].ty == common {
                            return Type { kind: TypeKind::Struct(i as u32), quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false };
                        }
                    }
                    return rd;
                }
            }
            match op {
                BinOp::LogAnd | BinOp::LogOr | BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne => Type::int(32, true),
                BinOp::Add | BinOp::Sub => {
                    let lt = lt.decay();
                    let rt = rt.decay();
                    if lt.is_pointer() && (rt.is_integer() || rt.is_pointer()) && matches!(op, BinOp::Add) { return lt; }
                    if lt.is_pointer() && rt.is_integer() { return lt; }
                    if rt.is_pointer() && lt.is_integer() && matches!(op, BinOp::Add) { return rt; }
                    if lt.is_pointer() && rt.is_pointer() { return Type::int(model.long_size as u32 * 8, true); }
                    usual_arith_type(&lt, &rt, model)
                }
                BinOp::Shl | BinOp::Shr => promote_int(&lt, model),
                _ => usual_arith_type(&lt, &rt, model),
            }
        }
        ExprKind::Unary { op, expr } => {
            let t = type_of(expr, env, enum_const, structs, model);
            match op {
                UnOp::Deref => match t.kind {
                    TypeKind::Pointer(ref p) => (**p).clone(),
                    TypeKind::Array { ref elem, .. } => (**elem).clone(),
                    TypeKind::Func { .. } => t.clone(),
                    _ => Type::void(),
                },
                UnOp::Addr => Type::ptr(t),
                UnOp::PreInc | UnOp::PreDec | UnOp::PostInc | UnOp::PostDec => t,
                UnOp::Not => Type::int(32, true),
                UnOp::Pos => promote_int(&t, model),
                UnOp::Neg | UnOp::BitNot => promote_int(&t, model),
            }
        }
        ExprKind::Cast { ty, .. } => ty.clone(),
        ExprKind::Call { func, .. } => {
            let ft = type_of(func, env, enum_const, structs, model);
            let ft = ft.decay();
            match ft.kind {
                TypeKind::Pointer(ref p) => match &p.kind {
                    TypeKind::Func { ret, .. } => (**ret).clone(),
                    _ => Type::int(32, true),
                },
                TypeKind::Func { ret, .. } => (*ret).clone(),
                _ => Type::int(32, true),
            }
        }
        ExprKind::Member { obj, field, arrow } => {
            let ot = type_of(obj, env, enum_const, structs, model);
            let inner = if *arrow {
                // The left operand of `->` undergoes array-to-pointer decay;
                // this matters for typedef'd array members such as
                // cpumask_var_t (array of struct cpumask when OFFSTACK=n).
                let decayed = ot.decay();
                match &decayed.kind { TypeKind::Pointer(ref p) => (**p).clone(), _ => ot.clone() }
            } else { ot };
            let mut ft = struct_field_type(&inner, field, structs).unwrap_or_else(|| Type::int(32, true));
            // C11 6.5.2.3p3: a member of a const/volatile-qualified struct
            // (or pointed-to struct via ->) is so-qualified. For array
            // members the qualifier applies to the element type so address-
            // of-element yields e.g. `const char *` (PostgreSQL unconstify).
            if inner.quals.is_const || inner.quals.is_volatile {
                fn apply_quals(ty: &mut Type, c: bool, v: bool) {
                    match &mut ty.kind {
                        TypeKind::Array { elem, .. } => apply_quals(elem, c, v),
                        _ => {
                            ty.quals.is_const |= c;
                            ty.quals.is_volatile |= v;
                        }
                    }
                }
                apply_quals(&mut ft, inner.quals.is_const, inner.quals.is_volatile);
            }
            ft
        }
        ExprKind::Index { base, .. } => {
            let bt = type_of(base, env, enum_const, structs, model).decay();
            match bt.kind { TypeKind::Pointer(ref p) => (**p).clone(), _ => Type::int(32, true) }
        }
        ExprKind::Ternary { then_e, else_e, .. } => {
            // Conditional operands undergo array/function decay before the
            // pointer/null-pointer and arithmetic type rules are applied.
            let tt = type_of(then_e, env, enum_const, structs, model).decay();
            let et = type_of(else_e, env, enum_const, structs, model).decay();
            if tt.is_pointer() && et.is_pointer() {
                // A null pointer constant yields the other operand's pointer
                // type (kernel __is_constexpr relies on this distinction).
                let then_null = is_null_pointer_constant(then_e, env, enum_const, structs, model);
                let else_null = is_null_pointer_constant(else_e, env, enum_const, structs, model);
                if then_null && !else_null { return et; }
                if else_null && !then_null { return tt; }
                let tt_void = matches!(&tt.kind, TypeKind::Pointer(p) if p.is_void());
                let et_void = matches!(&et.kind, TypeKind::Pointer(p) if p.is_void());
                if tt_void || et_void { return Type::ptr(Type::void()); }
                return tt;
            }
            if tt.is_pointer() && et.is_integer() { return tt; }
            if et.is_pointer() && tt.is_integer() { return et; }
            if tt.is_void() || et.is_void() { return Type::void(); }
            if tt.is_integer() && et.is_integer() { return usual_arith_type(&tt, &et, model); }
            if tt.is_float() || et.is_float() { return usual_arith_type(&tt, &et, model); }
            tt
        }
        ExprKind::Assign { op, lhs, .. } => {
            if matches!(op, AssignOp::Eq) { type_of(lhs, env, enum_const, structs, model) } else { type_of(lhs, env, enum_const, structs, model) }
        }
        ExprKind::Comma { rhs, .. } => type_of(rhs, env, enum_const, structs, model),
        ExprKind::StmtExpr { body } => {
            // type of last expression statement, with declarations from the
            // statement expression's own body in scope.
            let locals = stmt_expr_local_decls(body);
            let env_with_locals = |name: &str| -> Option<Type> {
                locals
                    .iter()
                    .rev()
                    .find(|(n, _)| n == name)
                    .map(|(_, t)| t.clone())
                    .or_else(|| env(name))
            };
            for s in body.iter().rev() {
                if let StmtKind::Expr(Some(e)) = &s.kind {
                    return type_of(e, &env_with_locals, enum_const, structs, model);
                }
            }
            Type::void()
        }
        ExprKind::CompoundLit { ty, .. } => ty.clone(),
        ExprKind::SizeofType(_) | ExprKind::SizeofExpr(_) | ExprKind::AlignofType(_) | ExprKind::AlignofExpr(_) => {
            Type::int(model.long_size as u32 * 8, false)
        }
        ExprKind::Generic { fallback, .. } => type_of(fallback, env, enum_const, structs, model),
        ExprKind::LabelAddr(_) => Type::ptr(Type::void()),
        ExprKind::VaArg { ty, .. } => ty.clone(),
        ExprKind::Builtin { name, args } => {
            if matches!(name.as_str(), "conj" | "conjf" | "conjl" | "__builtin_conj" | "__builtin_conjf" | "__builtin_conjl") && !args.is_empty() {
                return type_of(&args[0], env, enum_const, structs, model);
            }
            if (name == "shuffle" || name == "__builtin_shuffle") && args.len() >= 2 {
                let v1ty = type_of(&args[0], env, enum_const, structs, model);
                let mty = type_of(args.last().unwrap(), env, enum_const, structs, model);
                if let (Some(elem), mc) = (v1ty.vector_elem(), mty.vector_count()) {
                    let esz = size_of(&elem, model, structs).unwrap_or(4);
                    if mc > 0 {
                        return Type::vector(elem, mc, mc * esz);
                    }
                }
            }
            builtin_return_type(name, model)
        }
        ExprKind::Asm { .. } => Type::void(),
    }
}

pub fn builtin_return_type(name: &str, model: &DataModel) -> Type {
    match name {
        "expect" | "__builtin_expect" => Type::int(model.long_size as u32 * 8, true),
        "constant_p" | "__builtin_constant_p" => Type::int(32, true),
        "choose_expr" | "__builtin_choose_expr" => Type::int(32, true),
        "bswap16" | "__builtin_bswap16" => Type::int(16, false),
        "bswap32" | "__builtin_bswap32" => Type::int(32, false),
        "bswap64" | "__builtin_bswap64" => Type::int(64, false),
        _ => Type::int(32, true),
    }
}

/// Find field type, flattening anonymous struct/union members.
pub fn struct_field_type(ty: &Type, field: &str, structs: &StructTable) -> Option<Type> {
    let id = match &ty.kind {
        TypeKind::Struct(id) | TypeKind::Union(id) => *id as usize,
        _ => return None,
    };
    let info = structs.structs.get(id)?;
    for f in &info.fields {
        if f.name.as_deref() == Some(field) {
            return Some(f.ty.clone());
        }
        if f.name.is_none() {
            if let Some(t) = struct_field_type(&f.ty, field, structs) {
                return Some(t);
            }
        }
    }
    None
}

pub fn struct_field_info<'a>(ty: &Type, field: &str, structs: &'a StructTable) -> Option<(&'a Field, Vec<usize>)> {
    // Returns field plus path of field indexes through anonymous members (offsets summed by caller).
    fn search<'a>(info: &'a StructInfo, field: &str, structs: &'a StructTable, path: &mut Vec<usize>) -> Option<(&'a Field, Vec<usize>)> {
        for (i, f) in info.fields.iter().enumerate() {
            if f.name.as_deref() == Some(field) {
                let mut p = path.clone();
                p.push(i);
                return Some((f, p));
            }
            if f.name.is_none() {
                let sub_id = match &f.ty.kind {
                    TypeKind::Struct(id) | TypeKind::Union(id) => *id as usize,
                    _ => continue,
                };
                if let Some(sub) = structs.structs.get(sub_id) {
                    path.push(i);
                    if let Some(r) = search(sub, field, structs, path) {
                        return Some(r);
                    }
                    path.pop();
                }
            }
        }
        None
    }
    let id = match &ty.kind {
        TypeKind::Struct(id) | TypeKind::Union(id) => *id as usize,
        _ => return None,
    };
    let info = structs.structs.get(id)?;
    search(info, field, structs, &mut Vec::new())
}

/// Total byte offset of a field path (through anonymous members), for member access lowering.
pub fn field_byte_offset(ty: &Type, field: &str, structs: &StructTable) -> Option<(usize, Type, Option<Bitfield>)> {
    let (_, path) = struct_field_info(ty, field, structs)?;
    let root_id = match &ty.kind { TypeKind::Struct(id) | TypeKind::Union(id) => *id as usize, _ => return None };
    let mut cur = structs.structs.get(root_id)?;
    let mut off = 0usize;
    let mut result: Option<(usize, Type, Option<Bitfield>)> = None;
    for (step, idx) in path.iter().enumerate() {
        let fld = &cur.fields[*idx];
        off += fld.offset;
        if step == path.len() - 1 {
            result = Some((off, fld.ty.clone(), fld.bitfield.clone()));
        } else {
            let sub_id = match &fld.ty.kind { TypeKind::Struct(id) | TypeKind::Union(id) => *id as usize, _ => return None };
            cur = structs.structs.get(sub_id)?;
        }
    }
    result
}

/// Compile-time-constant predicate for __builtin_constant_p: integer/float
/// constants, string literals, address constants, and compounds thereof.
pub fn is_compile_time_constant(
    e: &Expr,
    env: &dyn Fn(&str) -> Option<Type>,
    enum_const: &dyn Fn(&str) -> Option<i128>,
    structs: &StructTable,
    model: &DataModel,
) -> bool {
    if const_eval_int(e, env, enum_const, structs, model).is_some() {
        return true;
    }
    if const_eval_float(e, env, enum_const, structs, model).is_some() {
        return true;
    }
    match &e.kind {
        ExprKind::StrLit { .. } | ExprKind::CompoundLit { .. } | ExprKind::LabelAddr(_) => true,
        ExprKind::Unary { op: UnOp::Addr, expr } => is_compile_time_constant(expr, env, enum_const, structs, model),
        ExprKind::Cast { expr, .. } => is_compile_time_constant(expr, env, enum_const, structs, model),
        ExprKind::Binary { lhs, rhs, .. } => {
            is_compile_time_constant(lhs, env, enum_const, structs, model)
                && is_compile_time_constant(rhs, env, enum_const, structs, model)
        }
        ExprKind::Unary { expr, .. } => is_compile_time_constant(expr, env, enum_const, structs, model),
        ExprKind::Ternary { cond, then_e, else_e, .. } => {
            is_compile_time_constant(cond, env, enum_const, structs, model)
                && is_compile_time_constant(then_e, env, enum_const, structs, model)
                && is_compile_time_constant(else_e, env, enum_const, structs, model)
        }
        ExprKind::Builtin { name, args } if name == "expect" || name == "__builtin_expect" => {
            args.first().map(|a| is_compile_time_constant(a, env, enum_const, structs, model)).unwrap_or(false)
        }
        ExprKind::Ident(_) => false,
        _ => false,
    }
}

pub fn const_eval_int(
    e: &Expr,
    env: &dyn Fn(&str) -> Option<Type>,
    enum_const: &dyn Fn(&str) -> Option<i128>,
    structs: &StructTable,
    model: &DataModel,
) -> Option<i128> {
    match &e.kind {
        ExprKind::Num { ty, uval, fval, .. } => {
            if ty.is_float() {
                Some(*fval as i128)
            } else {
                Some(*uval as i128)
            }
        }
        ExprKind::Ident(name) => enum_const(name),
        ExprKind::Cast { ty, expr } => {
            let src_ty = type_of(expr, env, enum_const, structs, model);
            let v = if src_ty.is_float() {
                let fv = const_eval_float(expr, env, enum_const, structs, model)?;
                if matches!(ty.kind, TypeKind::Bool) {
                    return Some(if fv != 0.0 { 1 } else { 0 });
                }
                fv as i128
            } else {
                const_eval_int(expr, env, enum_const, structs, model)?
            };
            match &ty.kind {
                TypeKind::Bool => Some(if v != 0 { 1 } else { 0 }),
                TypeKind::Float { .. } => Some(v),
                TypeKind::Int { bits, signed, .. } => Some(truncate_int(v as u128, *bits, *signed) as i128),
                TypeKind::Enum(_) => Some(truncate_int(v as u128, model.int_size as u32 * 8, true) as i128),
                _ => Some(v),
            }
        }
        ExprKind::Unary { op, expr } => {
            match op {
                UnOp::Neg => const_eval_int(expr, env, enum_const, structs, model).map(|v| -v),
                UnOp::Pos => const_eval_int(expr, env, enum_const, structs, model),
                UnOp::Not => const_eval_int(expr, env, enum_const, structs, model).map(|v| if v == 0 { 1 } else { 0 }),
                UnOp::BitNot => const_eval_int(expr, env, enum_const, structs, model).map(|v| !v),
                UnOp::Addr => None,
                _ => None,
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            // Operate in the C semantics types: truncate operands to the
            // usual-arithmetic-conversion type (promoted lhs for shifts)
            // and truncate the result, so e.g. (x<<32)>>32 on long long
            // folds like runtime code instead of in unbounded i128.
            let lt = type_of(lhs, env, enum_const, structs, model);
            let rt = type_of(rhs, env, enum_const, structs, model);
            let trunc_to = |v: i128, t: &Type| -> i128 {
                match &t.kind {
                    TypeKind::Int { bits, signed, .. } => truncate_int(v as u128, *bits, *signed) as i128,
                    TypeKind::Enum(_) => truncate_int(v as u128, model.int_size as u32 * 8, true) as i128,
                    TypeKind::Bool => if v != 0 { 1 } else { 0 },
                    _ => v,
                }
            };
            let lraw = const_eval_int(lhs, env, enum_const, structs, model)?;
            if matches!(op, BinOp::LogAnd | BinOp::LogOr) {
                // Short-circuit: a constant-false LHS of && (or constant-true
                // LHS of ||) determines the result without const-evaluating a
                // non-constant RHS (e.g. `0 && undefined_fn()` guards).
                let pt = &promote_int(&lt, model);
                let l = trunc_to(lraw, pt);
                if matches!(op, BinOp::LogAnd) && l == 0 {
                    return Some(0);
                }
                if matches!(op, BinOp::LogOr) && l != 0 {
                    return Some(1);
                }
                let rraw = const_eval_int(rhs, env, enum_const, structs, model)?;
                let r = trunc_to(rraw, &promote_int(&rt, model));
                return Some(if r != 0 { 1 } else { 0 });
            }
            let rraw = const_eval_int(rhs, env, enum_const, structs, model)?;
            let is_cmp = matches!(op, BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne);
            let is_shift = matches!(op, BinOp::Shl | BinOp::Shr);
            let is_logical = matches!(op, BinOp::LogAnd | BinOp::LogOr);
            let result_ty = if is_shift {
                promote_int(&lt, model)
            } else if is_cmp || is_logical {
                Type::int(32, true)
            } else {
                usual_arith_type(&lt, &rt, model)
            };
            let (l, r) = if is_shift {
                (trunc_to(lraw, &result_ty), rraw)
            } else if is_logical {
                (trunc_to(lraw, &promote_int(&lt, model)), trunc_to(rraw, &promote_int(&rt, model)))
            } else if is_cmp {
                let ct = usual_arith_type(&lt, &rt, model);
                (trunc_to(lraw, &ct), trunc_to(rraw, &ct))
            } else {
                let ct = &result_ty;
                (trunc_to(lraw, ct), trunc_to(rraw, ct))
            };
            let v = match op {
                BinOp::Add => l + r,
                BinOp::Sub => l - r,
                BinOp::Mul => l * r,
                BinOp::Div => if r == 0 { return None; } else { l / r },
                BinOp::Mod => if r == 0 { return None; } else { l % r },
                BinOp::Shl => l << (r as u32),
                BinOp::Shr => l >> (r as u32),
                BinOp::Lt => if l < r { 1 } else { 0 },
                BinOp::Gt => if l > r { 1 } else { 0 },
                BinOp::Le => if l <= r { 1 } else { 0 },
                BinOp::Ge => if l >= r { 1 } else { 0 },
                BinOp::Eq => if l == r { 1 } else { 0 },
                BinOp::Ne => if l != r { 1 } else { 0 },
                BinOp::BitAnd => l & r,
                BinOp::BitOr => l | r,
                BinOp::BitXor => l ^ r,
                BinOp::LogAnd => if l != 0 && r != 0 { 1 } else { 0 },
                BinOp::LogOr => if l != 0 || r != 0 { 1 } else { 0 },
            };
            Some(trunc_to(v, &result_ty))
        }
        ExprKind::Ternary { cond, then_e, else_e, .. } => {
            let c = const_eval_int(cond, env, enum_const, structs, model)?;
            if c != 0 {
                const_eval_int(then_e, env, enum_const, structs, model)
            } else {
                const_eval_int(else_e, env, enum_const, structs, model)
            }
        }
        ExprKind::Comma { lhs, rhs } => {
            // Both operands are evaluated; only fold when the left side has
            // no side effects (so lowering cannot drop an assignment/call).
            const_eval_int(lhs, env, enum_const, structs, model)?;
            const_eval_int(rhs, env, enum_const, structs, model)
        }
        ExprKind::SizeofType(t) => size_of(t, model, structs).map(|s| s as i128),
        ExprKind::SizeofExpr(inner) => {
            let t = type_of(inner, env, enum_const, structs, model);
            size_of(&t, model, structs).map(|s| s as i128)
        }
        ExprKind::AlignofType(t) => Some(align_of(t, model, structs) as i128),
        ExprKind::AlignofExpr(inner) => {
            let t = type_of(inner, env, enum_const, structs, model);
            Some(align_of(&t, model, structs) as i128)
        }
        ExprKind::Generic { controlling, assoc, fallback, .. } => {
            let mut ct = type_of(controlling, env, enum_const, structs, model).decay();
            ct.quals = Quals::default();
            for (t, e) in assoc {
                match t {
                    None => return const_eval_int(e, env, enum_const, structs, model),
                    Some(at) => {
                        if types_compatible_qualified(&ct, at, structs, model) {
                            return const_eval_int(e, env, enum_const, structs, model);
                        }
                    }
                }
            }
            const_eval_int(fallback, env, enum_const, structs, model)
        }
        ExprKind::Builtin { name, args } => {
            if (name == "constant_p" || name == "__builtin_constant_p") && args.len() == 1 {
                return Some(if is_compile_time_constant(&args[0], env, enum_const, structs, model) { 1 } else { 0 });
            }
            if (name == "expect" || name == "__builtin_expect") && args.len() >= 1 {
                return const_eval_int(&args[0], env, enum_const, structs, model);
            }
            const_bit_builtin(name, args, env, enum_const, structs, model)
        }
        _ => None,
    }
}

fn const_bit_builtin(
    name: &str,
    args: &[Expr],
    env: &dyn Fn(&str) -> Option<Type>,
    enum_const: &dyn Fn(&str) -> Option<i128>,
    structs: &StructTable,
    model: &DataModel,
) -> Option<i128> {
    if args.len() != 1 {
        return None;
    }
    let name = name.strip_prefix("__builtin_").unwrap_or(name);
    if matches!(name, "bswap16" | "bswap32" | "bswap64") {
        let v = const_eval_int(&args[0], env, enum_const, structs, model)?;
        let bits: u32 = match name {
            "bswap16" => 16,
            "bswap32" => 32,
            _ => 64,
        };
        let mask: u64 = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
        let u = (v as u128 as u64) & mask;
        let swapped = match bits {
            16 => (u as u16).swap_bytes() as u64,
            32 => (u as u32).swap_bytes() as u64,
            _ => u.swap_bytes(),
        };
        return Some(swapped as i128);
    }
    let base = name.trim_end_matches('l');
    if !matches!(base, "ffs" | "clz" | "ctz" | "popcount" | "parity" | "clrsb") {
        return None;
    }
    // Only the l/ll suffixed forms of these builtins exist; reject unknown
    // trailing letters instead of folding them as a 32-bit variant.
    let suffix = &name[base.len()..];
    if !matches!(suffix, "" | "l" | "ll") {
        return None;
    }
    let width: u32 = if suffix == "ll" {
        64
    } else if suffix == "l" {
        (model.long_size as u32) * 8
    } else {
        32
    };
    let v = const_eval_int(&args[0], env, enum_const, structs, model)?;
    let mask: u64 = if width >= 64 { u64::MAX } else { (1u64 << width) - 1 };
    let u = (v as u128 as u64) & mask;
    let res = match base {
        "ffs" => {
            if u == 0 { 0 } else { (u.trailing_zeros() + 1) as i128 }
        }
        "clz" => {
            if u == 0 {
                width as i128
            } else {
                (u.leading_zeros() - (64 - width)) as i128
            }
        }
        "ctz" => {
            if u == 0 { width as i128 } else { u.trailing_zeros() as i128 }
        }
        "popcount" => u.count_ones() as i128,
        "parity" => (u.count_ones() & 1) as i128,
        "clrsb" => {
            let sign = (u >> (width - 1)) & 1;
            let y = if sign == 1 { (!u) & mask } else { u };
            let lz = if y == 0 { width } else { u.leading_zeros() - (64 - width) };
            (lz as i128) - 1
        }
        _ => return None,
    };
    Some(res)
}

pub fn truncate_int(v: u128, bits: u32, signed: bool) -> i128 {
    if bits >= 128 {
        return v as i128;
    }
    let mask: u128 = if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 };
    let x = v & mask;
    if signed && bits > 0 && (x >> (bits - 1)) & 1 == 1 {
        // sign extend
        ((x as i128) << (128 - bits)) >> (128 - bits)
    } else {
        x as i128
    }
}

pub fn const_eval_float(
    e: &Expr,
    env: &dyn Fn(&str) -> Option<Type>,
    enum_const: &dyn Fn(&str) -> Option<i128>,
    structs: &StructTable,
    model: &DataModel,
) -> Option<f64> {
    match &e.kind {
        ExprKind::Num { ty, uval, fval, .. } => {
            if ty.is_float() {
                // Float literals carry the f64 decimal parse; round to the
                // literal's own width (f32 suffix literals) so static-init
                // folding matches runtime codegen exactly.
                Some(match ty.kind { TypeKind::Float { bits: 32 } => (*fval as f32) as f64, _ => *fval })
            } else { Some(*uval as i128 as f64) }
        }
        ExprKind::Cast { ty, expr } => {
            let v = const_eval_float(expr, env, enum_const, structs, model)?;
            Some(if matches!(ty.kind, TypeKind::Float { bits: 32 }) {
                (v as f32) as f64
            } else if matches!(ty.kind, TypeKind::Bool) {
                if v != 0.0 { 1.0 } else { 0.0 }
            } else if ty.is_integer() {
                let iv = v as i128;
                let (bits, signed) = match &ty.kind {
                    TypeKind::Int { bits, signed, .. } => (*bits, *signed),
                    TypeKind::Bool => (8, false),
                    TypeKind::Enum(_) => (model.int_size as u32 * 8, true),
                    _ => (64, true),
                };
                truncate_int(iv as u128, bits, signed) as f64
            } else { v })
        }
        ExprKind::Unary { op, expr } => {
            let v = const_eval_float(expr, env, enum_const, structs, model)?;
            Some(match op { UnOp::Neg => -v, UnOp::Pos => v, _ => return None })
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let l = const_eval_float(lhs, env, enum_const, structs, model)?;
            let r = const_eval_float(rhs, env, enum_const, structs, model)?;
            Some(match op {
                BinOp::Add => l + r,
                BinOp::Sub => l - r,
                BinOp::Mul => l * r,
                BinOp::Div => l / r,
                _ => return None,
            })
        }
        ExprKind::SizeofType(t) => size_of(t, model, structs).map(|s| s as f64),
        ExprKind::SizeofExpr(inner) => {
            let t = type_of(inner, env, enum_const, structs, model);
            size_of(&t, model, structs).map(|s| s as f64)
        }
        ExprKind::AlignofType(t) => Some(align_of(t, model, structs) as f64),
        ExprKind::AlignofExpr(inner) => {
            let t = type_of(inner, env, enum_const, structs, model);
            Some(align_of(&t, model, structs) as f64)
        }
        ExprKind::Ternary { cond, then_e, else_e, .. } => {
            let c = const_eval_int(cond, env, enum_const, structs, model)?;
            if c != 0 {
                const_eval_float(then_e, env, enum_const, structs, model)
            } else {
                const_eval_float(else_e, env, enum_const, structs, model)
            }
        }
        ExprKind::Comma { lhs, rhs } => {
            // Both operands are evaluated; only fold when the left side has
            // no side effects (so lowering cannot drop an assignment/call).
            const_eval_int(lhs, env, enum_const, structs, model)?;
            const_eval_float(rhs, env, enum_const, structs, model)
        }
        _ => {
            let _ = (env, enum_const, structs, model);
            None
        }
    }
}

pub fn types_compatible(a: &Type, b: &Type, structs: &StructTable, model: &DataModel) -> bool {
    // Top-level qualifiers are ignored; nested qualifiers are significant.
    let a2 = a.unqualified();
    let b2 = b.unqualified();
    types_compatible_q(&a2, &b2, structs, model, true)
}

/// Qualifier-sensitive compatibility for _Generic association matching:
/// after lvalue conversion of the controlling expression, `const int`
/// associations do not match a plain `int` controlling type (and vice versa),
/// while pointee qualifiers (`const int*`) remain significant.
pub fn types_compatible_qualified(a: &Type, b: &Type, structs: &StructTable, model: &DataModel) -> bool {
    types_compatible_q(a, b, structs, model, true)
}

fn types_compatible_q(a: &Type, b: &Type, structs: &StructTable, model: &DataModel, qualified: bool) -> bool {
    if qualified && a.quals != b.quals {
        return false;
    }
    match (&a.kind, &b.kind) {
        (TypeKind::Void, TypeKind::Void) => true,
        (TypeKind::Bool, TypeKind::Bool) => true,
        (TypeKind::Int { bits: x, signed: s1, rank: r1 }, TypeKind::Int { bits: y, signed: s2, rank: r2 }) => x == y && s1 == s2 && r1 == r2,
        (TypeKind::Float { bits: x }, TypeKind::Float { bits: y }) => x == y,
        (TypeKind::Pointer(x), TypeKind::Pointer(y)) => types_compatible_q(x, y, structs, model, qualified),
        (TypeKind::Array { elem: x, len: lx }, TypeKind::Array { elem: y, len: ly }) => {
            if a.is_vector != b.is_vector {
                return false;
            }
            if !types_compatible_q(x, y, structs, model, qualified) {
                return false;
            }
            match (lx, ly) {
                (ArrayLen::Const(p), ArrayLen::Const(q)) => p == q,
                _ => true,
            }
        }
        (TypeKind::Func { ret: x, params: px, variadic: vx }, TypeKind::Func { ret: y, params: py, variadic: vy }) => {
            vx == vy && types_compatible_q(x, y, structs, model, qualified) && px.len() == py.len()
                && px.iter().zip(py.iter()).all(|(p, q)| types_compatible_q(p, q, structs, model, qualified))
        }
        (TypeKind::Struct(x), TypeKind::Struct(y)) => x == y,
        (TypeKind::Union(x), TypeKind::Union(y)) => x == y,
        (TypeKind::Enum(x), TypeKind::Enum(y)) => x == y,
        (TypeKind::Enum(_), TypeKind::Int { .. }) | (TypeKind::Int { .. }, TypeKind::Enum(_)) => false,
        _ => false,
    }
}

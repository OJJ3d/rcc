//! Recursive-descent C parser (C11 + GNU extensions). Owner: parser agent.
//! Supports nested declarators, scoped tags/typedefs/enum constants, GNU statement
//! expressions, typeof, attributes, asm, builtins (offsetof/types_compatible/
//! choose_expr folded), designated initializers, case ranges, labels-as-values,
//! compound literals, _Generic, _Atomic, __builtin_va_list synthesis.

use crate::ast::{
    align_of, const_eval_int, layout_members, size_of, struct_field_type, type_of, types_compatible,
    ArrayLen, AsmOperand, Attr, AttrArg, BinOp, DataModel, Decl, Designator, Expr, ExprKind, ExtDecl,
    FuncDef, InitItem, Initializer, Quals, Stmt, StmtKind, Storage, StructInfo, StructTable,
    TranslationUnit, Type, TypeKind, UnOp, AssignOp,
};
use crate::token::{CharKind, NumLit, SourceMap, Span, TokKind, Token};
use std::collections::HashMap;

#[derive(Clone, Copy, Debug)]
pub struct ParseOpts {
    /// Accepted from driver options; kept on the parser contract for target-specific parsing.
    #[allow(dead_code)]
    pub freestanding: bool,
    pub arch: crate::target::Arch,
}

type R<T> = Result<T, String>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum TagKind { Struct, Union, Enum }

#[derive(Clone, Default)]
struct Scope {
    typedefs: HashMap<String, Type>,
    vars: HashMap<String, Type>,
    enums: HashMap<String, i128>,
    tags: HashMap<(TagKind, String), u32>,
    /// GNU `__label__` block-scoped local labels: source name -> unique AST name.
    labels: HashMap<String, String>,
}

#[derive(Clone, Debug)]
struct DeclSpec {
    base: Option<Type>,
    storage: Option<Storage>,
    quals: Quals,
    attrs: Vec<Attr>,
    align_override: Option<usize>,
    has_type: bool,
    complex: bool,
    auto_type: bool,
}
impl DeclSpec {
    fn new() -> Self { Self { base: None, storage: None, quals: Quals::default(), attrs: Vec::new(), align_override: None, has_type: false, complex: false, auto_type: false } }
    fn base_or_int(&self) -> Type { self.base.clone().unwrap_or_else(|| Type::int(32, true)) }
}

#[derive(Clone, Debug, PartialEq)]
enum Wrap {
    Pointer(Quals),
    Array(ArrayLen),
    Func { params: Vec<Type>, names: Vec<String>, variadic: bool, unspecified: bool, kr: bool },
}

#[derive(Clone, Debug, Default)]
struct Declared {
    name: Option<String>,
    wraps: Vec<Wrap>,
    attrs: Vec<Attr>,
}

struct RawDecl { decl: Decl, is_func: bool, param_names: Vec<String> }

#[derive(Clone)]
struct SavedState {
    structs: StructTable,
    scopes: Vec<Scope>,
    va_list: Option<u32>,
}

#[derive(Clone, Copy)]
struct Snapshot {
    pos: usize,
    index: usize,
}

pub struct Parser<'a> {
    toks: Vec<Token>,
    pos: usize,
    map: &'a SourceMap,
    model: &'a DataModel,
    #[allow(dead_code)]
    opts: ParseOpts,
    structs: StructTable,
    scopes: Vec<Scope>,
    va_list: Option<u32>,
    cur_func: Option<String>,
    local_label_counter: usize,
    /// Active speculative-parse checkpoints. Each entry starts as None; the
    /// full parser state is cloned lazily only if a mutation occurs while the
    /// checkpoint is live, so casts over large struct tables stay O(1).
    checkpoints: Vec<Option<SavedState>>,
}

pub fn parse(tokens: Vec<Token>, map: &SourceMap, model: &DataModel, opts: ParseOpts) -> Result<TranslationUnit, String> {
    let mut p = Parser {
        toks: tokens, pos: 0, map, model, opts,
        structs: StructTable::new(),
        scopes: vec![Scope::default()],
        va_list: None,
        cur_func: None,
        local_label_counter: 0,
        checkpoints: Vec::new(),
    };
    // Pre-intern common _Complex types so mixed-operand operations can
    // name their result type during lowering (structs are immutable there).
    let eager_elems = [
        Type::float_ty(32), Type::float_ty(64), Type::float_ty(80),
        Type::int(8, true), Type::int(8, false), Type::int(16, true), Type::int(16, false),
        Type::int(32, true), Type::int(32, false),
        Type::int_r((p.model.long_size * 8) as u32, true, 4), Type::int_r((p.model.long_size * 8) as u32, false, 4),
        Type::int_r(64, true, 5), Type::int_r(64, false, 5),
        Type::int(128, true), Type::int(128, false),
    ];
    for e in eager_elems {
        p.complex_type(e);
    }
    p.parse_tu()
}

fn norm_punct(s: &str) -> &str {
    match s {
        "<%" => "{", "%>" => "}", "<:" => "[", ":>" => "]", "%:" => "#", "%:%:" => "##",
        other => other,
    }
}

/// Propagate `__attribute__((noreturn))` onto function / pointer-to-function
/// types declared with it (including typedefs), so calls through typedefs
/// and function pointers carry the same non-returning property as direct calls.
fn mark_decl_noreturn(ty: &mut Type, attrs: &[Attr]) {
    fn reaches_func(ty: &Type) -> bool {
        match &ty.kind {
            TypeKind::Func { .. } => true,
            TypeKind::Pointer(p) => reaches_func(p),
            _ => false,
        }
    }
    if attrs.iter().any(|a| a.name == "noreturn") && reaches_func(ty) {
        ty.noreturn = true;
    }
}

fn mark_decl_returns_twice(ty: &mut Type, attrs: &[Attr], name: Option<&str>) {
    fn reaches_func(ty: &Type) -> bool {
        match &ty.kind {
            TypeKind::Func { .. } => true,
            TypeKind::Pointer(p) => reaches_func(p),
            _ => false,
        }
    }
    let attributed = attrs.iter().any(|a| a.name == "returns_twice");
    let builtin = matches!(name, Some("setjmp" | "_setjmp" | "sigsetjmp" | "__sigsetjmp"));
    if (attributed || builtin) && reaches_func(ty) {
        ty.returns_twice = true;
    }
}

/// C11/C23 `_FloatN` / `_FloatNx` extended float types (glibc headers use
/// them under `_GNU_SOURCE`). Mapped onto the float widths we can emit:
/// Nx variants take the next wider supported format, 128 maps to the
/// 80-bit long-double representation like `__float128`.
fn floatn_bits(s: &str) -> Option<u32> {
    match s {
        "_Float16" | "__bf16" | "_BFloat16" => Some(16),
        "_Float32" => Some(32),
        "_Float64" => Some(64),
        "_Float32x" => Some(64),
        "_Float64x" => Some(80),
        "_Float128" | "_Float128x" => Some(80),
        _ => None,
    }
}

fn is_keyword_like(s: &str) -> bool {
    matches!(s,
        "void"|"char"|"short"|"int"|"long"|"float"|"double"|"signed"|"unsigned"|"_Bool"|
        "struct"|"union"|"enum"|"typedef"|"extern"|"static"|"auto"|"register"|"inline"|"restrict"|
        "const"|"volatile"|"_Atomic"|"_Generic"|"_Static_assert"|"_Alignas"|"_Alignof"|"sizeof"|
        "typeof"|"__typeof__"|"__typeof"|"_Noreturn"|"_Thread_local"|"_Complex"|"_Imaginary"|
        "if"|"else"|"while"|"do"|"for"|"switch"|"case"|"default"|"break"|"continue"|"goto"|"return"|
        "__extension__"|"__attribute__"|"__attribute"|"__asm__"|"__asm"|"asm"|"__volatile__"|"__volatile"|
        "__const__"|"__const"|"__restrict__"|"__restrict"|"__signed__"|"__signed"|"__inline__"|"__inline"|
        "__alignof__"|"__alignof"|"alignof"|"__thread"|"thread_local"|"__int128"|"__complex__"|"__imaginary__"|
        "__builtin_va_list"|"__label__"|"_Float16"|"_Float32"|"_Float64"|"_Float32x"|"_Float64x"|"_Float128"|"_Float128x"|"__bf16"|"_BFloat16")
}

impl<'a> Parser<'a> {
    // ---------- token helpers ----------
    fn cur_span(&self) -> Span { self.toks.get(self.pos).map(|t| t.span).unwrap_or_else(Span::dummy) }
    fn err(&self, msg: &str) -> String { self.map.error(self.cur_span(), msg) }
    fn err_at(&self, span: Span, msg: &str) -> String { self.map.error(span, msg) }
    fn eof(&self) -> bool { matches!(self.toks.get(self.pos).map(|t| &t.kind), None | Some(TokKind::Eof)) }
    fn bump(&mut self) -> Option<Token> {
        let t = self.toks.get(self.pos).cloned();
        if let Some(tok) = &t { if !matches!(tok.kind, TokKind::Eof) { self.pos += 1; } }
        t
    }
    fn tok_at(&self, i: usize) -> Option<&Token> { self.toks.get(i) }
    fn is_punct_at(&self, i: usize, s: &str) -> bool {
        matches!(self.tok_at(i).map(|t| &t.kind), Some(TokKind::Punct(p)) if norm_punct(p) == s)
    }
    fn is_punct(&self, s: &str) -> bool { self.is_punct_at(self.pos, s) }
    fn eat_punct(&mut self, s: &str) -> bool { if self.is_punct(s) { self.bump(); true } else { false } }
    fn expect_punct(&mut self, s: &str) -> R<()> {
        if self.eat_punct(s) { Ok(()) } else { Err(self.err(&format!("expected '{}'", s))) }
    }
    fn ident_at(&self, i: usize) -> Option<String> {
        match self.tok_at(i).map(|t| &t.kind) { Some(TokKind::Ident(x)) => Some(x.clone()), _ => None }
    }
    fn cur_ident(&self) -> Option<String> { self.ident_at(self.pos) }
    fn is_ident(&self, s: &str) -> bool { self.cur_ident().as_deref() == Some(s) }
    fn eat_ident(&mut self, s: &str) -> bool { if self.is_ident(s) { self.bump(); true } else { false } }
    fn expect_any_ident(&mut self) -> R<String> {
        match self.cur_ident() {
            Some(x) => { self.bump(); Ok(x) }
            None => Err(self.err("expected identifier")),
        }
    }
    fn skip_extension(&mut self) { while self.eat_ident("__extension__") {} }
    fn is_attr_start_at(&self, i: usize) -> bool {
        matches!(self.ident_at(i).as_deref(), Some("__attribute__") | Some("__attribute"))
    }
    fn is_asm_at(&self, i: usize) -> bool {
        matches!(self.ident_at(i).as_deref(), Some("asm") | Some("__asm") | Some("__asm__"))
    }
    fn cur_is_asm(&self) -> bool { self.is_asm_at(self.pos) }

    fn snapshot(&mut self) -> Snapshot {
        let index = self.checkpoints.len();
        self.checkpoints.push(None);
        Snapshot { pos: self.pos, index }
    }
    fn commit(&mut self, s: Snapshot) {
        self.checkpoints.truncate(s.index);
    }
    fn restore(&mut self, s: Snapshot) {
        let mut saved: Option<SavedState> = None;
        for cp in self.checkpoints.drain(s.index..) {
            if saved.is_none() {
                saved = cp;
            }
        }
        if let Some(saved) = saved {
            self.structs = saved.structs;
            self.scopes = saved.scopes;
            self.va_list = saved.va_list;
        }
        self.pos = s.pos;
    }
    /// Call before mutating structs/scopes/va_list. If a speculative parse is
    /// active, save the pre-mutation state once so restore can roll it back.
    fn before_mutation(&mut self) {
        if self.checkpoints.is_empty() || self.checkpoints.iter().all(|c| c.is_some()) {
            return;
        }
        let saved = SavedState {
            structs: self.structs.clone(),
            scopes: self.scopes.clone(),
            va_list: self.va_list,
        };
        for cp in self.checkpoints.iter_mut() {
            if cp.is_none() {
                *cp = Some(saved.clone());
            }
        }
    }

    // ---------- scopes ----------
    fn push_scope(&mut self) {
        self.before_mutation();
        self.scopes.push(Scope::default());
    }
    fn pop_scope(&mut self) {
        if self.scopes.len() > 1 {
            self.before_mutation();
            self.scopes.pop();
        }
    }
    fn lookup_var(&self, name: &str) -> Option<Type> {
        for s in self.scopes.iter().rev() { if let Some(t) = s.vars.get(name) { return Some(t.clone()); } }
        None
    }
    fn declare_local_label(&mut self, name: &str) {
        let already = self.scopes.last().map(|s| s.labels.contains_key(name)).unwrap_or(false);
        if already { return; }
        self.before_mutation();
        let mangled = format!("__rcc_local_label_{}_{}", self.local_label_counter, name);
        self.local_label_counter += 1;
        if let Some(s) = self.scopes.last_mut() {
            s.labels.insert(name.to_string(), mangled);
        }
    }
    fn resolve_label(&self, name: &str) -> String {
        for s in self.scopes.iter().rev() {
            if let Some(m) = s.labels.get(name) { return m.clone(); }
        }
        name.to_string()
    }
    fn lookup_enum(&self, name: &str) -> Option<i128> {
        for s in self.scopes.iter().rev() {
            if s.vars.contains_key(name) { return None; }
            if let Some(v) = s.enums.get(name) { return Some(*v); }
        }
        None
    }
    fn lookup_typedef(&self, name: &str) -> Option<Type> {
        for s in self.scopes.iter().rev() {
            if s.vars.contains_key(name) || s.enums.contains_key(name) { return None; }
            if let Some(t) = s.typedefs.get(name) { return Some(t.clone()); }
        }
        None
    }
    fn is_typedef(&self, name: &str) -> bool { self.lookup_typedef(name).is_some() }
    fn lookup_tag(&self, kind: TagKind, name: &str) -> Option<u32> {
        for s in self.scopes.iter().rev() { if let Some(id) = s.tags.get(&(kind, name.to_string())) { return Some(*id); } }
        None
    }
    fn lookup_tag_current(&self, kind: TagKind, name: &str) -> Option<u32> {
        self.scopes.last().and_then(|s| s.tags.get(&(kind, name.to_string())).copied())
    }
    fn const_eval(&self, e: &Expr) -> Option<i128> {
        const_eval_int(e, &|n: &str| self.lookup_var(n), &|n: &str| self.lookup_enum(n), &self.structs, self.model)
    }
    fn expr_type(&self, e: &Expr) -> Type {
        type_of(e, &|n: &str| self.lookup_var(n), &|n: &str| self.lookup_enum(n), &self.structs, self.model)
    }

    fn is_type_start_ident(&self, s: &str) -> bool {
        matches!(s, "void"|"char"|"short"|"int"|"long"|"float"|"double"|"signed"|"unsigned"|"_Bool"|"bool"|"__auto_type"|
            "struct"|"union"|"enum"|"typeof"|"__typeof__"|"__typeof"|"_Atomic"|"__builtin_va_list"|
            "__int128"|"__signed__"|"__signed"|"_Complex"|"__complex__"|"__complex"|"_Imaginary"|"__imaginary__"|"__imaginary"|"__float128"|
            "_Float16"|"_Float32"|"_Float64"|"_Float32x"|"_Float64x"|"_Float128"|"_Float128x"|"__bf16"|"_BFloat16"|
            "__int128_t"|"__uint128_t"|"__int64_t"|"__uint64_t")
            || self.is_typedef(s)
    }
    fn is_qual_ident(s: &str) -> bool {
        matches!(s, "__seg_gs"|"__seg_fs"|"const"|"__const__"|"__const"|"volatile"|"__volatile__"|"__volatile"|
            "restrict"|"__restrict__"|"__restrict")
    }
    fn is_storage_ident(s: &str) -> bool {
        matches!(s, "typedef"|"extern"|"static"|"auto"|"register"|"_Thread_local"|"__thread"|"thread_local")
    }
    fn is_declspec_start_at(&self, i: usize) -> bool {
        let Some(name) = self.ident_at(i) else { return false };
        if self.is_attr_start_at(i) { return true; }
        if matches!(name.as_str(), "__extension__"|"_Alignas"|"alignas"|"inline"|"__inline__"|"__inline"|
            "_Noreturn"|"noreturn"|"__noreturn__"|"_Atomic") { return true; }
        if Self::is_storage_ident(&name) || Self::is_qual_ident(&name) { return true; }
        self.is_type_start_ident(&name)
    }
    fn is_decl_start_at(&self, i: usize) -> bool {
        // label pattern shadows declaration detection
        if let Some(name) = self.ident_at(i) {
            if !is_keyword_like(&name) && self.is_punct_at(i + 1, ":") { return false; }
        }
        self.is_declspec_start_at(i)
    }
    fn skip_balanced_parens(&self, mut i: usize) -> usize {
        // i points at '('
        let mut depth = 0i32;
        while i < self.toks.len() {
            if self.is_punct_at(i, "(") { depth += 1; }
            else if self.is_punct_at(i, ")") { depth -= 1; if depth == 0 { return i + 1; } }
            i += 1;
        }
        i
    }
    fn decl_start_after_prefixes(&self) -> bool {
        let mut i = self.pos;
        loop {
            if self.ident_at(i).as_deref() == Some("__extension__") { i += 1; continue; }
            if self.is_attr_start_at(i) && self.is_punct_at(i + 1, "(") { i = self.skip_balanced_parens(i + 1); continue; }
            break;
        }
        self.is_decl_start_at(i)
    }
    fn static_assert_after_prefixes(&self) -> bool {
        let mut i = self.pos;
        loop {
            if self.ident_at(i).as_deref() == Some("__extension__") { i += 1; continue; }
            if self.is_attr_start_at(i) && self.is_punct_at(i + 1, "(") { i = self.skip_balanced_parens(i + 1); continue; }
            break;
        }
        self.ident_at(i).as_deref() == Some("_Static_assert")
    }
    fn skip_prefixes_actual(&mut self) -> R<()> {
        loop {
            if self.eat_ident("__extension__") { continue; }
            if self.is_attr_start_at(self.pos) { let _ = self.parse_attrs()?; continue; }
            break;
        }
        Ok(())
    }

    // ---------- attributes ----------
    fn norm_attr_name(name: &str) -> String {
        let t = name.trim_matches('_');
        if t.is_empty() { name.to_string() } else { t.to_string() }
    }
    fn parse_attrs(&mut self) -> R<Vec<Attr>> {
        let mut out = Vec::new();
        loop {
            self.skip_extension();
            if !self.is_attr_start_at(self.pos) { break; }
            self.bump();
            self.expect_punct("(")?;
            let double = self.eat_punct("(");
            loop {
                if self.eat_punct(")") { break; }
                if self.eof() { return Err(self.err("unterminated attribute")); }
                let raw_name = match self.cur_ident() {
                    Some(n) => { self.bump(); n }
                    None => return Err(self.err("expected attribute name")),
                };
                let name = Self::norm_attr_name(&raw_name);
                let mut args = Vec::new();
                if self.eat_punct("(") {
                    if !self.is_punct(")") {
                        loop {
                            args.push(self.parse_attr_arg()?);
                            if self.eat_punct(",") { continue; }
                            break;
                        }
                    }
                    self.expect_punct(")")?;
                }
                out.push(Attr { name, args });
                if self.eat_punct(",") { continue; }
                self.expect_punct(")")?;
                break;
            }
            if double { self.expect_punct(")")?; }
        }
        Ok(out)
    }
    fn at_bracket_attr(&self) -> bool {
        self.is_punct_at(self.pos, "[") && self.is_punct_at(self.pos + 1, "[")
    }
    /// C23 attribute specifiers: `[[name]]`, `[[gnu::name]]`, with optional
    /// `(args)`. Namespace prefixes collapse to the final component.
    fn parse_bracket_attrs(&mut self) -> R<Vec<Attr>> {
        let mut out = Vec::new();
        while self.at_bracket_attr() {
            self.bump();
            self.bump();
            loop {
                self.skip_extension();
                let mut last: String;
                loop {
                    match self.cur_ident() {
                        Some(n) => { self.bump(); last = n; }
                        None => return Err(self.err("expected attribute name")),
                    }
                    if self.eat_punct("::") || (self.is_punct_at(self.pos, ":") && self.is_punct_at(self.pos + 1, ":")) {
                        if !self.eat_punct("::") { self.bump(); self.bump(); }
                        continue;
                    }
                    break;
                }
                let name = Self::norm_attr_name(&last);
                let mut args = Vec::new();
                if self.eat_punct("(") {
                    if !self.is_punct(")") {
                        loop {
                            args.push(self.parse_attr_arg()?);
                            if self.eat_punct(",") { continue; }
                            break;
                        }
                    }
                    self.expect_punct(")")?;
                }
                out.push(Attr { name, args });
                if self.eat_punct(",") { continue; }
                break;
            }
            self.expect_punct("]")?;
            self.expect_punct("]")?;
        }
        Ok(out)
    }
    fn parse_string_bytes(&mut self) -> R<(Vec<u8>, CharKind)> {
        let mut bytes: Vec<u8> = Vec::new();
        let mut kind = CharKind::Plain;
        let mut first = true;
        while let Some(TokKind::StringLit { bytes: b, kind: k }) = self.toks.get(self.pos).map(|t| &t.kind) {
            if first { kind = *k; first = false; }
            bytes.extend_from_slice(b);
            self.bump();
        }
        if first { return Err(self.err("expected string literal")); }
        Ok((bytes, kind))
    }
    fn bytes_to_string(bytes: &[u8]) -> String {
        let end = bytes.iter().rposition(|b| *b != 0).map(|i| i + 1).unwrap_or(0);
        // Keep embedded content; only strip a single trailing terminator if present.
        // (Above would strip all trailing NULs; messages/section names never rely on them.)
        let _ = end;
        let mut v = bytes.to_vec();
        if v.last() == Some(&0) { v.pop(); }
        String::from_utf8_lossy(&v).into_owned()
    }
    fn parse_attr_arg(&mut self) -> R<AttrArg> {
        if matches!(self.toks.get(self.pos).map(|t| &t.kind), Some(TokKind::StringLit { .. })) {
            let (b, _) = self.parse_string_bytes()?;
            return Ok(AttrArg::Str(Self::bytes_to_string(&b)));
        }
        // Parse a full assignment-expression so args like `2 * sizeof(unsigned long)`
        // work; classify literal results afterwards.
        let e = self.parse_assign()?;
        Ok(match &e.kind {
            ExprKind::Ident(n) => AttrArg::Ident(n.clone()),
            ExprKind::Num { ty, uval, fval, .. } => if ty.is_float() { AttrArg::Num(*fval as i128) } else { AttrArg::Num(*uval as i128) },
            ExprKind::StrLit { bytes, .. } => AttrArg::Str(Self::bytes_to_string(bytes)),
            _ => AttrArg::Expr(e),
        })
    }
    fn align_from_attrs(&self, attrs: &[Attr]) -> Option<usize> {
        let mut result = None;
        for a in attrs {
            if a.name == "aligned" {
                for arg in &a.args {
                    let v = match arg {
                        AttrArg::Num(n) => Some(*n),
                        AttrArg::Expr(e) => self.const_eval(e),
                        _ => None,
                    };
                    if let Some(v) = v { if v > 0 { result = Some(v as usize); } }
                }
            }
        }
        result
    }
    fn attrs_have_packed(attrs: &[Attr]) -> bool { attrs.iter().any(|a| a.name == "packed") }

    // ---------- tags ----------
    fn create_struct_placeholder(&mut self, name: Option<String>, is_union: bool) -> u32 {
        self.before_mutation();
        let id = self.structs.structs.len() as u32;
        self.structs.structs.push(StructInfo {
            name, fields: Vec::new(), size: 0, align: 1, packed: false, incomplete: true, is_union, is_complex: false,
        });
        id
    }
    fn create_enum_placeholder(&mut self, name: Option<String>) -> u32 {
        self.before_mutation();
        let id = self.structs.enums.len() as u32;
        self.structs.enums.push(crate::ast::EnumInfo {
            name, constants: Vec::new(), underlying: Type::int(32, true),
        });
        id
    }
    fn tag_ref(&mut self, kind: TagKind, name: &str) -> u32 {
        if let Some(id) = self.lookup_tag(kind, name) { return id; }
        let id = match kind {
            TagKind::Enum => self.create_enum_placeholder(Some(name.to_string())),
            _ => self.create_struct_placeholder(Some(name.to_string()), kind == TagKind::Union),
        };
        if let Some(scope) = self.scopes.last_mut() { scope.tags.insert((kind, name.to_string()), id); }
        id
    }
    fn tag_def(&mut self, kind: TagKind, name: &str) -> u32 {
        if let Some(id) = self.lookup_tag_current(kind, name) { return id; }
        let id = match kind {
            TagKind::Enum => self.create_enum_placeholder(Some(name.to_string())),
            _ => self.create_struct_placeholder(Some(name.to_string()), kind == TagKind::Union),
        };
        if let Some(scope) = self.scopes.last_mut() { scope.tags.insert((kind, name.to_string()), id); }
        id
    }
    fn complete_struct(&mut self, id: u32, name: Option<String>, members: Vec<(Option<String>, Type, Option<u32>)>, packed: bool, is_union: bool, sso_reversed: bool) {
        let (fields, size, align) = layout_members(
            members,
            packed,
            is_union,
            sso_reversed,
            self.model,
            &self.structs,
            self.opts.arch == crate::target::Arch::Aarch64,
        );
        self.before_mutation();
        if let Some(info) = self.structs.structs.get_mut(id as usize) {
            if info.name.is_none() { info.name = name; }
            info.fields = fields; info.size = size; info.align = align;
            info.packed = packed; info.incomplete = false; info.is_union = is_union;
        }
    }
    fn va_list_type(&mut self) -> Type {
        // RISC-V LP64D defines __builtin_va_list as void *.
        if self.opts.arch == crate::target::Arch::Riscv64 {
            return Type::ptr(Type::void());
        }
        // AArch64 AAPCS64: struct __va_list { void *__stack; void *__gr_top;
        // void *__vr_top; int __gr_offs; int __vr_offs; } (32 bytes, align 8).
        if self.opts.arch == crate::target::Arch::Aarch64 {
            if let Some(id) = self.va_list {
                return Type { kind: TypeKind::Struct(id), quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false };
            }
            if let Some(id) = self.lookup_tag(TagKind::Struct, "__va_list") {
                self.before_mutation();
                self.va_list = Some(id);
                return Type { kind: TypeKind::Struct(id), quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false };
            }
            let members: Vec<(Option<String>, Type, Option<u32>)> = vec![
                (Some("__stack".to_string()), Type::ptr(Type::void()), None),
                (Some("__gr_top".to_string()), Type::ptr(Type::void()), None),
                (Some("__vr_top".to_string()), Type::ptr(Type::void()), None),
                (Some("__gr_offs".to_string()), Type::int(32, true), None),
                (Some("__vr_offs".to_string()), Type::int(32, true), None),
            ];
            let id = self.create_struct_placeholder(Some("__va_list".to_string()), false);
            self.before_mutation();
            self.va_list = Some(id);
            if let Some(scope) = self.scopes.first_mut() {
                scope.tags.insert((TagKind::Struct, "__va_list".to_string()), id);
            }
            self.complete_struct(id, Some("__va_list".to_string()), members, false, false, false);
            return Type { kind: TypeKind::Struct(id), quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false };
        }
        if let Some(id) = self.va_list {
            return Type::array(Type { kind: TypeKind::Struct(id), quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false }, ArrayLen::Const(1));
        }
        if let Some(id) = self.lookup_tag(TagKind::Struct, "__va_list_tag") {
            self.before_mutation();
            self.va_list = Some(id);
            return Type::array(Type { kind: TypeKind::Struct(id), quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false }, ArrayLen::Const(1));
        }
        let members: Vec<(Option<String>, Type, Option<u32>)> = vec![
            (Some("gp_offset".to_string()), Type::int(32, false), None),
            (Some("fp_offset".to_string()), Type::int(32, false), None),
            (Some("overflow_arg_area".to_string()), Type::ptr(Type::void()), None),
            (Some("reg_save_area".to_string()), Type::ptr(Type::void()), None),
        ];
        let id = self.create_struct_placeholder(Some("__va_list_tag".to_string()), false);
        self.before_mutation();
        self.va_list = Some(id);
        if let Some(scope) = self.scopes.first_mut() { scope.tags.insert((TagKind::Struct, "__va_list_tag".to_string()), id); }
        self.complete_struct(id, Some("__va_list_tag".to_string()), members, false, false, false);
        Type::array(Type { kind: TypeKind::Struct(id), quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false }, ArrayLen::Const(1))
    }

    // ---------- type specifiers ----------
    fn parse_paren_type_name(&mut self) -> R<Type> {
        self.expect_punct("(")?;
        let ty = self.parse_type_name_inner()?;
        self.expect_punct(")")?;
        Ok(ty)
    }
    fn parse_typeof(&mut self) -> R<Type> {
        self.bump(); // typeof keyword
        self.expect_punct("(")?;
        let save = self.snapshot();
        match self.parse_type_name_inner() {
            Ok(ty) if self.is_punct(")") => { self.commit(save); self.bump(); return Ok(ty); }
            _ => self.restore(save),
        }
        let e = self.parse_expr()?;
        self.expect_punct(")")?;
        Ok(self.expr_type(&e))
    }
    fn merge_quals(dst: &mut Quals, src: Quals) {
        dst.segment = src.segment.or(dst.segment);
        dst.is_const |= src.is_const; dst.is_volatile |= src.is_volatile;
        dst.is_atomic |= src.is_atomic; dst.is_restrict |= src.is_restrict;
    }

    fn parse_declspecs(&mut self) -> R<DeclSpec> {
        let mut ds = DeclSpec::new();
        let mut sign: Option<bool> = None;
        let mut long_count: u32 = 0;
        let mut short_ = false; let mut char_ = false; let mut int_ = false;
        let mut float_ = false; let mut double_ = false; let mut bool_ = false; let mut int128_ = false;
        let mut seen_basic = false;
        let mut standalone = false;
        let mut align_as: Option<usize> = None;

        macro_rules! basic_modified {
            () => { seen_basic };
        }

        loop {
            self.skip_extension();
            if self.at_bracket_attr() {
                let a = self.parse_bracket_attrs()?;
                ds.attrs.extend(a);
                continue;
            }
            let Some(name) = self.cur_ident() else { break };
            // Once a complete type has been consumed (standalone typedef/struct/... or a
            // basic type like `int`), a following identifier is the declarator name, even
            // if it is itself a typedef name (e.g. `typedef __gnuc_va_list va_list;` or
            // `int T = 9;` shadowing a typedef T). Qualifiers may still follow.
            let complete_type = ds.complex || standalone || int_ || char_ || short_ || float_ || double_ || bool_ || int128_ || long_count >= 1;
            if complete_type
                && !matches!(name.as_str(),
                    "signed" | "__signed__" | "__signed" | "unsigned" | "short" | "int" | "long" | "char" | "float" | "double" | "void"
                    | "__auto_type"
                    | "__attribute__" | "__attribute" | "const" | "__const__" | "__const"
                    | "__seg_gs" | "__seg_fs" | "volatile" | "__volatile__" | "__volatile" | "restrict" | "__restrict__" | "__restrict"
                    | "_Atomic" | "inline" | "__inline__" | "__inline" | "__forceinline"
                    | "_Noreturn" | "noreturn" | "__noreturn__" | "typedef" | "extern" | "static"
                    | "auto" | "register" | "_Thread_local" | "__thread" | "thread_local"
                    | "_Alignas" | "alignas"
                    | "_Complex" | "__complex__" | "__complex" | "_Imaginary" | "__imaginary__" | "__imaginary")
            {
                break;
            }
            match name.as_str() {
                "__attribute__" | "__attribute" => { let a = self.parse_attrs()?; ds.attrs.extend(a); continue; }
                "typedef" => { ds.storage = Some(Storage::Typedef); self.bump(); continue; }
                "extern" => {
                    ds.storage = Some(match ds.storage {
                        Some(Storage::ThreadLocal) => Storage::ExternThreadLocal,
                        _ => Storage::Extern,
                    });
                    self.bump(); continue;
                }
                "static" => {
                    ds.storage = Some(match ds.storage {
                        Some(Storage::ThreadLocal) => Storage::StaticThreadLocal,
                        _ => Storage::Static,
                    });
                    self.bump(); continue;
                }
                "auto" => { ds.storage = Some(Storage::Auto); self.bump(); continue; }
                "register" => { ds.storage = Some(Storage::Register); self.bump(); continue; }
                "_Thread_local" | "__thread" | "thread_local" => {
                    ds.storage = Some(match ds.storage {
                        Some(Storage::Extern) => Storage::ExternThreadLocal,
                        Some(Storage::Static) => Storage::StaticThreadLocal,
                        _ => Storage::ThreadLocal,
                    });
                    self.bump(); continue;
                }
                "inline" | "__inline__" | "__inline" | "__forceinline" => {
                    self.bump();
                    ds.attrs.push(Attr { name: "inline".to_string(), args: Vec::new() });
                    continue;
                }
                "_Noreturn" | "noreturn" | "__noreturn__" => {
                    self.bump();
                    ds.attrs.push(Attr { name: "noreturn".to_string(), args: Vec::new() });
                    continue;
                }
                "_Alignas" | "alignas" => {
                    self.bump();
                    self.expect_punct("(")?;
                    let save = self.snapshot();
                    let mut done = false;
                    if let Ok(ty) = self.parse_type_name_inner() {
                        if self.is_punct(")") {
                            self.bump();
                            align_as = Some(align_of(&ty, self.model, &self.structs));
                            done = true;
                            self.commit(save);
                        }
                    }
                    if !done {
                        self.restore(save);
                        // snapshot pos was after '('; the '(' above was consumed before snapshot? No:
                        // snapshot taken after '(' consumed, restore returns there.
                        let e = self.parse_assign()?;
                        self.expect_punct(")")?;
                        if let Some(v) = self.const_eval(&e) { if v > 0 { align_as = Some(v as usize); } }
                    }
                    continue;
                }
                "const" | "__const__" | "__const" => { ds.quals.is_const = true; self.bump(); continue; }
                "__seg_gs" | "__seg_fs" => {
                    ds.quals.segment = Some(if name == "__seg_gs" { "gs" } else { "fs" });
                    self.bump(); continue;
                }
                "volatile" | "__volatile__" | "__volatile" => { ds.quals.is_volatile = true; self.bump(); continue; }
                "restrict" | "__restrict__" | "__restrict" => { ds.quals.is_restrict = true; self.bump(); continue; }
                "_Atomic" => {
                    if self.is_punct_at(self.pos + 1, "(") {
                        if standalone || basic_modified!() { return Err(self.err("invalid type specifier combination")); }
                        self.bump();
                        let mut ty = self.parse_paren_type_name()?;
                        ty.quals.is_atomic = true;
                        ds.base = Some(ty); standalone = true; ds.has_type = true;
                        continue;
                    } else { ds.quals.is_atomic = true; self.bump(); continue; }
                }
                "__auto_type" => {
                    if ds.has_type || ds.base.is_some() || ds.complex {
                        return Err(self.err("invalid __auto_type declaration"));
                    }
                    ds.auto_type = true;
                    ds.has_type = true;
                    standalone = true;
                    self.bump();
                    continue;
                }
                "void" => { float_ = false; seen_basic = true; ds.has_type = true; self.bump();
                    // mark void via special flag: reuse double_/float_ false and int_ false; encode below
                    // We use a dedicated marker by setting char_ etc false and void_seen through int_ sentinel:
                    // simplest: store in a local via bool_ special handling is avoided; use `float_` tri-state isn't available.
                    // Instead set double_ with float_ false and long_count==0 is ambiguous with nothing.
                    // Track with int_ = false and set a marker in seen_basic + void flag:
                    // We piggyback on `bool_`? No. Use a separate trick: set long_count = u32::MAX sentinel handled at assembly.
                    long_count = u32::MAX;
                    continue;
                }
                "char" => { char_ = true; seen_basic = true; ds.has_type = true; self.bump(); continue; }
                "short" => { short_ = true; seen_basic = true; ds.has_type = true; self.bump(); continue; }
                "int" => { int_ = true; seen_basic = true; ds.has_type = true; self.bump(); continue; }
                "long" => { if long_count != u32::MAX { long_count += 1; } seen_basic = true; ds.has_type = true; self.bump(); continue; }
                "float" => { float_ = true; seen_basic = true; ds.has_type = true; self.bump(); continue; }
                "double" => { double_ = true; seen_basic = true; ds.has_type = true; self.bump(); continue; }
                "signed" | "__signed__" | "__signed" => { sign = Some(true); seen_basic = true; ds.has_type = true; self.bump(); continue; }
                "unsigned" => { sign = Some(false); seen_basic = true; ds.has_type = true; self.bump(); continue; }
                "_Bool" | "bool" => {
                    if name == "bool" && self.is_typedef("bool") {
                        // fall through to typedef handling below
                    } else {
                        bool_ = true; seen_basic = true; ds.has_type = true; self.bump(); continue;
                    }
                    // typedef path
                    if standalone || basic_modified!() { return Err(self.err("invalid type specifier combination")); }
                    let ty = self.lookup_typedef(&name).unwrap();
                    self.bump(); ds.base = Some(ty); standalone = true; ds.has_type = true; continue;
                }
                "__int128" => { int128_ = true; seen_basic = true; ds.has_type = true; self.bump(); continue; }
                "__float128" => { double_ = true; long_count = 1; float_ = false; seen_basic = true; ds.has_type = true; self.bump(); continue; }
                "_Complex" | "__complex__" | "__complex" | "_Imaginary" | "__imaginary__" | "__imaginary" => { ds.complex = true; ds.has_type = true; self.bump(); continue; }
                "struct" | "union" => {
                    if standalone || basic_modified!() { return Err(self.err("invalid type specifier combination")); }
                    let pre_packed = Self::attrs_have_packed(&ds.attrs);
                    let (ty, post) = self.parse_struct_union(pre_packed)?;
                    // Attributes written after the tag name in a declaration
                    // specifier list (e.g. `struct page __init *fn()`) belong
                    // to the declaration, not just the struct type.
                    ds.attrs.extend(post);
                    ds.base = Some(ty); standalone = true; ds.has_type = true; continue;
                }
                "enum" => {
                    if standalone || basic_modified!() { return Err(self.err("invalid type specifier combination")); }
                    let (ty, post) = self.parse_enum_spec()?;
                    ds.attrs.extend(post);
                    ds.base = Some(ty); standalone = true; ds.has_type = true; continue;
                }
                "typeof" | "__typeof__" | "__typeof" => {
                    if standalone || basic_modified!() { return Err(self.err("invalid type specifier combination")); }
                    let ty = self.parse_typeof()?;
                    ds.base = Some(ty); standalone = true; ds.has_type = true; continue;
                }
                "__builtin_va_list" => {
                    if standalone || basic_modified!() { return Err(self.err("invalid type specifier combination")); }
                    let ty = self.va_list_type();
                    self.bump(); ds.base = Some(ty); standalone = true; ds.has_type = true; continue;
                }
                "__int128_t" => {
                    if standalone || basic_modified!() { return Err(self.err("invalid type specifier combination")); }
                    self.bump(); ds.base = Some(Type::int(128, true)); standalone = true; ds.has_type = true; continue;
                }
                "__uint128_t" => {
                    if standalone || basic_modified!() { return Err(self.err("invalid type specifier combination")); }
                    self.bump(); ds.base = Some(Type::int(128, false)); standalone = true; ds.has_type = true; continue;
                }
                n if floatn_bits(n).is_some() => {
                    if standalone || basic_modified!() { return Err(self.err("invalid type specifier combination")); }
                    let bits = floatn_bits(n).unwrap();
                    self.bump(); ds.base = Some(Type::float_ty(bits)); standalone = true; ds.has_type = true; continue;
                }
                _ => {
                    if let Some(ty) = self.lookup_typedef(&name) {
                        if standalone || basic_modified!() { return Err(self.err("invalid type specifier combination")); }
                        self.bump(); ds.base = Some(ty); standalone = true; ds.has_type = true; continue;
                    }
                    break;
                }
            }
        }

        if standalone && seen_basic && !(bool_ && false) {
            // basic_modified was checked at standalone-entry time; a basic keyword after a
            // standalone specifier is an error unless it was `void` sentinel interplay.
            // seen_basic may have been set before standalone in invalid combos already rejected.
            // If base came from standalone and basic tokens followed, assembly below would lose them.
            // Detect by: base.is_some() && seen_basic && long_count==u32::MAX is void-after-standalone etc.
            // Simplest: if both, error (valid code never mixes).
            if ds.base.is_some() {
                // Allow case where seen_basic was set only by the standalone's own... it isn't.
                // But `unsigned` handled as basic before a typedef is already rejected above.
                // To avoid false positives from bool_ typedef path, only error when a basic
                // keyword token was consumed after standalone was set; we cannot distinguish here,
                // and valid mixes are rejected at entry. So: if seen_basic, it happened either
                // before standalone (rejected) or after (invalid) -> error is correct except
                // when seen_basic came from... `__float128` sets seen_basic then standalone not set.
                return Err(self.err("invalid type specifier combination"));
            }
        }
        if ds.base.is_none() && seen_basic {
            let ty = if long_count == u32::MAX && !float_ && !double_ && !char_ && !short_ && !int_ && !bool_ && !int128_ {
                // void (possibly with sign/long ignored - invalid combos like `long void` land here too; accept void)
                Type::void()
            } else if float_ {
                Type::float_ty(32)
            } else if double_ {
                Type::float_ty(if long_count >= 1 && long_count != u32::MAX { 80 } else { 64 })
            } else if int128_ {
                Type::int(128, sign.unwrap_or(true))
            } else if bool_ {
                Type::bool()
            } else if char_ {
                Type::int(8, sign.unwrap_or(self.model.char_signed))
            } else if short_ {
                Type::int(16, sign.unwrap_or(true))
            } else if long_count == 2 {
                Type::int_r(64, sign.unwrap_or(true), 5)
            } else if long_count == 1 {
                Type::int_r((self.model.long_size * 8) as u32, sign.unwrap_or(true), 4)
            } else {
                let _ = int_;
                Type::int((self.model.int_size * 8) as u32, sign.unwrap_or(true))
            };
            ds.base = Some(ty);
        }
        if let Some(b) = &mut ds.base { Self::merge_quals(&mut b.quals, ds.quals); }
        // Trailing __aligned(n) on a struct/union definition: bake the raised
        // alignment (and rounded-up size) into the shared StructInfo so every
        // later reference observes it (e.g. struct page aligned to 16).
        {
            let align_bump = ds.base.as_ref().and_then(|b| b.align_override).or(ds.align_override);
            if let (Some(a), Some(TypeKind::Struct(id) | TypeKind::Union(id))) = (align_bump, ds.base.as_ref().map(|t| &t.kind)) {
                let id = *id as usize;
                let needs_bump = self
                    .structs
                    .structs
                    .get(id)
                    .map(|info| a > info.align)
                    .unwrap_or(false);
                if needs_bump {
                    self.before_mutation();
                    if let Some(info) = self.structs.structs.get_mut(id) {
                        info.align = a;
                        info.size = crate::ast::align_up(info.size, a);
                    }
                }
            }
        }
        // Packed enum via declspecs attributes (e.g. __packed enum E {...}):
        // shrink the enum's underlying type to the smallest fitting integer.
        if ds.attrs.iter().any(|a| a.name == "packed") {
            if let Some(TypeKind::Enum(id)) = ds.base.as_ref().map(|t| &t.kind) {
                let id = *id as usize;
                self.before_mutation();
                if let Some(info) = self.structs.enums.get_mut(id) {
                    let constants = info.constants.clone();
                    info.underlying = Self::packed_enum_underlying(&constants, self.model);
                }
            }
        }
        if ds.complex && !seen_basic && ds.base.is_none() {
            // Bare _Complex with no base type means _Complex double.
            ds.base = Some(Type::float_ty(64));
        }
        ds.has_type = ds.has_type || ds.base.is_some();
        ds.align_override = align_as.or_else(|| self.align_from_attrs(&ds.attrs));
        Ok(ds)
    }

    fn parse_struct_union(&mut self, pre_packed: bool) -> R<(Type, Vec<Attr>)> {
        let kw = self.cur_ident().unwrap_or_default();
        let is_union = kw == "union";
        let kind = if is_union { TagKind::Union } else { TagKind::Struct };
        self.bump();
        let mut name: Option<String> = None;
        let mut lead: Vec<Attr> = Vec::new();
        let mut post: Vec<Attr> = Vec::new();
        loop {
            self.skip_extension();
            if self.is_attr_start_at(self.pos) {
                let a = self.parse_attrs()?;
                if name.is_some() { post.extend(a); } else { lead.extend(a); }
                continue;
            }
            if name.is_none() {
                if let Some(idn) = self.cur_ident() {
                    if idn != "{" { name = Some(idn); self.bump(); continue; }
                }
            }
            break;
        }
        if self.is_punct("{") {
            let id = match &name {
                Some(n) => self.tag_def(kind, n),
                None => self.create_struct_placeholder(None, is_union),
            };
            self.bump();
            let members = self.parse_struct_members()?;
            self.expect_punct("}")?;
            let mut trailing: Vec<Attr> = Vec::new();
            loop {
                self.skip_extension();
                if self.is_attr_start_at(self.pos) { trailing.extend(self.parse_attrs()?); continue; }
                break;
            }
            let attrs: Vec<Attr> = lead.into_iter().chain(post.into_iter()).collect();
            let packed = pre_packed || Self::attrs_have_packed(&attrs) || Self::attrs_have_packed(&trailing);
            let sso_reversed = attrs.iter().chain(trailing.iter()).any(|a| {
                a.name == "scalar_storage_order"
                    && a.args.iter().any(|x| matches!(x, AttrArg::Str(s) if s == "big-endian"))
            });
            let align_override = self.align_from_attrs(&trailing).or_else(|| self.align_from_attrs(&attrs));
            self.complete_struct(id, name.clone(), members, packed, is_union, sso_reversed);
            let mut ty = Type { kind: if is_union { TypeKind::Union(id) } else { TypeKind::Struct(id) }, quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false };
            if let Some(a) = align_override { ty.align_override = Some(a); }
            Ok((ty, Vec::new()))
        } else {
            let id = match &name {
                Some(n) => self.tag_ref(kind, n),
                None => self.create_struct_placeholder(None, is_union),
            };
            let mut ty = Type { kind: if is_union { TypeKind::Union(id) } else { TypeKind::Struct(id) }, quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false };
            if let Some(a) = self.align_from_attrs(&lead) { ty.align_override = Some(a); }
            Ok((ty, post))
        }
    }

    fn parse_struct_members(&mut self) -> R<Vec<(Option<String>, Type, Option<u32>)>> {
        let mut members: Vec<(Option<String>, Type, Option<u32>)> = Vec::new();
        while !self.is_punct("}") {
            if self.eof() { return Err(self.err("unterminated struct/union")); }
            if self.eat_punct(";") { continue; }
            self.skip_extension();
            if self.eat_punct(";") { continue; }
            if self.is_ident("_Static_assert") {
                let _ = self.parse_static_assert_rest()?;
                self.expect_punct(";")?;
                continue;
            }
            let ds = self.parse_declspecs()?;
            if self.eat_punct(";") {
                if let Some(b) = &ds.base {
                    if matches!(b.kind, TypeKind::Struct(_) | TypeKind::Union(_)) {
                        let mut ty = b.clone();
                        if let Some(a) = ds.align_override { ty.align_override = Some(a); }
                        members.push((None, ty, None));
                    }
                }
                continue;
            }
            loop {
                let mut declared = self.parse_declarator(true)?;
                let extra_attrs = self.parse_attrs()?;
                declared.attrs.extend(extra_attrs);
                let mut width: Option<u32> = None;
                if self.eat_punct(":") {
                    let e = self.parse_conditional()?;
                    let v = self.const_eval(&e).ok_or_else(|| self.err("bitfield width must be constant"))?;
                    if v < 0 { return Err(self.err("bitfield width is negative")); }
                    if declared.name.is_some() && v == 0 {
                        return Err(self.err("zero width for bit-field"));
                    }
                    width = Some(v as u32);
                    let more = self.parse_attrs()?;
                    declared.attrs.extend(more);
                }
                let ty = self.build_type(&ds, &declared);
                if let Some(w) = width {
                    let tbits = match &ty.kind {
                        TypeKind::Int { bits, .. } => Some(*bits),
                        TypeKind::Bool => Some(8),
                        TypeKind::Enum(id) => self
                            .structs
                            .enums
                            .get(*id as usize)
                            .map(|e| match &e.underlying.kind {
                                TypeKind::Int { bits, .. } => *bits,
                                _ => 32,
                            })
                            .or(Some(32)),
                        _ => None,
                    };
                    let Some(tbits) = tbits else {
                        return Err(self.err("bit-field has invalid type"));
                    };
                    if w > tbits {
                        return Err(self.err("width of bit-field exceeds its type"));
                    }
                }
                members.push((declared.name.clone(), ty, width));
                if self.eat_punct(",") { continue; }
                break;
            }
            self.expect_punct(";")?;
        }
        Ok(members)
    }

    fn parse_enum_spec(&mut self) -> R<(Type, Vec<Attr>)> {
        self.bump(); // enum
        let mut name: Option<String> = None;
        let mut attrs: Vec<Attr> = Vec::new();
        let mut post: Vec<Attr> = Vec::new();
        loop {
            self.skip_extension();
            if self.is_attr_start_at(self.pos) {
                let a = self.parse_attrs()?;
                if name.is_some() { post.extend(a); } else { attrs.extend(a); }
                continue;
            }
            if name.is_none() {
                if let Some(idn) = self.cur_ident() { name = Some(idn); self.bump(); continue; }
            }
            break;
        }
        if self.is_punct("{") {
            let id = match &name {
                Some(n) => self.tag_def(TagKind::Enum, n),
                None => self.create_enum_placeholder(None),
            };
            self.bump();
            let mut constants: Vec<(String, i128)> = Vec::new();
            let mut next_val: i128 = 0;
            while !self.is_punct("}") {
                if self.eof() { return Err(self.err("unterminated enum")); }
                if self.eat_punct(",") { continue; }
                let cname = self.expect_any_ident()?;
                // Attributes may follow the enumerator name (glib.h
                // GLIB_DEPRECATED_ENUMERATOR_IN_x form).
                if self.is_attr_start_at(self.pos) { let _ = self.parse_attrs()?; }
                if self.at_bracket_attr() { let _ = self.parse_bracket_attrs()?; }
                let val = if self.eat_punct("=") {
                    let e = self.parse_assign()?;
                    // register earlier constants already in scope; also check within this enum
                    let v = self.const_eval(&e).or_else(|| {
                        constants.iter().find(|(n, _)| *n == cname).map(|(_, v)| *v)
                    }).ok_or_else(|| self.err("enumerator value must be constant"))?;
                    v
                } else { next_val };
                constants.push((cname.clone(), val));
                self.before_mutation();
                if let Some(scope) = self.scopes.last_mut() { scope.enums.insert(cname, val); }
                next_val = val.wrapping_add(1);
                if self.eat_punct(",") { continue; }
                break;
            }
            self.expect_punct("}")?;
            let trailing = self.parse_attrs().unwrap_or_default();
            let all_attrs: Vec<Attr> = attrs.into_iter().chain(post.into_iter()).collect();
            let is_packed = all_attrs.iter().chain(trailing.iter()).any(|a| a.name == "packed");
            let underlying = if is_packed {
                Self::packed_enum_underlying(&constants, self.model)
            } else {
                Self::enum_underlying(&constants, self.model)
            };
            self.before_mutation();
            if let Some(info) = self.structs.enums.get_mut(id as usize) {
                if info.name.is_none() { info.name = name.clone(); }
                info.constants = constants;
                info.underlying = underlying;
            }
            let mut ty = Type { kind: TypeKind::Enum(id), quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false };
            if let Some(a) = self.align_from_attrs(&all_attrs) { ty.align_override = Some(a); }
            Ok((ty, Vec::new()))
        } else {
            let id = match &name {
                Some(n) => self.tag_ref(TagKind::Enum, n),
                None => self.create_enum_placeholder(None),
            };
            Ok((Type { kind: TypeKind::Enum(id), quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false }, post))
        }
    }
    fn packed_enum_underlying(constants: &[(String, i128)], model: &DataModel) -> Type {
        if constants.is_empty() { return Type::int(32, true); }
        let min = constants.iter().map(|c| c.1).min().unwrap();
        let max = constants.iter().map(|c| c.1).max().unwrap();
        let long_bits = (model.long_size * 8) as u32;
        let ladder: [(i128, i128, u32, bool); 8] = [
            (-128, 127, 8, true),
            (0, 255, 8, false),
            (-32768, 32767, 16, true),
            (0, 65535, 16, false),
            (i32::MIN as i128, i32::MAX as i128, 32, true),
            (0, u32::MAX as i128, 32, false),
            (i64::MIN as i128, i64::MAX as i128, long_bits, true),
            (0, u64::MAX as i128, 64, false),
        ];
        for (lo, hi, bits, signed) in ladder {
            if min >= lo && max <= hi { return Type::int(bits, signed); }
        }
        Type::int(64, false)
    }

    fn enum_underlying(constants: &[(String, i128)], model: &DataModel) -> Type {
        if constants.is_empty() { return Type::int(32, true); }
        let min = constants.iter().map(|c| c.1).min().unwrap();
        let max = constants.iter().map(|c| c.1).max().unwrap();
        if min >= i32::MIN as i128 && max <= i32::MAX as i128 { return Type::int(32, true); }
        if min >= 0 && max <= u32::MAX as i128 { return Type::int(32, false); }
        if min >= i64::MIN as i128 && max <= i64::MAX as i128 {
            let bits = ((model.long_size * 8) as u32).max(32);
            if min >= -(1i128 << (bits - 1)) && max <= (1i128 << (bits - 1)) - 1 { return Type::int(bits, true); }
            return Type::int(64, true);
        }
        Type::int(64, false)
    }

    // ---------- declarators ----------
    fn can_start_abstract(&self) -> bool { self.is_punct("*") || self.is_punct("(") || self.is_punct("[") }
    fn grouped_ahead(&self) -> bool {
        // cur is '('; decide parenthesized declarator vs function-parameter suffix
        match self.tok_at(self.pos + 1).map(|t| &t.kind) {
            Some(TokKind::Punct(p)) => matches!(norm_punct(p), "*" | "(" | "["),
            Some(TokKind::Ident(n)) => {
                if matches!(n.as_str(), "__attribute__" | "__attribute") { return true; }
                if self.is_type_start_ident(n) { return false; }
                if Self::is_storage_ident(n) || Self::is_qual_ident(n) { return false; }
                if is_keyword_like(n) { return false; }
                if matches!(n.as_str(), "inline"|"__inline__"|"_Alignas"|"__extension__") { return false; }
                true
            }
            _ => false,
        }
    }
    fn parse_pointer_quals(&mut self) -> R<(Quals, Vec<Attr>)> {
        let mut q = Quals::default();
        let mut attrs = Vec::new();
        loop {
            self.skip_extension();
            if self.is_attr_start_at(self.pos) { attrs.extend(self.parse_attrs()?); continue; }
            let Some(name) = self.cur_ident() else { break };
            match name.as_str() {
                "const" | "__const__" | "__const" => q.is_const = true,
                "volatile" | "__volatile__" | "__volatile" => q.is_volatile = true,
                "restrict" | "__restrict__" | "__restrict" => q.is_restrict = true,
                "__seg_gs" => q.segment = Some("gs"),
                "__seg_fs" => q.segment = Some("fs"),
                "_Atomic" => q.is_atomic = true,
                _ => break,
            }
            self.bump();
        }
        Ok((q, attrs))
    }
    fn parse_declarator(&mut self, allow_name: bool) -> R<Declared> {
        // Attributes may precede the declarator proper (e.g.
        // `static int __section(".init.text") fn(void)`, grouped function
        // pointers `(__attribute__((ms_abi)) *fp)(...)`).
        let mut pre_attrs: Vec<Attr> = Vec::new();
        loop {
            self.skip_extension();
            if self.is_attr_start_at(self.pos) {
                pre_attrs.extend(self.parse_attrs()?);
                continue;
            }
            break;
        }
        if self.is_punct("*") {
            self.bump();
            let (q, pattrs) = self.parse_pointer_quals()?;
            let mut inner = self.parse_declarator(allow_name)?;
            inner.wraps.push(Wrap::Pointer(q));
            inner.attrs.extend(pattrs);
            inner.attrs.extend(pre_attrs);
            return Ok(inner);
        }
        let mut d = self.parse_direct_declarator(allow_name)?;
        if !pre_attrs.is_empty() {
            let mut merged = pre_attrs;
            merged.extend(d.attrs);
            d.attrs = merged;
        }
        Ok(d)
    }
    fn parse_direct_declarator(&mut self, allow_name: bool) -> R<Declared> {
        let mut declared = Declared::default();
        if self.is_punct("(") && self.grouped_ahead() {
            self.bump();
            let inner = self.parse_declarator(allow_name)?;
            self.expect_punct(")")?;
            declared = inner;
        } else if allow_name {
            if let Some(name) = self.cur_ident() {
                if !is_keyword_like(&name) {
                    declared.name = Some(name);
                    self.bump();
                }
            }
        }
        loop {
            self.skip_extension();
            if self.is_attr_start_at(self.pos) {
                let a = self.parse_attrs()?;
                declared.attrs.extend(a);
                continue;
            }
            if self.is_punct("[") {
                let len = self.parse_array_suffix()?;
                declared.wraps.push(Wrap::Array(len));
                continue;
            }
            if self.is_punct("(") {
                let (params, names, variadic, unspecified, kr) = self.parse_param_list()?;
                declared.wraps.push(Wrap::Func { params, names, variadic, unspecified, kr });
                continue;
            }
            break;
        }
        Ok(declared)
    }
    fn parse_array_suffix(&mut self) -> R<ArrayLen> {
        self.expect_punct("[")?;
        loop {
            self.skip_extension();
            if self.is_attr_start_at(self.pos) { let _ = self.parse_attrs()?; continue; }
            match self.cur_ident().as_deref() {
                Some("static") | Some("const") | Some("volatile") | Some("restrict") |
                Some("__restrict__") | Some("__restrict") | Some("__const__") | Some("__volatile__") => { self.bump(); continue; }
                _ => break,
            }
        }
        let len = if self.eat_punct("*") {
            ArrayLen::Incomplete
        } else if self.is_punct("]") {
            ArrayLen::Incomplete
        } else {
            let e = self.parse_assign()?;
            match self.const_eval(&e) {
                Some(v) => {
                    if v < 0 { return Err(self.err("array size is negative")); }
                    ArrayLen::Const(v as usize)
                }
                None => ArrayLen::Dynamic(Box::new(e)),
            }
        };
        self.expect_punct("]")?;
        Ok(len)
    }
    fn parse_param_list(&mut self) -> R<(Vec<Type>, Vec<String>, bool, bool, bool)> {
        self.expect_punct("(")?;
        let mut params: Vec<Type> = Vec::new();
        let mut names: Vec<String> = Vec::new();
        let mut variadic = false;
        let mut kr = false;
        if self.eat_punct(")") { return Ok((params, names, variadic, true, kr)); }
        loop {
            if self.eat_punct("...") {
                variadic = true;
                self.expect_punct(")")?;
                break;
            }
            if self.eat_punct(")") { break; }
            // K&R identifier-only parameter
            let kr_candidate = match self.cur_ident() {
                Some(n) => {
                    !self.is_declspec_start_at(self.pos)
                        && !is_keyword_like(&n)
                        && (self.is_punct_at(self.pos + 1, ",") || self.is_punct_at(self.pos + 1, ")"))
                }
                None => false,
            };
            if kr_candidate {
                let n = self.cur_ident().unwrap();
                self.bump();
                kr = true;
                params.push(Type::int(32, true));
                names.push(n);
            } else {
                let ds = self.parse_declspecs()?;
                if !ds.has_type { return Err(self.err("expected parameter type")); }
                // f(void) special case: a sole void parameter means no parameters.
                if params.is_empty() && !kr && matches!(ds.base_or_int().kind, TypeKind::Void)
                    && ds.storage.is_none() && self.is_punct(")") {
                    self.bump();
                    return Ok((Vec::new(), Vec::new(), false, false, false));
                }
                let mut declared = Declared::default();
                let starts_decl = self.is_punct("*") || self.is_punct("(") || self.is_punct("[")
                    || matches!(self.cur_ident(), Some(ref n) if !is_keyword_like(n));
                if starts_decl {
                    declared = self.parse_declarator(true)?;
                    let extra = self.parse_attrs()?;
                    declared.attrs.extend(extra);
                }
                let mut ty = self.build_type(&ds, &declared);
                let mut all_attrs = ds.attrs.clone();
                all_attrs.extend(declared.attrs.iter().cloned());
                mark_decl_noreturn(&mut ty, &all_attrs);
                mark_decl_returns_twice(&mut ty, &all_attrs, None);
                params.push(ty);
                names.push(declared.name.unwrap_or_default());
            }
            if self.eat_punct(",") { continue; }
            if self.eat_punct(")") { break; }
            return Err(self.err("expected ',' or ')' in parameter list"));
        }
        Ok((params, names, variadic, false, kr))
    }
    fn apply_wraps(base: Type, wraps: &[Wrap]) -> Type {
        let mut ty = base;
        for w in wraps.iter().rev() {
            ty = match w {
                Wrap::Pointer(q) => {
                    let mut p = Type::ptr(ty);
                    p.quals = *q;
                    p
                }
                Wrap::Array(len) => Type::array(ty, len.clone()),
                Wrap::Func { params, variadic, .. } => Type::func(ty, params.clone(), *variadic),
            };
        }
        ty
    }
    fn vector_bytes_from_attrs(&self, attrs: &[Attr]) -> Option<usize> {
        let mut result = None;
        for a in attrs {
            if a.name == "vector_size" {
                for arg in &a.args {
                    let v = match arg {
                        AttrArg::Num(n) => Some(*n),
                        AttrArg::Expr(e) => self.const_eval(e),
                        _ => None,
                    };
                    if let Some(v) = v { if v > 0 { result = Some(v as usize); } }
                }
            }
        }
        result
    }
    fn apply_vector_attr(&self, ty: Type, declared_attrs: &[Attr], ds_attrs: &[Attr]) -> Type {
        let n = match self.vector_bytes_from_attrs(declared_attrs).or_else(|| self.vector_bytes_from_attrs(ds_attrs)) {
            Some(n) => n,
            None => return ty,
        };
        if !(ty.is_integer() || ty.is_float()) { return ty; }
        let esz = crate::ast::size_of(&ty, &self.model, &self.structs).unwrap_or(0);
        if esz == 0 || n % esz != 0 { return ty; }
        Type::vector(ty, n / esz, n)
    }
    fn apply_mode_attr(&self, ty: Type, declared_attrs: &[Attr], ds_attrs: &[Attr]) -> Type {
        let mode_name = declared_attrs.iter().chain(ds_attrs.iter())
            .find(|a| a.name == "mode")
            .and_then(|a| a.args.first())
            .and_then(|x| match x { AttrArg::Ident(s) => Some(s.clone()), _ => None });
        let Some(mname) = mode_name else { return ty };
        let (bits, is_float_mode) = match mname.as_str() {
            "QI" => (8, false), "HI" => (16, false), "SI" => (32, false),
            "DI" => (64, false), "TI" => (128, false),
            "HF" => (16, true), "SF" => (32, true), "DF" => (64, true),
            "XF" => (80, true), "TF" => (80, true),
            _ => return ty,
        };
        if is_float_mode {
            Type::float_ty(bits)
        } else {
            let signed = match &ty.kind {
                TypeKind::Int { signed, .. } => *signed,
                TypeKind::Enum(_) => true,
                _ => return ty,
            };
            let mut t = Type::int(bits, signed);
            t.quals = ty.quals;
            t
        }
    }
    fn complex_type(&mut self, elem: Type) -> Type {
        // Intern synthetic _Complex types by element type.
        for (i, s) in self.structs.structs.iter().enumerate() {
            if s.is_complex && s.fields.len() == 2 && s.fields[0].ty == elem {
                return Type { kind: TypeKind::Struct(i as u32), quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false };
            }
        }
        let id = self.create_struct_placeholder(None, false);
        let members = vec![
            (Some("__rcc_real".to_string()), elem.clone(), None),
            (Some("__rcc_imag".to_string()), elem, None),
        ];
        self.complete_struct(id, None, members, false, false, false);
        if let Some(info) = self.structs.structs.get_mut(id as usize) {
            info.is_complex = true;
        }
        Type { kind: TypeKind::Struct(id), quals: Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false }
    }

    fn build_type(&mut self, ds: &DeclSpec, declared: &Declared) -> Type {
        let base0 = ds.base_or_int();
        let base = if ds.complex { self.complex_type(base0) } else { base0 };
        let mut ty = Self::apply_wraps(base, &declared.wraps);
        if declared.wraps.is_empty() {
            ty = self.apply_mode_attr(ty, &declared.attrs, &ds.attrs);
            ty = self.apply_vector_attr(ty, &declared.attrs, &ds.attrs);
        }
        let extra = self.align_from_attrs(&declared.attrs);
        if let Some(a) = extra.or(ds.align_override) { ty.align_override = Some(a); }
        ty
    }
    fn outermost_func(wraps: &[Wrap]) -> Option<&Wrap> {
        match wraps.first() { Some(w @ Wrap::Func { .. }) => Some(w), _ => None }
    }

    // ---------- type names ----------
    fn parse_type_name_inner(&mut self) -> R<Type> {
        let ds = self.parse_declspecs()?;
        if !ds.has_type { return Err(self.err("expected type name")); }
        let mut ty = ds.base_or_int();
        if ds.complex {
            ty = self.complex_type(ty);
        }
        if self.can_start_abstract() {
            let declared = self.parse_declarator(false)?;
            ty = Self::apply_wraps(ty, &declared.wraps);
            let mut all_attrs = ds.attrs.clone();
            all_attrs.extend(declared.attrs.iter().cloned());
            mark_decl_noreturn(&mut ty, &all_attrs);
            mark_decl_returns_twice(&mut ty, &all_attrs, None);
            if declared.wraps.is_empty() {
                ty = self.apply_mode_attr(ty, &declared.attrs, &ds.attrs);
                ty = self.apply_vector_attr(ty, &declared.attrs, &ds.attrs);
            }
            if let Some(a) = self.align_from_attrs(&declared.attrs).or(ds.align_override) { ty.align_override = Some(a); }
        } else {
            mark_decl_noreturn(&mut ty, &ds.attrs);
            mark_decl_returns_twice(&mut ty, &ds.attrs, None);
            ty = self.apply_mode_attr(ty, &[], &ds.attrs);
            ty = self.apply_vector_attr(ty, &[], &ds.attrs);
            if let Some(a) = ds.align_override {
                ty.align_override = Some(a);
            }
        }
        Ok(ty)
    }
    fn can_start_type_at(&self, i: usize) -> bool {
        if self.is_attr_start_at(i) { return true; }
        if self.is_punct_at(i, "[") && self.is_punct_at(i + 1, "[") { return true; }
        let Some(name) = self.ident_at(i) else { return false };
        if Self::is_qual_ident(&name) || Self::is_storage_ident(&name) { return true; }
        if matches!(name.as_str(), "_Alignas"|"__extension__") { return true; }
        self.is_type_start_ident(&name)
    }
    fn try_parse_paren_type(&mut self) -> Option<Type> {
        if !self.is_punct("(") { return None; }
        if !self.can_start_type_at(self.pos + 1) { return None; }
        let save = self.snapshot();
        self.bump();
        match self.parse_type_name_inner() {
            Ok(ty) if self.is_punct(")") => { self.commit(save); self.bump(); Some(ty) }
            _ => { self.restore(save); None }
        }
    }

    // ---------- literals ----------
    fn literal_type(&self, n: &NumLit) -> Type {
        let model = self.model;
        let int_bits = (model.int_size * 8) as u32;
        let long_bits = (model.long_size * 8) as u32;
        if n.is_float {
            let raw_trim = n.raw.trim_end_matches(['i', 'I']);
            if n.float_suffix { return Type::float_ty(32); }
            if raw_trim.ends_with('l') || raw_trim.ends_with('L') || n.long_count >= 1 { return Type::float_ty(80); }
            if raw_trim.ends_with('f') || raw_trim.ends_with('F') { return Type::float_ty(32); }
            return Type::float_ty(64);
        }
        let raw = n.raw.as_str();
        let is_hex = raw.starts_with("0x") || raw.starts_with("0X");
        let is_bin = raw.starts_with("0b") || raw.starts_with("0B");
        let is_oct = !is_hex && !is_bin && raw.len() > 1 && raw.starts_with('0') && raw[1..2].chars().next().map(|c| c.is_ascii_digit()).unwrap_or(false);
        let decimal = !is_hex && !is_bin && !is_oct;
        let lc = n.long_count;
        let u = n.unsigned;
        let mut cands: Vec<(u32, bool)> = Vec::new();
        match (u, lc) {
            (false, 0) => {
                if decimal { cands.push((int_bits, true)); cands.push((long_bits, true)); cands.push((64, true)); }
                else { cands.push((int_bits, true)); cands.push((int_bits, false)); cands.push((long_bits, true)); cands.push((long_bits, false)); cands.push((64, true)); cands.push((64, false)); }
            }
            (false, 1) => {
                if decimal { cands.push((long_bits, true)); cands.push((64, true)); }
                else { cands.push((long_bits, true)); cands.push((long_bits, false)); cands.push((64, true)); cands.push((64, false)); }
            }
            (false, _) => {
                cands.push((64, true));
                if !decimal { cands.push((64, false)); }
            }
            (true, 0) => { cands.push((int_bits, false)); cands.push((long_bits, false)); cands.push((64, false)); }
            (true, 1) => { cands.push((long_bits, false)); cands.push((64, false)); }
            (true, _) => { cands.push((64, false)); }
        }
        cands.dedup();
        let fits = |bits: u32, signed: bool, v: u128| -> bool {
            if bits >= 128 { return if signed { v <= (1u128 << 127) - 1 } else { true }; }
            if signed { v <= ((1u128 << (bits - 1)) - 1) } else { v <= (if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 }) }
        };
        for (bits, signed) in &cands {
            if fits(*bits, *signed, n.uval) {
                let rank = if lc >= 2 { 5 } else if lc == 1 { 4 } else if *bits == int_bits { 3 } else if *bits == long_bits { 4 } else if *bits == 64 { 5 } else if *bits == 128 { 6 } else { 3 };
                return Type::int_r(*bits, *signed, rank);
            }
        }
        if u || !decimal { Type::int(128, false) } else { Type::int(128, true) }
    }
    fn char_elem_type(&self, kind: CharKind) -> Type {
        match kind {
            CharKind::Plain => Type::int(8, self.model.char_signed),
            CharKind::Wide => Type::int((self.model.wchar_size * 8) as u32, true),
            CharKind::Utf16 => Type::int(16, false),
            CharKind::Utf32 => Type::int(32, false),
        }
    }
    fn encode_wide_string(&self, raw: &[u8], kind: CharKind) -> Vec<u8> {
        if kind == CharKind::Plain { return raw.to_vec(); }
        let elem_bytes = match kind {
            CharKind::Wide => (self.model.wchar_size).max(1),
            CharKind::Utf16 => 2,
            CharKind::Utf32 => 4,
            CharKind::Plain => 1,
        };
        let mut out: Vec<u8> = Vec::new();
        let mut i = 0usize;
        while i < raw.len() {
            let b0 = raw[i];
            let (cp, len): (u32, usize) = if b0 < 0x80 {
                (b0 as u32, 1)
            } else {
                let want = if (0xC2..=0xDF).contains(&b0) { 2 }
                    else if (0xE0..=0xEF).contains(&b0) { 3 }
                    else if (0xF0..=0xF4).contains(&b0) { 4 }
                    else { 0 };
                let mut ok = false;
                let mut val: u32 = 0;
                if want > 0 && i + want <= raw.len() {
                    val = (b0 as u32) & (0x7F >> want);
                    ok = true;
                    for k in 1..want {
                        let cb = raw[i + k];
                        if !(0x80..=0xBF).contains(&cb) { ok = false; break; }
                        val = (val << 6) | ((cb as u32) & 0x3F);
                    }
                    if ok {
                        let min = match want { 2 => 0x80, 3 => 0x800, _ => 0x10000 };
                        if val < min || val > 0x10FFFF || (0xD800..=0xDFFF).contains(&val) { ok = false; }
                    }
                }
                if ok { (val, want) } else { (b0 as u32, 1) }
            };
            i += len;
            match kind {
                CharKind::Wide | CharKind::Utf32 => {
                    out.extend_from_slice(&cp.to_le_bytes()[..elem_bytes.min(4)]);
                    for _ in elem_bytes.min(4)..elem_bytes { out.push(0); }
                }
                CharKind::Utf16 => {
                    if cp <= 0xFFFF {
                        out.extend_from_slice(&(cp as u16).to_le_bytes());
                    } else {
                        let v = cp - 0x10000;
                        let hi = 0xD800u16 + ((v >> 10) as u16);
                        let lo = 0xDC00u16 + ((v & 0x3FF) as u16);
                        out.extend_from_slice(&hi.to_le_bytes());
                        out.extend_from_slice(&lo.to_le_bytes());
                    }
                }
                CharKind::Plain => out.push(cp as u8),
            }
        }
        out
    }
    fn string_expr(&mut self) -> R<Expr> {
        let span = self.cur_span();
        let (raw, kind) = self.parse_string_bytes()?;
        let bytes = self.encode_wide_string(&raw, kind);
        let elem = self.char_elem_type(kind);
        let elem_bytes = match elem.kind { TypeKind::Int { bits, .. } => (bits / 8).max(1) as usize, _ => 1 };
        let count = bytes.len() / elem_bytes;
        let ty = Type::array(elem, ArrayLen::Const(count + 1));
        Ok(Expr::new(ExprKind::StrLit { bytes, ty }, span))
    }

    // ---------- initializers ----------
    fn expected_subty(&self, expected: &Option<Type>, path: &[Designator]) -> Option<Type> {
        let mut ty = expected.clone()?;
        for d in path {
            ty = match (&ty.kind, d) {
                (TypeKind::Array { elem, .. }, Designator::Index(_)) => (**elem).clone(),
                (TypeKind::Struct(_), Designator::Field(f)) | (TypeKind::Union(_), Designator::Field(f)) => {
                    struct_field_type(&ty, f, &self.structs)?
                }
                (TypeKind::Pointer(p), Designator::Index(_)) => (**p).clone(),
                _ => return None,
            };
        }
        Some(ty)
    }
    fn parse_initializer(&mut self, expected: Option<Type>) -> R<Initializer> {
        if self.is_punct("{") {
            self.bump();
            let mut items: Vec<InitItem> = Vec::new();
            while !self.is_punct("}") {
                if self.eof() { return Err(self.err("unterminated initializer list")); }
                items.extend(self.parse_init_item(&expected)?);
                if self.eat_punct(",") { continue; }
                break;
            }
            self.expect_punct("}")?;
            Ok(Initializer::List(items))
        } else {
            let e = self.parse_assign()?;
            Ok(Initializer::Expr(e))
        }
    }
    fn parse_init_item(&mut self, expected: &Option<Type>) -> R<Vec<InitItem>> {
        let mut path: Vec<Designator> = Vec::new();
        let mut range: Option<(usize, usize, usize)> = None; // lo, hi, insert_pos
        loop {
            if self.is_punct(".") {
                self.bump();
                let f = self.expect_any_ident()?;
                path.push(Designator::Field(f));
            } else if self.is_punct("[") {
                self.bump();
                let lo_e = self.parse_expr()?;
                let lo = self.const_eval(&lo_e).ok_or_else(|| self.err("designator index must be constant"))?;
                if lo < 0 { return Err(self.err("designator index is negative")); }
                if self.eat_punct("...") {
                    let hi_e = self.parse_expr()?;
                    let hi = self.const_eval(&hi_e).ok_or_else(|| self.err("designator index must be constant"))?;
                    if hi < lo { return Err(self.err("initializer range is reversed")); }
                    let pos = path.len();
                    range = Some((lo as usize, hi as usize, pos));
                } else {
                    path.push(Designator::Index(lo as usize));
                }
                self.expect_punct("]")?;
            } else if self.cur_ident().is_some() && self.is_punct_at(self.pos + 1, ":") && !is_keyword_like(&self.cur_ident().unwrap()) {
                let f = self.expect_any_ident()?;
                self.bump(); // ':'
                path.push(Designator::Field(f));
                break;
            } else {
                break;
            }
            if self.eat_punct("=") { break; }
            if self.eat_punct(":") { break; }
            if self.is_punct(".") || self.is_punct("[") { continue; }
            break;
        }
        let sub_expected = self.expected_subty(expected, &path);
        let value = self.parse_initializer(sub_expected)?;
        if let Some((lo, hi, insert_pos)) = range {
            if hi - lo > 100000 { return Err(self.err("initializer range too large")); }
            let mut out = Vec::new();
            let prefix: Vec<Designator> = path.iter().take(insert_pos).cloned().collect();
            let suffix: Vec<Designator> = path.iter().skip(insert_pos).cloned().collect();
            for idx in lo..=hi {
                let mut p = prefix.clone();
                p.push(Designator::Index(idx));
                p.extend(suffix.iter().cloned());
                out.push(InitItem { path: p, value: value.clone() });
            }
            Ok(out)
        } else {
            Ok(vec![InitItem { path, value }])
        }
    }
    fn init_leaf_count(&self, ty: &Type, depth: usize) -> usize {
        if depth > 40 { return 1; }
        match &ty.kind {
            TypeKind::Array { elem, len } => match len {
                ArrayLen::Const(n) => n.saturating_mul(self.init_leaf_count(elem, depth + 1)),
                _ => 1,
            },
            TypeKind::Struct(id) => {
                let Some(info) = self.structs.structs.get(*id as usize) else { return 1 };
                let mut n = 0usize;
                for f in &info.fields {
                    if f.bitfield.is_some() {
                        if f.name.is_some() { n += 1; }
                    } else {
                        n += self.init_leaf_count(&f.ty, depth + 1);
                    }
                }
                n.max(1)
            }
            _ => 1,
        }
    }

    fn required_len(&self, items: &[InitItem], elem: &Type) -> usize {
        // `char a[] = { "text" };` is a string initializer, not a
        // one-element array whose element is the string's address.
        if items.len() == 1 && items[0].path.is_empty() {
            if let Initializer::Expr(e) = &items[0].value {
                if let ExprKind::StrLit { ty: sty, .. } = &e.kind {
                    if matches!(elem.kind, TypeKind::Int { .. } | TypeKind::Bool | TypeKind::Enum(_)) {
                        if let TypeKind::Array { len: ArrayLen::Const(n), .. } = &sty.kind {
                            return *n;
                        }
                    }
                }
            }
        }
        let per = self.init_leaf_count(elem, 0).max(1);
        let mut max_idx = 0usize;
        let mut direct_elems = 0usize;
        let mut total_leaves = 0usize;
        for item in items {
            if let Some(Designator::Index(i)) = item.path.first() {
                max_idx = max_idx.max(i + 1);
                continue;
            }
            if !item.path.is_empty() {
                continue;
            }
            match &item.value {
                Initializer::List(_) => direct_elems += 1,
                Initializer::Expr(e) if per > 1
                    && matches!(elem.kind, TypeKind::Array { .. })
                    && matches!(e.kind, ExprKind::StrLit { .. } | ExprKind::CompoundLit { .. }) =>
                {
                    direct_elems += 1;
                }
                Initializer::Expr(_) => total_leaves += 1,
            }
        }
        let by_leaves = (total_leaves + per - 1) / per;
        max_idx.max(by_leaves).max(direct_elems)
    }
    fn adjust_array_ty(&self, ty: &Type, init: &Initializer) -> Type {
        let mut out = ty.clone();
        if let TypeKind::Array { elem, len: ArrayLen::Incomplete } = &ty.kind {
            let n = match init {
                Initializer::Expr(e) => match &e.kind {
                    ExprKind::StrLit { ty: sty, .. } => match &sty.kind {
                        TypeKind::Array { len: ArrayLen::Const(n), .. } => Some(*n),
                        _ => None,
                    },
                    _ => None,
                },
                Initializer::List(items) => Some(self.required_len(items, elem)),
            };
            if let Some(n) = n {
                out = Type::array((**elem).clone(), ArrayLen::Const(n));
                out.quals = ty.quals;
                out.align_override = ty.align_override;
            }
        }
        out
    }

    // ---------- declarations (init lists) ----------
    fn effective_storage(&self, ds_storage: Option<Storage>, is_file: bool, is_func: bool) -> Storage {
        if let Some(s) = ds_storage { return s; }
        if is_file && !is_func { Storage::Tentative } else if is_file || is_func { Storage::Extern } else { Storage::Auto }
    }
    fn parse_asm_label(&mut self) -> R<Option<String>> {
        if !self.cur_is_asm() { return Ok(None); }
        if !self.is_punct_at(self.pos + 1, "(") { return Ok(None); }
        self.bump();
        self.expect_punct("(")?;
        let (bytes, _) = self.parse_string_bytes()?;
        self.expect_punct(")")?;
        Ok(Some(Self::bytes_to_string(&bytes)))
    }
    fn parse_trailing(&mut self) -> R<(Vec<Attr>, Option<String>)> {
        let mut attrs = Vec::new();
        let mut asm_name = None;
        loop {
            self.skip_extension();
            if self.is_attr_start_at(self.pos) { attrs.extend(self.parse_attrs()?); continue; }
            if asm_name.is_none() && self.cur_is_asm() && self.is_punct_at(self.pos + 1, "(") {
                asm_name = self.parse_asm_label()?;
                continue;
            }
            break;
        }
        Ok((attrs, asm_name))
    }
    fn register_var(&mut self, name: &str, ty: Type) {
        self.before_mutation();
        if let Some(s) = self.scopes.last_mut() { s.vars.insert(name.to_string(), ty); }
    }
    fn parse_init_list(&mut self, ds: &DeclSpec, first: Declared, first_extra: (Vec<Attr>, Option<String>), is_file: bool) -> R<Vec<RawDecl>> {
        let mut out: Vec<RawDecl> = Vec::new();
        let mut cur = first;
        let mut extra = first_extra;
        loop {
            let span = self.cur_span();
            let name = match &cur.name {
                Some(n) => n.clone(),
                None => return Err(self.err("expected declarator name")),
            };
            if ds.auto_type && !cur.wraps.is_empty() {
                return Err(self.err("__auto_type requires a plain identifier as declarator"));
            }
            if ds.auto_type && ds.storage == Some(Storage::Typedef) {
                return Err(self.err("__auto_type cannot be used with typedef"));
            }
            let mut attrs: Vec<Attr> = Vec::new();
            attrs.extend(ds.attrs.iter().cloned());
            attrs.extend(cur.attrs.iter().cloned());
            attrs.extend(extra.0.iter().cloned());
            let (more_attrs, more_asm) = self.parse_trailing()?;
            attrs.extend(more_attrs);
            let asm_name = extra.1.clone().or(more_asm);
            let mut ty = self.build_type(ds, &cur);
            mark_decl_noreturn(&mut ty, &attrs);
            mark_decl_returns_twice(&mut ty, &attrs, cur.name.as_deref());
            if ty.align_override.is_none() {
                if let Some(a) = self.align_from_attrs(&attrs) { ty.align_override = Some(a); }
            }
            let is_typedef = ds.storage == Some(Storage::Typedef);
            let func_wrap = Self::outermost_func(&cur.wraps).cloned();
            let is_func = func_wrap.is_some() && !is_typedef;
            let param_names: Vec<String> = match &func_wrap {
                Some(Wrap::Func { names, .. }) => names.clone(),
                _ => Vec::new(),
            };
            if is_typedef {
                if self.is_punct("=") { return Err(self.err("typedef cannot have an initializer")); }
                self.before_mutation();
                if let Some(s) = self.scopes.last_mut() { s.typedefs.insert(name.clone(), ty.clone()); }
                out.push(RawDecl {
                    decl: Decl { name, ty, init: None, storage: Storage::Typedef, asm_name, attrs, span },
                    is_func: false, param_names: Vec::new(),
                });
            } else if is_func {
                if self.is_punct("=") { return Err(self.err("function declaration cannot have an initializer")); }
                self.register_var(&name, ty.clone());
                let storage = self.effective_storage(ds.storage, is_file, true);
                out.push(RawDecl {
                    decl: Decl { name, ty, init: None, storage, asm_name, attrs, span },
                    is_func: true, param_names,
                });
            } else {
                if !ds.auto_type {
                    self.register_var(&name, ty.clone());
                }
                let mut init: Option<Initializer> = None;
                if self.eat_punct("=") {
                    let expected = if ds.auto_type { None } else { Some(ty.clone()) };
                    let ini = self.parse_initializer(expected)?;
                    if ds.auto_type {
                        match &ini {
                            Initializer::Expr(e) => {
                                let old_align = ty.align_override;
                                ty = self.expr_type(e).decay();
                                if old_align.is_some() { ty.align_override = old_align; }
                            }
                            _ => return Err(self.err("__auto_type requires an expression initializer")),
                        }
                    }
                    ty = self.adjust_array_ty(&ty, &ini);
                    self.register_var(&name, ty.clone());
                    init = Some(ini);
                } else if ds.auto_type {
                    return Err(self.err("__auto_type requires an initialized data declaration"));
                }
                let (post_attrs, post_asm) = self.parse_trailing()?;
                attrs.extend(post_attrs);
                let asm_name = asm_name.or(post_asm);
                let storage = self.effective_storage(ds.storage, is_file, false);
                out.push(RawDecl {
                    decl: Decl { name, ty, init, storage, asm_name, attrs, span },
                    is_func: false, param_names: Vec::new(),
                });
            }
            if ds.auto_type && self.is_punct(",") {
                return Err(self.err("__auto_type may only be used with a single declarator"));
            }
            if self.eat_punct(",") {
                cur = self.parse_declarator(true)?;
                extra = self.parse_trailing()?;
                continue;
            }
            break;
        }
        Ok(out)
    }

    fn parse_static_assert_rest(&mut self) -> R<(Expr, Option<String>, Span)> {
        let span = self.cur_span();
        self.bump(); // _Static_assert
        self.expect_punct("(")?;
        let cond = self.parse_assign()?;
        let mut msg = None;
        if self.eat_punct(",") {
            if matches!(self.toks.get(self.pos).map(|t| &t.kind), Some(TokKind::StringLit { .. })) {
                let (b, _) = self.parse_string_bytes()?;
                msg = Some(Self::bytes_to_string(&b));
            } else {
                let e = self.parse_assign()?;
                if let ExprKind::StrLit { bytes, .. } = &e.kind { msg = Some(Self::bytes_to_string(bytes)); }
            }
        }
        self.expect_punct(")")?;
        Ok((cond, msg, span))
    }

    // ---------- statements ----------
    fn parse_compound_items(&mut self) -> R<Vec<Stmt>> {
        self.expect_punct("{")?;
        self.push_scope();
        let mut items = Vec::new();
        let result = (|| -> R<Vec<Stmt>> {
            while !self.is_punct("}") {
                if self.eof() { return Err(self.err("unterminated compound statement")); }
                items.extend(self.parse_block_item()?);
            }
            Ok(items)
        })();
        self.pop_scope();
        let items = result?;
        self.expect_punct("}")?;
        Ok(items)
    }
    fn parse_block_item(&mut self) -> R<Vec<Stmt>> {
        if self.static_assert_after_prefixes() {
            self.skip_prefixes_actual()?;
            let (cond, msg, span) = self.parse_static_assert_rest()?;
            self.expect_punct(";")?;
            return Ok(vec![Stmt { kind: StmtKind::StaticAssert { cond, msg }, span }]);
        }
        if self.decl_start_after_prefixes() {
            return self.parse_block_declaration();
        }
        Ok(vec![self.parse_stmt()?])
    }
    fn parse_block_declaration(&mut self) -> R<Vec<Stmt>> {
        let span = self.cur_span();
        if self.is_ident("_Static_assert") {
            let (cond, msg, sspan) = self.parse_static_assert_rest()?;
            self.expect_punct(";")?;
            return Ok(vec![Stmt { kind: StmtKind::StaticAssert { cond, msg }, span: sspan }]);
        }
        let ds = self.parse_declspecs()?;
        if self.eat_punct(";") {
            if ds.auto_type {
                return Err(self.err("__auto_type requires an initialized data declaration"));
            }
            // Type-only declaration: emit a marker so VLA struct sizes are
            // captured at the definition point during lowering.
            let ty = ds.base_or_int();
            return Ok(vec![Stmt { kind: StmtKind::Decl(crate::ast::Decl {
                name: String::new(), ty, init: None,
                storage: ds.storage.unwrap_or(crate::ast::Storage::Extern),
                asm_name: None, attrs: ds.attrs.clone(), span,
            }), span }]);
        }
        let first = self.parse_declarator(true)?;
        // GNU nested function definition: declarator is a function and a
        // body follows (lookahead through trailing attrs/asm for '{').
        if Self::outermost_func(&first.wraps).is_some() {
            let save = self.pos;
            let trailing = self.parse_trailing();
            if self.is_punct("{") {
                let (trailing_attrs, trailing_asm) = trailing?;
                let mut ty = self.build_type(&ds, &first);
                let (params, mut param_names) = match (ty.func_parts(), Self::outermost_func(&first.wraps)) {
                    (Some((_, ps, _)), Some(Wrap::Func { names, .. })) => (ps.to_vec(), names.clone()),
                    _ => (Vec::new(), Vec::new()),
                };
                while param_names.len() < params.len() { param_names.push(String::new()); }
                param_names.truncate(params.len());
                let synth_names: Vec<String> = param_names.iter().enumerate()
                    .map(|(i, n)| if n.is_empty() { format!("__unnamed_param_{}", i) } else { n.clone() })
                    .collect();
                let fname = first.name.clone().ok_or_else(|| self.err("nested function definition requires a name"))?;
                self.register_var(&fname, ty.clone());
                self.push_scope();
                for (i, pty) in params.iter().enumerate() {
                    let env_ty = pty.decay();
                    self.register_var(&synth_names[i], env_ty);
                }
                let prev_func = self.cur_func.replace(fname.clone());
                let body_result = self.parse_compound_items();
                self.cur_func = prev_func;
                self.pop_scope();
                let body = body_result?;
                let mut attrs: Vec<Attr> = Vec::new();
                attrs.extend(ds.attrs.iter().cloned());
                attrs.extend(first.attrs.iter().cloned());
                attrs.extend(trailing_attrs.iter().cloned());
                mark_decl_noreturn(&mut ty, &attrs);
                mark_decl_returns_twice(&mut ty, &attrs, Some(fname.as_str()));
                return Ok(vec![Stmt { kind: StmtKind::NestedFunc(Box::new(FuncDef {
                    name: fname, ty, param_names: synth_names, body: Some(body),
                    storage: ds.storage.unwrap_or(Storage::Extern),
                    attrs, asm_name: trailing_asm, span, old_style: false,
                })), span }]);
            }
            self.pos = save;
        }
        let raw = self.parse_init_list(&ds, first, (Vec::new(), None), false)?;
        self.expect_punct(";")?;
        let _ = span;
        Ok(raw.into_iter().map(|r| Stmt { kind: StmtKind::Decl(r.decl), span }).collect())
    }
    fn parse_stmt(&mut self) -> R<Stmt> {
        let span = self.cur_span();
        self.skip_extension();
        if self.is_attr_start_at(self.pos) {
            let _ = self.parse_attrs()?;
            if self.eat_punct(";") { return Ok(Stmt { kind: StmtKind::Expr(None), span }); }
            return self.parse_stmt();
        }
        if self.at_bracket_attr() {
            // C23 attribute specifiers before a statement (e.g.
            // [[fallthrough]];): parse and discard semantics we don't model.
            let _ = self.parse_bracket_attrs()?;
            if self.eat_punct(";") { return Ok(Stmt { kind: StmtKind::Expr(None), span }); }
            return self.parse_stmt();
        }
        if self.is_punct("{") {
            let items = self.parse_compound_items()?;
            return Ok(Stmt { kind: StmtKind::Compound(items), span });
        }
        if self.eat_punct(";") { return Ok(Stmt { kind: StmtKind::Expr(None), span }); }
        if self.is_ident("__label__") {
            self.bump();
            let first = self.expect_any_ident()?;
            self.declare_local_label(&first);
            while self.eat_punct(",") {
                let extra = self.expect_any_ident()?;
                self.declare_local_label(&extra);
            }
            self.expect_punct(";")?;
            return Ok(Stmt { kind: StmtKind::Expr(None), span });
        }
        // label
        if let Some(name) = self.cur_ident() {
            if !is_keyword_like(&name) && self.is_punct_at(self.pos + 1, ":") {
                self.bump();
                self.bump();
                let resolved = self.resolve_label(&name);
                let stmt = self.parse_stmt()?;
                return Ok(Stmt { kind: StmtKind::Label { name: resolved, stmt: Box::new(stmt) }, span });
            }
        }
        if self.is_ident("_Static_assert") {
            let (cond, msg, sspan) = self.parse_static_assert_rest()?;
            self.expect_punct(";")?;
            return Ok(Stmt { kind: StmtKind::StaticAssert { cond, msg }, span: sspan });
        }
        match self.cur_ident().as_deref() {
            Some("if") => {
                self.bump(); self.expect_punct("(")?;
                let cond = self.parse_expr()?;
                self.expect_punct(")")?;
                let then_s = self.parse_stmt()?;
                let else_s = if self.eat_ident("else") { Some(Box::new(self.parse_stmt()?)) } else { None };
                return Ok(Stmt { kind: StmtKind::If { cond, then_s: Box::new(then_s), else_s }, span });
            }
            Some("while") => {
                self.bump(); self.expect_punct("(")?;
                let cond = self.parse_expr()?;
                self.expect_punct(")")?;
                let body = self.parse_stmt()?;
                return Ok(Stmt { kind: StmtKind::While { cond, body: Box::new(body) }, span });
            }
            Some("do") => {
                self.bump();
                let body = self.parse_stmt()?;
                if !self.eat_ident("while") { return Err(self.err("expected 'while' after do body")); }
                self.expect_punct("(")?;
                let cond = self.parse_expr()?;
                self.expect_punct(")")?;
                self.expect_punct(";")?;
                return Ok(Stmt { kind: StmtKind::DoWhile { body: Box::new(body), cond }, span });
            }
            Some("for") => {
                self.bump(); self.expect_punct("(")?;
                self.push_scope();
                let result = (|| -> R<Stmt> {
                    let init: Option<Box<Stmt>> = if self.eat_punct(";") {
                        None
                    } else if self.static_assert_after_prefixes() {
                        self.skip_prefixes_actual()?;
                        let (cond, msg, sspan) = self.parse_static_assert_rest()?;
                        self.expect_punct(";")?;
                        Some(Box::new(Stmt { kind: StmtKind::StaticAssert { cond, msg }, span: sspan }))
                    } else if self.decl_start_after_prefixes() {
                        let mut stmts = self.parse_block_declaration()?;
                        if stmts.len() == 1 {
                            Some(Box::new(stmts.remove(0)))
                        } else {
                            Some(Box::new(Stmt { kind: StmtKind::Compound(stmts), span }))
                        }
                    } else {
                        let e = self.parse_expr()?;
                        self.expect_punct(";")?;
                        Some(Box::new(Stmt { kind: StmtKind::Expr(Some(e)), span }))
                    };
                    let cond: Option<Expr> = if self.eat_punct(";") { None } else {
                        let e = self.parse_expr()?;
                        self.expect_punct(";")?;
                        Some(e)
                    };
                    let post: Option<Expr> = if self.is_punct(")") { None } else { Some(self.parse_expr()?) };
                    self.expect_punct(")")?;
                    let body = self.parse_stmt()?;
                    Ok(Stmt { kind: StmtKind::For { init, cond, post, body: Box::new(body) }, span })
                })();
                self.pop_scope();
                return result;
            }
            Some("switch") => {
                self.bump(); self.expect_punct("(")?;
                let cond = self.parse_expr()?;
                self.expect_punct(")")?;
                let body = self.parse_stmt()?;
                return Ok(Stmt { kind: StmtKind::Switch { cond, body: Box::new(body) }, span });
            }
            Some("case") => {
                self.bump();
                let lo = self.parse_assign()?;
                if self.eat_punct("...") {
                    let hi = self.parse_assign()?;
                    self.expect_punct(":")?;
                    let stmt = self.parse_stmt()?;
                    return Ok(Stmt { kind: StmtKind::CaseRange { lo, hi, stmt: Box::new(stmt) }, span });
                }
                self.expect_punct(":")?;
                let stmt = self.parse_stmt()?;
                return Ok(Stmt { kind: StmtKind::Case { expr: lo, stmt: Box::new(stmt) }, span });
            }
            Some("default") => {
                self.bump(); self.expect_punct(":")?;
                let stmt = self.parse_stmt()?;
                return Ok(Stmt { kind: StmtKind::Default(Box::new(stmt)), span });
            }
            Some("return") => {
                self.bump();
                let e = if self.eat_punct(";") { None } else {
                    let e = self.parse_expr()?;
                    self.expect_punct(";")?;
                    Some(e)
                };
                return Ok(Stmt { kind: StmtKind::Return(e), span });
            }
            Some("break") => { self.bump(); self.expect_punct(";")?; return Ok(Stmt { kind: StmtKind::Break, span }); }
            Some("continue") => { self.bump(); self.expect_punct(";")?; return Ok(Stmt { kind: StmtKind::Continue, span }); }
            Some("goto") => {
                self.bump();
                if self.eat_punct("*") {
                    let e = self.parse_assign()?;
                    self.expect_punct(";")?;
                    return Ok(Stmt { kind: StmtKind::GotoExpr(Box::new(e)), span });
                }
                if self.is_punct("(") {
                    self.bump();
                    let e = self.parse_expr()?;
                    self.expect_punct(")")?;
                    self.expect_punct(";")?;
                    return Ok(Stmt { kind: StmtKind::GotoExpr(Box::new(e)), span });
                }
                let name = self.expect_any_ident()?;
                let resolved = self.resolve_label(&name);
                self.expect_punct(";")?;
                return Ok(Stmt { kind: StmtKind::Goto(resolved), span });
            }
            _ => {}
        }
        if self.decl_start_after_prefixes() {
            let mut stmts = self.parse_block_declaration()?;
            if stmts.len() == 1 { return Ok(stmts.remove(0)); }
            if stmts.is_empty() { return Ok(Stmt { kind: StmtKind::Expr(None), span }); }
            return Ok(Stmt { kind: StmtKind::Compound(stmts), span });
        }
        let e = self.parse_expr()?;
        self.expect_punct(";")?;
        Ok(Stmt { kind: StmtKind::Expr(Some(e)), span })
    }

    // ---------- translation unit ----------
    fn parse_tu(&mut self) -> R<TranslationUnit> {
        let mut decls: Vec<ExtDecl> = Vec::new();
        while !self.eof() {
            if self.eat_punct(";") { continue; }
            self.skip_extension();
            if self.eat_punct(";") { continue; }
            if self.is_ident("_Static_assert") {
                let (cond, msg, span) = self.parse_static_assert_rest()?;
                self.expect_punct(";")?;
                decls.push(ExtDecl::StaticAssert { cond, msg, span });
                continue;
            }
            if self.cur_is_asm() {
                let e = self.parse_asm_expr()?;
                self.expect_punct(";")?;
                let template = match &e.kind { ExprKind::Asm { template, .. } => template.clone(), _ => String::new() };
                decls.push(ExtDecl::AsmTop { template, span: e.span });
                continue;
            }
            let ds = self.parse_declspecs()?;
            if self.eat_punct(";") { continue; }
            if !ds.has_type && ds.storage.is_none() && ds.attrs.is_empty()
                && !(self.is_punct("*") || self.is_punct("(") || self.is_punct("[") || self.cur_ident().is_some()) {
                return Err(self.err("expected declaration"));
            }
            let decl_span = self.cur_span();
            let first = self.parse_declarator(true)?;
            let extra = self.parse_trailing()?;
            // Function definition?
            if let Some(Wrap::Func { kr, .. }) = Self::outermost_func(&first.wraps).cloned() {
                // K&R-style: parameter declarations may follow the `)`:
                //   int f(a, b) int a; char *b; { ... }
                let mut kr_types: HashMap<String, Type> = HashMap::new();
                if kr && !self.is_punct("{") && !self.is_punct(";") && !self.is_punct(",") {
                    while !self.is_punct("{") {
                        let pds = self.parse_declspecs()?;
                        let mut pfirst = self.parse_declarator(true)?;
                        let _ = self.parse_trailing()?;
                        loop {
                            let pty = self.build_type(&pds, &pfirst);
                            if let Some(nm) = &pfirst.name { kr_types.insert(nm.clone(), pty); }
                            if self.eat_punct(",") {
                                pfirst = self.parse_declarator(true)?;
                                let _ = self.parse_trailing()?;
                                continue;
                            }
                            break;
                        }
                        self.expect_punct(";")?;
                    }
                }
                if self.is_punct("{") {
                    if ds.storage == Some(Storage::Typedef) { return Err(self.err("typedef cannot define a function")); }
                    let ty0 = self.build_type(&ds, &first);
                    let ty = if kr && !kr_types.is_empty() {
                        match ty0.func_parts() {
                            Some((ret, ps, variadic)) => {
                                let mut nps: Vec<Type> = ps.to_vec();
                                if let Some(Wrap::Func { names, .. }) = Self::outermost_func(&first.wraps) {
                                    for (i, nm) in names.iter().enumerate() {
                                        if let Some(t) = kr_types.get(nm) {
                                            if i < nps.len() { nps[i] = t.clone(); }
                                        }
                                    }
                                }
                                Type::func(ret.clone(), nps, variadic)
                            }
                            None => ty0,
                        }
                    } else { ty0 };
                    let (params, mut param_names) = match (ty.func_parts(), Self::outermost_func(&first.wraps)) {
                        (Some((_, ps, _)), Some(Wrap::Func { names, .. })) => (ps.to_vec(), names.clone()),
                        _ => (Vec::new(), Vec::new()),
                    };
                    while param_names.len() < params.len() { param_names.push(String::new()); }
                    param_names.truncate(params.len());
                    let mut synth_names: Vec<String> = Vec::new();
                    for (i, n) in param_names.iter().enumerate() {
                        if n.is_empty() { synth_names.push(format!("__unnamed_param_{}", i)); } else { synth_names.push(n.clone()); }
                    }
                    // Register the defined function in the enclosing scope so later
                    // typeof/sizeof/ident lookups resolve its type (declarations go
                    // through register_var in parse_init_list; definitions must too).
                    if let Some(fname) = &first.name {
                        self.register_var(fname, ty.clone());
                    }
                    self.push_scope();
                    for (i, pty) in params.iter().enumerate() {
                        let env_ty = pty.decay();
                        self.register_var(&synth_names[i], env_ty);
                    }
                    let prev_func = self.cur_func.replace(first.name.clone().unwrap_or_default());
                    let body_result = self.parse_compound_items();
                    self.cur_func = prev_func;
                    self.pop_scope();
                    let body = body_result?;
                    let mut attrs: Vec<Attr> = Vec::new();
                    attrs.extend(ds.attrs.iter().cloned());
                    attrs.extend(first.attrs.iter().cloned());
                    attrs.extend(extra.0.iter().cloned());
                    // GCC merges attributes from earlier declarations of the
                    // same function into the definition (e.g. kernel pattern
                    // `static void __init f(void);` then `static void f(void){}`
                    // => section(".init.text") applies to the definition).
                    if let Some(fname) = &first.name {
                        let mut inherited: Vec<Attr> = Vec::new();
                        for d in &decls {
                            if let ExtDecl::Func(fd) = d {
                                if &fd.name == fname {
                                    for a in &fd.attrs {
                                        if a.name == "__rcc_plain_inline" { continue; }
                                        if !attrs.iter().any(|x| x.name == a.name)
                                            && !inherited.iter().any(|x| x.name == a.name)
                                        {
                                            inherited.push(a.clone());
                                        }
                                    }
                                }
                            }
                        }
                        attrs.extend(inherited);
                    }
                    // Plain `inline` definition with no storage keyword: with
                    // a matching extern declaration in the TU this is an
                    // external definition (C99 6.7.4p7) and must emit a copy,
                    // unlike `extern inline` header definitions.
                    if ds.storage.is_none() && attrs.iter().any(|a| a.name == "inline") {
                        attrs.push(Attr { name: "__rcc_plain_inline".to_string(), args: Vec::new() });
                    }
                    // Carry aligned() from this definition's attrs or an
                    // earlier declaration onto the function type so that
                    // __alignof__(func) sees it (align-3.c).
                    let mut ty = ty;
                    mark_decl_noreturn(&mut ty, &attrs);
                    mark_decl_returns_twice(&mut ty, &attrs, first.name.as_deref());
                    if ty.align_override.is_none() {
                        // also check the already-registered scoped type
                        let fname0 = first.name.clone().unwrap_or_default();
                        for s in self.scopes.iter().rev() {
                            if let Some(prev) = s.vars.get(&fname0) {
                                if prev.align_override.is_some() {
                                    ty.align_override = prev.align_override;
                                }
                                break;
                            }
                        }
                    }
                    if ty.align_override.is_none() {
                        if let Some(a) = self.align_from_attrs(&attrs) {
                            ty.align_override = Some(a);
                        } else if let Some(fname) = &first.name {
                            for d in &decls {
                                if let ExtDecl::Func(fd) = d {
                                    if &fd.name == fname {
                                        if let Some(a) = self.align_from_attrs(&fd.attrs) {
                                            ty.align_override = Some(a);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if let Some(fname) = &first.name {
                        self.register_var(fname, ty.clone());
                    }
                    if let Some(fname) = &first.name {
                        // Only a previous DEFINITION (body present) counts:
                        // `extern inline T f(void);` declarations precede the
                        // definition legitimately (kernel irqflags.h pattern).
                        if decls.iter().any(|d| matches!(d, ExtDecl::Func(fd) if &fd.name == fname && fd.body.is_some())) {
                            return Err(self.err_at(decl_span, &format!("redefinition of function '{}'", fname)));
                        }
                    }
                    decls.push(ExtDecl::Func(FuncDef {
                        name: first.name.clone().ok_or_else(|| self.err("function definition requires a name"))?,
                        ty, param_names: synth_names, body: Some(body),
                        storage: ds.storage.unwrap_or(Storage::Extern),
                        attrs, asm_name: extra.1.clone(), span: decl_span, old_style: kr,
                    }));
                    continue;
                }
                if kr && !self.is_punct(";") && !self.is_punct(",") {
                    return Err(self.err_at(decl_span, "K&R-style function definitions are not supported"));
                }
                if !self.is_punct(";") && !self.is_punct(",") && self.decl_start_after_prefixes() {
                    return Err(self.err_at(decl_span, "K&R-style function definitions are not supported"));
                }
            }
            let raw = self.parse_init_list(&ds, first, extra, true)?;
            self.expect_punct(";")?;
            for r in raw {
                if r.decl.storage == Storage::Typedef {
                    decls.push(ExtDecl::Typedef(r.decl));
                } else if r.is_func {
                    decls.push(ExtDecl::Func(FuncDef {
                        name: r.decl.name, ty: r.decl.ty, param_names: r.param_names, body: None,
                        storage: r.decl.storage, attrs: r.decl.attrs, asm_name: r.decl.asm_name, span: r.decl.span, old_style: false,
                    }));
                } else {
                    decls.push(ExtDecl::Var(r.decl));
                }
            }
        }
        Ok(TranslationUnit { decls, structs: std::mem::take(&mut self.structs) })
    }

    // ---------- expressions ----------
    fn parse_expr(&mut self) -> R<Expr> {
        let mut lhs = self.parse_assign()?;
        while self.is_punct(",") {
            let span = lhs.span;
            self.bump();
            let rhs = self.parse_assign()?;
            lhs = Expr::new(ExprKind::Comma { lhs: Box::new(lhs), rhs: Box::new(rhs) }, span);
        }
        Ok(lhs)
    }
    fn assign_op(&self) -> Option<AssignOp> {
        match self.toks.get(self.pos).map(|t| &t.kind) {
            Some(TokKind::Punct(p)) => Some(match norm_punct(p).as_ref() {
                "=" => AssignOp::Eq, "+=" => AssignOp::Add, "-=" => AssignOp::Sub,
                "*=" => AssignOp::Mul, "/=" => AssignOp::Div, "%=" => AssignOp::Mod,
                "<<=" => AssignOp::Shl, ">>=" => AssignOp::Shr, "&=" => AssignOp::BitAnd,
                "|=" => AssignOp::BitOr, "^=" => AssignOp::BitXor,
                _ => return None,
            }),
            _ => None,
        }
    }
    fn parse_assign(&mut self) -> R<Expr> {
        let lhs = self.parse_conditional()?;
        if let Some(op) = self.assign_op() {
            let span = lhs.span;
            self.bump();
            let rhs = self.parse_assign()?;
            return Ok(Expr::new(ExprKind::Assign { op, lhs: Box::new(lhs), rhs: Box::new(rhs) }, span));
        }
        Ok(lhs)
    }
    fn parse_conditional(&mut self) -> R<Expr> {
        let cond = self.parse_binary(1)?;
        if self.eat_punct("?") {
            let span = cond.span;
            let omit_middle = self.is_punct(":");
            let then_e = if omit_middle { cond.clone() } else { self.parse_expr()? };
            self.expect_punct(":")?;
            let else_e = self.parse_conditional()?;
            return Ok(Expr::new(ExprKind::Ternary { cond: Box::new(cond), then_e: Box::new(then_e), else_e: Box::new(else_e), omit_middle }, span));
        }
        Ok(cond)
    }
    fn binary_op(&self) -> Option<(BinOp, u8)> {
        let p = match self.toks.get(self.pos).map(|t| &t.kind) { Some(TokKind::Punct(p)) => norm_punct(p), _ => return None };
        Some(match p {
            "||" => (BinOp::LogOr, 1),
            "&&" => (BinOp::LogAnd, 2),
            "|" => (BinOp::BitOr, 3),
            "^" => (BinOp::BitXor, 4),
            "&" => (BinOp::BitAnd, 5),
            "==" => (BinOp::Eq, 6),
            "!=" => (BinOp::Ne, 6),
            "<" => (BinOp::Lt, 7),
            ">" => (BinOp::Gt, 7),
            "<=" => (BinOp::Le, 7),
            ">=" => (BinOp::Ge, 7),
            "<<" => (BinOp::Shl, 8),
            ">>" => (BinOp::Shr, 8),
            "+" => (BinOp::Add, 9),
            "-" => (BinOp::Sub, 9),
            "*" => (BinOp::Mul, 10),
            "/" => (BinOp::Div, 10),
            "%" => (BinOp::Mod, 10),
            _ => return None,
        })
    }
    fn parse_binary(&mut self, min_prec: u8) -> R<Expr> {
        let mut lhs = self.parse_unary()?;
        loop {
            let Some((op, prec)) = self.binary_op() else { break };
            if prec < min_prec { break; }
            let span = lhs.span;
            self.bump();
            let rhs = self.parse_binary(prec + 1)?;
            lhs = Expr::new(ExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs) }, span);
        }
        Ok(lhs)
    }
    fn parse_unary(&mut self) -> R<Expr> {
        let span = self.cur_span();
        self.skip_extension();
        if self.eat_punct("++") { let e = self.parse_unary()?; return Ok(Expr::new(ExprKind::Unary { op: UnOp::PreInc, expr: Box::new(e) }, span)); }
        if self.eat_punct("--") { let e = self.parse_unary()?; return Ok(Expr::new(ExprKind::Unary { op: UnOp::PreDec, expr: Box::new(e) }, span)); }
        if self.is_punct("&&") {
            self.bump();
            let raw = self.expect_any_ident()?;
            let name = self.resolve_label(&raw);
            return Ok(Expr::new(ExprKind::LabelAddr(name), span));
        }
        if self.eat_punct("&") { let e = self.parse_unary()?; return Ok(Expr::new(ExprKind::Unary { op: UnOp::Addr, expr: Box::new(e) }, span)); }
        if self.eat_punct("*") { let e = self.parse_unary()?; return Ok(Expr::new(ExprKind::Unary { op: UnOp::Deref, expr: Box::new(e) }, span)); }
        if self.eat_punct("+") { let e = self.parse_unary()?; return Ok(Expr::new(ExprKind::Unary { op: UnOp::Pos, expr: Box::new(e) }, span)); }
        if self.eat_punct("-") { let e = self.parse_unary()?; return Ok(Expr::new(ExprKind::Unary { op: UnOp::Neg, expr: Box::new(e) }, span)); }
        if self.eat_punct("!") { let e = self.parse_unary()?; return Ok(Expr::new(ExprKind::Unary { op: UnOp::Not, expr: Box::new(e) }, span)); }
        if self.eat_punct("~") { let e = self.parse_unary()?; return Ok(Expr::new(ExprKind::Unary { op: UnOp::BitNot, expr: Box::new(e) }, span)); }
        if self.is_ident("sizeof") {
            self.bump();
            if self.is_punct("(") && self.can_start_type_at(self.pos + 1) {
                let ty = self.parse_paren_type_name()?;
                return Ok(Expr::new(ExprKind::SizeofType(ty), span));
            }
            let e = self.parse_unary()?;
            return Ok(Expr::new(ExprKind::SizeofExpr(Box::new(e)), span));
        }
        if matches!(self.cur_ident().as_deref(), Some("_Alignof") | Some("__alignof__") | Some("__alignof") | Some("alignof")) {
            self.bump();
            if self.is_punct("(") && self.can_start_type_at(self.pos + 1) {
                let ty = self.parse_paren_type_name()?;
                return Ok(Expr::new(ExprKind::AlignofType(ty), span));
            }
            let e = self.parse_unary()?;
            return Ok(Expr::new(ExprKind::AlignofExpr(Box::new(e)), span));
        }
        if matches!(self.cur_ident().as_deref(), Some("__real__") | Some("__real") | Some("__imag__") | Some("__imag")) {
            let is_real = matches!(self.cur_ident().as_deref(), Some("__real__") | Some("__real"));
            self.bump();
            let operand = self.parse_unary()?;
            let e = Expr::new(ExprKind::Member { obj: Box::new(operand), field: if is_real { "__rcc_real".to_string() } else { "__rcc_imag".to_string() }, arrow: false }, span);
            return self.apply_postfix(e);
        }
        if self.cur_is_asm() {
            return self.parse_asm_expr();
        }
        if self.is_punct("(") {
            if let Some(ty) = self.try_parse_paren_type() {
                if self.is_punct("{") {
                    let init = self.parse_initializer(Some(ty.clone()))?;
                    let ty = self.adjust_array_ty(&ty, &init);
                    let e = Expr::new(ExprKind::CompoundLit { ty, init: Box::new(init) }, span);
                    return self.apply_postfix(e);
                }
                let operand = self.parse_unary()?;
                let e = Expr::new(ExprKind::Cast { ty, expr: Box::new(operand) }, span);
                return self.apply_postfix(e);
            }
        }
        let e = self.parse_primary()?;
        self.apply_postfix(e)
    }
    fn parse_generic(&mut self) -> R<Expr> {
        let span = self.cur_span();
        self.bump(); // _Generic
        self.expect_punct("(")?;
        let controlling = self.parse_assign()?;
        self.expect_punct(",")?;
        let mut assoc: Vec<(Option<Type>, Expr)> = Vec::new();
        let mut fallback: Option<Expr> = None;
        loop {
            if self.eat_ident("default") {
                self.expect_punct(":")?;
                let v = self.parse_assign()?;
                assoc.push((None, v.clone()));
                fallback = Some(v);
            } else {
                let ty = self.parse_type_name_inner()?;
                self.expect_punct(":")?;
                let v = self.parse_assign()?;
                assoc.push((Some(ty), v));
            }
            if self.eat_punct(",") { continue; }
            break;
        }
        self.expect_punct(")")?;
        let fallback = fallback.unwrap_or_else(|| Expr::new(ExprKind::Num { ty: Type::int(32, true), uval: 0, fval: 0.0, text: None }, span));
        Ok(Expr::new(ExprKind::Generic { controlling: Box::new(controlling), assoc, fallback: Box::new(fallback) }, span))
    }
    fn parse_asm_expr(&mut self) -> R<Expr> {
        let span = self.cur_span();
        self.bump(); // asm keyword
        let mut volatile_ = false;
        let mut goto_ = false;
        loop {
            if matches!(self.cur_ident().as_deref(), Some("volatile") | Some("__volatile__") | Some("__volatile")) {
                volatile_ = true; self.bump(); continue;
            }
            if self.eat_ident("goto") { goto_ = true; continue; }
            break;
        }
        self.expect_punct("(")?;
        let (tbytes, _) = self.parse_string_bytes()?;
        let template = Self::bytes_to_string(&tbytes);
        let mut outputs: Vec<AsmOperand> = Vec::new();
        let mut inputs: Vec<AsmOperand> = Vec::new();
        let mut clobbers: Vec<String> = Vec::new();
        let mut labels: Vec<String> = Vec::new();
        let mut section = 0usize;
        while self.eat_punct(":") {
            section += 1;
            match section {
                1 => outputs = self.parse_asm_operands()?,
                2 => inputs = self.parse_asm_operands()?,
                3 => {
                    while !self.is_punct(")") && !self.is_punct(":") {
                        let (b, _) = self.parse_string_bytes()?;
                        clobbers.push(Self::bytes_to_string(&b));
                        if !self.eat_punct(",") { break; }
                    }
                }
                _ => {
                    // asm goto labels, in operand order (for %l[N] substitution).
                    while !self.is_punct(")") {
                        if let Some(id) = self.cur_ident() {
                            let resolved = self.resolve_label(&id);
                            labels.push(resolved);
                            self.bump();
                        }
                        else if matches!(self.toks.get(self.pos).map(|t| &t.kind), Some(TokKind::StringLit { .. })) { let _ = self.parse_string_bytes()?; }
                        else { break; }
                        if !self.eat_punct(",") { break; }
                    }
                }
            }
        }
        self.expect_punct(")")?;
        Ok(Expr::new(ExprKind::Asm { volatile_, goto_, template, outputs, inputs, clobbers, labels }, span))
    }
    fn parse_asm_operands(&mut self) -> R<Vec<AsmOperand>> {
        let mut out = Vec::new();
        if self.is_punct(":") || self.is_punct(")") { return Ok(out); }
        loop {
            let mut name = None;
            if self.eat_punct("[") {
                name = Some(self.expect_any_ident()?);
                self.expect_punct("]")?;
            }
            let (cb, _) = self.parse_string_bytes()?;
            let constraint = Self::bytes_to_string(&cb);
            self.expect_punct("(")?;
            let e = self.parse_expr()?;
            self.expect_punct(")")?;
            out.push(AsmOperand { constraint, name, expr: e });
            if self.eat_punct(",") { continue; }
            break;
        }
        Ok(out)
    }
    fn parse_call_args(&mut self) -> R<Vec<Expr>> {
        self.expect_punct("(")?;
        let mut args = Vec::new();
        if self.eat_punct(")") { return Ok(args); }
        loop {
            args.push(self.parse_assign()?);
            if self.eat_punct(",") { continue; }
            self.expect_punct(")")?;
            break;
        }
        Ok(args)
    }
    fn num_expr(&self, ty: Type, uval: u128, span: Span) -> Expr {
        Expr::new(ExprKind::Num { ty, uval, fval: 0.0, text: None }, span)
    }
    /// Build a runtime size-expression for a type (VLA-aware), for
    /// __builtin_offsetof element scaling.
    fn type_size_expr(&self, ty: &Type, span: Span) -> Option<Expr> {
        let rt = Type::int((self.model.long_size * 8) as u32, false);
        let num = |v: u128, s: Span| self.num_expr(rt.clone(), v, s);
        match &ty.kind {
            TypeKind::Array { elem, len } => {
                let es = self.type_size_expr(elem, span)?;
                let n = match len {
                    ArrayLen::Const(n) => num(*n as u128, span),
                    ArrayLen::Dynamic(e) => (**e).clone(),
                    ArrayLen::Incomplete => return None,
                };
                Some(Expr::new(ExprKind::Binary { op: BinOp::Mul, lhs: Box::new(n), rhs: Box::new(es) }, span))
            }
            TypeKind::Struct(id) | TypeKind::Union(id) => {
                let info = self.structs.structs.get(*id as usize)?;
                let is_union = matches!(ty.kind, TypeKind::Union(_));
                let mut acc = num(0, span);
                for f in &info.fields {
                    if f.bitfield.is_some() {
                        continue;
                    }
                    let fsz = self.type_size_expr(&f.ty, span)?;
                    let term = if is_union {
                        fsz
                    } else if f.offset == 0 {
                        fsz
                    } else {
                        let off = num(f.offset as u128, span);
                        Expr::new(ExprKind::Binary { op: BinOp::Add, lhs: Box::new(off), rhs: Box::new(fsz) }, span)
                    };
                    let cond = Expr::new(ExprKind::Binary { op: BinOp::Gt, lhs: Box::new(acc.clone()), rhs: Box::new(term.clone()) }, span);
                    acc = Expr::new(ExprKind::Ternary { cond: Box::new(cond), then_e: Box::new(acc), else_e: Box::new(term), omit_middle: false }, span);
                }
                let al = crate::ast::align_of(ty, &self.model, &self.structs).max(1);
                if al > 1 {
                    let c1 = num((al - 1) as u128, span);
                    let added = Expr::new(ExprKind::Binary { op: BinOp::Add, lhs: Box::new(acc), rhs: Box::new(c1) }, span);
                    let alu = num(al as u128, span);
                    let q = Expr::new(ExprKind::Binary { op: BinOp::Div, lhs: Box::new(added), rhs: Box::new(alu.clone()) }, span);
                    let al2 = num(al as u128, span);
                    acc = Expr::new(ExprKind::Binary { op: BinOp::Mul, lhs: Box::new(q), rhs: Box::new(al2) }, span);
                }
                Some(acc)
            }
            _ => {
                let sz = crate::ast::size_of(ty, &self.model, &self.structs)?;
                Some(num(sz as u128, span))
            }
        }
    }

    fn parse_offsetof(&mut self, span: Span) -> R<Expr> {
        // cur at '('
        self.expect_punct("(")?;
        let ty = self.parse_type_name_inner()?;
        self.expect_punct(",")?;
        let mut offset: usize = 0;
        // Dynamic part for GNU-extension offsetof with runtime array indices
        // (e.g. container_of with node[idx]): result = const_offset + dyn_expr.
        let mut dyn_expr: Option<Expr> = None;
        let result_ty = Type::int((self.model.long_size * 8) as u32, false);
        let mut cur_ty = ty;
        let mut first = true;
        loop {
            if self.eat_punct(".") || (first && self.cur_ident().is_some() && !self.is_punct(")")) {
                let f = self.expect_any_ident()?;
                let (off, fty, _) = crate::ast::field_byte_offset(&cur_ty, &f, &self.structs)
                    .ok_or_else(|| self.err_at(span, "offsetof: no such field"))?;
                if let Some(d) = dyn_expr.take() {
                    let rhs = self.num_expr(result_ty.clone(), off as u128, span);
                    dyn_expr = Some(Expr::new(ExprKind::Binary { op: BinOp::Add, lhs: Box::new(d), rhs: Box::new(rhs) }, span));
                } else {
                    offset += off;
                }
                cur_ty = fty; first = false;
            } else if self.eat_punct("[") {
                let e = self.parse_expr()?;
                self.expect_punct("]")?;
                let elem = match &cur_ty.kind {
                    TypeKind::Array { elem, .. } => (**elem).clone(),
                    TypeKind::Pointer(p) => (**p).clone(),
                    _ => return Err(self.err("offsetof: indexing non-array")),
                };
                let scale = match size_of(&elem, self.model, &self.structs) {
                    Some(esz) => self.num_expr(result_ty.clone(), esz as u128, span),
                    None => self.type_size_expr(&elem, span).unwrap_or_else(|| self.num_expr(result_ty.clone(), 0, span)),
                };
                let const_idx = self.const_eval(&e);
                let const_scale = self.const_eval(&scale);
                match (const_idx, const_scale) {
                    (Some(idx), Some(esz)) => {
                        let add = (idx as usize).saturating_mul(esz as usize);
                        if let Some(d) = dyn_expr.take() {
                            let rhs = self.num_expr(result_ty.clone(), add as u128, span);
                            dyn_expr = Some(Expr::new(ExprKind::Binary { op: BinOp::Add, lhs: Box::new(d), rhs: Box::new(rhs) }, span));
                        } else {
                            offset += add;
                        }
                    }
                    _ => {
                        let e = match const_idx {
                            Some(idx) => self.num_expr(result_ty.clone(), idx as u128, span),
                            None => e,
                        };
                        let scale = scale;
                        let term = Expr::new(ExprKind::Binary { op: BinOp::Mul, lhs: Box::new(e), rhs: Box::new(scale) }, span);
                        dyn_expr = Some(match dyn_expr.take() {
                            Some(d) => Expr::new(ExprKind::Binary { op: BinOp::Add, lhs: Box::new(d), rhs: Box::new(term) }, span),
                            None => {
                                if offset > 0 {
                                    let base = self.num_expr(result_ty.clone(), offset as u128, span);
                                    offset = 0;
                                    Expr::new(ExprKind::Binary { op: BinOp::Add, lhs: Box::new(base), rhs: Box::new(term) }, span)
                                } else {
                                    term
                                }
                            }
                        });
                    }
                }
                cur_ty = elem; first = false;
            } else {
                break;
            }
        }
        self.expect_punct(")")?;
        Ok(match dyn_expr {
            None => self.num_expr(result_ty, offset as u128, span),
            Some(d) => {
                if offset > 0 {
                    let rhs = self.num_expr(result_ty, offset as u128, span);
                    Expr::new(ExprKind::Binary { op: BinOp::Add, lhs: Box::new(d), rhs: Box::new(rhs) }, span)
                } else {
                    d
                }
            }
        })
    }
    fn apply_postfix(&mut self, mut expr: Expr) -> R<Expr> {
        loop {
            if self.is_punct("[") {
                let span = expr.span;
                self.bump();
                let idx = self.parse_expr()?;
                self.expect_punct("]")?;
                expr = Expr::new(ExprKind::Index { base: Box::new(expr), idx: Box::new(idx) }, span);
                continue;
            }
            if self.is_punct("(") {
                let span = expr.span;
                // Special builtins keyed on callee identifier.
                let callee_name = match &expr.kind { ExprKind::Ident(n) => Some(n.clone()), _ => None };
                match callee_name.as_deref() {
                    Some("__has_attribute") | Some("__has_builtin") => {
                        // Expression-context feature probes (GCC extension):
                        // parse the raw argument ident(s), answer from the
                        // same known sets as the preprocessor.
                        let is_attr = callee_name.as_deref() == Some("__has_attribute");
                        self.expect_punct("(")?;
                        let mut last: Option<String> = None;
                        loop {
                            match self.cur_ident() {
                                Some(n) => { self.bump(); last = Some(n); }
                                None => break,
                            }
                            if self.eat_punct("::") || (self.is_punct_at(self.pos, ":") && self.is_punct_at(self.pos + 1, ":")) {
                                if !self.eat_punct("::") { self.bump(); self.bump(); }
                                continue;
                            }
                            break;
                        }
                        if self.eat_punct("(") {
                            // skip nested arg list
                            let mut depth = 1i32;
                            while depth > 0 && !self.eof() {
                                if self.eat_punct("(") { depth += 1; }
                                else if self.eat_punct(")") { depth -= 1; }
                                else { self.bump(); }
                            }
                        }
                        self.expect_punct(")")?;
                        let raw = last.unwrap_or_default();
                        let key = raw.trim_matches('_');
                        let known: &[&str] = if is_attr {
                            &["cleanup","unused","used","deprecated","weak","alias","section","noreturn","returns_twice","always_inline","noinline","pure","const","malloc","visibility","packed","aligned","transparent_union","format","access","error","warning","fallthrough","likely","unlikely","warn_unused_result","nonnull","returns_nonnull","sentinel","constructor","destructor","cold","hot","flatten","vector_size"]
                        } else {
                            &["expect","constant_p","choose_expr","memcpy","memset","strlen","fabs","alloca","va_start","unreachable","trap","abs","labs","llabs","isinf_sign","fpclassify","isfinite","isinf","isnan","classify_type","object_size","offsetof","printf","malloc","free","atomic_load_n"]
                        };
                        let probe = if is_attr { key } else { raw.strip_prefix("__builtin_").unwrap_or(&raw) };
                        let v: u128 = if known.contains(&probe) { 1 } else { 0 };
                        expr = self.num_expr(Type::int(32, true), v, span);
                        continue;
                    }
                    Some("__builtin_va_arg") => {
                        self.expect_punct("(")?;
                        let ap = self.parse_assign()?;
                        self.expect_punct(",")?;
                        let ty = self.parse_type_name_inner()?;
                        self.expect_punct(")")?;
                        expr = Expr::new(ExprKind::VaArg { ap: Box::new(ap), ty }, span);
                        continue;
                    }
                    Some("__builtin_offsetof") => {
                        expr = self.parse_offsetof(span)?;
                        continue;
                    }
                    Some("__builtin_types_compatible_p") => {
                        self.expect_punct("(")?;
                        let t1 = self.parse_type_name_inner()?;
                        self.expect_punct(",")?;
                        let t2 = self.parse_type_name_inner()?;
                        self.expect_punct(")")?;
                        let v = if types_compatible(&t1, &t2, &self.structs, self.model) { 1 } else { 0 };
                        expr = self.num_expr(Type::int(32, true), v, span);
                        continue;
                    }
                    Some("__builtin_choose_expr") => {
                        self.expect_punct("(")?;
                        let cond = self.parse_assign()?;
                        self.expect_punct(",")?;
                        let then_e = self.parse_assign()?;
                        self.expect_punct(",")?;
                        let else_e = self.parse_assign()?;
                        self.expect_punct(")")?;
                        expr = match self.const_eval(&cond) {
                            Some(v) => if v != 0 { then_e } else { else_e },
                            None => Expr::new(ExprKind::Builtin { name: "choose_expr".to_string(), args: vec![cond, then_e, else_e] }, span),
                        };
                        continue;
                    }
                    Some(name) if name.starts_with("__builtin_") => {
                        let args = self.parse_call_args()?;
                        let stripped = name.strip_prefix("__builtin_").unwrap().to_string();
                        expr = Expr::new(ExprKind::Builtin { name: stripped, args }, span);
                        continue;
                    }
                    _ => {
                        let args = self.parse_call_args()?;
                        expr = Expr::new(ExprKind::Call { func: Box::new(expr), args }, span);
                        continue;
                    }
                }
            }
            if self.eat_punct(".") {
                let span = expr.span;
                let field = self.expect_any_ident()?;
                expr = Expr::new(ExprKind::Member { obj: Box::new(expr), field, arrow: false }, span);
                continue;
            }
            if self.eat_punct("->") {
                let span = expr.span;
                let field = self.expect_any_ident()?;
                expr = Expr::new(ExprKind::Member { obj: Box::new(expr), field, arrow: true }, span);
                continue;
            }
            if self.eat_punct("++") {
                let span = expr.span;
                expr = Expr::new(ExprKind::Unary { op: UnOp::PostInc, expr: Box::new(expr) }, span);
                continue;
            }
            if self.eat_punct("--") {
                let span = expr.span;
                expr = Expr::new(ExprKind::Unary { op: UnOp::PostDec, expr: Box::new(expr) }, span);
                continue;
            }
            break;
        }
        Ok(expr)
    }
    fn parse_primary(&mut self) -> R<Expr> {
        let span = self.cur_span();
        match self.toks.get(self.pos).map(|t| t.kind.clone()) {
            Some(TokKind::Number(n)) => {
                self.bump();
                if let Err(e) = crate::lexer::parse_number_raw(&n.raw) {
                    return Err(self.err(&e));
                }
                let ty = self.literal_type(&n);
                // Long double literals keep their spelling: the value needs
                // more precision than f64 for codegen to round correctly.
                let text = if matches!(ty.kind, TypeKind::Float { bits: 80 }) { Some(n.raw.clone()) } else { None };
                let (uval, fval) = if ty.is_float() { (0, n.fval) } else { (n.uval, 0.0) };
                if n.imaginary {
                    // Imaginary literal: compound complex (0 + value*i).
                    let ety = ty.clone();
                    let cty = self.complex_type(ety.clone());
                    let zero = Expr::new(ExprKind::Num { ty: ety.clone(), uval: 0, fval: 0.0, text: None }, span);
                    let val = Expr::new(ExprKind::Num { ty: ety, uval, fval, text: text.clone() }, span);
                    let init = Initializer::List(vec![
                        crate::ast::InitItem { path: Vec::new(), value: Initializer::Expr(zero) },
                        crate::ast::InitItem { path: Vec::new(), value: Initializer::Expr(val) },
                    ]);
                    return Ok(Expr::new(ExprKind::CompoundLit { ty: cty, init: Box::new(init) }, span));
                }
                Ok(Expr::new(ExprKind::Num { ty, uval, fval, text }, span))
            }
            Some(TokKind::CharLit { value, kind }) => {
                self.bump();
                let ty = match kind {
                    CharKind::Plain => Type::int(32, true),
                    CharKind::Wide => Type::int((self.model.wchar_size * 8) as u32, true),
                    CharKind::Utf16 => Type::int(16, false),
                    CharKind::Utf32 => Type::int(32, false),
                };
                Ok(Expr::new(ExprKind::Num { ty, uval: value as u128, fval: 0.0, text: None }, span))
            }
            Some(TokKind::StringLit { .. }) => self.string_expr(),
            Some(TokKind::Ident(name)) => {
                if matches!(name.as_str(), "__func__" | "__PRETTY_FUNCTION__" | "__FUNCTION__") {
                    if let Some(fname) = self.cur_func.clone() {
                        if self.lookup_var(&name).is_none() {
                            self.bump();
                            let elem = self.char_elem_type(CharKind::Plain);
                            let ty = Type::array(elem, ArrayLen::Const(fname.len() + 1));
                            return Ok(Expr::new(ExprKind::StrLit { bytes: fname.into_bytes(), ty }, span));
                        }
                    }
                }
                if name == "_Generic" { return self.parse_generic(); }
                if matches!(name.as_str(), "asm" | "__asm" | "__asm__") { return self.parse_asm_expr(); }
                if is_keyword_like(&name) { return Err(self.err(&format!("unexpected keyword '{}'", name))); }
                self.bump();
                Ok(Expr::new(ExprKind::Ident(name), span))
            }
            Some(TokKind::Punct(_)) if self.is_punct("(") => {
                self.bump();
                if self.is_punct("{") {
                    let body = self.parse_compound_items()?;
                    self.expect_punct(")")?;
                    Ok(Expr::new(ExprKind::StmtExpr { body }, span))
                } else {
                    let e = self.parse_expr()?;
                    self.expect_punct(")")?;
                    Ok(e)
                }
            }
            _ => Err(self.err("expected expression")),
        }
    }
}

#[cfg(test)]
mod tests;

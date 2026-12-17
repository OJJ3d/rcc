use super::*;
use crate::ast::{
    const_eval_int, ArrayLen, AttrArg, BinOp, Decl, Designator, ExtDecl, Initializer, Stmt, StmtKind,
    TranslationUnit, TypeKind,
};
use crate::preproc::{preprocess_stdin, PreprocOpts};
use crate::target::Arch;

fn parse_src(src: &str) -> Result<TranslationUnit, String> {
    let mut map = SourceMap::new();
    let pres = preprocess_stdin(src, &mut map, &PreprocOpts::default())?;
    parse(
        pres.tokens,
        &map,
        &DataModel::x86_64(),
        ParseOpts { freestanding: false, arch: Arch::X86_64 },
    )
}

fn func<'a>(tu: &'a TranslationUnit, name: &str) -> &'a crate::ast::FuncDef {
    tu.decls
        .iter()
        .find_map(|d| match d {
            ExtDecl::Func(f) if f.name == name => Some(f),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing function {}", name))
}

fn var<'a>(tu: &'a TranslationUnit, name: &str) -> &'a crate::ast::Decl {
    tu.decls
        .iter()
        .find_map(|d| match d {
            ExtDecl::Var(v) if v.name == name => Some(v),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing variable {}", name))
}

#[test]
fn function_definition_keeps_params_and_return_type() {
    let tu = parse_src("int add(int a, const char *b) { return a; }").unwrap();
    let fd = func(&tu, "add");
    assert!(fd.body.is_some());
    assert_eq!(fd.param_names, vec!["a".to_string(), "b".to_string()]);
    match &fd.ty.kind {
        TypeKind::Func { ret, params, variadic } => {
            assert!(matches!(ret.kind, TypeKind::Int { bits: 32, signed: true, .. }));
            assert!(!variadic);
            assert_eq!(params.len(), 2);
            assert!(matches!(params[0].kind, TypeKind::Int { bits: 32, signed: true, .. }));
            match &params[1].kind {
                TypeKind::Pointer(p) => assert!(matches!(p.kind, TypeKind::Int { bits: 8, .. })),
                other => panic!("expected pointer param, got {:?}", other),
            }
        }
        other => panic!("expected function type, got {:?}", other),
    }
}

#[test]
fn struct_layout_matches_sysv_x86_64() {
    let tu = parse_src("struct S { char a; int b; long c; }; struct S g;").unwrap();
    let info = tu
        .structs
        .structs
        .iter()
        .find(|s| s.name.as_deref() == Some("S"))
        .expect("struct S");
    assert_eq!(info.size, 16);
    assert_eq!(info.align, 8);
    let offsets: Vec<usize> = info.fields.iter().map(|f| f.offset).collect();
    assert_eq!(offsets, vec![0, 4, 8]);
    let names: Vec<Option<&str>> = info.fields.iter().map(|f| f.name.as_deref()).collect();
    assert_eq!(names, vec![Some("a"), Some("b"), Some("c")]);

    let g = var(&tu, "g");
    assert!(matches!(g.ty.kind, TypeKind::Struct(_)));
    let (f, _) = crate::ast::struct_field_info(&g.ty, "c", &tu.structs).unwrap();
    assert_eq!(f.offset, 8);
}

#[test]
fn nested_declarators_arrays_and_typedefs() {
    let tu = parse_src(
        "typedef int (*binop)(int, int); binop ops[2]; int matrix[2][3]; int take(int (*cb)(int));",
    )
    .unwrap();
    let td = tu
        .decls
        .iter()
        .find_map(|d| match d {
            ExtDecl::Typedef(t) if t.name == "binop" => Some(t),
            _ => None,
        })
        .expect("typedef binop");
    match &td.ty.kind {
        TypeKind::Pointer(p) => match &p.kind {
            TypeKind::Func { ret, params, variadic } => {
                assert!(matches!(ret.kind, TypeKind::Int { bits: 32, .. }));
                assert_eq!(params.len(), 2);
                assert!(!variadic);
            }
            other => panic!("expected function behind pointer, got {:?}", other),
        },
        other => panic!("expected pointer type, got {:?}", other),
    }

    let ops = var(&tu, "ops");
    match &ops.ty.kind {
        TypeKind::Array { elem, len } => {
            assert_eq!(*len, ArrayLen::Const(2));
            assert!(matches!(elem.kind, TypeKind::Pointer(_)));
        }
        other => panic!("expected array, got {:?}", other),
    }
    let matrix = var(&tu, "matrix");
    match &matrix.ty.kind {
        TypeKind::Array { elem, len } => {
            assert_eq!(*len, ArrayLen::Const(2));
            match &elem.kind {
                TypeKind::Array { len: inner, .. } => assert_eq!(*inner, ArrayLen::Const(3)),
                other => panic!("expected inner array, got {:?}", other),
            }
        }
        other => panic!("expected outer array, got {:?}", other),
    }
}

#[test]
fn expression_precedence_and_unary_binding() {
    let tu = parse_src("int f(void) { return 1 + 2 * 3 - -4; }").unwrap();
    let fd = func(&tu, "f");
    let body = fd.body.as_ref().unwrap();
    let ret = body
        .iter()
        .find_map(|s| match &s.kind {
            StmtKind::Return(Some(e)) => Some(e),
            StmtKind::Compound(items) => items.iter().find_map(|s| match &s.kind {
                StmtKind::Return(Some(e)) => Some(e),
                _ => None,
            }),
            _ => None,
        })
        .expect("return statement");
    match &ret.kind {
        ExprKind::Binary { op: BinOp::Sub, lhs, rhs } => {
            match &lhs.kind {
                ExprKind::Binary { op: BinOp::Add, rhs: mul, .. } => {
                    assert!(matches!(mul.kind, ExprKind::Binary { op: BinOp::Mul, .. }));
                }
                other => panic!("expected add lhs, got {:?}", other),
            }
            assert!(matches!(rhs.kind, ExprKind::Unary { .. }));
        }
        other => panic!("expected subtraction at top, got {:?}", other),
    }
}

#[test]
fn enums_and_sizeof_constant_expression() {
    let tu = parse_src(
        "struct S { char c; int i; }; enum E { A = 1, B, C = 10 }; int x = sizeof(struct S);",
    )
    .unwrap();
    let e = tu
        .structs
        .enums
        .iter()
        .find(|e| e.name.as_deref() == Some("E"))
        .expect("enum E");
    assert_eq!(
        e.constants,
        vec![("A".to_string(), 1), ("B".to_string(), 2), ("C".to_string(), 10)]
    );
    let x = var(&tu, "x");
    let init = x.init.as_ref().expect("x initializer");
    let expr = match init {
        Initializer::Expr(e) => e,
        other => panic!("expected scalar initializer, got {:?}", other),
    };
    let model = DataModel::x86_64();
    let val = const_eval_int(expr, &|_| None, &|_| None, &tu.structs, &model).expect("const eval sizeof");
    assert_eq!(val, 8);
}

#[test]
fn attributes_attach_to_functions_and_variables() {
    let tu = parse_src(
        "__attribute__((section(\".mytext\"), weak, noinline)) int f(int x) { return x; }\n\
         int g __attribute__((aligned(16)));\n\
         [[gnu::aligned(8)]] int h;\n",
    )
    .unwrap();
    let f = func(&tu, "f");
    let section = f.attrs.iter().find(|a| a.name == "section").expect("section attr");
    assert!(matches!(section.args.first(), Some(AttrArg::Str(s)) if s == ".mytext"));
    assert!(f.attrs.iter().any(|a| a.name == "weak"));
    assert!(f.attrs.iter().any(|a| a.name == "noinline"));

    let g = var(&tu, "g");
    assert!(g.attrs.iter().any(|a| a.name == "aligned"));
    assert_eq!(g.ty.align_override, Some(16));

    let h = var(&tu, "h");
    assert!(h.attrs.iter().any(|a| a.name == "aligned"), "attrs: {:?}", h.attrs);
    assert_eq!(h.ty.align_override, Some(8));
}

#[test]
fn designated_initializers_and_array_ranges() {
    let tu = parse_src(
        "struct P { int x, y; }; struct P p = { .y = 2, .x = 1 }; int arr[5] = { [1 ... 3] = 7 };",
    )
    .unwrap();
    let p = var(&tu, "p");
    let items = match p.init.as_ref().unwrap() {
        Initializer::List(items) => items,
        other => panic!("expected list initializer, got {:?}", other),
    };
    let fields: Vec<Vec<Designator>> = items.iter().map(|it| it.path.clone()).collect();
    assert_eq!(
        fields,
        vec![
            vec![Designator::Field("y".to_string())],
            vec![Designator::Field("x".to_string())]
        ]
    );
    let arr = var(&tu, "arr");
    let items = match arr.init.as_ref().unwrap() {
        Initializer::List(items) => items,
        other => panic!("expected list initializer, got {:?}", other),
    };
    let indices: Vec<usize> = items
        .iter()
        .map(|it| match it.path.as_slice() {
            [Designator::Index(i)] => *i,
            other => panic!("expected index designator, got {:?}", other),
        })
        .collect();
    assert_eq!(indices, vec![1, 2, 3]);
}

#[test]
fn statement_expression_and_generic_parse() {
    let tu = parse_src(
        "int f(void) { int x = _Generic(1, int: 5, default: 0); return ({ int y = x; y + 1; }); }",
    )
    .unwrap();
    let fd = func(&tu, "f");
    let body = fd.body.as_ref().unwrap();
    let compound = body
        .iter()
        .find_map(|s| match &s.kind {
            StmtKind::Compound(items) => Some(items),
            _ => None,
        })
        .unwrap_or_else(|| {
            // Body may already be the inner compound depending on parser shape.
            assert!(!body.is_empty());
            body
        });
    assert!(compound.iter().any(|s| matches!(s.kind, StmtKind::Decl(_))));
    assert!(compound.iter().any(|s| matches!(s.kind, StmtKind::Return(Some(_)))));
}

#[test]
fn unnamed_bitfield_width_expression_matches_build_bug_on_zero() {
    let tu = parse_src(
        "#define BUILD_BUG_ON_ZERO(e) ((int)(sizeof(struct { int:(-!!(e)); })))\n\
         int a = BUILD_BUG_ON_ZERO(0);\n\
         int b = BUILD_BUG_ON_ZERO(1 == 0);\n\
         int c = (int)sizeof(struct { int:(-!!(0)); });\n\
         int d = _Alignof(struct { int:(-!!(0)); });\n",
    )
    .unwrap();
    let model = DataModel::x86_64();
    for (name, expected) in [("a", 0), ("b", 0), ("c", 0), ("d", 1)] {
        let decl = var(&tu, name);
        let expr = match decl.init.as_ref().unwrap() {
            Initializer::Expr(e) => e,
            other => panic!("expected scalar initializer for {}, got {:?}", name, other),
        };
        let val = const_eval_int(expr, &|_| None, &|_| None, &tu.structs, &model)
            .unwrap_or_else(|| panic!("{} is not constant", name));
        assert_eq!(val, expected, "unexpected value for {}", name);
    }

    // GCC rejects a negative width (the BUILD_BUG_ON_ZERO trigger) and the
    // parser must surface that error instead of falling back to a bogus
    // "unexpected keyword 'struct'" parse error.
    let err = parse_src("int bad = (int)sizeof(struct { int:(-!!(1)); });").unwrap_err();
    assert!(err.contains("negative"), "unexpected error: {}", err);
    assert!(!err.contains("unexpected keyword"), "masked parse error: {}", err);

    assert!(parse_src("struct S { int a:0; };").is_err());
    assert!(parse_src("struct S { int : 33; };").is_err());
    assert!(parse_src("struct S { float a:1; };").is_err());
    assert!(parse_src("struct S { int : (-!!(1)); };").is_err());
}

#[test]
fn is_constexpr_folds_like_gcc_in_build_bug_idiom() {
    let defs = "#define BUILD_BUG_ON_ZERO(e) ((int)(sizeof(struct { int:(-!!(e)); })))\n\
                #define __is_constexpr(x) (sizeof(int) == sizeof(*(8 ? ((void *)((long)(x) * 0l)) : (int *)8)))\n\
                #define CHECK(h, l) BUILD_BUG_ON_ZERO(__builtin_choose_expr(__is_constexpr((l) > (h)), (l) > (h), 0))\n";
    let tu = parse_src(&format!("{}int ok = CHECK(7, 0);\n", defs)).unwrap();
    let decl = var(&tu, "ok");
    let expr = match decl.init.as_ref().unwrap() {
        Initializer::Expr(e) => e,
        other => panic!("expected scalar initializer, got {:?}", other),
    };
    let model = DataModel::x86_64();
    assert_eq!(const_eval_int(expr, &|_| None, &|_| None, &tu.structs, &model), Some(0));
    let bad = parse_src(&format!("{}int bad = CHECK(0, 7);\n", defs)).unwrap_err();
    assert!(bad.contains("negative"), "unexpected error: {}", bad);
}

fn parse_src_arch(src: &str, arch: Arch, model: DataModel) -> Result<TranslationUnit, String> {
    let mut map = SourceMap::new();
    let pres = preprocess_stdin(src, &mut map, &PreprocOpts::default())?;
    parse(pres.tokens, &map, &model, ParseOpts { freestanding: false, arch })
}

#[test]
fn unnamed_bitfield_layout_matches_target_abi() {
    let src = "struct B { int:4; };\n\
               struct C { char a; int:0; char b; };\n\
               struct F { char a; int:4; char b; };\n\
               union U { int:4; };\n";
    let find = |tu: &TranslationUnit, name: &str| {
        tu.structs
            .structs
            .iter()
            .find(|s| s.name.as_deref() == Some(name))
            .unwrap_or_else(|| panic!("missing {}", name))
            .clone()
    };
    let x86 = parse_src_arch(src, Arch::X86_64, DataModel::x86_64()).unwrap();
    for (name, size, align) in [("B", 1, 1), ("C", 5, 1), ("F", 3, 1), ("U", 1, 1)] {
        let s = find(&x86, name);
        assert_eq!((s.size, s.align), (size, align), "x86_64 layout for {}", name);
    }
    let a64 = parse_src_arch(src, Arch::Aarch64, DataModel::aarch64()).unwrap();
    for (name, size, align) in [("B", 4, 4), ("C", 8, 4), ("F", 4, 4), ("U", 4, 4)] {
        let s = find(&a64, name);
        assert_eq!((s.size, s.align), (size, align), "aarch64 layout for {}", name);
    }
}

#[test]
fn parser_checkpoint_rolls_back_lazy_mutations() {
    let map = SourceMap::new();
    let model = DataModel::x86_64();
    let mut p = Parser {
        toks: Vec::new(),
        pos: 0,
        map: &map,
        model: &model,
        opts: ParseOpts { freestanding: false, arch: Arch::X86_64 },
        structs: crate::ast::StructTable::new(),
        scopes: vec![Scope::default()],
        va_list: None,
        cur_func: None,
        local_label_counter: 0,
        checkpoints: Vec::new(),
    };
    let save = p.snapshot();
    p.create_struct_placeholder(Some("RolledBack".to_string()), false);
    p.push_scope();
    assert_eq!(p.structs.structs.len(), 1);
    assert_eq!(p.scopes.len(), 2);
    p.restore(save);
    assert!(p.structs.structs.is_empty(), "speculative struct placeholder leaked");
    assert_eq!(p.scopes.len(), 1, "speculative scope leaked");

    let save2 = p.snapshot();
    p.create_struct_placeholder(Some("Kept".to_string()), false);
    p.commit(save2);
    assert_eq!(p.structs.structs.len(), 1);
    assert!(p.checkpoints.is_empty());
}

#[test]
fn many_casts_with_large_struct_table_parse_linearly() {
    let mut src = String::new();
    for i in 0..500 {
        src.push_str(&format!("typedef struct {{ int a{i}; long b{i}; }} S{i};\n"));
    }
    src.push_str("int g(int x){\n");
    for j in 0..5000 {
        src.push_str(&format!("  x = (int)(long)(void *)(long)x + {j};\n"));
    }
    src.push_str("  return x;\n}\n");
    let start = std::time::Instant::now();
    let tu = parse_src(&src).unwrap();
    let elapsed = start.elapsed();
    assert!(tu.decls.iter().any(|d| matches!(d, ExtDecl::Func(f) if f.name == "g")));
    assert!(
        elapsed < std::time::Duration::from_secs(2),
        "500 structs + 5000 casts parsed in {:?}; cast backtracking regressed to quadratic",
        elapsed
    );
}

#[test]
fn const_eval_folds_bit_builtins() {
    let tu = parse_src(
        "struct Bits { unsigned int x : (__builtin_ffsll(1)); };\n\
         int ffs0 = __builtin_ffs(0);\n\
         int ffs8 = __builtin_ffs(8);\n\
         int ffsll0 = __builtin_ffsll(0);\n\
         int ffsll8 = __builtin_ffsll(8);\n\
         int clz0 = __builtin_clz(0);\n\
         int clz1 = __builtin_clz(1);\n\
         int clzll0 = __builtin_clzll(0);\n\
         int clzll1 = __builtin_clzll(1);\n\
         int ctz0 = __builtin_ctz(0);\n\
         int ctz8 = __builtin_ctz(8);\n\
         int ctzll0 = __builtin_ctzll(0);\n\
         int pop7 = __builtin_popcount(7);\n\
         int popll = __builtin_popcountll(0x8000000000000000ULL);\n\
         int par7 = __builtin_parity(7);\n\
         int par3 = __builtin_parity(3);\n\
         int parll = __builtin_parityll(0x8000000000000000ULL);\n\
         int clrsb0 = __builtin_clrsb(0);\n\
         int clrsbm1 = __builtin_clrsb(-1);\n\
         int clrsb1 = __builtin_clrsb(1);\n\
         int clrsb7 = __builtin_clrsb(7);\n\
         int clrsbll0 = __builtin_clrsbll(0);\n\
         int clrsbll1 = __builtin_clrsbll(1);\n\
         int bs16 = __builtin_bswap16(0x1234);\n\
         int bs32 = __builtin_bswap32(0x12345678) == 0x78563412;\n\
         int bs64 = __builtin_bswap64(0x00000000000000ffULL) == 0xff00000000000000ULL;\n",
    )
    .unwrap();
    let model = DataModel::x86_64();
    for (name, expected) in [
        ("ffs0", 0),
        ("ffs8", 4),
        ("ffsll0", 0),
        ("ffsll8", 4),
        ("clz0", 32),
        ("clz1", 31),
        ("clzll0", 64),
        ("clzll1", 63),
        ("ctz0", 32),
        ("ctz8", 3),
        ("ctzll0", 64),
        ("pop7", 3),
        ("popll", 1),
        ("par7", 1),
        ("par3", 0),
        ("parll", 1),
        ("clrsb0", 31),
        ("clrsbm1", 31),
        ("clrsb1", 30),
        ("clrsb7", 28),
        ("clrsbll0", 63),
        ("clrsbll1", 62),
        ("bs16", 0x3412),
        ("bs32", 1),
        ("bs64", 1),
    ] {
        let decl = var(&tu, name);
        let expr = match decl.init.as_ref().unwrap() {
            Initializer::Expr(e) => e,
            other => panic!("expected scalar initializer for {}, got {:?}", name, other),
        };
        let val = const_eval_int(expr, &|_| None, &|_| None, &tu.structs, &model)
            .unwrap_or_else(|| panic!("{} did not fold", name));
        assert_eq!(val, expected, "unexpected value for {}", name);
    }
    let bits = tu.structs.structs.iter().find(|s| s.name.as_deref() == Some("Bits")).unwrap();
    assert_eq!(bits.fields[0].bitfield.as_ref().unwrap().width, 1);

    // long-width variants honor the target's long size (i686 long is 32-bit).
    let tu686 = parse_src_arch(
        "int a = __builtin_ffsl(0x100000000L);\nint b = __builtin_clzl(0);\nint c = __builtin_ctzl(8);\n",
        Arch::I686,
        DataModel::i686(),
    )
    .unwrap();
    for (name, expected) in [("a", 0), ("b", 32), ("c", 3)] {
        let decl = var(&tu686, name);
        let expr = match decl.init.as_ref().unwrap() {
            Initializer::Expr(e) => e,
            other => panic!("expected scalar initializer for {}, got {:?}", name, other),
        };
        let val = const_eval_int(expr, &|_| None, &|_| None, &tu686.structs, &DataModel::i686())
            .unwrap_or_else(|| panic!("{} did not fold", name));
        assert_eq!(val, expected, "unexpected i686 value for {}", name);
    }
}

#[test]
fn stmt_expr_type_preserves_inner_locals() {
    let tu = parse_src("int ok = ({ unsigned int v = 1; v; });").unwrap();
    let model = DataModel::x86_64();
    let decl = var(&tu, "ok");
    let expr = match decl.init.as_ref().unwrap() {
        Initializer::Expr(e) => e,
        other => panic!("expected scalar initializer, got {:?}", other),
    };
    let ty = crate::ast::type_of(expr, &|_| None, &|_| None, &tu.structs, &model);
    assert!(
        matches!(ty.kind, TypeKind::Int { bits: 32, signed: false, .. }),
        "statement expression lost inner local type: {:?}",
        ty.kind
    );

    let src = r#"
#define __is_constexpr(x) (sizeof(int) == sizeof(*(8 ? ((void *)((long)(x) * 0l)) : (int *)8)))
#define is_signed_type(type) (((type)(-1)) < ((type)1))
#define __is_signed(x) __builtin_choose_expr(__is_constexpr(is_signed_type(typeof(x))), is_signed_type(typeof(x)), 0)
_Static_assert(__is_signed(({ unsigned int v = 1; v; })) == 0, "stmt expr unsigned lost");
"#;
    let tu2 = parse_src(src).unwrap();
    let cond = tu2
        .decls
        .iter()
        .find_map(|d| match d {
            ExtDecl::StaticAssert { cond, .. } => Some(cond),
            _ => None,
        })
        .expect("static assert");
    let val = const_eval_int(cond, &|_| None, &|_| None, &tu2.structs, &model);
    assert_eq!(val, Some(1), "__is_signed lost unsigned local in statement expression");

    let tu3 = parse_src(
        "int same = __builtin_types_compatible_p(typeof(({ unsigned int v = 1; v; })), unsigned int);",
    )
    .unwrap();
    let same = var(&tu3, "same");
    let expr = match same.init.as_ref().unwrap() {
        Initializer::Expr(e) => e,
        other => panic!("expected scalar initializer, got {:?}", other),
    };
    assert_eq!(const_eval_int(expr, &|_| None, &|_| None, &tu3.structs, &model), Some(1));
}

fn body_decls<'a>(stmts: &'a [Stmt], out: &mut Vec<&'a Decl>) {
    for s in stmts {
        match &s.kind {
            StmtKind::Decl(d) => out.push(d),
            StmtKind::Compound(items) => body_decls(items, out),
            _ => {}
        }
    }
}

#[test]
fn auto_type_infers_initializer_type_with_decay() {
    let tu = parse_src(
        "struct S { int a; };\n\
         const int ci = 1;\n\
         int arr[4];\n\
         int fn(int);\n\
         int f(void) {\n\
           __auto_type a = arr;\n\
           __auto_type b = fn;\n\
           __auto_type c = 1u;\n\
           __auto_type d = (char)1;\n\
           __auto_type e = \"hi\";\n\
           __auto_type g = (struct S){1};\n\
           __auto_type k = ci;\n\
           return 0;\n\
         }\n",
    )
    .unwrap();
    let fd = func(&tu, "f");
    let mut decls = Vec::new();
    body_decls(fd.body.as_ref().expect("body"), &mut decls);
    let find = |name: &str| decls.iter().find(|d| d.name == name).unwrap_or_else(|| panic!("missing {}", name));

    assert!(
        matches!(&find("a").ty.kind, TypeKind::Pointer(inner) if matches!(inner.kind, TypeKind::Int { bits: 32, signed: true, .. })),
        "array did not decay to pointer: {:?}",
        find("a").ty.kind
    );
    match &find("b").ty.kind {
        TypeKind::Pointer(inner) => match &inner.kind {
            TypeKind::Func { ret, params, variadic } => {
                assert!(matches!(ret.kind, TypeKind::Int { bits: 32, signed: true, .. }));
                assert_eq!(params.len(), 1);
                assert!(!variadic);
            }
            other => panic!("function did not decay to pointer-to-function: {:?}", other),
        },
        other => panic!("expected pointer for __auto_type b = fn, got {:?}", other),
    }
    assert!(matches!(find("c").ty.kind, TypeKind::Int { bits: 32, signed: false, .. }));
    assert!(matches!(find("d").ty.kind, TypeKind::Int { bits: 8, signed: true, .. }));
    assert!(matches!(&find("e").ty.kind, TypeKind::Pointer(inner) if matches!(inner.kind, TypeKind::Int { bits: 8, .. })));
    assert!(matches!(find("g").ty.kind, TypeKind::Struct(_)));
    assert!(find("k").ty.quals.is_const, "lvalue qualifier should be retained");

    let cleanup = parse_src(
        "void *f(void *q) { void **p = &q; return ({ __auto_type __ptr = &(p); __auto_type __val = *__ptr; *__ptr = 0; __val; }); }",
    );
    assert!(cleanup.is_ok(), "cleanup.h __auto_type pattern should parse: {:?}", cleanup.err());

    for bad in [
        "void f(void) { __auto_type a = 1, b = 2; }",
        "void f(void) { __auto_type a; }",
        "void f(void) { __auto_type *p = 0; }",
        "void f(void) { __auto_type a = { 1 }; }",
        "typedef __auto_type T = 1;",
    ] {
        assert!(parse_src(bad).is_err(), "expected error for: {}", bad);
    }
}

#[test]
fn local_label_declarations_scope_duplicate_names() {
    let tu = parse_src(
        "unsigned long f(void) {\n\
           unsigned long a = ({ __label__ __here; __here: (unsigned long)&&__here; });\n\
           unsigned long b = ({ __label__ __here; __here: (unsigned long)&&__here; });\n\
           return a + b;\n\
         }\n",
    )
    .unwrap();
    let fd = func(&tu, "f");
    fn find_label_addr(e: &crate::ast::Expr) -> Option<String> {
        use crate::ast::ExprKind;
        match &e.kind {
            ExprKind::LabelAddr(n) => Some(n.clone()),
            ExprKind::Cast { expr, .. } | ExprKind::Unary { expr, .. } => find_label_addr(expr),
            _ => None,
        }
    }
    fn find_label_addr_stmt(s: &Stmt) -> Option<String> {
        match &s.kind {
            StmtKind::Expr(Some(e)) => find_label_addr(e),
            _ => None,
        }
    }
    fn stmt_expr_label_addr(s: &Stmt) -> Option<(String, String)> {
        match &s.kind {
            StmtKind::Decl(d) => match d.init.as_ref()? {
                Initializer::Expr(e) => match &e.kind {
                    crate::ast::ExprKind::StmtExpr { body } => {
                        for st in body {
                            if let StmtKind::Label { name, stmt } = &st.kind {
                                return find_label_addr_stmt(stmt).map(|addr| (name.clone(), addr));
                            }
                        }
                        None
                    }
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }
    let body = fd.body.as_ref().unwrap();
    let pairs: Vec<(String, String)> = body.iter().filter_map(stmt_expr_label_addr).collect();
    assert_eq!(pairs.len(), 2, "expected two statement-expression labels: {:?}", body);
    assert_eq!(pairs[0].0, pairs[0].1);
    assert_eq!(pairs[1].0, pairs[1].1);
    assert_ne!(pairs[0].0, pairs[1].0, "local labels must not collide across statement expressions");
}

#[test]
fn syntax_errors_are_reported() {
    assert!(parse_src("int f( { return 0; }").is_err());
    assert!(parse_src("struct Broken { int x;").is_err());
    assert!(parse_src("int x = ;").is_err());
}

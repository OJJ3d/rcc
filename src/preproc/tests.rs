use super::*;
use crate::token::{SourceMap, TokKind, Token};

fn run_with(src: &str, opts: &PreprocOpts) -> Result<PreprocResult, String> {
    let mut map = SourceMap::new();
    preprocess_stdin(src, &mut map, opts)
}

fn descs(tokens: &[Token]) -> Vec<String> {
    tokens
        .iter()
        .filter(|t| !matches!(t.kind, TokKind::Eof))
        .map(|t| t.describe())
        .collect()
}

fn expand(src: &str) -> Vec<String> {
    let r = run_with(src, &PreprocOpts::default()).expect("preprocess failed");
    descs(&r.tokens)
}

#[test]
fn object_macros_rescan_recursively() {
    let d = expand("#define ONE 1\n#define TWO ONE + ONE\nint x = TWO;\n");
    assert_eq!(d, vec!["int", "x", "=", "1", "+", "1", ";"]);
}

#[test]
fn function_macros_prescan_args_and_stringify() {
    let r = run_with(
        "#define ADD(a, b) ((a) + (b))\n#define STR(x) #x\nint y = ADD(1, ADD(2, 3));\nconst char *s = STR(hello   world);\n",
        &PreprocOpts::default(),
    )
    .unwrap();
    let d = descs(&r.tokens);
    assert!(d.contains(&"1".to_string()));
    assert!(d.contains(&"2".to_string()));
    assert!(d.contains(&"3".to_string()));
    assert!(!d.iter().any(|t| t == "ADD" || t == "STR"));
    assert_eq!(d.iter().filter(|t| *t == "+").count(), 2);
    assert!(
        r.tokens.iter().any(|t| matches!(&t.kind, TokKind::StringLit { bytes, .. } if bytes == b"hello world")),
        "stringification should collapse whitespace: {:?}",
        d
    );
}

#[test]
fn token_pasting_and_empty_arguments() {
    let r = run_with(
        "#define CAT(a, b) a##b\n#define OPT(a, b) a b\nCAT(foo, bar);\nCAT(1, 2);\nOPT(kept, )\n",
        &PreprocOpts::default(),
    )
    .unwrap();
    let d = descs(&r.tokens);
    assert_eq!(d, vec!["foobar", ";", "12", ";", "kept"]);
}

#[test]
fn variadic_macros_forward_arguments() {
    let d = expand("#define LOG(fmt, ...) log(fmt, __VA_ARGS__)\nLOG(\"v=%d\", 1, 2);\n");
    assert_eq!(d, vec!["log", "(", "\"v=%d\"", ",", "1", ",", "2", ")", ";"]);
}

#[test]
fn conditionals_select_one_branch_and_skip_nested() {
    let src = "#define X 2\n#if defined(X) && X == 2\nint yes;\n#elif 1\nint no;\n#else\nint no2;\n#endif\n#ifndef Y\nint y;\n#endif\n#if 0\n#if 1\nint hidden;\n#endif\n#endif\n";
    let d = expand(src);
    assert!(d.contains(&"yes".to_string()));
    assert!(d.contains(&"y".to_string()));
    assert!(!d.contains(&"no".to_string()));
    assert!(!d.contains(&"no2".to_string()));
    assert!(!d.contains(&"hidden".to_string()));
}

#[test]
fn undef_error_and_warning_directives() {
    let d = expand("#define Z 5\n#undef Z\nZ\n");
    assert_eq!(d, vec!["Z"]);

    let err = run_with("#error custom failure\n", &PreprocOpts::default()).unwrap_err();
    assert!(err.contains("custom failure"), "unexpected error: {}", err);

    let r = run_with("#warning careful here\nint ok;\n", &PreprocOpts::default()).unwrap();
    assert!(r.warnings.iter().any(|w| w.contains("careful here")), "warnings: {:?}", r.warnings);
}

#[test]
fn include_angle_uses_search_dir_and_records_file() {
    let dir = std::env::temp_dir().join(format!("rcc_pp_test_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let hdr = dir.join("rcc_pp_hdr.h");
    std::fs::write(&hdr, "#define HEADER_VALUE 77\n").unwrap();
    let mut opts = PreprocOpts::default();
    opts.include_dirs.push(dir.clone());
    let r = run_with("#include <rcc_pp_hdr.h>\nint v = HEADER_VALUE;\n", &opts).unwrap();
    let d = descs(&r.tokens);
    assert!(d.contains(&"77".to_string()), "tokens: {:?}", d);
    assert!(
        r.includes.iter().any(|n| n.ends_with("rcc_pp_hdr.h")),
        "includes: {:?}",
        r.includes
    );
    let missing = run_with("#include <rcc_pp_missing_header.h>\n", &opts);
    assert!(missing.is_err());
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn stringify_decodes_backslashes_like_c_string_literals() {
    let src = "#define S1(x) #x\n\
               #define S(x) S1(x)\n\
               const char *a = S((\\\\sreg));\n\
               const char *b = S(\"\\\\n\");\n\
               const char *c = S('\\n');\n";
    let mut map = SourceMap::new();
    let r = preprocess_stdin(src, &mut map, &PreprocOpts::default()).expect("preprocess");
    let strings: Vec<Vec<u8>> = r
        .tokens
        .iter()
        .filter_map(|t| match &t.kind {
            TokKind::StringLit { bytes, .. } => Some(bytes.clone()),
            _ => None,
        })
        .collect();
    assert_eq!(strings.len(), 3, "strings: {:?}", strings);
    assert_eq!(strings[0], br#"(\sreg)"#);
    assert_eq!(strings[1], br#""\\n""#);
    assert_eq!(strings[2], br#"'\n'"#);

    // C -E output prints the literal with C escaping, matching gcc -E.
    let out = tokens_to_source(&r.tokens, &map, true, false);
    assert!(out.contains(r#"const char *a = "(\\sreg)";"#), "C -E must escape the backslash: {}", out);
}

#[test]
fn asm_cpp_hash_comment_with_apostrophe_is_skipped() {
    let mut opts = PreprocOpts::default();
    opts.assembly = true;
    opts.hash_comment = false;
    opts.dollar_ident = true;
    let mut map = SourceMap::new();
    let src = "# Check the trans_pgd_stub_vectors didn't overflow\n\
               \tmov x0, #1\n\
               # Another comment with 'apostrophe'\n\
               \tstr x1, [x0, #8]\n";
    let r = preprocess_stdin(src, &mut map, &opts).expect("asm preprocess");
    let out = tokens_to_source(&r.tokens, &map, true, true);
    assert!(out.contains("mov x0, #1"), "immediate/directive tokens lost: {}", out);
    assert!(out.contains("str x1, [x0, #8]"), "immediate tokens lost: {}", out);
    assert!(!out.contains("overflow"), "comment leaked into output: {}", out);
    assert!(!out.contains("apostrophe"), "comment leaked into output: {}", out);
}

#[test]
fn asm_cpp_keeps_directives_and_continuations() {
    let mut opts = PreprocOpts::default();
    opts.assembly = true;
    opts.hash_comment = false;
    opts.dollar_ident = true;
    let mut map = SourceMap::new();
    let src = "#define A (2)\n\
               \tmov x0, #A\n\
               \tmacro \\\n\
               \t\tA, x0\n\
               \t.ifnc \\fixup,\n\
               \tfoo \\fixup\n\
               \tCALL(a, b,\n\
               \t\tc)\n";
    let r = preprocess_stdin(src, &mut map, &opts).expect("asm preprocess");
    let out = tokens_to_source(&r.tokens, &map, true, true);
    let lines: Vec<&str> = out.lines().map(|l| l.trim()).filter(|l| !l.is_empty()).collect();
    assert!(lines.contains(&"mov x0, #(2)"), "directive/immediate mismatch: {:?}", lines);
    assert!(
        lines.iter().any(|l| l.contains("macro") && l.contains("(2), x0")),
        "spliced line with macro expansion was split: {:?}",
        lines
    );
    assert!(
        lines.iter().any(|l| l.starts_with(".ifnc") && l.ends_with(',')),
        "comma-ending directive line was merged: {:?}",
        lines
    );
    assert!(
        lines.iter().any(|l| l.starts_with("foo")),
        "line after .ifnc was merged: {:?}",
        lines
    );
    assert!(
        lines.iter().any(|l| l.starts_with("CALL(") && l.contains('c')),
        "parenthesized macro call continuation was split: {:?}",
        lines
    );
}

#[test]
fn asm_cpp_preserves_dollar_immediates_and_symbols() {
    // RISC-V: $ is an identifier character (GNU symbol names).
    let mut rv = PreprocOpts::default();
    rv.assembly = true;
    rv.hash_comment = true;
    rv.dollar_ident = true;
    let mut map = SourceMap::new();
    let r = preprocess_stdin("\tla t0, __global_pointer$\n", &mut map, &rv).expect("riscv asm");
    let out = tokens_to_source(&r.tokens, &map, true, true);
    assert!(out.contains("__global_pointer$"), "riscv symbol lost: {}", out);

    // x86: $ introduces immediates and must stay glued to the operand.
    let mut x86 = PreprocOpts::default();
    x86.assembly = true;
    x86.hash_comment = true;
    x86.dollar_ident = false;
    let mut map2 = SourceMap::new();
    let r2 = preprocess_stdin("\tmovl $1, %eax\n", &mut map2, &x86).expect("x86 asm");
    let out2 = tokens_to_source(&r2.tokens, &map2, true, true);
    assert!(out2.contains("$1"), "x86 immediate lost: {}", out2);
}

#[test]
fn predefined_macros_and_line_directive_affect_expansion() {
    let mut opts = PreprocOpts::default();
    opts.predefined.push(("FOO".to_string(), "41".to_string()));
    let r = run_with("FOO __LINE__\n#line 100\n__LINE__\n", &opts).unwrap();
    let nums: Vec<i128> = r
        .tokens
        .iter()
        .filter_map(|t| match &t.kind {
            TokKind::Number(n) if !n.is_float => Some(n.uval as i128),
            _ => None,
        })
        .collect();
    assert_eq!(nums.first(), Some(&41));
    assert!(nums.contains(&1), "__LINE__ on line 1 expected: {:?}", nums);
    assert!(nums.contains(&100), "#line 100 should renumber next line: {:?}", nums);
}

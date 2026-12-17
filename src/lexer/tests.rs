use super::*;
use crate::token::{CharKind, SourceMap, TokKind, Token};

fn tokenize_c(src: &str) -> Vec<Token> {
    let map = SourceMap::new();
    tokenize_asm(src, 0, &map, false, false, false).expect("tokenize_asm failed")
}

fn descs(src: &str) -> Vec<String> {
    tokenize_c(src)
        .into_iter()
        .filter(|t| !matches!(t.kind, TokKind::Eof))
        .map(|t| t.describe())
        .collect()
}

#[test]
fn number_literal_forms_and_suffixes() {
    let n = parse_number_raw("0x1f").unwrap();
    assert!(!n.is_float);
    assert_eq!(n.uval, 31);
    assert_eq!(parse_number_raw("0b1010").unwrap().uval, 10);
    assert_eq!(parse_number_raw("077").unwrap().uval, 63);

    let u = parse_number_raw("42u").unwrap();
    assert!(u.unsigned);
    assert_eq!(u.long_count, 0);
    let ull = parse_number_raw("123ULL").unwrap();
    assert!(ull.unsigned);
    assert_eq!(ull.long_count, 2);

    let f = parse_number_raw("1.5e2").unwrap();
    assert!(f.is_float);
    assert_eq!(f.fval, 150.0);
    let ff = parse_number_raw("2.0f").unwrap();
    assert!(ff.is_float);
    assert!(ff.float_suffix);
    assert_eq!(ff.fval, 2.0);
}

#[test]
fn integer_token_sequence() {
    let d = descs("int main(void) { return 0x2a + 010 + 0b11; }");
    assert_eq!(
        d,
        vec!["int", "main", "(", "void", ")", "{", "return", "0x2a", "+", "010", "+", "0b11", ";", "}"]
    );
}

#[test]
fn longest_punctuators_and_digraphs() {
    let d = descs("a<<=b>>=c...d<:e:>f<%g%>h%:");
    assert_eq!(
        d,
        vec!["a", "<<=", "b", ">>=", "c", "...", "d", "[", "e", "]", "f", "{", "g", "}", "h", "#"]
    );
}

#[test]
fn string_and_char_literal_values() {
    let toks = tokenize_c("\"a\\n\\x41\\101\" 'z' L\"hi\" u\"x\" U'y'");
    match &toks[0].kind {
        TokKind::StringLit { bytes, kind } => {
            assert_eq!(bytes, &vec![b'a', b'\n', b'A', b'A']);
            assert_eq!(*kind, CharKind::Plain);
        }
        other => panic!("expected string literal, got {:?}", other),
    }
    assert!(matches!(toks[1].kind, TokKind::CharLit { value: 122, kind: CharKind::Plain }));
    match &toks[2].kind {
        TokKind::StringLit { bytes, kind } => {
            assert_eq!(bytes, b"hi");
            assert_eq!(*kind, CharKind::Wide);
        }
        other => panic!("expected wide string, got {:?}", other),
    }
    match &toks[3].kind {
        TokKind::StringLit { kind, .. } => assert_eq!(*kind, CharKind::Utf16),
        other => panic!("expected u\"x\" to be Utf16, got {:?}", other),
    }
    assert!(matches!(toks[4].kind, TokKind::CharLit { value: 121, kind: CharKind::Utf32 }));
}

#[test]
fn comments_are_skipped_and_flagged() {
    let toks = tokenize_c("int /* one\ntwo */ value; // trailing\nnext");
    let d: Vec<String> = toks.iter().filter(|t| !matches!(t.kind, TokKind::Eof)).map(|t| t.describe()).collect();
    assert_eq!(d, vec!["int", "value", ";", "next"]);
    let value = toks.iter().find(|t| t.describe() == "value").unwrap();
    assert_eq!(value.span.line, 2);
    let next = toks.iter().find(|t| t.describe() == "next").unwrap();
    assert!(next.at_beg);
}

#[test]
fn spacing_and_line_splice_flags() {
    let toks = tokenize_c("a+b c\nint \\\nfoo;");
    let a = &toks[0];
    assert!(a.at_beg && !a.has_space);
    let c = toks.iter().find(|t| t.describe() == "c").unwrap();
    assert!(!c.at_beg && c.has_space);
    let foo = toks.iter().find(|t| t.describe() == "foo").unwrap();
    assert!(foo.spliced_before, "token after backslash-newline must be marked spliced");
    assert_eq!(foo.span.line, 3);
}

#[test]
fn identifiers_allow_dollar_and_ucn() {
    let d = descs("$dollar foo\\u00e9");
    assert_eq!(d.len(), 2);
    assert_eq!(d[0], "$dollar");
    assert!(d[1].starts_with("foo"));
}

#[test]
fn header_name_after_include() {
    let d = descs("#include <stdint.h>\n");
    assert_eq!(d, vec!["#", "include", "<stdint.h>"]);
}

#[test]
fn asm_line_start_hash_comment_skipped_when_hash_is_immediate() {
    let map = SourceMap::new();
    let toks = tokenize_asm("# comment didn't overflow\n\tmov x0, #1\n", 0, &map, true, false, true)
        .expect("tokenize asm");
    let d: Vec<String> = toks
        .iter()
        .filter(|t| !matches!(t.kind, TokKind::Eof))
        .map(|t| t.describe())
        .collect();
    assert_eq!(d, vec!["mov", "x0", ",", "#", "1"]);
}

#[test]
fn lexer_reports_unterminated_literals() {
    let map = SourceMap::new();
    assert!(tokenize_asm("\"unterminated", 0, &map, false, false, false).is_err());
    assert!(tokenize_asm("'\\x'", 0, &map, false, false, false).is_err());
    assert!(tokenize_asm("/* never closed", 0, &map, false, false, false).is_err());
}

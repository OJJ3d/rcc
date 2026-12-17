use super::*;

fn temp_dir(tag: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("rcc_driver_test_{}_{}", tag, std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn response_file_tokenizer_handles_quotes_and_escapes() {
    assert_eq!(split_response_file("a b").unwrap(), vec!["a", "b"]);
    assert_eq!(
        split_response_file("'a b' \"c d\" e\\ f").unwrap(),
        vec!["a b", "c d", "e f"]
    );
    assert_eq!(split_response_file("\"x\\\"y\"").unwrap(), vec!["x\"y"]);
    assert!(split_response_file("  ").unwrap().is_empty());
    assert!(split_response_file("\"unterminated").is_err());
}

#[test]
fn response_file_expansion_nests_and_reports_limits() {
    let dir = temp_dir("rsp");
    let inner = dir.join("inner.rsp");
    let outer = dir.join("outer.rsp");
    std::fs::write(&inner, "\"file with space.c\" -c\n").unwrap();
    std::fs::write(&outer, format!("-DNAME=1 @{}", inner.display())).unwrap();
    let args = vec![
        "rcc".to_string(),
        format!("@{}", outer.display()),
        "tail.c".to_string(),
        "@".to_string(),
    ];
    let out = expand_response_files(&args, 0).expect("expand");
    assert_eq!(
        out,
        vec![
            "rcc".to_string(),
            "-DNAME=1".to_string(),
            "file with space.c".to_string(),
            "-c".to_string(),
            "tail.c".to_string(),
            "@".to_string(),
        ]
    );
    assert!(expand_response_files(&args, 33).is_err());
    let missing = vec![format!("@{}", dir.join("missing.rsp").display())];
    let err = expand_response_files(&missing, 0).unwrap_err();
    assert!(err.contains("missing.rsp"), "unexpected error: {}", err);
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn parse_args_parses_modes_inputs_defines_and_includes() {
    let args: Vec<String> = [
        "rcc", "-c", "-O2", "-g", "-DNAME=1", "-UOLD", "-Iinc", "-std=c11", "-o", "out.o", "a.c",
        "b.S",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    let d = parse_args(&args, Arch::X86_64).expect("parse_args");
    assert!(matches!(d.mode, Mode::Compile));
    assert_eq!(d.output.as_deref(), Some("out.o"));
    assert_eq!(d.opt_level, crate::opt::OptLevel::O2);
    assert!(d.debug);
    assert_eq!(d.std.version, Some("201112L"));
    assert!(!d.std.gnu);
    assert_eq!(d.include_dirs, vec![PathBuf::from("inc")]);
    assert_eq!(d.inputs.len(), 2);
    assert_eq!(d.inputs[0].display, "a.c");
    assert_eq!(d.inputs[0].kind, InputKind::C);
    assert_eq!(d.inputs[1].display, "b.S");
    assert_eq!(d.inputs[1].kind, InputKind::AsmCpp);
    assert!(d.define_ops.iter().any(|op| matches!(op, DefineOp::Def(v) if v == "NAME=1")));
    assert!(d.define_ops.iter().any(|op| matches!(op, DefineOp::Undef(v) if v == "OLD")));
    assert!(parse_args(&["rcc".to_string(), "--definitely-not-an-option".to_string()], Arch::X86_64).is_err());
}

#[test]
fn parse_args_selects_target_with_m32_and_m64() {
    let d32 = parse_args(&["rcc".to_string(), "-m32".to_string(), "x.c".to_string()], Arch::X86_64).unwrap();
    assert_eq!(d32.arch, Arch::I686);
    let d64 = parse_args(&["rcc".to_string(), "-m64".to_string(), "x.c".to_string()], Arch::I686).unwrap();
    assert_eq!(d64.arch, Arch::X86_64);
    let d = parse_args(&["rcc".to_string(), "-shared".to_string(), "-fPIC".to_string(), "x.c".to_string()], Arch::X86_64)
        .unwrap();
    assert!(d.shared && d.pic_effective());
}

#[test]
fn parse_args_maps_general_regs_only_to_no_sse() {
    let a64 = parse_args(
        &["rcc".to_string(), "-mgeneral-regs-only".to_string(), "x.c".to_string()],
        Arch::Aarch64,
    )
    .unwrap();
    assert!(a64.no_sse, "-mgeneral-regs-only must set CodeGenOpts::no_sse");

    let default_a64 = parse_args(&["rcc".to_string(), "x.c".to_string()], Arch::Aarch64).unwrap();
    assert!(!default_a64.no_sse);

    // x86 -mno-sse behavior and ordering with -msse stay intact.
    let x86_no = parse_args(
        &["rcc".to_string(), "-mno-sse".to_string(), "x.c".to_string()],
        Arch::X86_64,
    )
    .unwrap();
    assert!(x86_no.no_sse);
    let x86_reenabled = parse_args(
        &["rcc".to_string(), "-mno-sse".to_string(), "-msse".to_string(), "x.c".to_string()],
        Arch::X86_64,
    )
    .unwrap();
    assert!(!x86_reenabled.no_sse);
    let x86_general = parse_args(
        &["rcc".to_string(), "-mgeneral-regs-only".to_string(), "x.c".to_string()],
        Arch::X86_64,
    )
    .unwrap();
    assert!(x86_general.no_sse);
}

#[test]
fn predefined_macros_match_x86_64_defaults() {
    let d = parse_args(&["rcc".to_string(), "x.c".to_string()], Arch::X86_64).unwrap();
    let (macros, warnings) = build_predefined(&d, &TargetInfo::x86_64_linux());
    assert!(warnings.is_empty(), "warnings: {:?}", warnings);
    let get = |k: &str| macros.iter().find(|(n, _)| n == k).map(|(_, v)| v.as_str());
    assert_eq!(get("__GNUC__"), Some("14"));
    assert_eq!(get("__GNUC_MINOR__"), Some("2"));
    assert_eq!(get("__STDC_VERSION__"), Some("201710L"));
    assert_eq!(get("__STDC_HOSTED__"), Some("1"));
    assert_eq!(get("__x86_64__"), Some("1"));
    assert_eq!(get("__LP64__"), Some("1"));
    assert_eq!(get("_LP64"), Some("1"));
    assert_eq!(get("__SIZEOF_POINTER__"), Some("8"));
    assert_eq!(get("__SIZEOF_LONG__"), Some("8"));
    assert_eq!(get("__SIZEOF_LONG_DOUBLE__"), Some("16"));
    assert_eq!(get("__BYTE_ORDER__"), Some("1234"));
}

#[test]
fn predefined_macros_reflect_i686_freestanding_c99() {
    let args: Vec<String> = ["rcc", "-m32", "-ffreestanding", "-std=c99", "x.c"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let d = parse_args(&args, Arch::X86_64).unwrap();
    let tgt = target_from_arch(d.arch);
    assert_eq!(tgt.arch, Arch::I686);
    let (macros, _) = build_predefined(&d, &tgt);
    let get = |k: &str| macros.iter().find(|(n, _)| n == k).map(|(_, v)| v.as_str());
    assert_eq!(get("__STDC_HOSTED__"), Some("0"));
    assert_eq!(get("__STDC_VERSION__"), Some("199901L"));
    assert_eq!(get("__i386__"), Some("1"));
    assert_eq!(get("__SIZEOF_POINTER__"), Some("4"));
    assert_eq!(get("__SIZEOF_LONG__"), Some("4"));
    assert_eq!(get("__SIZEOF_LONG_DOUBLE__"), Some("12"));
    assert_eq!(get("__x86_64__"), None);
    assert_eq!(get("_LP64"), None);
}

#[test]
fn target_lookup_maps_triples_and_architectures() {
    let x = TargetInfo::from_triple("x86_64-linux-gnu").unwrap();
    assert_eq!(x.arch, Arch::X86_64);
    assert!(x.is64());
    assert_eq!((x.model.ptr_size, x.model.long_size), (8, 8));
    assert_eq!(x.elf_machine, 62);

    let i = TargetInfo::from_triple("i686-pc-linux-gnu").unwrap();
    assert_eq!(i.arch, Arch::I686);
    assert!(!i.is64());
    assert_eq!((i.model.ptr_size, i.model.long_size, i.model.long_double_size), (4, 4, 12));
    assert_eq!(i.elf_machine, 3);

    assert_eq!(TargetInfo::from_triple("arm64-apple-darwin").unwrap().arch, Arch::Aarch64);
    assert_eq!(TargetInfo::from_triple("riscv64-unknown-linux-gnu").unwrap().arch, Arch::Riscv64);
    assert!(TargetInfo::from_triple("mips-unknown-linux").is_none());

    assert_eq!(target_from_arch(Arch::X86_16).elf_machine, 3);
    assert_eq!(target_from_arch(Arch::Aarch64).elf_machine, 183);
    assert_eq!(target_from_arch(Arch::Riscv64).elf_machine, 243);
}

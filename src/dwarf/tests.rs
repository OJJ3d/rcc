use super::*;
use crate::asm::{AsmProgram, AssemblyInfo, SectionInfo, SymbolInfo};
use crate::elf::{ObjSection, ObjectFile, ObjSymbol, Shndx, SHF_ALLOC, SHF_EXECINSTR, STB_LOCAL, STT_SECTION};

fn sample_debug_input(is64: bool) -> (ObjectFile, AssemblyInfo, Vec<String>, DwarfOpts) {
    let mut obj = ObjectFile::default();
    obj.sections.push(ObjSection::progbits(
        ".text",
        SHF_ALLOC | SHF_EXECINSTR,
        16,
        vec![0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90],
    ));
    obj.symbols.push(ObjSymbol::new("", STB_LOCAL, STT_SECTION, Shndx::Index(0), 0, 0));

    let info = AssemblyInfo {
        sections: vec![SectionInfo { name: ".text".to_string(), index: 0, size: 8 }],
        symbols: vec![
            SymbolInfo {
                name: "main".to_string(),
                section: ".text".to_string(),
                offset: 0,
                size: 4,
                is_func: true,
            },
            SymbolInfo {
                name: "helper".to_string(),
                section: ".text".to_string(),
                offset: 4,
                size: 4,
                is_func: true,
            },
        ],
        line_rows: vec![
            (".text".to_string(), 0, 0, 10),
            (".text".to_string(), 4, 0, 20),
        ],
    };
    let files = vec!["test.c".to_string()];
    let opts = DwarfOpts { comp_dir: "/tmp/proj".to_string(), cu_name: "test.c".to_string(), is64 };
    (obj, info, files, opts)
}

fn sec<'a>(obj: &'a ObjectFile, name: &str) -> &'a ObjSection {
    obj.sections
        .iter()
        .find(|s| s.name == name)
        .unwrap_or_else(|| panic!("missing section {}", name))
}

#[test]
fn emits_dwarf5_sections_and_relocations() {
    let (mut obj, info, files, opts) = sample_debug_input(true);
    build_debug_sections(&mut obj, &info, &AsmProgram::default(), &files, &opts).expect("dwarf");
    assert_eq!(obj.sections.len(), 4);
    assert_eq!(
        obj.sections.iter().map(|s| s.name.as_str()).collect::<Vec<_>>(),
        vec![".text", ".debug_abbrev", ".debug_info", ".debug_line"]
    );
    assert!(!sec(&obj, ".debug_abbrev").data.is_empty());
    assert!(!sec(&obj, ".debug_info").data.is_empty());
    assert!(!sec(&obj, ".debug_line").data.is_empty());

    let info_sec = obj.sections.iter().position(|s| s.name == ".debug_info").unwrap();
    let line_sec = obj.sections.iter().position(|s| s.name == ".debug_line").unwrap();

    // DWARF v5 compile-unit header: unit_length, version=5, DW_UT_compile=1, addr_size=8.
    let di = &sec(&obj, ".debug_info").data;
    assert_eq!(u16::from_le_bytes([di[4], di[5]]), 5);
    assert_eq!(di[6], 1, "DW_UT_compile");
    assert_eq!(di[7], 8, "address size for 64-bit target");
    assert_eq!(&di[12..13], &[1], "first DIE uses abbrev code 1");

    // Line table header: version 5 with matching address size.
    let dl = &sec(&obj, ".debug_line").data;
    assert_eq!(u16::from_le_bytes([dl[4], dl[5]]), 5);
    assert_eq!(dl[6], 8);
    assert_eq!(dl[7], 0);

    for needle in ["rcc (GCC) 14.2.0", "test.c", "/tmp/proj", "main", "helper"] {
        assert!(
            di.windows(needle.len()).any(|w| w == needle.as_bytes()),
            "missing {:?} in .debug_info",
            needle
        );
    }
    assert!(dl.windows(b"test.c".len()).any(|w| w == b"test.c"));
    assert!(dl.windows(b"/tmp/proj".len()).any(|w| w == b"/tmp/proj"));

    let info_relocs: Vec<&ObjReloc> = obj.relocs.iter().filter(|r| r.section == info_sec).collect();
    assert!(info_relocs.len() >= 3, "CU + subprogram low_pc relocs expected: {:?}", obj.relocs);
    assert!(info_relocs.iter().all(|r| r.ty == 1 && matches!(r.sym, 0)));
    let addends: Vec<i64> = info_relocs.iter().map(|r| r.addend).collect();
    assert!(addends.contains(&0));
    assert!(addends.contains(&4), "helper low_pc addend 4 expected: {:?}", addends);

    let line_relocs: Vec<&ObjReloc> = obj.relocs.iter().filter(|r| r.section == line_sec).collect();
    assert!(!line_relocs.is_empty(), "line sequence start needs an address reloc: {:?}", obj.relocs);
    assert!(line_relocs.iter().all(|r| r.ty == 1 && r.sym == 0));
    assert!(line_relocs.iter().any(|r| r.addend == 0));
}

#[test]
fn dwarf32_uses_four_byte_addresses() {
    let (mut obj, info, files, opts) = sample_debug_input(false);
    build_debug_sections(&mut obj, &info, &AsmProgram::default(), &files, &opts).expect("dwarf32");
    let di = &sec(&obj, ".debug_info").data;
    assert_eq!(u16::from_le_bytes([di[4], di[5]]), 5);
    assert_eq!(di[6], 1);
    assert_eq!(di[7], 4, "address size for 32-bit target");
    let dl = &sec(&obj, ".debug_line").data;
    assert_eq!(dl[6], 4);
    assert!(!obj.relocs.is_empty());
}

#[test]
fn missing_section_symbol_falls_back_without_breaking() {
    let (mut obj, info, files, mut opts) = sample_debug_input(true);
    obj.symbols.clear();
    opts.cu_name = String::new();
    build_debug_sections(&mut obj, &info, &AsmProgram::default(), &files, &opts).expect("dwarf fallback");
    assert_eq!(obj.sections.len(), 4);
    let di = &sec(&obj, ".debug_info").data;
    // Unit name falls back to the first file name.
    assert!(di.windows(b"test.c".len()).any(|w| w == b"test.c"));
    assert!(!sec(&obj, ".debug_line").data.is_empty());
}

#[test]
fn empty_line_rows_and_no_functions_still_emit_sections() {
    let mut obj = ObjectFile::default();
    obj.sections.push(ObjSection::progbits(
        ".text",
        SHF_ALLOC | SHF_EXECINSTR,
        16,
        vec![0xc3],
    ));
    let info = AssemblyInfo {
        sections: vec![SectionInfo { name: ".text".to_string(), index: 0, size: 1 }],
        symbols: vec![],
        line_rows: vec![],
    };
    let opts = DwarfOpts { comp_dir: String::new(), cu_name: "empty.c".to_string(), is64: true };
    build_debug_sections(&mut obj, &info, &AsmProgram::default(), &[], &opts).expect("empty dwarf");
    assert_eq!(obj.sections.len(), 4);
    assert!(obj.sections.iter().any(|s| s.name == ".debug_abbrev"));
    assert!(sec(&obj, ".debug_info").data.windows(b"empty.c".len()).any(|w| w == b"empty.c"));
}

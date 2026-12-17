use super::*;

fn sample_object(is64: bool) -> ObjectFile {
    let mut obj = ObjectFile::default();
    obj.sections.push(ObjSection::progbits(
        ".text",
        SHF_ALLOC | SHF_EXECINSTR,
        16,
        vec![0x90, 0xe8, 0, 0, 0, 0, 0xc3, 0x00],
    ));
    obj.sections.push(ObjSection::progbits(
        ".data",
        SHF_ALLOC | SHF_WRITE,
        4,
        vec![1, 2, 3, 4],
    ));
    let mut bss = ObjSection::progbits(".bss", SHF_ALLOC | SHF_WRITE, 8, vec![0; 16]);
    bss.ty = SHT_NOBITS;
    obj.sections.push(bss);

    obj.symbols.push(ObjSymbol::new("", STB_LOCAL, STT_NOTYPE, Shndx::Undef, 0, 0));
    obj.symbols.push(ObjSymbol::new("", STB_LOCAL, STT_SECTION, Shndx::Index(0), 0, 0));
    obj.symbols.push(ObjSymbol::new(
        "func",
        STB_GLOBAL,
        STT_FUNC,
        Shndx::Index(0),
        0,
        if is64 { 7 } else { 7 },
    ));
    obj.symbols.push(ObjSymbol::new("data", STB_GLOBAL, STT_OBJECT, Shndx::Index(1), 0, 4));
    obj.symbols.push(ObjSymbol::new("bss_sym", STB_WEAK, STT_OBJECT, Shndx::Index(2), 0, 16));
    obj.symbols.push(ObjSymbol::new("ext", STB_GLOBAL, STT_NOTYPE, Shndx::Undef, 0, 0));
    obj.symbols.push(ObjSymbol::new("abs_sym", STB_GLOBAL, STT_NOTYPE, Shndx::Abs, 0x1234, 0));
    obj.symbols.push(ObjSymbol::new("common_sym", STB_GLOBAL, STT_OBJECT, Shndx::Common, 8, 8));

    if is64 {
        obj.relocs.push(ObjReloc { section: 0, offset: 1, ty: 2, sym: 5, addend: -4 });
        obj.relocs.push(ObjReloc { section: 1, offset: 0, ty: 1, sym: 3, addend: 8 });
    } else {
        obj.relocs.push(ObjReloc { section: 0, offset: 1, ty: 2, sym: 5, addend: -4 });
    }
    obj
}

fn sec<'a>(ef: &'a ElfFile, name: &str) -> &'a ElfSection {
    ef.sections.iter().find(|s| s.name == name).unwrap_or_else(|| panic!("no section {}", name))
}

#[test]
fn elf64_object_roundtrip() {
    let obj = sample_object(true);
    let bytes = write_object(&obj, 62, true);
    let ef = parse_elf(&bytes).expect("parse_elf");
    assert!(ef.is64);
    assert_eq!(ef.machine, 62);
    assert_eq!(ef.ty, 1);

    let names: Vec<&str> = ef.sections.iter().map(|s| s.name.as_str()).collect();
    assert!(names.contains(&".text") && names.contains(&".data") && names.contains(&".bss"));
    assert_eq!(sec(&ef, ".text").data, vec![0x90, 0xe8, 0, 0, 0, 0, 0xc3, 0x00]);
    assert_eq!(sec(&ef, ".data").data, vec![1, 2, 3, 4]);
    assert_eq!(sec(&ef, ".bss").ty, SHT_NOBITS);
    assert_eq!(sec(&ef, ".text").align, 16);

    let sym = |name: &str| ef.symbols.iter().find(|s| s.name == name).unwrap();
    assert_eq!(sym("func").bind(), STB_GLOBAL);
    assert_eq!(sym("func").ty(), STT_FUNC);
    assert_eq!(sym("func").shndx, 1);
    assert_eq!(sym("data").shndx, 2);
    assert_eq!(sym("bss_sym").bind(), STB_WEAK);
    assert_eq!(sym("bss_sym").shndx, 3);
    assert_eq!(sym("ext").shndx, SHN_UNDEF);
    assert_eq!(sym("abs_sym").shndx, SHN_ABS);
    assert_eq!(sym("abs_sym").value, 0x1234);
    assert_eq!(sym("common_sym").shndx, SHN_COMMON);
    assert_eq!(sym("common_sym").size, 8);

    assert_eq!(ef.relocs.len(), 2);
    let text_idx = ef.sections.iter().position(|s| s.name == ".text").unwrap();
    let data_idx = ef.sections.iter().position(|s| s.name == ".data").unwrap();
    let r0 = ef.relocs.iter().find(|r| r.section == text_idx).unwrap();
    assert_eq!((r0.offset, r0.ty, r0.sym, r0.addend, r0.rela), (1, 2, 5, -4, true));
    let r1 = ef.relocs.iter().find(|r| r.section == data_idx).unwrap();
    assert_eq!((r1.offset, r1.ty, r1.sym, r1.addend), (0, 1, 3, 8));
}

#[test]
fn elf32_object_uses_rel_and_stores_addend_in_field() {
    let obj = sample_object(false);
    let bytes = write_object(&obj, 3, false);
    let ef = parse_elf(&bytes).expect("parse_elf");
    assert!(!ef.is64);
    assert_eq!(ef.machine, 3);
    let text = sec(&ef, ".text");
    let text_idx = ef.sections.iter().position(|s| s.name == ".text").unwrap();
    assert_eq!(ef.relocs.len(), 1);
    let r = &ef.relocs[0];
    assert!(!r.rela, "ELF32 object must use REL relocations");
    assert_eq!(r.addend, 0, "REL reader reports addend 0; addend lives in field");
    assert_eq!((r.section, r.offset, r.ty, r.sym), (text_idx, 1, 2, 5));
    // Addend -4 was patched into the target field at offset 1.
    let field = u32::from_le_bytes([text.data[1], text.data[2], text.data[3], text.data[4]]);
    assert_eq!(field as i32, -4);
    let sym = |name: &str| ef.symbols.iter().find(|s| s.name == name).unwrap();
    assert_eq!(sym("func").shndx, 1);
    assert_eq!(sym("abs_sym").value, 0x1234);
}

#[test]
fn elf_write_with_few_symbols_roundtrips() {
    let mut obj = ObjectFile::default();
    obj.sections.push(ObjSection::progbits(".text", SHF_ALLOC | SHF_EXECINSTR, 1, vec![0xc3]));
    obj.symbols.push(ObjSymbol::new("_start", STB_GLOBAL, STT_FUNC, Shndx::Index(0), 0, 1));
    let bytes = write_object(&obj, 62, true);
    let ef = parse_elf(&bytes).expect("parse_elf");
    assert_eq!(ef.symbols.len(), 1);
    assert_eq!(ef.symbols[0].name, "_start");
    assert_eq!(ef.symbols[0].shndx, 1);
    assert_eq!(sec(&ef, ".text").data, vec![0xc3]);
}

#[test]
fn archive_roundtrip_with_long_names_and_symbol_index() {
    let o1 = write_object(&sample_object(true), 62, true);
    let mut o2 = ObjectFile::default();
    o2.sections.push(ObjSection::progbits(".text", SHF_ALLOC | SHF_EXECINSTR, 1, vec![0xc3]));
    o2.symbols.push(ObjSymbol::new("beta_symbol", STB_GLOBAL, STT_FUNC, Shndx::Index(0), 0, 1));
    let o2 = write_object(&o2, 62, true);
    let members = vec![
        ("a.o".to_string(), o1.clone()),
        ("a_rather_long_member_name.o".to_string(), o2.clone()),
    ];
    let ar = write_ar(&members);
    let parsed = parse_ar(&ar).expect("parse_ar");
    assert_eq!(parsed.len(), 2);
    assert_eq!(parsed[0].name, "a.o");
    assert_eq!(parsed[0].data, o1);
    assert_eq!(parsed[1].name, "a_rather_long_member_name.o");
    assert_eq!(parsed[1].data, o2);
    assert!(parse_ar(b"!<arch>\n").unwrap().is_empty());
}

#[test]
fn parse_elf_rejects_malformed_input() {
    assert!(parse_elf(&[]).is_err());
    assert!(parse_elf(b"not an elf").is_err());
    let bytes = write_object(&sample_object(true), 62, true);
    assert!(parse_elf(&bytes[..20]).is_err());
    let mut bad_machine = bytes.clone();
    // Corrupt the section header offset field (e_shoff at byte 40 in ELF64).
    bad_machine[40..48].copy_from_slice(&u64::MAX.to_le_bytes());
    assert!(parse_elf(&bad_machine).is_err());
}

#[test]
fn parse_ar_rejects_malformed_input() {
    assert!(parse_ar(b"nope").is_err());
    // Header terminator must be "`\n".
    let mut hdr = vec![b' '; 60];
    hdr[..4].copy_from_slice(b"a.o/");
    hdr[48..50].copy_from_slice(b"0 ");
    let mut bad = b"!<arch>\n".to_vec();
    bad.extend_from_slice(&hdr);
    assert!(parse_ar(&bad).is_err());
    // Declared size exceeds available data.
    let mut hdr2 = hdr.clone();
    hdr2[58] = b'`';
    hdr2[59] = b'\n';
    hdr2[48..58].copy_from_slice(b"12345     ");
    let mut bad2 = b"!<arch>\n".to_vec();
    bad2.extend_from_slice(&hdr2);
    assert!(parse_ar(&bad2).is_err());
}

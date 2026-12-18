use super::*;
fn obj(text: &str, arch: Arch) -> crate::elf::ElfFile {
    let bytes = assemble_text(text, arch, "t.s").expect("assemble_text failed");
    crate::elf::parse_elf(&bytes).expect("parse_elf failed")
}
fn sec<'a>(f: &'a crate::elf::ElfFile, name: &str) -> &'a crate::elf::ElfSection {
    f.sections.iter().find(|s| s.name == name).unwrap_or_else(|| panic!("no section {}", name))
}
fn sym<'a>(f: &'a crate::elf::ElfFile, name: &str) -> &'a crate::elf::ElfSymbol {
    f.symbols.iter().find(|s| s.name == name).unwrap_or_else(|| panic!("no symbol {}", name))
}

#[test]
fn simple_text() {
    let f = obj(".text\n.globl foo\n.type foo,@function\nfoo:\n\tmov $42, %eax\n\tret\n", Arch::X86_64);
    assert_eq!(f.machine, 62);
    assert_eq!(sec(&f, ".text").data, vec![0xb8, 42, 0, 0, 0, 0xc3]);
    let s = sym(&f, "foo");
    assert_eq!(s.value, 0);
    assert_eq!(s.ty(), STT_FUNC);
    assert!(f.relocs.is_empty());
}

#[test]
fn jmp_same_section_resolves() {
    let f = obj(".text\nfoo:\n\tnop\n\tjmp foo\n", Arch::X86_64);
    assert_eq!(sec(&f, ".text").data, vec![0x90, 0xe9, 0xfa, 0xff, 0xff, 0xff]);
    assert!(f.relocs.is_empty());
}

#[test]
fn call_external_plt_reloc() {
    let f = obj(".text\n\tcall ext@PLT\n", Arch::X86_64);
    assert_eq!(sec(&f, ".text").data, vec![0xe8, 0, 0, 0, 0]);
    assert_eq!(f.relocs.len(), 1);
    let r = &f.relocs[0];
    assert_eq!(r.ty, 4);
    assert_eq!(r.addend, -4);
    assert_eq!(f.symbols[r.sym].name, "ext");
}

#[test]
fn structured_mov_immediates() {
    let mut prog = AsmProgram::default();
    prog.machine = 62; prog.is64 = true;
    prog.items = vec![
        AsmItem::Section { name: ".text".into(), flags: 0, entsize: 0 },
        AsmItem::Instr(Insn::sized("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Imm(5)])),
        AsmItem::Instr(Insn::new("movabs", vec![Operand::Reg(Reg::RCX), Operand::Imm(-1)])),
    ];
    let (o, _i) = assemble_to_object(&prog, Arch::X86_64).unwrap();
    let expect: Vec<u8> = vec![0x48, 0xc7, 0xc0, 5, 0, 0, 0, 0x48, 0xb9, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff];
    assert_eq!(o.sections[0].data, expect);
}

#[test]
fn lea_rip_external() {
    let f = obj(".text\n\tlea foo(%rip), %rax\n", Arch::X86_64);
    assert_eq!(sec(&f, ".text").data, vec![0x48, 0x8d, 0x05, 0, 0, 0, 0]);
    assert_eq!(f.relocs.len(), 1);
    assert_eq!(f.relocs[0].ty, 2);
    assert_eq!(f.relocs[0].addend, -4);
}

#[test]
fn data_relocs() {
    let f = obj(".text\n.globl foo\nfoo:\n\tret\n.data\n\t.quad ext\n\t.long foo - .\n", Arch::X86_64);
    let d = sec(&f, ".data");
    assert_eq!(d.data.len(), 12);
    assert_eq!(f.relocs.len(), 2);
    let r0 = f.relocs.iter().find(|r| r.offset == 0).unwrap();
    assert_eq!(r0.ty, 1);
    assert_eq!(f.symbols[r0.sym].name, "ext");
    let r1 = f.relocs.iter().find(|r| r.offset == 8).unwrap();
    assert_eq!(r1.ty, 2);
    assert_eq!(r1.addend, 0);
}

#[test]
fn rept_and_numeric_labels() {
    let f = obj(".text\n1:\n.rept 2\n\tnop\n.endr\n\tjmp 1b\n", Arch::X86_64);
    // nop nop jmp->0 : jmp at 2, rel = 0 - 7 = -7
    assert_eq!(sec(&f, ".text").data, vec![0x90, 0x90, 0xe9, 0xf9, 0xff, 0xff, 0xff]);
}

#[test]
fn i686_basics_and_rel_patch() {
    let f = obj(".text\n\tmov $1, %eax\n\tpush %ebp\n\tmov %esp, %ebp\n\tpop %ebp\n\tret\n", Arch::I686);
    assert_eq!(f.machine, 3);
    assert!(!f.is64);
    assert_eq!(sec(&f, ".text").data, vec![0xb8, 1, 0, 0, 0, 0x55, 0x89, 0xe5, 0x5d, 0xc3]);
    let g = obj(".text\n\tcall ext\n", Arch::I686);
    // REL: elf writer patches addend (-4) into the field
    assert_eq!(sec(&g, ".text").data, vec![0xe8, 0xfc, 0xff, 0xff, 0xff]);
    assert_eq!(g.relocs.len(), 1);
    assert_eq!(g.relocs[0].ty, 2);
}

#[test]
fn common_symbol() {
    let f = obj(".bss\n.comm buf, 16, 8\n", Arch::X86_64);
    let s = sym(&f, "buf");
    assert_eq!(s.shndx, 0xfff2);
    assert_eq!(s.value, 8);
    assert_eq!(s.size, 16);
}

#[test]
fn sse_scalar() {
    let f = obj(".text\n\tmovss .LC0(%rip), %xmm0\n\taddss %xmm1, %xmm0\n", Arch::X86_64);
    let d = &sec(&f, ".text").data;
    assert_eq!(&d[..3], &[0xf3, 0x0f, 0x10]);
    assert_eq!(&d[d.len() - 3..], &[0xf3, 0x0f, 0x58, 0xc1][1..]);
    assert_eq!(f.relocs.len(), 1);
}

#[test]
fn unknown_instruction_errors() {
    let e = assemble_text(".text\n\tfrobnicate %rax\n", Arch::X86_64, "t.s").unwrap_err();
    assert!(e.contains("unsupported instruction 'frobnicate'"), "err: {}", e);
}

#[test]
fn emit_roundtrip() {
    let mut prog = AsmProgram::default();
    prog.machine = 62; prog.is64 = true;
    prog.symbols = vec![AsmSymbol { name: "ext".into(), section: None, bind: STB_GLOBAL, ty: STT_NOTYPE, abs: None,
                                    weak: false, size: 0, common_align: None, alias: None, hidden: false }];
    prog.items = vec![
        AsmItem::Section { name: ".text".into(), flags: 0, entsize: 0 },
        AsmItem::Label("start".into()),
        AsmItem::Instr(Insn::sized("mov", 8, vec![Operand::Mem(Mem { base: Some(Reg::RIP), index: None, scale: 0, disp: 0,
            sym: Some(("ext".into(), 0)), hint: RelocHint::PcRel, seg: 0 }), Operand::Reg(Reg::RAX)])),
        AsmItem::Instr(Insn::new("call", vec![Operand::Sym("ext".into(), 0, RelocHint::Plt)])),
        AsmItem::Instr(Insn::new("ret", vec![])),
    ];
    let orig = assemble(&prog, Arch::X86_64).unwrap();
    let text = emit_asm_text(&prog);
    let again = assemble_text(&text, Arch::X86_64, "rt.s").unwrap();
    let fo = crate::elf::parse_elf(&orig).unwrap();
    let fa = crate::elf::parse_elf(&again).unwrap();
    assert_eq!(sec(&fo, ".text").data, sec(&fa, ".text").data);
    assert_eq!(fo.relocs.len(), fa.relocs.len());
}

#[test]
fn macro_expansion() {
    let f = obj(".macro INCR reg\n\tincq \\reg\n.endm\n.text\n\tmov $0, %rax\n\tINCR %rax\n\tINCR %rax\n", Arch::X86_64);
    // mov $0,%rax (48 c7 c0 0) incq %rax (48 ff c0) x2
    assert_eq!(sec(&f, ".text").data.len(), 7 + 3 + 3);
}

#[test]
fn conditional_and_set() {
    let f = obj(".set VAL, 7\n.text\n.if VAL\n\tmov $VAL, %eax\n.else\n\tmov $9, %eax\n.endif\n", Arch::X86_64);
    assert_eq!(sec(&f, ".text").data, vec![0xb8, 7, 0, 0, 0]);
}

#[test]
fn opcode_extended_regs_use_rex_b() {
    let f = obj(".text\n\tpushq %r8\n\tpopq %r15\n\tmovabs $0x1122334455667788, %r9\n\txchgq %rax, %r10\n", Arch::X86_64);
    let d = &sec(&f, ".text").data;
    assert_eq!(&d[0..2], &[0x41, 0x50]);
    assert_eq!(&d[2..4], &[0x41, 0x5f]);
    assert_eq!(&d[4..6], &[0x49, 0xb9]);
    assert_eq!(&d[14..16], &[0x49, 0x92]);
}

#[test]
fn movzx_signextend_sil_and_high_bytes() {
    let f = obj(".text\n\tmovzbl %sil, %ecx\n\tmovzbl %ah, %ecx\n\tmovsbl %dil, %ecx\n\tmovsbq %r9b, %r10\n", Arch::X86_64);
    let d = &sec(&f, ".text").data;
    assert_eq!(&d[0..4], &[0x40, 0x0f, 0xb6, 0xce]);
    assert_eq!(&d[4..7], &[0x0f, 0xb6, 0xcc]);
    assert_eq!(&d[7..11], &[0x40, 0x0f, 0xbe, 0xcf]);
    assert_eq!(&d[11..15], &[0x4d, 0x0f, 0xbe, 0xd1]);
}

#[test]
fn iretq_has_rex_w() {
    let f = obj(".text\n\tiretq\n\tiret\n\tsysretq\n", Arch::X86_64);
    let d = &sec(&f, ".text").data;
    assert_eq!(&d[0..2], &[0x48, 0xcf]);
    assert_eq!(d[2], 0xcf);
    assert_eq!(&d[3..6], &[0x48, 0x0f, 0x07]);
}

#[test]
fn x87_sub_div_direction_encodings() {
    // Bytes verified against GNU as for the same AT&T mnemonics.
    let f = obj(".text\n\
        \tfsubp %st, %st(1)\n\
        \tfsubrp %st, %st(1)\n\
        \tfdivp %st, %st(1)\n\
        \tfdivrp %st, %st(1)\n\
        \tfsubp %st(1)\n\
        \tfsubrp %st(1)\n\
        \tfdivp %st(1)\n\
        \tfdivrp %st(1)\n", Arch::X86_64);
    let d = &sec(&f, ".text").data;
    assert_eq!(d, &[
        0xde, 0xe1, 0xde, 0xe9, 0xde, 0xf1, 0xde, 0xf9,
        0xde, 0xe1, 0xde, 0xe9, 0xde, 0xf1, 0xde, 0xf9,
    ]);
}

#[test]
fn vex_moves_match_gas() {
    let f = obj(".text\n\
        \tvmovdqa %xmm0, %xmm1\n\
        \tvmovdqa (%rax), %xmm2\n\
        \tvmovdqa %xmm3, (%rax)\n\
        \tvmovdqa (%r8), %xmm9\n\
        \tvmovdqa %xmm10, 8(%r9,%r10,1)\n\
        \tvmovdqu (%rax), %xmm1\n\
        \tvmovdqu %xmm1, (%rax)\n\
        \tvmovdqu (%r12), %xmm15\n\
        \tvmovaps %xmm0, %xmm1\n\
        \tvmovaps (%rax), %xmm2\n\
        \tvmovaps %xmm3, (%rax)\n\
        \tvmovapd %xmm0, %xmm1\n\
        \tvmovups %xmm0, %xmm1\n\
        \tvmovupd %xmm0, %xmm1\n\
        \tvmovdqa %ymm0, %ymm1\n\
        \tvmovdqa (%rax), %ymm2\n\
        \tvmovdqa %ymm3, (%rax)\n\
        \tvmovdqu (%r8), %ymm9\n\
        \tvmovdqu %ymm10, 8(%r9,%r10,1)\n\
        \tvmovaps %ymm0, %ymm1\n\
        \tvmovss (%rax), %xmm1\n\
        \tvmovss %xmm1, (%rax)\n\
        \tvmovsd (%rax), %xmm1\n\
        \tvmovsd %xmm1, (%rax)\n", Arch::X86_64);
    let expected: &[u8] = &[
        0xc5, 0xf9, 0x6f, 0xc8,
        0xc5, 0xf9, 0x6f, 0x10,
        0xc5, 0xf9, 0x7f, 0x18,
        0xc4, 0x41, 0x79, 0x6f, 0x08,
        0xc4, 0x01, 0x79, 0x7f, 0x54, 0x11, 0x08,
        0xc5, 0xfa, 0x6f, 0x08,
        0xc5, 0xfa, 0x7f, 0x08,
        0xc4, 0x41, 0x7a, 0x6f, 0x3c, 0x24,
        0xc5, 0xf8, 0x28, 0xc8,
        0xc5, 0xf8, 0x28, 0x10,
        0xc5, 0xf8, 0x29, 0x18,
        0xc5, 0xf9, 0x28, 0xc8,
        0xc5, 0xf8, 0x10, 0xc8,
        0xc5, 0xf9, 0x10, 0xc8,
        0xc5, 0xfd, 0x6f, 0xc8,
        0xc5, 0xfd, 0x6f, 0x10,
        0xc5, 0xfd, 0x7f, 0x18,
        0xc4, 0x41, 0x7e, 0x6f, 0x08,
        0xc4, 0x01, 0x7e, 0x7f, 0x54, 0x11, 0x08,
        0xc5, 0xfc, 0x28, 0xc8,
        0xc5, 0xfa, 0x10, 0x08,
        0xc5, 0xfa, 0x11, 0x08,
        0xc5, 0xfb, 0x10, 0x08,
        0xc5, 0xfb, 0x11, 0x08,
    ];
    assert_eq!(sec(&f, ".text").data, expected);
}

#[test]
fn bmi2_shifts_match_gas() {
    let f = obj(".text\n\
        \tshrxq %rsi, %rdi, %rax\n\
        \tshrxl %esi, %edi, %eax\n\
        \tshlxq %rsi, %rdi, %rax\n\
        \tshlxl %esi, %edi, %eax\n\
        \tsarxq %rsi, %rdi, %rax\n\
        \tsarxl %esi, %edi, %eax\n\
        \tshrxq %r14, 8(%r12,%r13,4), %r15\n\
        \tshlxq %r8, (%rax), %r9\n", Arch::X86_64);
    let expected: &[u8] = &[
        0xc4, 0xe2, 0xcb, 0xf7, 0xc7,
        0xc4, 0xe2, 0x4b, 0xf7, 0xc7,
        0xc4, 0xe2, 0xc9, 0xf7, 0xc7,
        0xc4, 0xe2, 0x49, 0xf7, 0xc7,
        0xc4, 0xe2, 0xca, 0xf7, 0xc7,
        0xc4, 0xe2, 0x4a, 0xf7, 0xc7,
        0xc4, 0x02, 0x8b, 0xf7, 0x7c, 0xac, 0x08,
        0xc4, 0x62, 0xb9, 0xf7, 0x08,
    ];
    assert_eq!(sec(&f, ".text").data, expected);
}

#[test]
fn fill_rept_absolute_stride() {
    let f = obj(".text\ntable:\ni = 0\n.rept 3\n\tpushq $i\n\tjmp common\ni = i + 1\n\t.fill table + i*9 - ., 1, 0xcc\n.endr\ncommon:\n\tret\n", Arch::X86_64);
    let d = &sec(&f, ".text").data;
    assert_eq!(d.len(), 27 + 1);
    assert_eq!(d[0], 0x6a);
    assert_eq!(d[1], 0x00);
    assert_eq!(&d[7..9], &[0xcc, 0xcc]);
    assert_eq!(d[9], 0x6a);
    assert_eq!(d[10], 0x01);
    assert_eq!(&d[16..18], &[0xcc, 0xcc]);
    assert_eq!(d[18], 0x6a);
    assert_eq!(d[19], 0x02);
    assert_eq!(&d[25..27], &[0xcc, 0xcc]);
}


#[test]
fn alias_inherits_target_function_size() {
    let mut prog = AsmProgram::default();
    prog.machine = 62;
    prog.is64 = true;
    let mk = |name: &str, bind: u8, alias: Option<&str>, size: u64| AsmSymbol {
        name: name.into(), section: Some(".text".into()), bind, ty: STT_FUNC,
        weak: bind == STB_WEAK, size, common_align: None,
        alias: alias.map(|s| s.to_string()), hidden: false, abs: None,
    };
    prog.symbols = vec![
        mk("alias2", STB_WEAK, Some("alias1"), 0),
        mk("alias1", STB_GLOBAL, Some("target"), 0),
        mk("target", STB_GLOBAL, None, 0),
        mk("explicit", STB_GLOBAL, Some("target"), 5),
    ];
    prog.items = vec![
        AsmItem::Section { name: ".text".into(), flags: 0x2 | 0x4, entsize: 0 },
        AsmItem::Label("target".into()),
        AsmItem::Bytes(vec![0x90, 0xc3]),
        AsmItem::SymbolSize { name: "target".into(), size: -1 },
    ];
    let bytes = assemble(&prog, Arch::X86_64).unwrap();
    let f = crate::elf::parse_elf(&bytes).unwrap();
    assert_eq!(sym(&f, "target").size, 2);
    assert_eq!(sym(&f, "alias1").size, 2);
    assert_eq!(sym(&f, "alias2").size, 2);
    assert_eq!(sym(&f, "alias2").value, sym(&f, "target").value);
    assert_eq!(sym(&f, "explicit").size, 5);
}

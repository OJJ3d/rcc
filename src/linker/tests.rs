use super::*;
use crate::asm::assemble_text;
use crate::elf::{write_ar, ElfFile};
use crate::target::Arch;

fn obj(src: &str) -> Vec<u8> {
    assemble_text(src, Arch::X86_64, "test.s").expect("assemble_text")
}

fn opts() -> LinkOpts {
    LinkOpts { entry: "_start".to_string(), ..Default::default() }
}

fn linked(bytes: &[u8]) -> ElfFile {
    crate::elf::parse_elf(bytes).expect("parse linked ELF")
}

fn at_addr<'a>(ef: &'a ElfFile, addr: u64) -> &'a [u8] {
    let s = ef
        .sections
        .iter()
        .find(|s| !s.data.is_empty() && addr >= s.addr && addr < s.addr + s.data.len() as u64)
        .unwrap_or_else(|| panic!("no section data covers address {:#x}", addr));
    &s.data[(addr - s.addr) as usize..]
}

fn sym_addr(ef: &ElfFile, name: &str) -> u64 {
    ef.symbols
        .iter()
        .find(|s| s.name == name)
        .unwrap_or_else(|| panic!("missing symbol {}", name))
        .value
}

const START_RET: &str = ".text\n.globl _start\n.type _start,@function\n_start:\n\txorl %eax, %eax\n\tret\n";

#[test]
fn static_link_builds_executable_with_entry_point() {
    let out = link(&[obj(START_RET)], &[], &[], &opts()).expect("link");
    let ef = linked(&out);
    assert_eq!(ef.ty, 2, "ET_EXEC");
    assert_eq!(ef.machine, 62);
    let start = sym_addr(&ef, "_start");
    assert_eq!(ef.entry, start);
    assert!(ef.phdrs.iter().any(|p| p.0 == 1), "expected a PT_LOAD program header");
    assert!(at_addr(&ef, start).starts_with(&[0x31, 0xc0, 0xc3]), "text at _start: {:02x?}", at_addr(&ef, start));
}

#[test]
fn cross_object_call_relocation_is_patched() {
    let a = obj(".text\n.globl _start\n_start:\n\tcall foo\n\tret\n");
    let b = obj(".text\n.globl foo\nfoo:\n\txorl %eax, %eax\n\tret\n");
    let out = link(&[a, b], &[], &[], &opts()).expect("link");
    let ef = linked(&out);
    let start = sym_addr(&ef, "_start");
    let foo = sym_addr(&ef, "foo");
    let call_bytes = at_addr(&ef, start);
    assert_eq!(call_bytes[0], 0xe8, "expected rel32 call at _start");
    let disp = i32::from_le_bytes([call_bytes[1], call_bytes[2], call_bytes[3], call_bytes[4]]) as i64;
    let target = start as i64 + 5 + disp;
    assert_eq!(target, foo as i64, "call should target foo symbol");
    assert!(at_addr(&ef, foo).starts_with(&[0x31, 0xc0, 0xc3]));
}

#[test]
fn undefined_symbol_error_names_the_symbol() {
    let a = obj(".text\n.globl _start\n_start:\n\tcall missing_sym\n\tret\n");
    let err = link(&[a], &[], &[], &opts()).unwrap_err();
    assert!(err.contains("missing_sym"), "unexpected error: {}", err);
    assert!(err.contains("undefined"), "unexpected error: {}", err);
}

#[test]
fn strong_duplicate_definition_is_reported() {
    let a = obj(START_RET);
    let b = obj(START_RET);
    let err = link(&[a, b], &[], &[], &opts()).unwrap_err();
    assert!(err.contains("multiple definition"), "unexpected error: {}", err);
    assert!(err.contains("_start"), "unexpected error: {}", err);
}

#[test]
fn weak_definition_yields_to_strong_definition() {
    let weak = obj(".text\n.weak foo\nfoo:\n\tnop\n\tret\n");
    let strong = obj(".text\n.globl _start\n.globl foo\n_start:\n\tcall foo\n\tret\nfoo:\n\txorl %eax, %eax\n\tret\n");
    let out = link(&[weak, strong], &[], &[], &opts()).expect("link");
    let ef = linked(&out);
    let foo = sym_addr(&ef, "foo");
    assert!(
        at_addr(&ef, foo).starts_with(&[0x31, 0xc0, 0xc3]),
        "strong foo should win, got {:02x?}",
        at_addr(&ef, foo)
    );
}

#[test]
fn archive_member_is_pulled_to_resolve_undefined_symbol() {
    let main = obj(".text\n.globl _start\n_start:\n\tcall helper\n\tret\n");
    let helper = obj(".text\n.globl helper\nhelper:\n\txorl %eax, %eax\n\tret\n");
    let ar = write_ar(&[("helper.o".to_string(), helper)]);
    let out = link(&[main], &[ar], &[], &opts()).expect("link with archive");
    let ef = linked(&out);
    assert!(ef.symbols.iter().any(|s| s.name == "helper" && s.shndx != 0));
    let start = sym_addr(&ef, "_start");
    let h = sym_addr(&ef, "helper");
    let call_bytes = at_addr(&ef, start);
    let disp = i32::from_le_bytes([call_bytes[1], call_bytes[2], call_bytes[3], call_bytes[4]]) as i64;
    assert_eq!(start as i64 + 5 + disp, h as i64);
}

#[test]
fn missing_entry_symbol_is_reported() {
    let a = obj(".text\n.globl foo\nfoo:\n\tret\n");
    let err = link(&[a], &[], &[], &opts()).unwrap_err();
    assert!(err.contains("cannot find entry symbol `_start`"), "unexpected error: {}", err);
}

#[test]
fn gc_sections_drops_unreachable_function_section() {
    let a = obj(
        ".section .text.start,\"ax\",@progbits\n.globl _start\n_start:\n\txorl %eax, %eax\n\tret\n\
         .section .text.unused,\"ax\",@progbits\n.globl unused_fn\nunused_fn:\n\tnop\n\tret\n",
    );
    let lopts = LinkOpts { entry: "_start".to_string(), gc_sections: true, ..Default::default() };
    let out = link(&[a], &[], &[], &lopts).expect("link gc");
    let ef = linked(&out);
    assert!(
        !ef.sections.iter().any(|s| s.name == ".text.unused"),
        "unreachable section kept: {:?}",
        ef.sections.iter().map(|s| &s.name).collect::<Vec<_>>()
    );
    assert!(ef.symbols.iter().any(|s| s.name == "_start"));
}

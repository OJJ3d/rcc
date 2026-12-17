//! Architecture dispatch for code generation and assembly.
//! x86 backends keep using the existing `asm::AsmProgram` pipeline; AArch64
//! and RISC-V own self-contained program/encoder types in their modules.

use crate::ast::{DataModel, StructTable};
use crate::codegen::CodeGenOpts;
use crate::ir::IrModule;
use crate::target::{Arch, TargetInfo};

pub enum Program {
    X86(crate::asm::AsmProgram),
    Aarch64(crate::aarch64::Program),
    Riscv64(crate::riscv64::Program),
}

pub fn compile_module(
    ir: &IrModule,
    tgt: &TargetInfo,
    structs: &StructTable,
    model: &DataModel,
    opts: &CodeGenOpts,
) -> Result<Program, String> {
    match tgt.arch {
        Arch::X86_64 | Arch::I686 | Arch::X86_16 => Ok(Program::X86(
            crate::codegen::compile_module(ir, tgt, structs, model, *opts)?,
        )),
        Arch::Aarch64 => Ok(Program::Aarch64(crate::aarch64::compile_module(
            ir, tgt, structs, model, opts,
        )?)),
        Arch::Riscv64 => Ok(Program::Riscv64(crate::riscv64::compile_module(
            ir, tgt, structs, model, opts,
        )?)),
    }
}

impl Program {
    pub fn emit_text(&self) -> String {
        match self {
            Program::X86(p) => crate::asm::emit_asm_text(p),
            Program::Aarch64(p) => p.emit_text(),
            Program::Riscv64(p) => p.emit_text(),
        }
    }

    pub fn peephole(&mut self, arch: Arch) {
        if let Program::X86(p) = self {
            crate::opt::peephole(p, arch);
        }
    }

    pub fn assemble_object(
        &self,
        tgt: &TargetInfo,
        debug: bool,
        comp_dir: &str,
        cu_name: &str,
        file_names: &[String],
    ) -> Result<Vec<u8>, String> {
        match self {
            Program::X86(p) => {
                if debug {
                    let (mut obj, info) = crate::asm::assemble_to_object(p, tgt.arch)?;
                    crate::dwarf::build_debug_sections(
                        &mut obj,
                        &info,
                        p,
                        file_names,
                        &crate::dwarf::DwarfOpts {
                            comp_dir: comp_dir.to_string(),
                            cu_name: cu_name.to_string(),
                            is64: tgt.is64(),
                        },
                    )?;
                    Ok(crate::elf::write_object(&obj, tgt.elf_machine, tgt.is64()))
                } else {
                    crate::asm::assemble(p, tgt.arch)
                }
            }
            Program::Aarch64(p) => {
                p.assemble_object(tgt, debug, comp_dir, cu_name, file_names)
            }
            Program::Riscv64(p) => {
                p.assemble_object(tgt, debug, comp_dir, cu_name, file_names)
            }
        }
    }
}

pub fn assemble_text(text: &str, tgt: &TargetInfo, display: &str) -> Result<Vec<u8>, String> {
    match tgt.arch {
        Arch::X86_64 | Arch::I686 | Arch::X86_16 => {
            crate::asm::assemble_text(text, tgt.arch, display)
        }
        Arch::Aarch64 => crate::aarch64::assemble_text(text, display),
        Arch::Riscv64 => crate::riscv64::assemble_text_for(text, display, tgt),
    }
}

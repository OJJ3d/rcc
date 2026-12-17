//! RISC-V 64 backend: SSA IR -> GNU assembly text -> integrated ELF64 object.

pub mod abi;
pub mod asm;
pub mod codegen;
pub mod insn;
pub mod isa;

use crate::ast::{DataModel, StructTable};
use crate::codegen::CodeGenOpts;
use crate::ir::IrModule;
use crate::target::TargetInfo;

pub struct Program {
    text: String,
}

pub fn compile_module(
    ir: &IrModule,
    tgt: &TargetInfo,
    structs: &StructTable,
    model: &DataModel,
    opts: &CodeGenOpts,
) -> Result<Program, String> {
    let text = codegen::compile(ir, tgt, structs, model, opts)?;
    Ok(Program { text })
}

impl Program {
    pub fn emit_text(&self) -> String {
        self.text.clone()
    }

    pub fn assemble_object(
        &self,
        _tgt: &TargetInfo,
        _debug: bool,
        _comp_dir: &str,
        _cu_name: &str,
        _file_names: &[String],
    ) -> Result<Vec<u8>, String> {
        asm::assemble_text(&self.text, "<rcc-generated>")
    }
}

pub fn assemble_text(text: &str, display: &str) -> Result<Vec<u8>, String> {
    asm::assemble_text(text, display)
}

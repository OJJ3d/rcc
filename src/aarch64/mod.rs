//! AArch64 backend (developer entry point).
//!
//! Contract consumed by `backend.rs` and the driver:
//! - `compile_module(ir, tgt, structs, model, opts) -> Result<Program, String>`
//! - `Program::emit_text(&self) -> String` (`-S` GNU assembly text)
//! - `Program::assemble_object(&self, tgt, debug, comp_dir, cu_name, file_names) -> Result<Vec<u8>, String>`
//!   (ELF64 object bytes for `-c`; may ignore DWARF debug info initially)
//! - `assemble_text(text, display) -> Result<Vec<u8>, String>` (`.s`/`.S` input)

pub mod asm;
pub mod encode;

use crate::ast::{DataModel, StructTable};
use crate::codegen::CodeGenOpts;
use crate::ir::IrModule;
use crate::target::TargetInfo;

pub struct Program;

pub fn compile_module(
    _ir: &IrModule,
    _tgt: &TargetInfo,
    _structs: &StructTable,
    _model: &DataModel,
    _opts: &CodeGenOpts,
) -> Result<Program, String> {
    Err("rcc: error: aarch64 backend not implemented yet".to_string())
}

impl Program {
    pub fn emit_text(&self) -> String {
        String::new()
    }

    pub fn assemble_object(
        &self,
        _tgt: &TargetInfo,
        _debug: bool,
        _comp_dir: &str,
        _cu_name: &str,
        _file_names: &[String],
    ) -> Result<Vec<u8>, String> {
        Err("rcc: error: aarch64 backend not implemented yet".to_string())
    }
}

pub fn assemble_text(text: &str, display: &str) -> Result<Vec<u8>, String> {
    asm::assemble_text(text, display)
}

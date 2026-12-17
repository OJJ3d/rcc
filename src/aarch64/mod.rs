//! AArch64 backend.
//!
//! Contract consumed by `backend.rs` and the driver:
//! - `compile_module(ir, tgt, structs, model, opts) -> Result<Program, String>`
//! - `Program::emit_text(&self) -> String` (`-S` GNU assembly text)
//! - `Program::assemble_object(&self, tgt, debug, comp_dir, cu_name, file_names) -> Result<Vec<u8>, String>`
//!   (ELF64 object bytes for `-c`; debug info not emitted yet)
//! - `assemble_text(text, display) -> Result<Vec<u8>, String>` (`.s`/`.S` input)

pub mod asm;
pub mod codegen;
pub mod encode;
pub mod sysregs;

use crate::ast::{DataModel, StructTable};
use crate::codegen::CodeGenOpts;
use crate::ir::IrModule;
use crate::target::TargetInfo;

pub struct Program {
    pub text: String,
}

pub fn compile_module(
    ir: &IrModule,
    tgt: &TargetInfo,
    structs: &StructTable,
    model: &DataModel,
    opts: &CodeGenOpts,
) -> Result<Program, String> {
    let _t = std::time::Instant::now();
    let text = codegen::compile(ir, tgt, structs, model, opts)?;
    if std::env::var_os("RCC_A64_TIMING").is_some() {
        eprintln!("[a64 timing] codegen: {:?}", _t.elapsed());
    }
    Ok(Program { text })
}

impl Program {
    pub fn emit_text(&self) -> String {
        self.text.clone()
    }

    pub fn assemble_object(
        &self,
        _tgt: &TargetInfo,
        debug: bool,
        comp_dir: &str,
        cu_name: &str,
        _file_names: &[String],
    ) -> Result<Vec<u8>, String> {
        let _ = (debug, comp_dir);
        asm::assemble_text(&self.text, cu_name)
    }
}

pub fn assemble_text(text: &str, display: &str) -> Result<Vec<u8>, String> {
    asm::assemble_text(text, display)
}

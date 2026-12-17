use crate::ast::{DataModel, StructTable};
use crate::codegen::CodeGenOpts;
use crate::ir::IrModule;
use crate::target::TargetInfo;
pub struct Program;
pub fn compile_module(_ir: &IrModule, _tgt: &TargetInfo, _structs: &StructTable, _model: &DataModel, _opts: &CodeGenOpts) -> Result<Program, String> {
    Err("rcc: error: riscv64 backend not implemented yet".to_string())
}
impl Program {
    pub fn emit_text(&self) -> String { String::new() }
    pub fn assemble_object(&self, _tgt: &TargetInfo, _debug: bool, _comp_dir: &str, _cu_name: &str, _file_names: &[String]) -> Result<Vec<u8>, String> {
        Err("rcc: error: riscv64 backend not implemented yet".to_string())
    }
}
pub fn assemble_text(_text: &str, _display: &str) -> Result<Vec<u8>, String> {
    Err("rcc: error: riscv64 assembler not implemented yet".to_string())
}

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
    eflags: u32,
}

pub fn compile_module(
    ir: &IrModule,
    tgt: &TargetInfo,
    structs: &StructTable,
    model: &DataModel,
    opts: &CodeGenOpts,
) -> Result<Program, String> {
    let text = codegen::compile(ir, tgt, structs, model, opts)?;
    Ok(Program { text, eflags: tgt.riscv_float_abi as u32 })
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
        asm::assemble_text_with_eflags(&self.text, "<rcc-generated>", self.eflags)
    }
}

pub fn assemble_text(text: &str, display: &str) -> Result<Vec<u8>, String> {
    asm::assemble_text(text, display)
}

pub fn assemble_text_for(text: &str, display: &str, tgt: &TargetInfo) -> Result<Vec<u8>, String> {
    asm::assemble_text_with_eflags(text, display, tgt.riscv_float_abi as u32)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower::{lower, LowerOpts};
    use crate::opt::OptLevel;
    use crate::parser::{parse, ParseOpts};
    use crate::preproc::{preprocess_stdin, PreprocOpts};
    use crate::target::Arch;
    use crate::token::SourceMap;

    fn compile_c(src: &str) -> String {
        let model = DataModel::riscv64();
        let mut map = SourceMap::new();
        let pres = preprocess_stdin(src, &mut map, &PreprocOpts::default())
            .expect("preprocess");
        let tu = parse(
            pres.tokens,
            &map,
            &model,
            ParseOpts { freestanding: false, arch: Arch::Riscv64 },
        )
        .expect("parse");
        let ir = lower(
            &tu,
            &map,
            &model,
            LowerOpts { pic: false, freestanding: false, common: false, arch: Arch::Riscv64 },
        )
        .expect("lower");
        let tgt = TargetInfo::from_triple("riscv64-unknown-linux-gnu").expect("target");
        let opts = CodeGenOpts {
            pic: false,
            pie: false,
            debug: false,
            opt_level: OptLevel::O2,
            stack_protector: false,
            no_red_zone: true,
            no_sse: false,
            function_sections: false,
            data_sections: false,
            regparm: 0,
            stack_boundary: 16,
        };
        compile_module(&ir, &tgt, &tu.structs, &model, &opts)
            .expect("codegen")
            .emit_text()
    }

    #[test]
    fn epilogue_loads_saved_s0_before_restoring_sp() {
        // Regression: restoring sp before loading saved s0 leaves -16(s0)
        // below sp; a timer interrupt in that window overwrites saved s0 with
        // pt_regs PT_CAUSE (0x8000000000000005) and faults on return.
        let text = compile_c(
            "int leaf(int x) { return x + 1; }\n\
             int var(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); return n; }\n",
        );
        let lines: Vec<&str> = text.lines().map(str::trim).filter(|l| !l.is_empty()).collect();
        let ret_positions: Vec<usize> = lines.iter().enumerate()
            .filter(|(_, l)| **l == "ret")
            .map(|(i, _)| i)
            .collect();
        assert!(!ret_positions.is_empty(), "no ret in:\n{text}");
        for ret_i in ret_positions {
            let lo = ret_i.saturating_sub(8);
            let window = &lines[lo..ret_i];
            let ld_ra = window.iter().rposition(|&l| l == "ld ra, -8(s0)").expect("ld ra missing");
            let ld_s0 = window.iter().rposition(|&l| l == "ld t0, -16(s0)").expect("saved s0 load missing");
            let restore_sp = window.iter().rposition(|&l| {
                l == "mv sp, s0" || l.starts_with("addi sp, s0, ") || l.starts_with("add sp, s0, ")
            }).expect("sp restore missing");
            let restore_s0 = window.iter().rposition(|&l| l == "mv s0, t0").expect("s0 restore missing");
            assert!(ld_ra < ld_s0 && ld_s0 < restore_sp && restore_sp < restore_s0,
                "unsafe epilogue order in:\n{text}");
            assert!(!window.iter().any(|&l| l == "ld s0, -16(s0)"),
                "old unsafe epilogue load still present:\n{text}");
        }
        assemble_text(&text, "<epilogue-test>").expect("fixed epilogue must assemble");
    }
}

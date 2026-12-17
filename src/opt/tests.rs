use super::*;
use crate::asm::{AsmItem, AsmProgram, Insn, Operand, Reg};
use crate::ast::{DataModel, Type};
use crate::ir::{Block, BlockId, Instr, InstrKind, IrFunction, IrModule, Terminator, ValueId};
use crate::lower::{lower, LowerOpts};
use crate::parser::{parse, ParseOpts};
use crate::preproc::{preprocess_stdin, PreprocOpts};
use crate::target::Arch;
use crate::token::{SourceMap, Span};

fn optimize_src(src: &str, level: OptLevel) -> IrModule {
    let model = DataModel::x86_64();
    let mut map = SourceMap::new();
    let pres = preprocess_stdin(src, &mut map, &PreprocOpts::default()).expect("preprocess");
    let tu = parse(
        pres.tokens,
        &map,
        &model,
        ParseOpts { freestanding: false, arch: Arch::X86_64 },
    )
    .expect("parse");
    let mut ir = lower(
        &tu,
        &map,
        &model,
        LowerOpts { pic: false, freestanding: false, common: false, arch: Arch::X86_64 },
    )
    .expect("lower");
    optimize(&mut ir, level, &model);
    ir
}

fn all_instrs(m: &IrModule) -> Vec<&Instr> {
    m.functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instrs.iter())
        .collect()
}

fn has_const(m: &IrModule, v: i128) -> bool {
    all_instrs(m).iter().any(|i| matches!(i.kind, InstrKind::ConstInt(x) if x == v))
}

#[test]
fn constant_folds_arithmetic_tree_at_o2() {
    let m = optimize_src("int f(void) { return (2 + 3 * 4) ^ 1; }", OptLevel::O2);
    assert!(has_const(&m, 15), "expected folded constant 15: {:?}", all_instrs(&m));
    assert!(
        !all_instrs(&m).iter().any(|i| matches!(i.kind, InstrKind::BinOp(..))),
        "binary ops should be folded away"
    );
}

#[test]
fn folds_constant_branch_and_drops_dead_return() {
    let m = optimize_src("int f(void) { if (1) return 7; else return 9; }", OptLevel::O2);
    let ins = all_instrs(&m);
    assert!(has_const(&m, 7), "expected taken branch return: {:?}", ins);
    assert!(!has_const(&m, 9), "dead branch constant should be gone: {:?}", ins);
    assert!(
        !m.functions[0].blocks.iter().any(|b| matches!(b.term, Terminator::CondBr { .. })),
        "constant branch should be eliminated"
    );
}

#[test]
fn dead_code_elimination_removes_unused_computation() {
    let m = optimize_src("int f(int x) { int y = x * 3; return 4; }", OptLevel::O2);
    let ins = all_instrs(&m);
    assert!(
        !ins.iter().any(|i| matches!(i.kind, InstrKind::BinOp(crate::ast::BinOp::Mul, ..))),
        "unused multiply should be eliminated: {:?}",
        ins
    );
    assert!(has_const(&m, 4));
}

#[test]
fn mem2reg_promotes_scalar_local_alloca() {
    let m = optimize_src(
        "int f(int a) { int x = a + 1; x = x * 2; return x; }",
        OptLevel::O2,
    );
    let ins = all_instrs(&m);
    assert!(
        !ins.iter().any(|i| matches!(i.kind, InstrKind::Alloca { .. })),
        "promoted local should not keep its alloca: {:?}",
        ins
    );
    assert!(!ins.iter().any(|i| matches!(i.kind, InstrKind::Load { .. } | InstrKind::Store { .. })));
    assert!(ins.iter().any(|i| matches!(i.kind, InstrKind::BinOp(crate::ast::BinOp::Add, ..))));
    assert!(ins.iter().any(|i| matches!(i.kind, InstrKind::BinOp(crate::ast::BinOp::Mul, ..))));
}

#[test]
fn narrow_unsigned_folding_wraps_to_destination_width() {
    let m = optimize_src(
        "unsigned char f(void) { return (unsigned char)(250 + 10); }",
        OptLevel::O2,
    );
    assert!(has_const(&m, 4), "expected wrapped byte 4: {:?}", all_instrs(&m));
    assert!(!has_const(&m, 260), "untruncated value should not remain");
}

#[test]
fn int_to_ptr_constant_fold_preserves_source_signedness() {
    let model = DataModel::x86_64();
    let ptr = Type::ptr(Type::void());
    let fold = |v: i128, src: &Type| -> i128 {
        match fold_cast(crate::ir::CastKind::IntToPtr, &ConstVal::Int(v), src, &ptr, &model) {
            Some(InstrKind::ConstInt(n)) => n,
            other => panic!("expected folded ConstInt, got {other:?}"),
        }
    };
    let i32s = Type::int(32, true);
    let i32u = Type::int(32, false);
    assert_eq!(fold(-1, &i32s), -1, "(void *)-1 must sign-extend to all ones");
    assert_eq!(fold(0x7fff_ffff, &i32s), 0x7fff_ffff);
    assert_eq!(fold(0x8000_0000, &i32u), 0x8000_0000, "unsigned narrow int must zero-extend");
    assert_eq!(fold(-1, &Type::int(8, true)), -1);
    assert_eq!(fold(0xff, &Type::int(8, false)), 0xff);

    let m = optimize_src("void *f(void) { return (void *)-1; }", OptLevel::O2);
    assert!(has_const(&m, -1), "expected sign-extended -1 constant: {:?}", all_instrs(&m));
    assert!(!has_const(&m, 0xffff_ffff), "must not zero-extend int -1 to 0xffffffff");
    assert!(
        !all_instrs(&m)
            .iter()
            .any(|i| matches!(i.kind, InstrKind::Cast(crate::ir::CastKind::IntToPtr, _))),
        "IntToPtr cast should fold away"
    );
    let m = optimize_src("void *f(void) { return (void *)0x80000000u; }", OptLevel::O2);
    assert!(has_const(&m, 0x8000_0000), "expected zero-extended unsigned constant: {:?}", all_instrs(&m));
    assert!(!has_const(&m, -0x8000_0000), "unsigned narrow int must not sign-extend");
}

#[test]
fn prune_unreachable_blocks_even_at_o0() {
    let model = DataModel::x86_64();
    let int_ty = crate::ast::Type::int(32, true);
    let f = IrFunction {
        name: "f".to_string(),
        ty: crate::ast::Type::func(int_ty.clone(), vec![], false),
        params: vec![],
        blocks: vec![
            Block { id: BlockId(0), label: None, instrs: vec![], term: Terminator::Br(BlockId(1)) },
            Block { id: BlockId(1), label: None, instrs: vec![], term: Terminator::Ret(None) },
            Block {
                id: BlockId(2),
                label: None,
                instrs: vec![Instr { id: ValueId(0), kind: InstrKind::ConstInt(99), ty: int_ty, span: Span::dummy() }],
                term: Terminator::Ret(None),
            },
        ],
        is_static: false,
        is_inline: false,
        plain_inline: false,
        noreturn: false,
        section: None,
        weak: false,
        alias: None,
        used: false,
        constructor: false,
        destructor: false,
        ctor_priority: None,
        dtor_priority: None,
    };
    let mut m = IrModule { functions: vec![f], globals: vec![], top_asm: vec![], tls_globals: vec![] };
    optimize(&mut m, OptLevel::O0, &model);
    assert_eq!(m.functions[0].blocks.len(), 2);
    assert!(!has_const(&m, 99));
}

#[test]
fn peephole_removes_noops_and_inverts_conditional_jumps() {
    let mut prog = AsmProgram {
        items: vec![
            AsmItem::Instr(Insn::sized("mov", 8, vec![Operand::Reg(Reg::RAX), Operand::Reg(Reg::RAX)])),
            AsmItem::Instr(Insn::new("push", vec![Operand::Reg(Reg::RBX)])),
            AsmItem::Instr(Insn::new("pop", vec![Operand::Reg(Reg::RBX)])),
            AsmItem::Instr(Insn::new("jmp", vec![Operand::Label("L1".to_string())])),
            AsmItem::Label("L1".to_string()),
            AsmItem::Instr(Insn::new("nop", vec![])),
        ],
        ..Default::default()
    };
    peephole(&mut prog, Arch::X86_64);
    assert_eq!(
        prog.items,
        vec![AsmItem::Label("L1".to_string()), AsmItem::Instr(Insn::new("nop", vec![]))]
    );

    let mut branch = AsmProgram {
        items: vec![
            AsmItem::Instr(Insn::new("je", vec![Operand::Label("L1".to_string())])),
            AsmItem::Instr(Insn::new("jmp", vec![Operand::Label("L2".to_string())])),
            AsmItem::Label("L1".to_string()),
            AsmItem::Instr(Insn::new("nop", vec![])),
        ],
        ..Default::default()
    };
    peephole(&mut branch, Arch::X86_64);
    assert_eq!(
        branch.items,
        vec![
            AsmItem::Instr(Insn::new("jne", vec![Operand::Label("L2".to_string())])),
            AsmItem::Label("L1".to_string()),
            AsmItem::Instr(Insn::new("nop", vec![])),
        ]
    );
}

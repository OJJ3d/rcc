use super::*;
use crate::ast::{DataModel, Type};
use crate::ir::{BlockId, InstrKind, IrBuilder, IrConst, IrModule, Terminator};
use crate::parser::{parse, ParseOpts};
use crate::preproc::{preprocess_stdin, PreprocOpts};
use crate::target::Arch;
use crate::token::{SourceMap, Span};

fn lower_src(src: &str, common: bool) -> IrModule {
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
    lower(
        &tu,
        &map,
        &model,
        LowerOpts { pic: false, freestanding: false, common, arch: Arch::X86_64 },
    )
    .expect("lower")
}

fn kinds(m: &IrModule) -> Vec<&InstrKind> {
    m.functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instrs.iter())
        .map(|i| &i.kind)
        .collect()
}

#[test]
fn global_initializers_are_evaluated_to_constants() {
    let m = lower_src(
        "int g = 2 + 3 * 4;\nint arr[4] = { 1, [2] = 9 };\nchar msg[] = \"hi\";\n",
        false,
    );
    let g = m.globals.iter().find(|g| g.name == "g").unwrap();
    assert_eq!(g.init, Some(IrConst::Int(14)));

    let arr = m.globals.iter().find(|g| g.name == "arr").unwrap();
    match arr.init.as_ref().unwrap() {
        IrConst::Array(elems) => {
            assert_eq!(elems.len(), 4);
            assert_eq!(elems[0], IrConst::Int(1));
            assert_eq!(elems[1], IrConst::Zero);
            assert_eq!(elems[2], IrConst::Int(9));
            assert_eq!(elems[3], IrConst::Zero);
        }
        other => panic!("expected array init, got {:?}", other),
    }

    let msg = m.globals.iter().find(|g| g.name == "msg").unwrap();
    match msg.init.as_ref().unwrap() {
        IrConst::Bytes(b) => assert!(b == b"hi" || b == b"hi\0", "unexpected bytes: {:?}", b),
        other => panic!("expected byte initializer, got {:?}", other),
    }
}

#[test]
fn tentative_definition_respects_common_option() {
    let common = lower_src("int tentative;\n", true);
    let g = common.globals.iter().find(|g| g.name == "tentative").unwrap();
    assert!(g.common, "common=true should mark tentative definition common");

    let bss = lower_src("int tentative;\n", false);
    let g = bss.globals.iter().find(|g| g.name == "tentative").unwrap();
    assert!(!g.common, "common=false should emit a normal definition");
    assert!(matches!(g.init, Some(IrConst::Zero)) || g.init.is_none());
}

#[test]
fn function_lowers_locals_to_ir_instructions() {
    let m = lower_src("int add(int a, int b) { int s = a + b; return s; }", false);
    assert_eq!(m.functions.len(), 1);
    let f = &m.functions[0];
    assert_eq!(f.name, "add");
    assert_eq!(f.params.len(), 2);
    assert!(!f.blocks.is_empty());
    let ks = kinds(&m);
    assert!(ks.iter().any(|k| matches!(k, InstrKind::Alloca { .. })), "expected alloca: {:#?}", ks);
    assert!(ks.iter().any(|k| matches!(k, InstrKind::Store { .. })), "expected store");
    assert!(ks.iter().any(|k| matches!(k, InstrKind::BinOp(crate::ast::BinOp::Add, ..))));
    assert!(f.blocks.iter().any(|b| matches!(b.term, Terminator::Ret(Some(_)))));
}

#[test]
fn string_literal_is_pooled_and_referenced_by_function() {
    let m = lower_src("const char *greeting(void) { return \"hello\"; }", false);
    let pool = m
        .globals
        .iter()
        .find(|g| matches!(&g.init, Some(IrConst::Bytes(b)) if b.starts_with(b"hello")))
        .expect("string literal global");
    assert!(pool.is_static);
    assert!(kinds(&m).iter().any(|k| matches!(k, InstrKind::ConstGlobal(name, _) if name == &pool.name)));
}

#[test]
fn static_local_gets_static_mangled_global() {
    let m = lower_src("int counter(void) { static int n = 5; return n; }", false);
    let gs: Vec<_> = m.globals.iter().filter(|g| g.name.contains('n')).collect();
    assert_eq!(gs.len(), 1, "globals: {:?}", m.globals);
    assert!(gs[0].is_static);
    assert_ne!(gs[0].name, "n");
    assert_eq!(gs[0].init, Some(IrConst::Int(5)));
}

#[test]
fn switch_and_labels_create_control_flow_blocks() {
    let m = lower_src(
        "int pick(int x) { switch (x) { case 1: return 10; case 2: return 20; default: return 30; } }\
         int f(int x) { if (x) goto out; return 1; out: return 2; }",
        false,
    );
    assert_eq!(m.functions.len(), 2);
    let pick = &m.functions[0];
    assert!(pick.blocks.len() >= 2);
    assert!(
        pick.blocks.iter().any(|b| matches!(b.term, Terminator::Switch { .. })),
        "switch terminator missing"
    );
    let f = &m.functions[1];
    assert!(f.blocks.iter().any(|b| b.label.as_deref() == Some("out")));
    assert!(f.blocks.iter().any(|b| matches!(b.term, Terminator::CondBr { .. })));
}

#[test]
fn block_reachable_follows_terminator_edges() {
    let mut b = IrBuilder::new(0);
    let live = b.emit(InstrKind::ConstInt(1), Type::int(32, true), Span::dummy());
    let dead_block = b.new_block(Some("dead".to_string()));
    assert_ne!(dead_block, BlockId(0));
    b.switch_to(dead_block);
    let dead = b.emit(InstrKind::ConstInt(2), Type::int(32, true), Span::dummy());
    b.switch_to(BlockId(0));
    b.terminator(Terminator::Ret(Some(live)));
    let blocks = b.finish();
    assert!(block_reachable(&blocks, live));
    assert!(!block_reachable(&blocks, dead));
}

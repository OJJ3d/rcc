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

fn lower_src_arch(src: &str, model: DataModel, arch: Arch) -> IrModule {
    let mut map = SourceMap::new();
    let pres = preprocess_stdin(src, &mut map, &PreprocOpts::default()).expect("preprocess");
    let tu = parse(pres.tokens, &map, &model, ParseOpts { freestanding: false, arch }).expect("parse");
    lower(&tu, &map, &model, LowerOpts { pic: false, freestanding: false, common: false, arch }).expect("lower")
}

fn value_ty<'a>(m: &'a IrModule, id: crate::ir::ValueId) -> Option<&'a Type> {
    m.functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instrs.iter())
        .find(|i| i.id == id)
        .map(|i| &i.ty)
}

fn value_kind<'a>(m: &'a IrModule, id: crate::ir::ValueId) -> Option<&'a InstrKind> {
    m.functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instrs.iter())
        .find(|i| i.id == id)
        .map(|i| &i.kind)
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


fn compile_opt_noreturn(src: &str) -> IrModule {
    let model = DataModel::x86_64();
    let mut map = SourceMap::new();
    let pres = preprocess_stdin(src, &mut map, &PreprocOpts::default()).expect("preprocess");
    let tu = parse(pres.tokens, &map, &model, ParseOpts { freestanding: true, arch: Arch::X86_64 }).expect("parse");
    let mut ir = lower(&tu, &map, &model, LowerOpts { pic: false, freestanding: true, common: false, arch: Arch::X86_64 }).expect("lower");
    crate::opt::optimize(&mut ir, crate::opt::OptLevel::O2, &model);
    ir
}

fn noreturn_func<'a>(ir: &'a IrModule, name: &str) -> &'a crate::ir::IrFunction {
    ir.functions.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("missing function {}", name))
}

fn noreturn_has_ret(f: &crate::ir::IrFunction) -> bool {
    f.blocks.iter().any(|b| matches!(b.term, Terminator::Ret(_)))
}

fn noreturn_has_call(f: &crate::ir::IrFunction) -> bool {
    f.blocks.iter().any(|b| b.instrs.iter().any(|i| matches!(i.kind, InstrKind::Call { .. })))
}

#[test]
fn noreturn_call_does_not_fall_through() {
    let ir = compile_opt_noreturn(
        "extern void panic(const char *, ...) __attribute__((noreturn));\n\
         void stop(void) { panic(\"stop\"); }\n",
    );
    let stop = noreturn_func(&ir, "stop");
    assert!(noreturn_has_call(stop));
    assert!(!noreturn_has_ret(stop), "call to noreturn function must not emit a return path");
    assert!(stop.blocks.iter().any(|b| matches!(b.term, Terminator::Unreachable)
        && b.instrs.iter().any(|i| matches!(i.kind, InstrKind::Call { .. }))));
}

#[test]
fn noreturn_attribute_survives_redeclaration_and_definition() {
    let ir = compile_opt_noreturn(
        "__attribute__((noreturn)) void die(void);\n\
         void die(void);\n\
         void caller(void) { die(); }\n\
         void __attribute__((noreturn)) def(void) { }\n",
    );
    assert!(!noreturn_has_ret(noreturn_func(&ir, "caller")));
    assert!(!noreturn_has_ret(noreturn_func(&ir, "def")));
}

#[test]
fn noreturn_function_pointer_typedef() {
    let ir = compile_opt_noreturn(
        "typedef void (*stop_fn)(void) __attribute__((noreturn));\n\
         void call_stop(stop_fn p) { p(); }\n",
    );
    let f = noreturn_func(&ir, "call_stop");
    assert!(noreturn_has_call(f));
    assert!(!noreturn_has_ret(f), "call through noreturn function pointer typedef must not fall through");
}

#[test]
fn inline_asm_memory_constraints_pass_addresses() {
    // AArch64 "Q" is a memory operand: the IR input is the lvalue address
    // (pointer typed), never a Load of the pointee value.
    let m = lower_src_arch(
        "typedef unsigned int u32;\n\
         void st(u32 *p, u32 v) { u32 *q = p; asm volatile(\"stlr %w1, %0\" : : \"Q\"(*q), \"rZ\"(v) : \"memory\"); }",
        DataModel::aarch64(),
        Arch::Aarch64,
    );
    let inputs = m.functions[0]
        .blocks
        .iter()
        .flat_map(|b| b.instrs.iter())
        .find_map(|i| match &i.kind {
            InstrKind::InlineAsm { inputs, .. } => Some(inputs.clone()),
            _ => None,
        })
        .expect("inline asm");
    let (_, _, qv) = inputs.iter().find(|x| x.0.contains('Q')).expect("Q input");
    let qty = value_ty(&m, *qv).expect("Q input definition");
    assert!(qty.is_pointer(), "Q operand must be an address, got {:?}", qty);

    // x86 "Q" is a register class, so it still receives the value.
    let mx = lower_src_arch(
        "int f(int x) { asm volatile(\"\" : : \"Q\"(x)); return x; }",
        DataModel::x86_64(),
        Arch::X86_64,
    );
    let xinputs = mx.functions[0]
        .blocks
        .iter()
        .flat_map(|b| b.instrs.iter())
        .find_map(|i| match &i.kind {
            InstrKind::InlineAsm { inputs, .. } => Some(inputs.clone()),
            _ => None,
        })
        .expect("inline asm");
    let (_, _, xv) = xinputs.iter().find(|x| x.0.contains('Q')).expect("Q input");
    let xty = value_ty(&mx, *xv).expect("x86 Q input definition");
    assert!(!xty.is_pointer(), "x86 Q is a register value, got {:?}", xty);
}

#[test]
fn inline_asm_memory_outputs_do_not_allocate_temp_copies() {
    for (src, out_constraint, param_allocas) in [
        (
            "typedef unsigned int u32;\n\
             void inc(u32 *p) { asm volatile(\"add %w0, %w0, #1\" : \"+Q\"(*p)); }",
            "+Q",
            1usize,
        ),
        (
            "typedef unsigned int u32;\n\
             void put(u32 *p, u32 v) { asm volatile(\"stlr %w1, %0\" : \"=Q\"(*p) : \"rZ\"(v)); }",
            "=Q",
            2usize,
        ),
    ] {
        let m = lower_src_arch(src, DataModel::aarch64(), Arch::Aarch64);
        let f = &m.functions[0];
        let mut saw_asm = false;
        let mut saw_output = false;
        let mut allocas = 0usize;
        for ins in f.blocks.iter().flat_map(|b| b.instrs.iter()) {
            match &ins.kind {
                InstrKind::InlineAsm { outputs, inputs, .. } => {
                    saw_asm = true;
                    assert_eq!(outputs[0].constraint, out_constraint);
                    let aux = inputs[0].2;
                    let aty = value_ty(&m, aux).expect("aux address definition");
                    assert!(aty.is_pointer(), "memory output aux must be address, got {:?}", aty);
                    saw_output = true;
                }
                InstrKind::Alloca { .. } => allocas += 1,
                InstrKind::Store { .. } if saw_asm => {
                    panic!("memory output must not copy back from a temp after the asm: {:?}", ins.kind);
                }
                _ => {}
            }
        }
        assert!(saw_asm && saw_output);
        assert_eq!(allocas, param_allocas, "memory output must not allocate a temp alloca");
    }
}

#[test]
fn inline_asm_immediate_constraints_fold_to_constint() {
    for (model, arch) in [
        (DataModel::x86_64(), Arch::X86_64),
        (DataModel::aarch64(), Arch::Aarch64),
        (DataModel::riscv64(), Arch::Riscv64),
    ] {
        let m = lower_src_arch(
            "int f(int x) {\n\
               int y;\n\
               asm volatile(\"mov %0, %1\" : \"=r\"(y) : \"i\"(1 + 2), \"n\"(sizeof(long)), \"I\"(2 + 3));\n\
               return y;\n\
             }",
            model,
            arch,
        );
        let (n_out, inputs) = m.functions[0]
            .blocks
            .iter()
            .flat_map(|b| b.instrs.iter())
            .find_map(|i| match &i.kind {
                InstrKind::InlineAsm { outputs, inputs, .. } => Some((outputs.len(), inputs.clone())),
                _ => None,
            })
            .expect("inline asm");
        let real = &inputs[n_out..];
        assert_eq!(real.len(), 3, "expected three immediate inputs");
        for (idx, expected) in [(0usize, 3i128), (1, model.long_size as i128), (2, 5i128)] {
            let kind = value_kind(&m, real[idx].2).expect("immediate operand definition");
            assert!(
                matches!(kind, InstrKind::ConstInt(v) if *v == expected),
                "constraint {:?} input {idx} was {:?}, expected ConstInt({expected})",
                real[idx].0,
                kind
            );
        }
    }
}

#[test]
fn generic_function_designator_call_lowers_without_recursion() {
    let m = lower_src(
        "int foo(int x) { return x; }\n\
         int bar(int x) { return x + 1; }\n\
         int f(int x) { return _Generic(x, int: foo, default: bar)(x); }\n\
         int g(int x) { return _Generic(x, default: bar)(x); }\n",
        false,
    );
    for name in ["f", "g"] {
        let f = m.functions.iter().find(|f| f.name == name).expect(name);
        assert!(
            f.blocks.iter().flat_map(|b| b.instrs.iter()).any(|i| matches!(i.kind, InstrKind::Call { .. })),
            "{} should lower a call through _Generic",
            name
        );
    }
}

#[test]
fn array_aggregate_compound_literal_init_is_inlined() {
    let m = lower_src(
        "struct S { int a; int b; };\n\
         struct S arr[2] = { (struct S){1, 2}, (struct S){3, 4} };\n",
        false,
    );
    let arr = m.globals.iter().find(|g| g.name == "arr").expect("arr global");
    match arr.init.as_ref().expect("arr init") {
        IrConst::Array(elems) => {
            assert_eq!(elems.len(), 2);
            assert_eq!(elems[0], IrConst::Struct(vec![IrConst::Int(1), IrConst::Int(2)]));
            assert_eq!(elems[1], IrConst::Struct(vec![IrConst::Int(3), IrConst::Int(4)]));
        }
        other => panic!("expected inline array of struct constants, got {:?}", other),
    }
}

#[test]
fn struct_aggregate_field_compound_literal_init_is_inlined() {
    let m = lower_src(
        "struct S { int a; int b; };\n\
         struct E { struct S s; void *p; const char *n; };\n\
         int g;\n\
         struct E e = { (struct S){1, 2}, &g, \"name\" };\n",
        false,
    );
    let e = m.globals.iter().find(|g| g.name == "e").expect("e global");
    match e.init.as_ref().expect("e init") {
        IrConst::Struct(vals) => {
            assert_eq!(vals[0], IrConst::Struct(vec![IrConst::Int(1), IrConst::Int(2)]));
            assert_eq!(vals[1], IrConst::Global("g".to_string(), 0));
            assert!(matches!(&vals[2], IrConst::Global(name, 0) if name.starts_with(".L.str")));
        }
        other => panic!("expected inline struct field constant, got {:?}", other),
    }
}

#[test]
fn weak_extern_declarations_emit_weak_directives() {
    let m = lower_src(
        "extern int weak_var __attribute__((weak));\n\
         extern void weak_fn(void) __attribute__((weak));\n\
         int use(void) { return weak_var + (weak_fn != 0); }\n\
         int def_var __attribute__((weak)) = 5;\n\
         __attribute__((weak)) void def_fn(void) {}\n",
        false,
    );
    assert!(m.top_asm.iter().any(|l| l == ".weak weak_var"), "top_asm: {:?}", m.top_asm);
    assert!(m.top_asm.iter().any(|l| l == ".weak weak_fn"), "top_asm: {:?}", m.top_asm);
    assert!(!m.top_asm.iter().any(|l| l == ".weak def_var"), "defined weak var must not be emitted as extern: {:?}", m.top_asm);
    assert!(!m.top_asm.iter().any(|l| l == ".weak def_fn"), "defined weak fn must not be emitted as extern: {:?}", m.top_asm);
    assert!(m.globals.iter().find(|g| g.name == "def_var").expect("def_var").weak);
    assert!(m.functions.iter().find(|f| f.name == "def_fn").expect("def_fn").weak);
}

#[test]
fn returning_calls_and_unreachable_builtin_preserved() {
    let ir = compile_opt_noreturn(
        "int helper(int x);\n\
         int wrapper(int x) { if (x) return helper(x); return 0; }\n\
         void dead(void) { __builtin_unreachable(); }\n",
    );
    let wrapper = noreturn_func(&ir, "wrapper");
    assert!(noreturn_has_call(wrapper));
    assert!(noreturn_has_ret(wrapper));
    let dead = noreturn_func(&ir, "dead");
    assert!(noreturn_has_ret(dead), "__builtin_unreachable() must fall through like a no-op");
}

fn lower_src_pruned(src: &str) -> IrModule {
    let mut m = lower_src(src, false);
    let model = DataModel::x86_64();
    crate::opt::optimize(&mut m, crate::opt::OptLevel::O0, &model);
    m
}

fn cleanup_function<'a>(m: &'a IrModule, name: &str) -> &'a crate::ir::IrFunction {
    m.functions
        .iter()
        .find(|f| f.name == name)
        .unwrap_or_else(|| panic!("missing function {name}"))
}

/// Direct calls to global symbols as (block, callee) in block/instruction order.
fn direct_call_names(f: &crate::ir::IrFunction) -> Vec<(BlockId, String)> {
    let mut globals: std::collections::HashMap<crate::ir::ValueId, String> = std::collections::HashMap::new();
    for b in &f.blocks {
        for ins in &b.instrs {
            if let InstrKind::ConstGlobal(name, 0) = &ins.kind {
                globals.insert(ins.id, name.clone());
            }
        }
    }
    let mut out = Vec::new();
    for b in &f.blocks {
        for ins in &b.instrs {
            if let InstrKind::Call { callee, .. } = &ins.kind {
                if let Some(name) = globals.get(callee) {
                    out.push((b.id, name.clone()));
                }
            }
        }
    }
    out
}

fn calls_in_block(calls: &[(BlockId, String)], b: BlockId) -> Vec<String> {
    calls.iter().filter(|(id, _)| *id == b).map(|(_, n)| n.clone()).collect()
}

#[test]
fn cleanup_runs_on_normal_exit_and_early_return_paths() {
    let m = lower_src_pruned(
        "extern void d_a(void *);\n\
         extern void d_b(void *);\n\
         int h(int x) {\n\
           int lock = 0;\n\
           int *p __attribute__((cleanup(d_a))) = &lock;\n\
           if (x) return 0;\n\
           return 1;\n\
         }\n\
         int both(int x) {\n\
           int *p __attribute__((cleanup(d_b))) = 0;\n\
           if (x) return 1; else return 2;\n\
         }\n\
         void normal(void) {\n\
           int *p __attribute__((cleanup(d_a))) = 0;\n\
         }\n",
    );
    for (name, dtor, rets) in [("h", "d_a", 2usize), ("both", "d_b", 2), ("normal", "d_a", 1)] {
        let f = cleanup_function(&m, name);
        let calls = direct_call_names(f);
        let dtor_blocks: Vec<BlockId> = calls.iter().filter(|(_, n)| n == dtor).map(|(b, _)| *b).collect();
        let ret_blocks: Vec<BlockId> = f
            .blocks
            .iter()
            .filter(|b| matches!(b.term, Terminator::Ret(_)))
            .map(|b| b.id)
            .collect();
        assert_eq!(ret_blocks.len(), rets, "{name}: expected {rets} return blocks, got {ret_blocks:?}");
        for rb in &ret_blocks {
            assert!(
                calls_in_block(&calls, *rb).iter().any(|n| n == dtor),
                "{name}: return block {rb:?} missing {dtor}; calls={calls:?}"
            );
        }
        assert_eq!(dtor_blocks.len(), rets, "{name}: expected {rets} {dtor} calls, got {calls:?}");
    }
}

#[test]
fn cleanup_orders_nested_scopes_and_both_if_branches() {
    let m = lower_src_pruned(
        "extern void d_a(void *);\n\
         extern void d_b(void *);\n\
         extern void d_c(void *);\n\
         int branches(int x) {\n\
           int a __attribute__((cleanup(d_a))) = 1;\n\
           if (x) {\n\
             int b __attribute__((cleanup(d_b))) = 2;\n\
           } else {\n\
             int c __attribute__((cleanup(d_c))) = 3;\n\
           }\n\
           return 0;\n\
         }\n\
         int nested_order(void) {\n\
           int a __attribute__((cleanup(d_a))) = 1;\n\
           int b __attribute__((cleanup(d_b))) = 2;\n\
           return 0;\n\
         }\n",
    );
    let f = cleanup_function(&m, "branches");
    let calls = direct_call_names(f);
    let b_blocks: Vec<BlockId> = calls.iter().filter(|(_, n)| n == "d_b").map(|(b, _)| *b).collect();
    let c_blocks: Vec<BlockId> = calls.iter().filter(|(_, n)| n == "d_c").map(|(b, _)| *b).collect();
    let a_blocks: Vec<BlockId> = calls.iter().filter(|(_, n)| n == "d_a").map(|(b, _)| *b).collect();
    assert_eq!((a_blocks.len(), b_blocks.len(), c_blocks.len()), (1, 1, 1), "calls={calls:?}");
    assert_ne!(b_blocks[0], c_blocks[0]);
    assert_ne!(a_blocks[0], b_blocks[0]);
    assert_ne!(a_blocks[0], c_blocks[0]);
    let ret = f.blocks.iter().find(|b| b.id == a_blocks[0]).unwrap();
    assert!(matches!(ret.term, Terminator::Ret(_)));
    assert_eq!(calls_in_block(&calls, b_blocks[0]), vec!["d_b".to_string()]);
    assert_eq!(calls_in_block(&calls, c_blocks[0]), vec!["d_c".to_string()]);

    let f = cleanup_function(&m, "nested_order");
    let calls = direct_call_names(f);
    let names: Vec<&str> = calls.iter().map(|(_, n)| n.as_str()).collect();
    assert_eq!(names, vec!["d_b", "d_a"], "later/inner cleanup must run first: {calls:?}");
}

#[test]
fn cleanup_runs_on_break_and_continue_from_nested_scopes() {
    let m = lower_src_pruned(
        "extern void d_w(void *);\n\
         extern void d_i(void *);\n\
         int loop_while(int n) {\n\
           int r = 0;\n\
           while (n--) {\n\
             int w __attribute__((cleanup(d_w))) = 1;\n\
             {\n\
               int i __attribute__((cleanup(d_i))) = 2;\n\
               if (n == 3) continue;\n\
               if (n == 1) break;\n\
             }\n\
             r++;\n\
           }\n\
           return r;\n\
         }\n",
    );
    let f = cleanup_function(&m, "loop_while");
    let calls = direct_call_names(f);
    let i_blocks: Vec<BlockId> = calls.iter().filter(|(_, n)| n == "d_i").map(|(b, _)| *b).collect();
    let w_blocks: Vec<BlockId> = calls.iter().filter(|(_, n)| n == "d_w").map(|(b, _)| *b).collect();
    assert_eq!(i_blocks.len(), 3, "continue, break and fallthrough each clean inner: {calls:?}");
    assert_eq!(w_blocks.len(), 3, "continue, break and fallthrough each clean body: {calls:?}");
    for b in &i_blocks {
        let names = calls_in_block(&calls, *b);
        let pos_i = names.iter().position(|n| n == "d_i").unwrap();
        let pos_w = names
            .iter()
            .position(|n| n == "d_w")
            .unwrap_or_else(|| panic!("block {b:?} cleaned inner but not body: {names:?}"));
        assert!(pos_i < pos_w, "inner cleanup must precede body cleanup in {b:?}: {names:?}");
    }
    let ret_blocks: Vec<BlockId> = f
        .blocks
        .iter()
        .filter(|b| matches!(b.term, Terminator::Ret(_)))
        .map(|b| b.id)
        .collect();
    assert_eq!(ret_blocks.len(), 1);
    assert!(calls_in_block(&calls, ret_blocks[0]).is_empty(), "loop cleanups must not leak to return: {calls:?}");
}

#[test]
fn cleanup_for_init_scope_exits_on_break_continue_and_normal_exit() {
    let m = lower_src_pruned(
        "extern void d_for(void *);\n\
         extern void d_body(void *);\n\
         int loop_for(int x) {\n\
           int success = 0;\n\
           for (int *g __attribute__((cleanup(d_for))) = 0; g && !success; ) {\n\
             int v __attribute__((cleanup(d_body))) = 1;\n\
             if (x == 1) continue;\n\
             if (x == 2) break;\n\
             success = 1;\n\
           }\n\
           return success;\n\
         }\n\
         int const_false(void) {\n\
           for (int *g __attribute__((cleanup(d_for))) = 0; 0; ) {}\n\
           return 1;\n\
         }\n",
    );
    let f = cleanup_function(&m, "loop_for");
    let calls = direct_call_names(f);
    let for_blocks: Vec<BlockId> = calls.iter().filter(|(_, n)| n == "d_for").map(|(b, _)| *b).collect();
    let body_blocks: Vec<BlockId> = calls.iter().filter(|(_, n)| n == "d_body").map(|(b, _)| *b).collect();
    assert_eq!(for_blocks.len(), 1, "for-init cleanup runs once at loop exit: {calls:?}");
    assert_eq!(body_blocks.len(), 3, "continue, break and fallthrough clean body var: {calls:?}");
    for b in &body_blocks {
        assert!(!for_blocks.contains(b), "for-init cleanup must not run with body cleanup: {calls:?}");
    }
    let exit = f.blocks.iter().find(|b| b.id == for_blocks[0]).unwrap();
    assert!(matches!(exit.term, Terminator::Ret(_)), "for-init cleanup should run at exit before return: {:?}", exit);
    assert!(calls_in_block(&calls, exit.id).iter().all(|n| n == "d_for"));

    let cf = cleanup_function(&m, "const_false");
    let cf_calls = direct_call_names(cf);
    assert_eq!(
        cf_calls.iter().filter(|(_, n)| n == "d_for").count(),
        1,
        "constant-false for still cleans init: {cf_calls:?}"
    );
    let cf_ret = cf.blocks.iter().find(|b| matches!(b.term, Terminator::Ret(_))).unwrap();
    assert!(
        calls_in_block(&cf_calls, cf_ret.id).iter().any(|n| n == "d_for"),
        "constant-false for cleanup missing before return: {cf_calls:?}"
    );
}

#[test]
fn cleanup_goto_unwinds_only_exited_scopes() {
    let m = lower_src_pruned(
        "extern void d_outer(void *);\n\
         extern void d_inner(void *);\n\
         int jump(int x) {\n\
           int a __attribute__((cleanup(d_outer))) = 1;\n\
           if (x) {\n\
             int b __attribute__((cleanup(d_inner))) = 2;\n\
             goto out;\n\
           }\n\
         out:\n\
           return x;\n\
         }\n\
         int same_scope(int x) {\n\
           int a __attribute__((cleanup(d_outer))) = 1;\n\
           if (x) goto done;\n\
         done:\n\
           return x;\n\
         }\n",
    );
    let f = cleanup_function(&m, "jump");
    let calls = direct_call_names(f);
    let inner_blocks: Vec<BlockId> = calls.iter().filter(|(_, n)| n == "d_inner").map(|(b, _)| *b).collect();
    let outer_blocks: Vec<BlockId> = calls.iter().filter(|(_, n)| n == "d_outer").map(|(b, _)| *b).collect();
    assert_eq!(inner_blocks.len(), 1, "goto must clean exited inner scope: {calls:?}");
    assert_eq!(outer_blocks.len(), 1, "outer cleanup runs once at return: {calls:?}");
    assert_ne!(inner_blocks[0], outer_blocks[0]);
    let out_block = f.blocks.iter().find(|b| b.id == outer_blocks[0]).unwrap();
    assert!(matches!(out_block.term, Terminator::Ret(_)));
    assert!(calls_in_block(&calls, inner_blocks[0]).iter().all(|n| n == "d_inner"));
    let inner_blk = f.blocks.iter().find(|b| b.id == inner_blocks[0]).unwrap();
    assert!(matches!(inner_blk.term, Terminator::Br(_)), "goto block must branch to label: {:?}", inner_blk.term);

    let f = cleanup_function(&m, "same_scope");
    let calls = direct_call_names(f);
    assert_eq!(
        calls.iter().filter(|(_, n)| n == "d_outer").count(),
        1,
        "same-scope goto must not clean early: {calls:?}"
    );
    let ret = f.blocks.iter().find(|b| matches!(b.term, Terminator::Ret(_))).unwrap();
    assert!(calls_in_block(&calls, ret.id).iter().any(|n| n == "d_outer"));
}

#[test]
fn cleanup_inline_early_return_keeps_caller_and_inlinee_scopes_separate() {
    let m = lower_src_pruned(
        "extern void d_caller(void *);\n\
         extern void d_inline(void *);\n\
         static inline void helper(int x) {\n\
           int h __attribute__((cleanup(d_inline))) = 1;\n\
           if (x) return;\n\
         }\n\
         int inlined(int x) {\n\
           int c __attribute__((cleanup(d_caller))) = 2;\n\
           {\n\
             helper(x);\n\
           }\n\
           return 0;\n\
         }\n",
    );
    let f = cleanup_function(&m, "inlined");
    let calls = direct_call_names(f);
    assert!(!calls.iter().any(|(_, n)| n == "helper"), "helper should be inlined: {calls:?}");
    let inline_blocks: Vec<BlockId> = calls.iter().filter(|(_, n)| n == "d_inline").map(|(b, _)| *b).collect();
    let caller_blocks: Vec<BlockId> = calls.iter().filter(|(_, n)| n == "d_caller").map(|(b, _)| *b).collect();
    assert_eq!(inline_blocks.len(), 2, "inlinee cleanup on early return and fallthrough: {calls:?}");
    assert_eq!(caller_blocks.len(), 1, "caller cleanup once at return: {calls:?}");
    assert_ne!(inline_blocks[0], inline_blocks[1]);
    for b in &inline_blocks {
        assert!(
            !calls_in_block(&calls, *b).iter().any(|n| n == "d_caller"),
            "inline early return must not run caller cleanup: {calls:?}"
        );
    }
    let ret = f.blocks.iter().find(|b| b.id == caller_blocks[0]).unwrap();
    assert!(matches!(ret.term, Terminator::Ret(_)));
    assert!(!calls_in_block(&calls, ret.id).iter().any(|n| n == "d_inline"));
}

#[test]
fn cleanup_scoped_guard_break_and_inlined_return_runs_guard_once() {
    let m = lower_src_pruned(
        "extern void d_guard(void *);\n\
         static inline void stat_helper(int x) {\n\
           if (!x) return;\n\
         }\n\
         int scoped_break(int x) {\n\
           int success = 0;\n\
           for (int *g __attribute__((cleanup(d_guard))) = 0; g && !success; ) {\n\
             if (!x) break;\n\
             success = 1;\n\
           }\n\
           stat_helper(success);\n\
           return success;\n\
         }\n",
    );
    let f = cleanup_function(&m, "scoped_break");
    let calls = direct_call_names(f);
    let guard_blocks: Vec<BlockId> = calls.iter().filter(|(_, n)| n == "d_guard").map(|(b, _)| *b).collect();
    assert_eq!(guard_blocks.len(), 1, "guard destructor must run exactly once: {calls:?}");
    let gb = f.blocks.iter().find(|b| b.id == guard_blocks[0]).unwrap();
    assert!(
        matches!(gb.term, Terminator::CondBr { .. }),
        "guard cleanup must run before the inlined early-return branch: {:?}",
        gb.term
    );
    let ret = f.blocks.iter().find(|b| matches!(b.term, Terminator::Ret(_))).unwrap();
    assert!(
        !calls_in_block(&calls, ret.id).iter().any(|n| n == "d_guard"),
        "guard cleanup must not leak to return: {calls:?}"
    );
}

#[test]
fn cleanup_runs_at_statement_expression_scope_exit() {
    let m = lower_src_pruned(
        "extern void d_se(void *);\n\
         int f(void) {\n\
           int x = ({ int y __attribute__((cleanup(d_se))) = 1; y; });\n\
           return x;\n\
         }\n",
    );
    let f = cleanup_function(&m, "f");
    let calls = direct_call_names(f);
    assert_eq!(
        calls.iter().filter(|(_, n)| n == "d_se").count(),
        1,
        "statement-expression cleanup should run once: {calls:?}"
    );
    let ret = f.blocks.iter().find(|b| matches!(b.term, Terminator::Ret(_))).unwrap();
    assert!(calls_in_block(&calls, ret.id).iter().any(|n| n == "d_se"));
}

#[test]
fn duplicate_local_labels_in_statement_expressions_stay_distinct() {
    let m = lower_src_pruned(
        "struct irqtrace { unsigned long hardirq_disable_ip, softirq_enable_ip; };\n\
         static struct irqtrace t;\n\
         void f(void) {\n\
           t.hardirq_disable_ip = ({ __label__ __here; __here: (unsigned long)&&__here; });\n\
           t.softirq_enable_ip = ({ __label__ __here; __here: (unsigned long)&&__here; });\n\
         }\n",
    );
    let f = cleanup_function(&m, "f");
    let stores = f
        .blocks
        .iter()
        .flat_map(|b| b.instrs.iter())
        .filter(|i| matches!(i.kind, InstrKind::Store { .. }))
        .count();
    assert!(stores >= 2, "both assignments must survive lowering: {:#?}", f.blocks);
    for b in &f.blocks {
        if let Terminator::Br(t) = &b.term {
            assert_ne!(*t, b.id, "block {:?} branches to itself", b.id);
        }
    }
    let labels: Vec<_> = f
        .blocks
        .iter()
        .filter_map(|b| b.label.clone())
        .filter(|l| l.contains("__here"))
        .collect();
    assert_eq!(labels.len(), 2, "expected two distinct local-label blocks, got {labels:?}");
}

#[test]
fn address_constant_ternary_and_comparisons_fold_in_static_inits() {
    let m = lower_src(
        "typedef int (*fn_t)(void *, void *);\n\
         extern int foo(void *, void *);\n\
         struct S { const void *data; };\n\
         static const void *p_direct __attribute__((used)) = (void *)foo;\n\
         static const void *p_ternary_void __attribute__((used)) = ((void *)foo == (void *)0) ? (void *)0 : (void *)foo;\n\
         static const void *p_ternary_fn __attribute__((used)) = (foo == (fn_t)0) ? (void *)0 : (void *)foo;\n\
         static const void *p_ternary_true __attribute__((used)) = (1 ? (void *)foo : (void *)0);\n\
         static const void *p_ternary_false __attribute__((used)) = (0 ? (void *)0 : (void *)foo);\n\
         static struct S s __attribute__((used)) = { .data = (foo == (fn_t)0) ? (void *)0 : (void *)foo };\n\
         static int eq_null __attribute__((used)) = ((void *)foo == (void *)0);\n\
         static int ne_null __attribute__((used)) = (foo != (fn_t)0);\n\
         static int truth __attribute__((used)) = (foo ? 1 : 2);\n\
         static int not_addr __attribute__((used)) = !foo;\n\
         void local_static(void) {\n\
           static const void *p __attribute__((used)) = ((void *)foo == (void *)0) ? (void *)0 : (void *)foo;\n\
         }\n\
         int foo(void *a, void *b) { return 0; }\n",
        false,
    );
    let init_of = |name: &str| -> IrConst {
        m.globals
            .iter()
            .find(|g| g.name == name)
            .unwrap_or_else(|| panic!("missing global {name}"))
            .init
            .clone()
            .unwrap_or_else(|| panic!("missing init for {name}"))
    };
    for name in ["p_direct", "p_ternary_void", "p_ternary_fn", "p_ternary_true", "p_ternary_false"] {
        assert_eq!(init_of(name), IrConst::Global("foo".to_string(), 0), "{name} should resolve to foo");
    }
    match init_of("s") {
        IrConst::Struct(vals) => assert_eq!(vals[0], IrConst::Global("foo".to_string(), 0)),
        other => panic!("expected struct init for s, got {other:?}"),
    }
    assert_eq!(init_of("eq_null"), IrConst::Int(0));
    assert_eq!(init_of("ne_null"), IrConst::Int(1));
    assert_eq!(init_of("truth"), IrConst::Int(1));
    assert_eq!(init_of("not_addr"), IrConst::Int(0));
    let local = m
        .globals
        .iter()
        .find(|g| g.name.starts_with("p."))
        .unwrap_or_else(|| panic!("missing local static p; globals={:?}", m.globals.iter().map(|g| &g.name).collect::<Vec<_>>()));
    assert_eq!(local.init, Some(IrConst::Global("foo".to_string(), 0)));
}

#[test]
fn union_designated_initializers_keep_all_anonymous_struct_fields() {
    let m = lower_src(
        "typedef unsigned __int128 u128;\n\
         typedef union {\n\
           struct { void *freelist; unsigned long counter; };\n\
           u128 full;\n\
         } freelist_aba_t;\n\
         extern int sym;\n\
         freelist_aba_t g_vals = { .freelist = 0, .counter = 0x1122334455667788UL };\n\
         freelist_aba_t g_reloc = { .freelist = &sym, .counter = 7 };\n\
         unsigned long f(void *fl, unsigned long c) {\n\
           freelist_aba_t old = { .freelist = fl, .counter = c };\n\
           freelist_aba_t new = { .freelist = (void *)0, .counter = c + 1 };\n\
           return (unsigned long)(old.counter == c) | ((unsigned long)(new.counter == c + 1) << 8);\n\
         }\n",
        false,
    );
    let g_vals = m.globals.iter().find(|g| g.name == "g_vals").unwrap();
    match g_vals.init.as_ref().unwrap() {
        IrConst::Bytes(bytes) => {
            assert_eq!(bytes.len(), 16, "unexpected union init bytes: {bytes:?}");
            assert_eq!(
                &bytes[8..16],
                &[0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11],
                "counter field was dropped: {bytes:?}"
            );
        }
        other => panic!("expected byte init for g_vals, got {other:?}"),
    }
    let g_reloc = m.globals.iter().find(|g| g.name == "g_reloc").unwrap();
    match g_reloc.init.as_ref().unwrap() {
        IrConst::Struct(vals) => match &vals[0] {
            IrConst::Struct(inner) => {
                assert_eq!(inner[0], IrConst::Global("sym".to_string(), 0));
                assert_eq!(inner[1], IrConst::Int(7));
            }
            other => panic!("expected anonymous struct field 0, got {other:?}"),
        },
        other => panic!("expected struct init for g_reloc, got {other:?}"),
    }
    let f = cleanup_function(&m, "f");
    let mut counter_stores = 0usize;
    for b in &f.blocks {
        for ins in &b.instrs {
            if let InstrKind::Store { ptr, val } = &ins.kind {
                let is_off8 = match value_kind(&m, *ptr) {
                    Some(InstrKind::PtrAdd(_, off)) => {
                        matches!(value_kind(&m, *off), Some(InstrKind::ConstInt(8)))
                    }
                    _ => false,
                };
                if is_off8 && !matches!(value_kind(&m, *val), Some(InstrKind::ConstInt(0))) {
                    counter_stores += 1;
                }
            }
        }
    }
    assert!(
        counter_stores >= 2,
        "expected non-zero counter stores for old and new, got {counter_stores}"
    );
}

#[test]
fn same_unqualified_ignores_declaration_alignment_overrides() {
    use crate::ast::ArrayLen;
    let base = Type::int(32, true);
    let mut aligned = base.clone();
    aligned.align_override = Some(16);
    assert!(base.same_unqualified(&aligned));
    assert!(!base.same_unqualified(&Type::int(32, false)));
    let mut ptr_a = Type::ptr(aligned.clone());
    ptr_a.align_override = Some(8);
    let ptr_b = Type::ptr(base.clone());
    assert!(
        ptr_a.same_unqualified(&ptr_b),
        "pointer pointee alignment override must be ignored"
    );
    let arr_a = Type::array(aligned.clone(), ArrayLen::Const(4));
    let arr_b = Type::array(base.clone(), ArrayLen::Const(4));
    assert!(
        arr_a.same_unqualified(&arr_b),
        "array element alignment override must be ignored"
    );
    let fn_a = Type::func(aligned.clone(), vec![aligned.clone()], false);
    let fn_b = Type::func(base.clone(), vec![base.clone()], false);
    assert!(
        fn_a.same_unqualified(&fn_b),
        "function signature alignment override must be ignored"
    );
    let mut const_base = base.clone();
    const_base.quals.is_const = true;
    assert!(
        !Type::ptr(const_base).same_unqualified(&ptr_b),
        "nested qualifiers remain significant"
    );
}

#[test]
fn aligned_variable_compound_literal_global_init_is_preserved() {
    let m = lower_src(
        "struct lock { int raw; unsigned magic; void *owner; };\n\
         typedef struct lock lock_t;\n\
         static __attribute__((aligned(64))) lock_t l2 = (lock_t){ .raw = 0, .magic = 0xdead4ead, .owner = (void *)-1L };\n\
         lock_t *get_l2(void) { return &l2; }\n",
        false,
    );
    let l2 = m.globals.iter().find(|g| g.name == "l2").expect("l2 global");
    assert_eq!(l2.align_override, Some(64), "aligned declaration must keep its alignment override");
    match l2.init.as_ref().expect("l2 init") {
        IrConst::Struct(fields) => {
            assert_eq!(fields[0], IrConst::Int(0));
            assert_eq!(fields[1], IrConst::Int(0xdead4ead), "magic field lost from aligned initializer: {fields:?}");
            assert!(
                matches!(fields[2], IrConst::Int(v) if v as u64 == u64::MAX),
                "owner field lost from aligned initializer: {fields:?}"
            );
        }
        other => panic!("expected struct initializer for l2, got {other:?}"),
    }
}

#[test]
fn block_scope_static_initializers_reference_self_and_sibling_statics() {
    let m = lower_src(
        "struct list_head { struct list_head *next, *prev; };\n\
         struct work_struct { unsigned long data; struct list_head entry; void (*func)(struct work_struct *); };\n\
         struct delayed_work { struct work_struct work; };\n\
         static void cb(struct work_struct *w) { (void)w; }\n\
         int shadowed = 99;\n\
         void f(void) {\n\
           static struct delayed_work next = {\n\
             .work = { .data = 0xfffffffe0UL, .entry = { &next.work.entry, &next.work.entry }, .func = cb },\n\
           };\n\
           static int a = 1;\n\
           static int *p = &a;\n\
           static int shadowed = 5;\n\
           static int *q = &shadowed;\n\
           (void)next; (void)p; (void)q;\n\
         }\n",
        false,
    );
    fn expect_global(c: &IrConst) -> (&str, i64) {
        match c {
            IrConst::Global(s, o) => (s.as_str(), *o),
            other => panic!("expected Global, got {other:?}"),
        }
    }
    let next = m.globals.iter().find(|g| g.name.starts_with("next.")).expect("mangled next");
    let mangled_next = next.name.clone();
    match next.init.as_ref().unwrap() {
        IrConst::Struct(dw) => match &dw[0] {
            IrConst::Struct(work) => {
                assert_eq!(work[0], IrConst::Int(0xfffffffe0));
                match &work[1] {
                    IrConst::Struct(entry) => {
                        assert_eq!(expect_global(&entry[0]), (mangled_next.as_str(), 8));
                        assert_eq!(expect_global(&entry[1]), (mangled_next.as_str(), 8));
                    }
                    other => panic!("expected entry struct, got {other:?}"),
                }
                assert_eq!(expect_global(&work[2]), ("cb", 0));
            }
            other => panic!("expected work struct, got {other:?}"),
        },
        other => panic!("expected delayed_work struct, got {other:?}"),
    }
    let a = m.globals.iter().find(|g| g.name.starts_with("a.")).expect("mangled a");
    let p = m.globals.iter().find(|g| g.name.starts_with("p.")).expect("mangled p");
    assert_eq!(
        p.init.as_ref().unwrap(),
        &IrConst::Global(a.name.clone(), 0),
        "p should point to block static a"
    );
    let shadow = m.globals.iter().find(|g| g.name.starts_with("shadowed.")).expect("mangled shadowed");
    let q = m.globals.iter().find(|g| g.name.starts_with("q.")).expect("mangled q");
    assert_eq!(
        q.init.as_ref().unwrap(),
        &IrConst::Global(shadow.name.clone(), 0),
        "q should point to block static shadowing global"
    );
}

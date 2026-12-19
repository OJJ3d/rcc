use super::*;

impl<'a> Lowerer<'a> {
    // ---------- function lowering ----------

    pub(super) fn lower_function(&mut self, fd: &FuncDef, nested_ctx: Option<(String, Vec<(String, Type)>)>) -> Result<IrFunction, String> {
        // (reachability helper is the free fn block_reachable below)
        let sig = sig_of(&fd.ty).unwrap_or(FuncSig { ret: Type::void(), params: Vec::new(), variadic: false, returns_twice: false });
        let ret_ty = sig.ret.clone();
        let param_count = sig.params.len();
        self.builder = Some(crate::ir::IrBuilder::new(param_count));
        self.deferred_attr_diags.clear();
        self.bf_precision.clear();
        self.force_dead = false;
        self.scopes = vec![HashMap::new()];
        self.nested_scopes = vec![HashMap::new()];
        self.scope_floor = 0;
        self.break_stack.clear();
        self.continue_stack.clear();
        self.vla_snaps.clear();
        self.vla_size_cache.clear();
        self.switch_stack.clear();
        self.labels.clear();
        self.label_depths.clear();
        self.goto_labels.clear();
        self.cleanups.clear();
        self.cur_ret = ret_ty.clone();
        self.cur_instr_count = 0;
        let emitted = match &nested_ctx {
            Some((mangled, _)) => mangled.clone(),
            None => fd.asm_name.clone().unwrap_or_else(|| fd.name.clone()),
        };
        self.cur_fn_name = emitted.clone();
        self.vla_bound_cache.clear();
        self.cur_param_names = fd.param_names.clone();
        self.cur_last_param = if param_count > 0 { param_count - 1 } else { 0 };

        let body = fd.body.clone().unwrap_or_default();
        // pre-create label blocks
        let mut label_names: Vec<String> = Vec::new();
        for s in &body {
            collect_label_defs_stmt(s, &mut label_names);
        }
        for name in &label_names {
            let b = self.new_block(Some(name.clone()));
            self.labels.insert(name.clone(), b);
        }
        let mut goto_names: Vec<String> = Vec::new();
        for s in &body {
            collect_label_addrs_stmt(s, &mut goto_names);
        }
        self.goto_labels = goto_names;
        for s in &body {
            collect_label_depths_stmt(s, 1, &mut self.label_depths);
        }

        let span = fd.span;
        // Nested function: snapshot the static chain from %r10 (set by
        // callers), seed captured variables, and register self-calls.
        let saved_chain = self.cur_chain.take();
        if let Some((mangled, captures)) = &nested_ctx {
            let chain_ty = Type::ptr(Type::ptr(Type::void()));
            let chain_val = self.emit(InstrKind::ConstReg("r10".to_string()), chain_ty, span);
            self.cur_chain = Some(chain_val);
            for (idx, (cname, cty)) in captures.iter().enumerate() {
                self.scopes[0].insert(cname.clone(), VarInfo { ty: cty.clone(), kind: VarKind::Capture(idx as u32) });
            }
            if let Some(scope) = self.nested_scopes.first_mut() {
                scope.insert(fd.name.clone(), NestedInfo {
                    mangled: mangled.clone(),
                    sig: sig_of(&fd.ty),
                    noreturn: has_attr_named(&fd.attrs, &["noreturn"]),
                    chain: chain_val,
                });
            }
        }
        let mut ir_params: Vec<IrParam> = Vec::new();
        for i in 0..param_count {
            let pty = adjust_param_ty(&sig.params[i]);
            let pname = fd.param_names.get(i).cloned().unwrap_or_default();
            // K&R definitions receive float parameters promoted to double.
            let recv_ty = if fd.old_style && matches!(pty.kind, TypeKind::Float { bits: 32 }) {
                Type::float_ty(64)
            } else {
                pty.clone()
            };
            ir_params.push(IrParam { name: pname.clone(), ty: recv_ty.clone() });
            let addr = self.emit(InstrKind::Alloca { count: None }, Type::ptr(pty.clone()), span);
            if recv_ty.same_unqualified(&pty) {
                self.emit(InstrKind::Store { ptr: addr, val: ValueId(i as u32) }, pty.clone(), span);
            } else {
                let cv = self.convert(ValueId(i as u32), &recv_ty, &pty, span);
                self.emit(InstrKind::Store { ptr: addr, val: cv }, pty.clone(), span);
            }
            if !pname.is_empty() {
                self.scopes[0].insert(pname, VarInfo { ty: pty, kind: VarKind::Local(addr, None) });
            }
        }
        // VLA parameter size expressions are evaluated at entry, in order
        // (pr77767: int b[a++] increments the already-stored parameter a).
        for pty_raw in &sig.params {
            let pt = pty_raw.clone();
            self.eval_param_vla_bounds(&pt, span);
        }
        if body.iter().any(|s| self.stmt_contains_vla(s)) {
            self.emit_save_rsp(span);
        }
        for s in &body {
            self.lower_stmt(s);
        }
        if let Some(e) = self.pending_error.take() {
            return Err(e);
        }
        let fn_noreturn = has_attr_named(&fd.attrs, &["noreturn"])
            || fd.ty.is_noreturn_func()
            || (nested_ctx.is_none() && self.symbols.get(&fd.name).map(|s| s.noreturn).unwrap_or(false));
        if !self.dead() {
            self.run_cleanups_to(0, span);
            if fn_noreturn {
                // Attribute promises no return; reaching the end is
                // undefined, trap rather than emit an epilogue.
                self.set_term(Terminator::Unreachable);
            } else if ret_ty.is_void() {
                self.set_term(Terminator::Ret(None));
            } else {
                let z = self.const_zero(&ret_ty, span);
                self.set_term(Terminator::Ret(Some(z)));
            }
        }
        let blocks = self.builder.take().unwrap().finish();
        self.cur_chain = saved_chain;
        self.scopes.clear();
        self.nested_scopes.clear();
        self.scope_floor = 0;
        self.cleanups.clear();
        self.label_depths.clear();
        // error/warning attribute diagnostics are reported by the driver
        // after optimization (calls the optimizer proves dead, e.g. kernel
        // FIELD_PREP bad-mask guards, must not diagnose).
        let is_constructor = has_attr_named(&fd.attrs, &["constructor"]);
        let is_destructor = has_attr_named(&fd.attrs, &["destructor"]);
        Ok(IrFunction {
            name: emitted,
            ty: fd.ty.clone(),
            params: ir_params,
            blocks,
            is_static: fd.storage == Storage::Static || nested_ctx.is_some(),
            is_inline: has_attr_named(&fd.attrs, &["inline", "always_inline"]),
            plain_inline: has_attr_named(&fd.attrs, &["__rcc_plain_inline"]),
            noreturn: has_attr_named(&fd.attrs, &["noreturn"]),
            section: attr_str_arg(&fd.attrs, &["section"]),
            weak: has_attr_named(&fd.attrs, &["weak"]),
            alias: attr_str_arg(&fd.attrs, &["alias"]),
            used: has_attr_named(&fd.attrs, &["used"]) || is_constructor || is_destructor,
            constructor: is_constructor,
            destructor: is_destructor,
            ctor_priority: attr_int_arg(&fd.attrs, &["constructor"]),
            dtor_priority: attr_int_arg(&fd.attrs, &["destructor"]),
        })
    }

    pub(super) fn label_block_for(&mut self, name: &str) -> BlockId {
        self.label_block(name)
    }

    // ---------- statements ----------

    pub(super) fn lower_stmt(&mut self, s: &Stmt) {
        let span = s.span;
        match &s.kind {
            StmtKind::Label { name, stmt } => {
                let b = self.label_block_for(name);
                let name_c = name.clone();
                self.br(b);
                self.switch_to_block(b);
                self.set_label(b, name_c);
                self.lower_stmt(stmt);
            }
            StmtKind::Case { stmt, .. } | StmtKind::CaseRange { stmt, .. } => {
                let target = self
                    .switch_stack
                    .last()
                    .and_then(|ctx| ctx.blocks.get(&(s as *const Stmt as usize)).copied());
                match target {
                    Some(b) => {
                        self.br(b);
                        self.switch_to_block(b);
                        self.lower_stmt(stmt);
                    }
                    None => self.lower_stmt(stmt),
                }
            }
            StmtKind::Default(inner) => {
                let target = self.switch_stack.last().map(|ctx| ctx.default_block);
                match target {
                    Some(b) => {
                        self.br(b);
                        self.switch_to_block(b);
                        self.lower_stmt(inner);
                    }
                    None => self.lower_stmt(inner),
                }
            }
            _ => {
                self.ensure_live();
                match &s.kind {
                    StmtKind::Expr(e) => {
                        if let Some(e) = e {
                            let _ = self.eval_expr(e);
                        }
                    }
                    StmtKind::Compound(list) => {
                        self.scopes.push(HashMap::new()); self.nested_scopes.push(HashMap::new());
                        let snap_depth = self.vla_snaps.len();
                        if list.iter().any(|x| self.stmt_contains_vla(x)) {
                            self.emit_save_rsp(span);
                        }
                        for st in list.iter() {
                            self.lower_stmt(st);
                        }
                        self.leave_cleanup_scope(self.scopes.len() - 1, span);
                        self.restore_snaps_to(snap_depth, span);
                        self.scopes.pop(); self.nested_scopes.pop();
                    }
                    StmtKind::Decl(decl) => self.lower_decl_stmt(decl),
                    StmtKind::NestedFunc(nfd) => self.register_nested(nfd),
                    StmtKind::If { cond, then_s, else_s } => {
                        // Constant condition: lower only the taken branch so
                        // dead calls/refs in the other branch never materialize
                        // (matches GCC at all -O levels for `if (0)` et al).
                        if let Some(k) = self.const_int_of(cond) {
                            let merge_b = self.new_block(None);
                            if k != 0 {
                                self.lower_stmt(then_s);
                                self.br(merge_b);
                                if let Some(es) = else_s {
                                    self.lower_dead_labels(es, Some(merge_b));
                                }
                            } else {
                                if let Some(es) = else_s {
                                    self.lower_stmt(es);
                                }
                                self.br(merge_b);
                                self.lower_dead_labels(then_s, Some(merge_b));
                            }
                            self.switch_to_block(merge_b);
                            return;
                        }
                        let then_b = self.new_block(None);
                        let else_b = self.new_block(None);
                        let merge_b = self.new_block(None);
                        let false_target = if else_s.is_some() { else_b } else { merge_b };
                        self.eval_cond_branch(cond, then_b, false_target, span);
                        self.switch_to_block(then_b);
                        self.lower_stmt(then_s);
                        self.br(merge_b);
                        if let Some(else_s) = else_s {
                            self.switch_to_block(else_b);
                            self.lower_stmt(else_s);
                            self.br(merge_b);
                        }
                        self.switch_to_block(merge_b);
                    }
                    StmtKind::While { cond, body } => {
                        if let Some(k) = self.const_int_of(cond) {
                            if k == 0 {
                                let merge_b = self.new_block(None);
                                self.br(merge_b);
                                self.lower_dead_labels(body, Some(merge_b));
                                self.switch_to_block(merge_b);
                                return;
                            }
                        }
                        let cond_b = self.new_block(None);
                        let body_b = self.new_block(None);
                        let exit_b = self.new_block(None);
                        self.br(cond_b);
                        self.switch_to_block(cond_b);
                        self.eval_cond_branch(cond, body_b, exit_b, span);
                        self.switch_to_block(body_b);
                        let cleanup_depth = self.scopes.len();
                        self.break_stack.push((exit_b, self.vla_snaps.len(), cleanup_depth));
                        self.continue_stack.push((cond_b, self.vla_snaps.len(), cleanup_depth));
                        self.lower_stmt(body);
                        self.break_stack.pop();
                        self.continue_stack.pop();
                        self.br(cond_b);
                        self.switch_to_block(exit_b);
                    }
                    StmtKind::DoWhile { body, cond } => {
                        let body_b = self.new_block(None);
                        let cond_b = self.new_block(None);
                        let exit_b = self.new_block(None);
                        self.br(body_b);
                        self.switch_to_block(body_b);
                        let cleanup_depth = self.scopes.len();
                        self.break_stack.push((exit_b, self.vla_snaps.len(), cleanup_depth));
                        self.continue_stack.push((cond_b, self.vla_snaps.len(), cleanup_depth));
                        self.lower_stmt(body);
                        self.break_stack.pop();
                        self.continue_stack.pop();
                        self.br(cond_b);
                        self.switch_to_block(cond_b);
                        self.eval_cond_branch(cond, body_b, exit_b, span);
                        self.switch_to_block(exit_b);
                    }
                    StmtKind::For { init, cond, post, body } => {
                        self.scopes.push(HashMap::new()); self.nested_scopes.push(HashMap::new());
                        let for_depth = self.scopes.len();
                        if let Some(init_s) = init.as_deref() {
                            // Synthetic Compound from multi-declarator for-init:
                            // its declarations belong to the for scope, not a
                            // nested compound scope (which would pop them
                            // before cond/body lowering).
                            if let StmtKind::Compound(list) = &init_s.kind {
                                for st in list.iter() {
                                    self.lower_stmt(st);
                                }
                            } else {
                                self.lower_stmt(init_s);
                            }
                        }
                        if let Some(cond_e) = cond.as_ref() {
                            if let Some(k) = self.const_int_of(cond_e) {
                                if k == 0 {
                                    let merge_b = self.new_block(None);
                                    self.br(merge_b);
                                    self.lower_dead_labels(body, Some(merge_b));
                                    self.switch_to_block(merge_b);
                                    self.leave_cleanup_scope(for_depth - 1, span);
                                    self.scopes.pop(); self.nested_scopes.pop();
                                    return;
                                }
                            }
                        }
                        let cond_b = self.new_block(None);
                        let post_b = if post.is_some() { Some(self.new_block(None)) } else { None };
                        let body_b = self.new_block(None);
                        let exit_b = self.new_block(None);
                        self.br(cond_b);
                        self.switch_to_block(cond_b);
                        if let Some(cond_e) = cond.as_ref() {
                            self.eval_cond_branch(cond_e, body_b, exit_b, span);
                        } else {
                            self.set_term(Terminator::Br(body_b));
                        }
                        self.switch_to_block(body_b);
                        self.break_stack.push((exit_b, self.vla_snaps.len(), for_depth));
                        self.continue_stack.push((post_b.unwrap_or(cond_b), self.vla_snaps.len(), for_depth));
                        self.lower_stmt(body);
                        self.break_stack.pop();
                        self.continue_stack.pop();
                        self.br(post_b.unwrap_or(cond_b));
                        if post.is_some() {
                            self.switch_to_block(post_b.unwrap());
                            let _ = self.eval_expr(post.as_ref().unwrap());
                            self.br(cond_b);
                        }
                        self.switch_to_block(exit_b);
                        self.leave_cleanup_scope(for_depth - 1, span);
                        self.scopes.pop(); self.nested_scopes.pop();
                    }
                    StmtKind::Switch { cond, body } => {
                        self.lower_switch(cond, body, span);
                    }
                    StmtKind::Return(e) => {
                        let e_c = e.clone();
                        if let Some(ctx) = self.inline_ctxs.last().cloned() {
                            if ctx.ret_ty.is_void() {
                                if let Some(ex) = &e_c {
                                    let _ = self.eval_expr(ex);
                                }
                            } else if let Some(ex) = &e_c {
                                let (v, t) = self.eval_expr(ex);
                                let cv = if is_agg(&ctx.ret_ty) { v } else { self.convert(v, &t, &ctx.ret_ty, span) };
                                self.store_val(ctx.result_addr, cv, &ctx.ret_ty, span);
                            } else {
                                let z = self.const_zero(&ctx.ret_ty, span);
                                self.store_val(ctx.result_addr, z, &ctx.ret_ty, span);
                            }
                            self.run_cleanups_to(ctx.base_depth, span);
                            self.restore_snaps_to(ctx.snap_len, span);
                            let after = ctx.after_b;
                            self.br(after);
                            return;
                        }
                        let ret_ty = self.cur_ret.clone();
                        if ret_ty.is_void() {
                            if let Some(ex) = &e_c {
                                let _ = self.eval_expr(ex);
                            }
                            self.run_cleanups_to(0, span);
                            self.set_term(Terminator::Ret(None));
                        } else if let Some(ex) = &e_c {
                            let (v, t) = if matches!(ex.kind, ExprKind::Call { .. }) {
                                self.eval_call_node(ex, true)
                            } else {
                                self.eval_expr(ex)
                            };
                            let cv = if is_agg(&ret_ty) { v } else { self.convert(v, &t, &ret_ty, span) };
                            self.run_cleanups_to(0, span);
                            self.set_term(Terminator::Ret(Some(cv)));
                        } else {
                            let z = self.const_zero(&ret_ty, span);
                            self.run_cleanups_to(0, span);
                            self.set_term(Terminator::Ret(Some(z)));
                        }
                    }
                    StmtKind::Break => {
                        if let Some(&(t, depth, cleanup_depth)) = self.break_stack.last() {
                            self.run_cleanups_to(cleanup_depth, span);
                            self.restore_snaps_to(depth, span);
                            self.br(t);
                        } else {
                            self.set_term(Terminator::Unreachable);
                        }
                    }
                    StmtKind::Continue => {
                        if let Some(&(t, depth, cleanup_depth)) = self.continue_stack.last() {
                            self.run_cleanups_to(cleanup_depth, span);
                            self.restore_snaps_to(depth, span);
                            self.br(t);
                        } else {
                            self.set_term(Terminator::Unreachable);
                        }
                    }
                    StmtKind::Goto(name) => {
                        let target_depth = self.label_depths.get(name).copied().unwrap_or(0);
                        self.run_cleanups_to(target_depth, span);
                        let b = self.label_block_for(name);
                        self.emit_restore_all_snaps(span);
                        self.br(b);
                    }
                    StmtKind::GotoExpr(e) => {
                        let e_c = (**e).clone();
                        self.lower_goto_expr(&e_c, span);
                    }
                    StmtKind::StaticAssert { cond, msg } => {
                        if let Some(v) = self.const_int_of(cond) {
                            if v == 0 {
                                let m = format!("static assertion failed{}", msg.as_ref().map(|x| format!(": {}", x)).unwrap_or_default());
                                if self.pending_error.is_none() {
                                    self.pending_error = Some(self.err(span, &m));
                                }
                                self.set_term(Terminator::Unreachable);
                            }
                        }
                    }
                    StmtKind::Label { .. } | StmtKind::Case { .. } | StmtKind::CaseRange { .. } | StmtKind::Default(_) => {
                        unreachable!()
                    }
                }
            }
        }
    }

    pub(super) fn lower_decl_stmt(&mut self, decl: &Decl) {
        let span = decl.span;
        self.cache_vla_struct_sizes(&decl.ty.clone(), span, 0);
        if decl.name.is_empty() {
            return;
        }
        if decl.storage == Storage::Typedef {
            if self.type_has_dynamic(&decl.ty, 0) {
                let dt = decl.ty.clone();
                self.eval_param_vla_bounds(&dt, span);
            }
            return;
        }
        if decl.ty.is_func() {
            let sig = sig_of(&decl.ty);
            let emitted = decl.asm_name.clone().unwrap_or_else(|| decl.name.clone());
            self.record_func_symbol(decl.name.clone(), decl.ty.clone(), emitted, sig, has_attr_named(&decl.attrs, &["noreturn"]));
            return;
        }
        if decl.storage == Storage::Extern || decl.storage == Storage::ExternThreadLocal {
            let emitted = decl.asm_name.clone().unwrap_or_else(|| decl.name.clone());
            let tls = decl.storage == Storage::ExternThreadLocal;
            let entry = self.symbols.entry(decl.name.clone()).or_insert(GlobalSym {
                ty: decl.ty.clone(),
                emitted: emitted.clone(),
                is_func: false,
                sig: None,
                noreturn: decl.ty.is_noreturn_func(),
                reg_asm: None,
                tls,
            });
            if tls {
                entry.tls = true;
            }
            if let Some(scope) = self.scopes.last_mut() {
                scope.insert(decl.name.clone(), VarInfo { ty: decl.ty.clone(), kind: VarKind::Global(emitted) });
            }
            return;
        }
        if decl.storage == Storage::Static
            || decl.storage == Storage::StaticThreadLocal
            || decl.storage == Storage::ThreadLocal
        {
            let (mangled, eff_ty) = self.ensure_static_global(decl);
            if let Some(scope) = self.scopes.last_mut() {
                scope.insert(decl.name.clone(), VarInfo { ty: eff_ty, kind: VarKind::Global(mangled) });
            }
            return;
        }
        // automatic local
        let mut eff_ty = decl.ty.clone();
        let mut count_val: Option<ValueId> = None;
        let mut alloca_ty = decl.ty.clone();
        if matches!(&decl.ty.kind, TypeKind::Array { .. }) {
            // VLA (possibly multi-dimensional): allocate total element count
            // times the innermost element type.
            let mut dims: Vec<ArrayLen> = Vec::new();
            let mut cur = decl.ty.clone();
            let mut is_vla = false;
            while let TypeKind::Array { elem, len } = &cur.kind {
                if matches!(len, ArrayLen::Dynamic(_)) { is_vla = true; }
                dims.push(len.clone());
                cur = (**elem).clone();
            }
            if is_vla {
                let sty = self.size_ty();
                let mut acc = self.const_int(1, sty.clone(), span);
                for d in &dims {
                    match d {
                        ArrayLen::Const(n) => {
                            let c = self.const_int(*n as i128, sty.clone(), span);
                            acc = self.emit(InstrKind::BinOp(BinOp::Mul, acc, c), sty.clone(), span);
                        }
                        ArrayLen::Dynamic(e) => {
                            let cv = self.eval_vla_len(e, span);
                            acc = self.emit(InstrKind::BinOp(BinOp::Mul, acc, cv), sty.clone(), span);
                        }
                        ArrayLen::Incomplete => {}
                    }
                }
                count_val = Some(acc);
                alloca_ty = cur;
            } else if let Some(init) = &decl.init {
                eff_ty = self.infer_array_ty(&decl.ty, init);
                alloca_ty = eff_ty.clone();
            }
        } else if self.type_has_dynamic(&decl.ty, 0) {
            // Struct/union with VLA members: allocate runtime byte size.
            if let Some(sz) = self.eval_runtime_size(&decl.ty.clone(), span) {
                count_val = Some(sz);
                alloca_ty = Type::int(8, false);
            }
            if let Some(init) = &decl.init {
                eff_ty = self.infer_array_ty(&decl.ty, init);
            }
        } else if let Some(init) = &decl.init {
            eff_ty = self.infer_array_ty(&decl.ty, init);
            alloca_ty = eff_ty.clone();
        }
        let addr = self.emit(InstrKind::Alloca { count: count_val }, Type::ptr(alloca_ty), span);
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(decl.name.clone(), VarInfo { ty: eff_ty.clone(), kind: VarKind::Local(addr, decl.asm_name.clone()) });
        }
        if let Some(init) = decl.init.clone() {
            self.init_store(addr, &eff_ty, &init, span);
        }
        if let Some(cattr) = decl.attrs.iter().find(|a| a.name == "cleanup") {
            let func = cattr.args.first().and_then(|a| match a {
                crate::ast::AttrArg::Ident(s) => Some(s.clone()),
                crate::ast::AttrArg::Expr(e) => match &e.kind {
                    ExprKind::Ident(n) => Some(n.clone()),
                    _ => None,
                },
                _ => None,
            });
            if let Some(func) = func {
                let depth = self.scopes.len();
                self.cleanups.push((depth, addr, eff_ty.clone(), func));
            }
        }
    }

    /// Lower only the parts of a dead (constant-folded away) region that
    /// remain reachable from outside it: `case`/`default` labels of an
    /// enclosing switch (Duff's device, medce-1.c) and goto labels. Code
    /// from such a label onward lowers normally.
    pub(super) fn lower_dead_labels(&mut self, s: &Stmt, merge: Option<BlockId>) {
        match &s.kind {
            StmtKind::Compound(list) => {
                for st in list.iter() {
                    self.lower_dead_labels(st, merge);
                }
            }
            StmtKind::Case { stmt, .. } | StmtKind::CaseRange { stmt, .. } | StmtKind::Default(stmt) => {
                // NOTE: case blocks are keyed by AST node pointer, so this
                // must traverse the original tree by reference (no clones).
                let key = s as *const Stmt as usize;
                let target = self.switch_stack.last().and_then(|ctx| ctx.blocks.get(&key).copied());
                match target {
                    Some(b) => {
                        self.switch_to_block(b);
                        self.lower_stmt(stmt);
                        if let Some(m) = merge { self.br(m); }
                    }
                    None => self.lower_dead_labels(stmt, merge),
                }
            }
            StmtKind::Label { name, stmt } => {
                let target = self.labels.get(name).copied();
                match target {
                    Some(b) => {
                        self.switch_to_block(b);
                        self.lower_stmt(stmt);
                        if let Some(m) = merge { self.br(m); }
                    }
                    None => self.lower_dead_labels(stmt, merge),
                }
            }
            StmtKind::If { then_s, else_s, .. } => {
                self.lower_dead_labels(then_s, merge);
                if let Some(es) = else_s {
                    self.lower_dead_labels(es, merge);
                }
            }
            StmtKind::While { body, .. } | StmtKind::DoWhile { body, .. } => {
                self.lower_dead_labels(body, merge);
            }
            StmtKind::For { init, body, .. } => {
                if let Some(i) = init {
                    self.lower_dead_labels(i, merge);
                }
                self.lower_dead_labels(body, merge);
            }
            // Nested switch: its cases bind to it, unreachable here. Other
            // statements in dead regions are not lowered.
            _ => {}
        }
    }

    pub(super) fn lower_switch(&mut self, cond: &Expr, body: &Stmt, span: Span) {
        let (cv, ct) = self.eval_expr(cond);
        if !self.norm(&ct).is_integer() && self.pending_error.is_none() {
            self.pending_error = Some(self.err(span, "switch quantity not an integer"));
        }
        let switch_val = if ct.is_integer() { self.convert(cv, &ct, &promote_int(&self.norm(&ct), &self.model), span) } else { cv };
        // collect cases
        let mut recs: Vec<(usize, Vec<i128>)> = Vec::new();
        let mut default_key: Option<usize> = None;
        self.collect_cases(body, &mut recs, &mut default_key);
        let sw_id = self.switch_counter;
        self.switch_counter += 1;
        let entry_b = self.new_block(None);
        let exit_b = self.new_block(None);
        let mut blocks_map: HashMap<usize, BlockId> = HashMap::new();
        let mut cases_term: Vec<(i128, BlockId)> = Vec::new();
        for (idx, (key, values)) in recs.iter().enumerate() {
            let b = self.new_block(Some(format!("__rcc_sw{}_case{}", sw_id, idx)));
            blocks_map.insert(*key, b);
            for v in values {
                cases_term.push((*v, b));
            }
        }
        let default_block = if let Some(dk) = default_key {
            let b = self.new_block(Some(format!("__rcc_sw{}_default", sw_id)));
            blocks_map.insert(dk, b);
            b
        } else {
            // No default: unmatched values exit the switch entirely.
            exit_b
        };
        // Constant controlling expression (e.g. switch(sizeof(*p))): branch
        // straight to the selected case so unselected branches (including
        // compiletime_error defaults) are dead IR.
        let const_key = self.const_int_of(cond);
        if let Some(k) = const_key {
            let sel = cases_term.iter().find(|(v, _)| *v == k).map(|(_, b)| *b).unwrap_or(default_block);
            self.set_term(Terminator::Br(sel));
        } else {
            self.set_term(Terminator::Switch { val: switch_val, default: default_block, cases: cases_term });
        }
        self.break_stack.push((exit_b, self.vla_snaps.len(), self.scopes.len()));
        self.switch_stack.push(SwitchCtx { blocks: blocks_map, default_block });
        self.switch_to_block(entry_b);
        self.lower_stmt(body);
        self.switch_stack.pop();
        self.break_stack.pop();
        self.br(exit_b);
        self.switch_to_block(exit_b);
    }

    pub(super) fn collect_cases(&self, s: &Stmt, recs: &mut Vec<(usize, Vec<i128>)>, default_key: &mut Option<usize>) {
        match &s.kind {
            StmtKind::Switch { .. } => {}
            StmtKind::Case { expr, stmt } => {
                let v = self.const_int_of(expr).unwrap_or(0);
                recs.push((s as *const Stmt as usize, vec![v]));
                self.collect_cases(stmt, recs, default_key);
            }
            StmtKind::CaseRange { lo, hi, stmt } => {
                let lov = self.const_int_of(lo).unwrap_or(0);
                let hiv = self.const_int_of(hi).unwrap_or(0);
                let mut vals = Vec::new();
                if lov <= hiv && hiv - lov < 65536 {
                    let mut x = lov;
                    loop {
                        vals.push(x);
                        if x == hiv {
                            break;
                        }
                        x += 1;
                    }
                } else {
                    vals.push(lov);
                }
                recs.push((s as *const Stmt as usize, vals));
                self.collect_cases(stmt, recs, default_key);
            }
            StmtKind::Default(stmt) => {
                *default_key = Some(s as *const Stmt as usize);
                self.collect_cases(stmt, recs, default_key);
            }
            _ => {
                each_sub_stmt(s, &mut |sub| self.collect_cases(sub, recs, default_key));
            }
        }
    }

    pub(super) fn lower_goto_expr(&mut self, e: &Expr, span: Span) {
        let (v, vt) = self.eval_expr(e);
        // direct const block address?
        let direct_label: Option<String> = {
            // find the defining instr by scanning builder blocks in current function
            let b = self.builder.as_ref().unwrap();
            let mut found = None;
            'outer: for blk in &b.blocks {
                for ins in &blk.instrs {
                    if ins.id == v {
                        if let InstrKind::ConstBlockAddr(_, l) = &ins.kind {
                            found = Some(l.clone());
                        }
                        break 'outer;
                    }
                }
            }
            found
        };
        if let Some(l) = direct_label {
            let b = self.label_block_for(&l);
            self.br(b);
            return;
        }
        let _ = vt;
        if self.goto_labels.is_empty() {
            self.set_term(Terminator::Unreachable);
            return;
        }
        // compare chain against each collected label address
        let labels = self.goto_labels.clone();
        let mut remaining: Vec<String> = labels;
        loop {
            if remaining.is_empty() {
                self.set_term(Terminator::Unreachable);
                return;
            }
            let lab = remaining[0].clone();
            let target = self.label_block_for(&lab);
            let ptr_ty = Type::ptr(Type::void());
            let cand = self.emit(InstrKind::ConstBlockAddr(self.cur_fn_name.clone(), lab.clone()), ptr_ty, span);
            let eq = self.emit(InstrKind::BinOp(BinOp::Eq, v, cand), Type::int(32, true), span);
            if remaining.len() == 1 {
                self.set_term(Terminator::CondBr { cond: eq, t: target, f: target });
                return;
            }
            let next_b = self.new_block(None);
            self.set_term(Terminator::CondBr { cond: eq, t: target, f: next_b });
            self.switch_to_block(next_b);
            remaining.remove(0);
        }
    }
}

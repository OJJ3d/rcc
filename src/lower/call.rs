use super::*;

impl<'a> Lowerer<'a> {
    // ---------- calls ----------

    pub(super) fn default_promote(&mut self, v: ValueId, t: &Type, span: Span) -> (ValueId, Type) {
        let nt = self.norm(t);
        if matches!(&nt.kind, TypeKind::Float { bits: 32 }) {
            let r = self.convert(v, t, &Type::float_ty(64), span);
            return (r, Type::float_ty(64));
        }
        if nt.is_integer() {
            let bits = ty_bits(&nt, &self.model, self.structs());
            if bits < 32 || matches!(nt.kind, TypeKind::Bool) {
                return self.promote(v, t, span);
            }
        }
        (v, t.clone())
    }

    /// Map a va_list lvalue to the va_list struct pointer: address-of for a
    /// local va_list array object (x86-64), loaded pointer value when the
    /// va_list was passed by value (decayed array parameter) or is a native
    /// pointer type (i386 char*).
    pub(super) fn va_list_ptr(&mut self, lv: &LValue, span: Span) -> ValueId {
        // RISC-V `va_list` is a native void * lvalue: pass the address of the
        // va_list variable so the backend can update the pointer in place.
        if self.opts.arch == crate::target::Arch::Riscv64 {
            return lv.addr;
        }
        if lv.ty.is_pointer() {
            self.load_val(lv.addr, &lv.ty, span).0
        } else {
            lv.addr
        }
    }

    pub(super) fn eval_inline_call(&mut self, fd: &FuncDef, args: &[Expr], span: Span) -> (ValueId, Type) {
        let (ret_ty, param_tys, is_variadic): (Type, Vec<Type>, bool) = match &fd.ty.kind {
            TypeKind::Func { ret, params, variadic } => ((**ret).clone(), params.clone(), *variadic),
            _ => (Type::void(), Vec::new(), false),
        };
        // Evaluate arguments in the caller environment.
        let mut arg_vals: Vec<(ValueId, Type)> = Vec::new();
        for a in args {
            arg_vals.push(self.eval_expr(a));
        }
        let mut va_pack: Option<Vec<(ValueId, Type)>> = None;
        if is_variadic {
            for idx in param_tys.len()..arg_vals.len() {
                let (v, t) = arg_vals[idx].clone();
                let (pv, pt) = self.default_promote(v, &t, span);
                arg_vals[idx] = (pv, pt);
            }
            va_pack = Some(arg_vals[param_tys.len()..].to_vec());
        }
        let result_addr = if ret_ty.is_void() {
            self.const_int(0, Type::int(32, true), span)
        } else {
            self.alloca_temp(&ret_ty, span)
        };
        let after_b = self.new_block(None);
        let body: Vec<Stmt> = fd.body.clone().unwrap_or_default();
        // Save/restore caller label bindings shadowed by inlinee labels.
        let mut label_names: Vec<String> = Vec::new();
        for s in &body {
            collect_label_defs_stmt(s, &mut label_names);
        }
        let mut saved_labels: Vec<(String, Option<BlockId>)> = Vec::new();
        for name in &label_names {
            saved_labels.push((name.clone(), self.labels.remove(name)));
            let b = self.new_block(Some(name.clone()));
            self.labels.insert(name.clone(), b);
        }
        let mut saved_label_depths: Vec<(String, Option<usize>)> = Vec::new();
        let saved_goto_len = self.goto_labels.len();
        {
            let mut gn: Vec<String> = Vec::new();
            for s in &body {
                collect_label_addrs_stmt(s, &mut gn);
            }
            for n in gn {
                if !self.goto_labels.contains(&n) { self.goto_labels.push(n); }
            }
        }
        let saved_scope_floor = self.scope_floor;
        self.scopes.push(HashMap::new()); self.nested_scopes.push(HashMap::new());
        self.scope_floor = self.scopes.len() - 1;
        let mut inline_label_depths: HashMap<String, usize> = HashMap::new();
        for s in &body {
            collect_label_depths_stmt(s, self.scopes.len(), &mut inline_label_depths);
        }
        for (name, depth) in inline_label_depths {
            let old = self.label_depths.insert(name.clone(), depth);
            saved_label_depths.push((name, old));
        }
        for (i, pty_raw) in param_tys.iter().enumerate() {
            let pty = adjust_param_ty(pty_raw);
            let addr = self.alloca_temp(&pty, span);
            if let Some((v, t)) = arg_vals.get(i) {
                let cv = self.convert(*v, t, &pty, span);
                self.store_val(addr, cv, &pty, span);
            }
            let pname = fd.param_names.get(i).cloned().unwrap_or_default();
            if !pname.is_empty() {
                self.scopes.last_mut().unwrap().insert(pname, VarInfo { ty: pty, kind: VarKind::Local(addr) });
            }
        }
        let saved_ret = std::mem::replace(&mut self.cur_ret, ret_ty.clone());
        let saved_last = self.cur_last_param;
        self.cur_last_param = if param_tys.is_empty() { 0 } else { param_tys.len() - 1 };
        let base_depth = self.scopes.len() - 1;
        let snap_len = self.vla_snaps.len();
        self.inline_ctxs.push(InlineCtx { result_addr, ret_ty: ret_ty.clone(), after_b, base_depth, snap_len, va_pack });
        self.inline_active.push(fd.name.clone());
        for s in &body {
            self.lower_stmt(s);
        }
        self.leave_cleanup_scope(base_depth, span);
        self.inline_active.pop();
        self.inline_ctxs.pop();
        // Terminate the inlinee's fallthrough block (e.g. an if-merge with
        // no terminator yet) into after_b; no-op if already terminated.
        self.br(after_b);
        self.cur_ret = saved_ret;
        self.cur_last_param = saved_last;
        self.scopes.pop(); self.nested_scopes.pop();
        self.scope_floor = saved_scope_floor;
        for (name, old) in saved_labels {
            match old {
                Some(b) => { self.labels.insert(name, b); }
                None => { self.labels.remove(&name); }
            }
        }
        for (name, old) in saved_label_depths {
            match old {
                Some(d) => { self.label_depths.insert(name, d); }
                None => { self.label_depths.remove(&name); }
            }
        }
        self.goto_labels.truncate(saved_goto_len);
        self.switch_to_block(after_b);
        if ret_ty.is_void() {
            (self.const_int(0, Type::int(32, true), span), Type::void())
        } else {
            self.load_val(result_addr, &ret_ty, span)
        }
    }

    pub(super) fn eval_call_node(&mut self, e: &Expr, tail_hint: bool) -> (ValueId, Type) {
        let span = e.span;
        let (func, args) = match &e.kind {
            ExprKind::Call { func, args } => (func.as_ref(), args.as_slice()),
            _ => unreachable!(),
        };
        if let ExprKind::Ident(name) = &func.kind {
            if name == "__builtin_va_arg_pack_len" && args.is_empty() {
                let n: i128 = self.inline_ctxs.iter().rev()
                    .find_map(|c| c.va_pack.as_ref())
                    .map(|p| p.len() as i128)
                    .unwrap_or(-1);
                let z = self.const_int(n, Type::int(32, true), span);
                return (z, Type::int(32, true));
            }
        }
        // GNU nested function direct call: resolve to the mangled
        // out-of-line copy and pass the static chain (codegen loads it
        // into %r10 just before the call).
        let mut pending_chain: Option<ValueId> = None;
        let mut nested_direct: Option<(String, Option<FuncSig>)> = None;
        let mut callee_noreturn = false;
        if let ExprKind::Ident(name) = &func.kind {
            if self.lookup_var(name).is_none() {
                if let Some(info) = self.lookup_nested(name) {
                    pending_chain = Some(info.chain);
                    callee_noreturn = info.noreturn;
                    nested_direct = Some((info.mangled.clone(), info.sig.clone()));
                }
            }
        }
        // atomic / builtin routing for direct calls
        let mut attr_diag: Option<(String, bool)> = None;
        if let ExprKind::Ident(name) = &func.kind {
            if self.lookup_var(name).is_none() && nested_direct.is_none() {
                if let Some(msg) = self.error_attrs.get(name).cloned() {
                    attr_diag = Some((msg, true));
                } else if let Some(msg) = self.warn_attrs.get(name).cloned() {
                    attr_diag = Some((msg, false));
                }
                if let Some(fd) = self.inline_defs.get(name).cloned() {
                    if !self.inline_active.contains(name) {
                        // Budget: expanding a large static always-inline body
                        // into an already-large caller multiplies optimizer/
                        // codegen costs superlinearly; keep the out-of-line
                        // local copy instead (DCE reachability retains it).
                        let over_budget = !has_attr_named(&fd.attrs, &["always_inline"])
                            && !self.single_call_static.contains(&fd.name)
                            && fd.storage == Storage::Static
                            && self.inline_sizes.get(name).copied().unwrap_or(0) > 8000
                            && self.cur_instr_count > 2000;
                        if !over_budget {
                            let inline_noreturn = has_attr_named(&fd.attrs, &["noreturn"])
                                || fd.ty.is_noreturn_func()
                                || self.symbols.get(name).map(|s| s.noreturn).unwrap_or(false);
                            let res = self.eval_inline_call(&fd, args, span);
                            if inline_noreturn {
                                self.set_term(Terminator::Unreachable);
                            }
                            return res;
                        }
                    }
                }
                if name.starts_with("__atomic_") || name.starts_with("__sync_") {
                    if let Some(r) = self.atomic_builtin(name, args, span) {
                        return r;
                    }
                }
                if let Some(stripped) = name.strip_prefix("__builtin_") {
                    if is_special_builtin(stripped) {
                        return self.eval_builtin(name, args, span);
                    }
                }
                // GCC folds plain fabs/fabsf/fabsl/abs/labs/llabs/signbit as
                // builtins too (no libm call); honor a user definition of
                // fabs in this TU (abs-family folding matches GCC even
                // against a later definition).
                if matches!(name.as_str(), "abs" | "labs" | "llabs") {
                    return self.eval_builtin(name, args, span);
                }
                // Plain alloca() with no user definition in this TU folds to
                // the builtin (GCC does this even undeclared, gnu89 style).
                if name.as_str() == "alloca" {
                    let user_defined = self.tu.decls.iter().any(|d| matches!(d, crate::ast::ExtDecl::Func(fd) if fd.name == *name && fd.body.is_some()));
                    if !user_defined {
                        return self.eval_builtin(name, args, span);
                    }
                }
                if matches!(name.as_str(), "fabs" | "fabsf" | "fabsl" | "signbit") {
                    let user_defined = self.tu.decls.iter().any(|d| matches!(d, crate::ast::ExtDecl::Func(fd) if fd.name == *name && fd.body.is_some()));
                    if !user_defined {
                        return self.eval_builtin(name, args, span);
                    }
                }
            }
        }
        // resolve callee
        let mut direct: Option<(String, Option<FuncSig>)> = None;
        let mut callee_val: Option<(ValueId, Type)> = None;
        let mut sig: Option<FuncSig> = None;
        if let ExprKind::Ident(name) = &func.kind {
            if self.lookup_var(name).is_none() {
                if let Some(nd) = &nested_direct {
                    direct = Some(nd.clone());
                    sig = nd.1.clone();
                } else if let Some(sym) = self.symbols.get(name).cloned() {
                    if sym.is_func {
                        direct = Some((sym.emitted.clone(), sym.sig.clone()));
                        sig = sym.sig.clone();
                        callee_noreturn = sym.noreturn || sym.ty.is_noreturn_func();
                    } else if sym.ty.is_pointer() {
                        // function pointer variable
                        let (v, t) = self.eval_expr(func);
                        sig = sig_of(&t).or_else(|| t.pointee().and_then(sig_of));
                        callee_noreturn = sym.noreturn || sym.ty.is_noreturn_func() || t.is_noreturn_func();
                        callee_val = Some((v, t));
                    } else {
                        direct = Some((sym.emitted.clone(), sym.sig.clone()));
                        sig = sym.sig.clone();
                    }
                } else {
                    let emitted = name.strip_prefix("__builtin_").unwrap_or(name.as_str()).to_string();
                    direct = Some((emitted, None));
                }
            }
        }
        if direct.is_none() && callee_val.is_none() {
            let (v, t) = self.eval_expr(func);
            callee_noreturn = t.is_noreturn_func() || t.decay().is_noreturn_func();
            let td = t.decay();
            sig = sig_of(&td).or_else(|| td.pointee().and_then(sig_of));
            callee_val = Some((v, t));
        }
        if sig.is_none() {
            if let Some((_, Some(s))) = &direct {
                sig = Some(s.clone());
            }
        }
        let ret_ty = sig.as_ref().map(|s| s.ret.clone()).unwrap_or_else(|| self.type_of_expr(e));
        // evaluate args (expanding __builtin_va_arg_pack in the enclosing
        // always_inline variadic expansion)
        let mut call_items: Vec<CallArgItem> = Vec::new();
        for arg in args {
            if is_va_arg_pack_call(arg) {
                if let Some(pack) = self.inline_ctxs.iter().rev().find_map(|c| c.va_pack.as_ref()).cloned() {
                    for (v, t) in pack {
                        call_items.push(CallArgItem::Val(v, t));
                    }
                    continue;
                }
            }
            call_items.push(CallArgItem::Expr(arg));
        }
        let mut arg_vals: Vec<ValueId> = Vec::new();
        let mut arg_sizes: Vec<Option<ValueId>> = Vec::new();
        for (i, item) in call_items.iter().enumerate() {
            if let CallArgItem::Val(v, t) = item {
                let mut handled = false;
                if let Some(s) = &sig {
                    if i < s.params.len() {
                        let pty = adjust_param_ty(&s.params[i]);
                        let cv = if is_agg(&pty) { *v } else { self.convert(*v, t, &pty, span) };
                        arg_vals.push(cv);
                        arg_sizes.push(None);
                        handled = true;
                    }
                }
                if !handled {
                    arg_vals.push(*v);
                    arg_sizes.push(None);
                }
                continue;
            }
            let arg = match item { CallArgItem::Expr(e) => *e, _ => unreachable!() };
            let mut handled = false;
            if let Some(s) = &sig {
                if i < s.params.len() {
                    let pty = adjust_param_ty(&s.params[i]);
                    // Dynamic-size aggregate args travel by address: the
                    // loaded value's home would hold zero static bytes, so
                    // hand gen_call the lvalue address + runtime size.
                    let dyn_agg = is_agg(&pty) && self.type_has_dynamic(&pty, 0);
                    let cv = if dyn_agg {
                        self.eval_lvalue(arg).addr
                    } else {
                        let (v, t) = self.eval_expr(arg);
                        if is_agg(&pty) { v } else { self.convert(v, &t, &pty, span) }
                    };
                    arg_vals.push(cv);
                    let sz = if dyn_agg {
                        self.eval_runtime_size(&pty, span)
                    } else { None };
                    arg_sizes.push(sz);
                    handled = true;
                }
            }
            if !handled {
                let aty = self.type_of_expr(arg);
                let dyn_agg = is_agg(&aty) && self.type_has_dynamic(&aty, 0);
                let pv = if dyn_agg {
                    self.eval_lvalue(arg).addr
                } else {
                    let (v, t) = self.eval_expr(arg);
                    let (pv, _) = self.default_promote(v, &t, span);
                    pv
                };
                arg_vals.push(pv);
                let sz = if dyn_agg {
                    self.eval_runtime_size(&aty, span)
                } else { None };
                arg_sizes.push(sz);
            }
        }
        let callee = if let Some((v, _)) = callee_val {
            v
        } else if let Some((emitted, s)) = &direct {
            let fty = match s {
                Some(sg) => Type::func(sg.ret.clone(), sg.params.clone(), sg.variadic),
                None => Type::func(Type::int(32, true), vec![], true),
            };
            self.const_global(emitted, 0, Type::ptr(fty), span)
        } else {
            self.const_int(0, Type::ptr(Type::void()), span)
        };
        let tail = tail_hint
            && sig.as_ref().map(|s| self.norm(&s.ret).unqualified() == self.norm(&self.cur_ret).unqualified()).unwrap_or(false);
        let call = self.emit(InstrKind::Call { callee, args: arg_vals, sizes: arg_sizes, tail, chain: pending_chain }, ret_ty.clone(), span);
        if let Some((msg, is_error)) = attr_diag {
            self.deferred_attr_diags.push((call, span, msg, is_error));
        }
        if callee_noreturn {
            // A call to a __noreturn function never falls through: close the
            // block so no epilogue or code after the call is emitted.
            self.set_term(Terminator::Unreachable);
        }
        (call, ret_ty)
    }

    // ---------- builtins ----------

    pub(super) fn pseudo_call(&mut self, key: &str, arg: ValueId, ret_ty: Type, span: Span) -> (ValueId, Type) {
        let callee = self.const_global(&format!("@builtin.{}", key), 0, Type::ptr(Type::func(Type::void(), vec![], true)), span);
        let ty = ret_ty.clone();
        let c = self.emit(InstrKind::Call { callee, args: vec![arg], sizes: vec![None], tail: false, chain: None }, ty, span);
        (c, ret_ty)
    }

}

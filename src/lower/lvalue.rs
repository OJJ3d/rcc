use super::*;

impl<'a> Lowerer<'a> {
    // ---------- lvalues ----------

    pub(super) fn align_up_val(&mut self, v: ValueId, ty: &Type, al: usize, span: Span) -> ValueId {
        if al <= 1 {
            return v;
        }
        let sty = self.size_ty();
        let c = self.const_int((al - 1) as i128, sty.clone(), span);
        let added = self.emit(InstrKind::BinOp(BinOp::Add, v, c), sty.clone(), span);
        let mask = self.const_int(-(al as i128), sty.clone(), span);
        let _ = ty;
        self.emit(InstrKind::BinOp(BinOp::BitAnd, added, mask), sty, span)
    }

    /// Runtime byte offset of a field path in a (possibly VLA-containing)
    /// struct: fields after a VLA member sit at runtime offsets.
    pub(super) fn dyn_field_offset(&mut self, ty: &Type, path: &[usize], span: Span) -> ValueId {
        let sty = self.size_ty();
        let mut off = self.const_int(0, sty.clone(), span);
        if path.is_empty() {
            return off;
        }
        let info = match &ty.kind {
            TypeKind::Struct(id) | TypeKind::Union(id) => match self.structs().structs.get(*id as usize) {
                Some(i) => i.clone(),
                None => return off,
            },
            _ => return off,
        };
        let is_union = matches!(ty.kind, TypeKind::Union(_));
        for (fi, f) in info.fields.iter().enumerate() {
            if fi == path[0] {
                if !is_union {
                    let al = align_of(&f.ty, &self.model, self.structs());
                    off = self.align_up_val(off, &f.ty, al, span);
                }
                if path.len() > 1 {
                    let sub = self.dyn_field_offset(&f.ty, &path[1..], span);
                    off = self.emit(InstrKind::BinOp(BinOp::Add, off, sub), sty, span);
                }
                return off;
            }
            if is_union {
                continue;
            }
            let al = align_of(&f.ty, &self.model, self.structs());
            off = self.align_up_val(off, &f.ty, al, span);
            if let Some(fsz) = self.runtime_size_or_const(&f.ty, span) {
                let fszv = self.convert(fsz, &self.size_ty(), &sty, span);
                off = self.emit(InstrKind::BinOp(BinOp::Add, off, fszv), sty.clone(), span);
            }
        }
        off
    }

    pub(super) fn member_addr(&mut self, base_addr: ValueId, base_ty: &Type, field: &str, span: Span) -> (ValueId, Type, Option<crate::ast::Bitfield>) {
        let (off, fty, bf) = field_byte_offset(base_ty, field, self.structs())
            .unwrap_or((0, Type::int(32, true), None));
        if bf.is_none() && self.type_has_dynamic(base_ty, 0) {
            if let Some((_, path)) = struct_field_info(base_ty, field, self.structs()) {
                if !path.is_empty() {
                    let ov = self.dyn_field_offset(base_ty, &path, span);
                    let addr = self.emit(InstrKind::PtrAdd(base_addr, ov), Type::ptr(fty.clone()), span);
                    return (addr, fty, bf);
                }
            }
        }
        let addr = self.ptr_add_offset(base_addr, off as i64, Type::ptr(fty.clone()), span);
        (addr, fty, bf)
    }

    pub(super) fn eval_lvalue(&mut self, e: &Expr) -> LValue {
        let span = e.span;
        match &e.kind {
            ExprKind::Ident(name) => {
                if let Some(var) = self.lookup_var(name) {
                    return match var.kind {
                        VarKind::Local(a) => LValue { addr: a, ty: var.ty, bf: None },
                        VarKind::Capture(idx) => {
                            let ty = var.ty.clone();
                            let a = self.capture_ptr(idx, &ty, span);
                            LValue { addr: a, ty, bf: None }
                        }
                        VarKind::Global(emitted) => {
                            let ty = var.ty.clone();
                            let a = self.const_global(&emitted, 0, Type::ptr(ty.clone()), span);
                            LValue { addr: a, ty, bf: None }
                        }
                    };
                }
                if let Some(sym) = self.symbols.get(name).cloned() {
                    if let Some(regname) = &sym.reg_asm {
                        // Register-asm variable: snapshot the register into
                        // a temp (reads are current; writes discarded).
                        let ty = sym.ty.clone();
                        let tmp = self.alloca_temp(&ty, span);
                        let v = self.emit(InstrKind::ConstReg(regname.clone()), ty.clone(), span);
                        self.store_val(tmp, v, &ty, span);
                        return LValue { addr: tmp, ty, bf: None };
                    }
                    let a = self.const_global(&sym.emitted, 0, Type::ptr(sym.ty.clone()), span);
                    return LValue { addr: a, ty: sym.ty, bf: None };
                }
                if self.enum_const(name).is_some() {
                    let a = self.const_int(0, Type::ptr(Type::int(32, true)), span);
                    return LValue { addr: a, ty: Type::int(32, true), bf: None };
                }
                if let Some(info) = self.lookup_nested(name) {
                    // Address of a nested function taken as a value. Calls
                    // through it cannot set the static chain (no trampoline
                    // yet); direct calls by name are handled in eval_call_node.
                    let fty = match &info.sig {
                        Some(sg) => Type::func(sg.ret.clone(), sg.params.clone(), sg.variadic),
                        None => Type::func(Type::int(32, true), vec![], true),
                    };
                    let a = self.const_global(&info.mangled, 0, Type::ptr(fty.clone()), span);
                    return LValue { addr: a, ty: fty, bf: None };
                }
                // Undeclared identifier used as a value: diagnose like GCC
                // (configure probes rely on the failure). Keep the implicit
                // extern fallback so codegen can continue for the message.
                if self.pending_error.is_none() {
                    self.pending_error = Some(self.err(span, &format!("\u{2018}{}\u{2019} undeclared (first use in this function)", name)));
                }
                self.symbols.insert(
                    name.clone(),
                    GlobalSym { ty: Type::int(32, true), emitted: name.clone(), is_func: false, sig: None, noreturn: false, reg_asm: None, tls: false },
                );
                let a = self.const_global(name, 0, Type::ptr(Type::int(32, true)), span);
                LValue { addr: a, ty: Type::int(32, true), bf: None }
            }
            ExprKind::StrLit { bytes, ty } => {
                let label = self.string_label(bytes, ty);
                let a = self.const_global(&label, 0, Type::ptr(ty.clone()), span);
                LValue { addr: a, ty: ty.clone(), bf: None }
            }
            ExprKind::Unary { op: UnOp::Deref, expr } => {
                let (v, vt) = self.eval_expr(expr);
                let pointee = vt.pointee().cloned().unwrap_or_else(|| {
                    match &vt.kind {
                        TypeKind::Array { elem, .. } => (**elem).clone(),
                        _ => Type::void(),
                    }
                });
                LValue { addr: v, ty: pointee, bf: None }
            }
            ExprKind::Member { obj, field, arrow } => {
                if *arrow {
                    let (pv, pt) = self.eval_expr(obj);
                    let base_ty = match &pt.kind {
                        TypeKind::Pointer(p) => (**p).clone(),
                        TypeKind::Array { elem, .. } => (**elem).clone(),
                        _ => Type::int(32, true),
                    };
                    let (addr, fty, bf) = self.member_addr(pv, &base_ty, field, span);
                    LValue { addr, ty: fty, bf }
                } else {
                    let lv = self.eval_lvalue(obj);
                    let base_ty = lv.ty.clone();
                    let (addr, fty, bf) = self.member_addr(lv.addr, &base_ty, field, span);
                    LValue { addr, ty: fty, bf }
                }
            }
            ExprKind::Index { base, idx } => {
                let bt = self.type_of_expr(base);
                let it = self.type_of_expr(idx);
                let (ptr_e, idx_e) = if bt.is_integer() && (it.is_pointer() || it.is_array()) {
                    (idx, base)
                } else {
                    (base, idx)
                };
                let pt = self.type_of_expr(ptr_e);
                let (pval, elem_ty) = if pt.is_array() {
                    let lv = self.eval_lvalue(ptr_e);
                    let elem = match &lv.ty.kind {
                        TypeKind::Array { elem, .. } => (**elem).clone(),
                        _ => Type::int(32, true),
                    };
                    (lv.addr, elem)
                } else {
                    let (v, vt) = self.eval_expr(ptr_e);
                    let elem = vt.pointee().cloned().unwrap_or_else(|| Type::int(32, true));
                    (v, elem)
                };
                let (iv, ity) = self.eval_expr(idx_e);
                let scaled = self.scale_index(iv, &ity, &elem_ty, span);
                let addr = self.emit(InstrKind::PtrAdd(pval, scaled), Type::ptr(elem_ty.clone()), span);
                LValue { addr, ty: elem_ty, bf: None }
            }
            ExprKind::Ternary { cond, then_e, else_e, .. } => {
                let (cv, ct) = self.eval_expr(cond);
                let cb = self.to_bool(cv, &ct, span);
                let lv1 = self.eval_lvalue(then_e);
                let lv2 = self.eval_lvalue(else_e);
                let addr = self.emit(
                    InstrKind::Select { cond: cb, a: lv1.addr, b: lv2.addr },
                    Type::ptr(lv1.ty.clone()),
                    span,
                );
                let bf = if lv1.bf.is_some() { lv1.bf.clone() } else { lv2.bf.clone() };
                LValue { addr, ty: lv1.ty, bf }
            }
            ExprKind::Comma { lhs, rhs } => {
                let _ = self.eval_expr(lhs);
                self.eval_lvalue(rhs)
            }
            ExprKind::StmtExpr { body } => self.eval_stmt_expr_lvalue(body, span),
            ExprKind::Generic { controlling, assoc, fallback } => {
                let chosen = self.generic_chosen_expr(controlling, assoc, fallback).clone();
                self.eval_lvalue(&chosen)
            }
            ExprKind::CompoundLit { ty, init } => {
                let ty = ty.clone();
                let addr = self.alloca_temp(&ty, span);
                self.init_store(addr, &ty, init, span);
                LValue { addr, ty, bf: None }
            }
            ExprKind::Cast { ty, expr } => {
                let lv = self.eval_lvalue(expr);
                LValue { addr: lv.addr, ty: ty.clone(), bf: None }
            }
            ExprKind::Assign { lhs, .. } => {
                // GNU statement-expression ending in an assignment: the
                // result lvalue is the assignment's LHS (evaluated again
                // for its address; assignment itself evaluated once here).
                let ec = e.clone();
                let _ = self.eval_expr(&ec);
                self.eval_lvalue(lhs)
            }
            _ => {
                let (v, vt) = self.eval_expr(e);
                if is_agg(&vt) && self.type_has_dynamic(&vt, 0) {
                    if let Some(sv) = self.eval_runtime_size(&vt, span) {
                        let addr = self.emit(InstrKind::Alloca { count: Some(sv) }, Type::ptr(vt.clone()), span);
                        self.emit(InstrKind::AggCopyFromValue { dst: addr, src: v, size: Some(sv) }, vt.clone(), span);
                        return LValue { addr, ty: vt, bf: None };
                    }
                }
                let addr = self.alloca_temp(&vt, span);
                self.store_val(addr, v, &vt, span);
                LValue { addr, ty: vt, bf: None }
            }
        }
    }

    pub(super) fn eval_stmt_expr_lvalue(&mut self, body: &[Stmt], span: Span) -> LValue {
        self.scopes.push(HashMap::new()); self.nested_scopes.push(HashMap::new());
        let mut result: Option<LValue> = None;
        let n = body.len();
        for (idx, s) in body.iter().enumerate() {
            if idx + 1 == n && Self::stmt_expr_tail_starts_expr(s) {
                result = Some(self.lower_stmt_expr_tail_lvalue(s));
                continue;
            }
            self.lower_stmt(s);
        }
        self.leave_cleanup_scope(self.scopes.len() - 1, span);
        self.scopes.pop(); self.nested_scopes.pop();
        match result {
            Some(lv) => lv,
            None => {
                let a = self.const_int(0, Type::ptr(Type::void()), span);
                LValue { addr: a, ty: Type::void(), bf: None }
            }
        }
    }
}

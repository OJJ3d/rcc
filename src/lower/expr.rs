use super::*;

impl<'a> Lowerer<'a> {

    // ---------- expressions ----------

    /// Runtime size for VLA types (product of dimension expressions times base
    /// element size). Returns None when the type has a compile-time size or an
    /// incomplete dimension.
    pub(super) fn type_has_dynamic(&self, ty: &Type, depth: usize) -> bool {
        if depth > 40 { return false; }
        match &ty.kind {
            TypeKind::Array { elem, len } => {
                matches!(len, crate::ast::ArrayLen::Dynamic(_)) || self.type_has_dynamic(elem, depth + 1)
            }
            TypeKind::Struct(id) | TypeKind::Union(id) => {
                self.structs().structs.get(*id as usize)
                    .map(|info| info.fields.iter().any(|f| self.type_has_dynamic(&f.ty, depth + 1)))
                    .unwrap_or(false)
            }
            _ => false,
        }
    }

    pub(super) fn eval_runtime_size(&mut self, ty: &Type, span: Span) -> Option<ValueId> {
        if !self.type_has_dynamic(ty, 0) {
            return None;
        }
        let struct_id = match &ty.kind {
            TypeKind::Struct(id) | TypeKind::Union(id) => Some(*id),
            _ => None,
        };
        if let Some(id) = struct_id {
            if let Some(&v) = self.vla_size_cache.get(&id) {
                return Some(v);
            }
        }
        let r = self.runtime_size_rec(ty, span)?;
        if let Some(id) = struct_id {
            self.vla_size_cache.insert(id, r);
        }
        Some(r)
    }

    /// Evaluate a VLA dimension expression once and cache the size_t value
    /// keyed by its source span. Clones of the declared type reuse the cached
    /// IR value for sizeof/pointer arithmetic instead of re-evaluating the
    /// side-effecting bound expression later.
    pub(super) fn eval_vla_len(&mut self, e: &Expr, span: Span) -> ValueId {
        if let Some(&v) = self.vla_bound_cache.get(&e.span) {
            return v;
        }
        let (v, t) = self.eval_expr(e);
        let sty = self.size_ty();
        let cv = self.convert(v, &t, &sty, span);
        self.vla_bound_cache.insert(e.span, cv);
        cv
    }

    pub(super) fn eval_param_vla_bounds(&mut self, ty: &Type, span: Span) {
        match &ty.kind {
            TypeKind::Array { elem, len } => {
                if let ArrayLen::Dynamic(e) = len {
                    let ec = (**e).clone();
                    let _ = self.eval_vla_len(&ec, span);
                }
                let et = (**elem).clone();
                self.eval_param_vla_bounds(&et, span);
            }
            TypeKind::Pointer(inner) => {
                let it = (**inner).clone();
                if !it.is_func() {
                    self.eval_param_vla_bounds(&it, span);
                }
            }
            _ => {}
        }
    }

    /// Evaluate and cache sizes of VLA-containing struct types in `ty`
    /// at their declaration point.
    pub(super) fn cache_vla_struct_sizes(&mut self, ty: &Type, span: Span, depth: usize) {
        if depth > 40 {
            return;
        }
        match &ty.kind {
            TypeKind::Array { elem, .. } => {
                let e = (**elem).clone();
                self.cache_vla_struct_sizes(&e, span, depth + 1);
            }
            TypeKind::Struct(id) | TypeKind::Union(id) => {
                let id = *id;
                if self.type_has_dynamic(ty, 0) && !self.vla_size_cache.contains_key(&id) {
                    let tyc = ty.clone();
                    let _ = self.eval_runtime_size(&tyc, span);
                }
                let fields: Vec<Type> = self.structs().structs.get(id as usize)
                    .map(|s| s.fields.iter().map(|f| f.ty.clone()).collect())
                    .unwrap_or_default();
                for ft in &fields {
                    self.cache_vla_struct_sizes(ft, span, depth + 1);
                }
            }
            _ => {}
        }
    }

    pub(super) fn runtime_size_or_const(&mut self, ty: &Type, span: Span) -> Option<ValueId> {
        if !self.type_has_dynamic(ty, 0) {
            if let Some(sz) = size_of(ty, &self.model, self.structs()) {
                let sty = self.size_ty();
                return Some(self.const_int(sz as i128, sty, span));
            }
        }
        self.runtime_size_rec(ty, span)
    }

    pub(super) fn runtime_size_rec(&mut self, ty: &Type, span: Span) -> Option<ValueId> {
        use crate::ast::ArrayLen;
        let sty = self.size_ty();
        match &ty.kind {
            TypeKind::Array { elem, len } => {
                let es = self.runtime_size_or_const(elem, span)?;
                let nv = match len {
                    ArrayLen::Const(n) => self.const_int(*n as i128, sty.clone(), span),
                    ArrayLen::Dynamic(e) => self.eval_vla_len(e, span),
                    ArrayLen::Incomplete => return None,
                };
                Some(self.emit(InstrKind::BinOp(BinOp::Mul, es, nv), sty, span))
            }
            TypeKind::Struct(id) => {
                let info = self.structs().structs.get(*id as usize)?.clone();
                let mut acc = self.const_int(0, sty.clone(), span);
                // Running aligned cursor: static field offsets are wrong
                // after VLA members (layout assigns them size 0).
                let mut cursor = self.const_int(0, sty.clone(), span);
                for f in &info.fields {
                    let end = if let Some(bf) = &f.bitfield {
                        self.const_int((bf.container_offset + bf.container_size) as i128, sty.clone(), span)
                    } else {
                        let fsz = self.runtime_size_or_const(&f.ty, span)?;
                        let al = align_of(&f.ty, &self.model, self.structs());
                        cursor = self.align_up_val(cursor, &f.ty, al, span);
                        let e = self.emit(InstrKind::BinOp(BinOp::Add, cursor, fsz), sty.clone(), span);
                        cursor = e;
                        e
                    };
                    let gt = self.emit(InstrKind::BinOp(BinOp::Gt, end, acc), Type::int(32, true), span);
                    acc = self.emit(InstrKind::Select { cond: gt, a: end, b: acc }, sty.clone(), span);
                }
                let al = align_of(ty, &self.model, self.structs()).max(1) as i128;
                if al > 1 {
                    let c = self.const_int(al - 1, sty.clone(), span);
                    let added = self.emit(InstrKind::BinOp(BinOp::Add, acc, c), sty.clone(), span);
                    let neg_mask = self.const_int(-al, sty.clone(), span);
                    acc = self.emit(InstrKind::BinOp(BinOp::BitAnd, added, neg_mask), sty.clone(), span);
                }
                Some(acc)
            }
            TypeKind::Union(id) => {
                let info = self.structs().structs.get(*id as usize)?.clone();
                let mut acc = self.const_int(0, sty.clone(), span);
                for f in &info.fields {
                    let fsz = self.runtime_size_or_const(&f.ty, span)?;
                    let gt = self.emit(InstrKind::BinOp(BinOp::Gt, fsz, acc), Type::int(32, true), span);
                    acc = self.emit(InstrKind::Select { cond: gt, a: fsz, b: acc }, sty.clone(), span);
                }
                let al = align_of(ty, &self.model, self.structs()).max(1) as i128;
                if al > 1 {
                    let c = self.const_int(al - 1, sty.clone(), span);
                    let added = self.emit(InstrKind::BinOp(BinOp::Add, acc, c), sty.clone(), span);
                    let neg_mask = self.const_int(-al, sty.clone(), span);
                    acc = self.emit(InstrKind::BinOp(BinOp::BitAnd, added, neg_mask), sty.clone(), span);
                }
                Some(acc)
            }
            _ => None,
        }
    }

    pub(super) fn find_complex_type(&self, elem: &Type) -> Option<Type> {
        for (i, s) in self.structs().structs.iter().enumerate() {
            if s.is_complex && s.fields.len() >= 2 && s.fields[0].ty == *elem {
                return Some(Type { kind: TypeKind::Struct(i as u32), quals: crate::ast::Quals::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false });
            }
        }
        None
    }

    pub(super) fn eval_complex_binop(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, span: Span) -> (ValueId, Type) {
        let lty = self.type_of_expr(lhs);
        let rty = self.type_of_expr(rhs);
        let lelem0 = self.complex_elem(&lty).unwrap_or_else(|| lty.clone());
        let relem0 = self.complex_elem(&rty).unwrap_or_else(|| rty.clone());
        let elem = usual_arith_type(&lelem0, &relem0, &self.model);
        let cty = self.find_complex_type(&elem)
            .or_else(|| self.complex_elem(&lty).map(|_| lty.clone()))
            .unwrap_or_else(|| rty.clone());
        let is_cmp = matches!(op, BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne);
        // Returns (re, im) converted to the common element type.
        fn load_parts(lw: &mut Lowerer<'_>, e: &Expr, ty: &Type, src_elem: &Type, dst_elem: &Type, span: Span) -> (ValueId, ValueId) {
            if lw.complex_elem(ty).is_some() {
                let addr = lw.eval_lvalue(e).addr;
                let p0 = lw.vec_lane_addr(addr, src_elem, 0, span);
                let (re0, rt0) = lw.load_val(p0, src_elem, span);
                let p1 = lw.vec_lane_addr(addr, src_elem, 1, span);
                let (im0, it0) = lw.load_val(p1, src_elem, span);
                let re = lw.convert(re0, &rt0, dst_elem, span);
                let im = lw.convert(im0, &it0, dst_elem, span);
                (re, im)
            } else {
                let (v, t) = lw.eval_expr(e);
                let re = lw.convert(v, &t, dst_elem, span);
                let im = lw.const_zero(dst_elem, span);
                (re, im)
            }
        }
        let (lre, lim) = load_parts(self, lhs, &lty, &lelem0, &elem, span);
        let (rre, rim) = load_parts(self, rhs, &rty, &relem0, &elem, span);
        let ety = elem.clone();
        if is_cmp {
            let (cre, _) = self.binary_values(BinOp::Eq, lre, &ety, rre, &elem, span);
            let (cim, _) = self.binary_values(BinOp::Eq, lim, &ety, rim, &elem, span);
            let both = self.emit(InstrKind::BinOp(BinOp::LogAnd, cre, cim), Type::int(32, true), span);
            let r = if matches!(op, BinOp::Ne) {
                self.emit(InstrKind::UnOp(UnOp::Not, both), Type::int(32, true), span)
            } else {
                both
            };
            return (r, Type::int(32, true));
        }
        let bop2 = |lw: &mut Self, o: BinOp, a: ValueId, b: ValueId, span: Span| -> ValueId {
            let (nv, nt) = lw.binary_values(o, a, &elem, b, &elem, span);
            lw.convert(nv, &nt, &elem, span)
        };
        let (re, im) = match op {
            BinOp::Add | BinOp::Sub => {
                let ro = if matches!(op, BinOp::Add) { BinOp::Add } else { BinOp::Sub };
                (bop2(self, ro, lre, rre, span), bop2(self, ro, lim, rim, span))
            }
            BinOp::Mul => {
                let ac = bop2(self, BinOp::Mul, lre, rre, span);
                let bd = bop2(self, BinOp::Mul, lim, rim, span);
                let re = bop2(self, BinOp::Sub, ac, bd, span);
                let ad = bop2(self, BinOp::Mul, lre, rim, span);
                let bc = bop2(self, BinOp::Mul, lim, rre, span);
                let im = bop2(self, BinOp::Add, ad, bc, span);
                (re, im)
            }
            BinOp::Div => {
                let ac = bop2(self, BinOp::Mul, lre, rre, span);
                let bd = bop2(self, BinOp::Mul, lim, rim, span);
                let num_re = bop2(self, BinOp::Add, ac, bd, span);
                let bc = bop2(self, BinOp::Mul, lim, rre, span);
                let ad = bop2(self, BinOp::Mul, lre, rim, span);
                let num_im = bop2(self, BinOp::Sub, bc, ad, span);
                let cc = bop2(self, BinOp::Mul, rre, rre, span);
                let dd = bop2(self, BinOp::Mul, rim, rim, span);
                let den = bop2(self, BinOp::Add, cc, dd, span);
                (bop2(self, BinOp::Div, num_re, den, span), bop2(self, BinOp::Div, num_im, den, span))
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                (bop2(self, op, lre, rre, span), bop2(self, op, lim, rim, span))
            }
            _ => (lre, lim),
        };
        let daddr = self.alloca_temp(&cty, span);
        let dp0 = self.vec_lane_addr(daddr, &elem, 0, span);
        self.store_val(dp0, re, &elem, span);
        let dp1 = self.vec_lane_addr(daddr, &elem, 1, span);
        self.store_val(dp1, im, &elem, span);
        self.load_val(daddr, &cty, span)
    }

    pub(super) fn eval_vector_binop(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, span: Span) -> (ValueId, Type) {
        let lty0 = self.type_of_expr(lhs);
        let rty0 = self.type_of_expr(rhs);
        let vty = if self.norm(&lty0).is_vector { lty0.clone() } else { rty0.clone() };
        let elem = vty.vector_elem().unwrap_or_else(|| Type::int(32, true));
        let count = vty.vector_count();
        let is_cmp = matches!(op, BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne);
        let is_shift = matches!(op, BinOp::Shl | BinOp::Shr);
        let laddr = if lty0.is_vector { Some(self.eval_lvalue(lhs).addr) } else { None };
        let raddr = if rty0.is_vector { Some(self.eval_lvalue(rhs).addr) } else { None };
        let lscalar = if laddr.is_none() {
            let (v, t) = self.eval_expr(lhs);
            Some(self.convert(v, &t, &elem, span))
        } else { None };
        let rscalar: Option<(ValueId, Type)> = if raddr.is_none() {
            let (v, t) = self.eval_expr(rhs);
            if is_shift { Some((v, t)) } else { Some((self.convert(v, &t, &elem, span), elem.clone())) }
        } else { None };
        let daddr = self.alloca_temp(&vty, span);
        for i in 0..count {
            let lv = match (laddr, lscalar) {
                (Some(a), _) => {
                    let lp = self.vec_lane_addr(a, &elem, i, span);
                    self.load_val(lp, &elem, span).0
                }
                (None, Some(sv)) => sv,
                _ => unreachable!(),
            };
            let (rv, rt_ty): (ValueId, Type) = match (raddr, &rscalar) {
                (Some(a), _) => {
                    let lp = self.vec_lane_addr(a, &elem, i, span);
                    (self.load_val(lp, &elem, span).0, elem.clone())
                }
                (None, Some((sv, st))) => (*sv, st.clone()),
                _ => unreachable!(),
            };
            let lane = if is_cmp {
                let (cv, ct) = self.binary_values(op, lv, &elem, rv, &rt_ty, span);
                // GNU vector compare: lane is all-ones when true, else 0.
                let ct_ty = match &elem.kind {
                    TypeKind::Float { bits } => Type::int(*bits, false),
                    TypeKind::Int { bits, signed, .. } => Type::int(*bits, *signed),
                    _ => Type::int(32, true),
                };
                let t1 = self.convert(cv, &ct, &ct_ty, span);
                let z = self.const_int(0, ct_ty.clone(), span);
                let neg = self.emit(InstrKind::BinOp(BinOp::Sub, z, t1), ct_ty.clone(), span);
                if elem.is_float() {
                    self.cast_val(neg, CastKind::BitCast, elem.clone(), span)
                } else {
                    neg
                }
            } else {
                let (nv, nt) = self.binary_values(op, lv, &elem, rv, &rt_ty, span);
                self.convert(nv, &nt, &elem, span)
            };
            let dp = self.vec_lane_addr(daddr, &elem, i, span);
            self.store_val(dp, lane, &elem, span);
        }
        self.load_val(daddr, &vty, span)
    }

    pub(super) fn eval_vector_unop(&mut self, op: UnOp, expr: &Expr, span: Span) -> (ValueId, Type) {
        let vty = self.type_of_expr(expr);
        let elem = vty.vector_elem().unwrap_or_else(|| Type::int(32, true));
        let addr = self.eval_lvalue(expr).addr;
        let daddr = self.alloca_temp(&vty, span);
        for i in 0..vty.vector_count() {
            let lp = self.vec_lane_addr(addr, &elem, i, span);
            let (lv, _) = self.load_val(lp, &elem, span);
            let r = self.emit(InstrKind::UnOp(op, lv), elem.clone(), span);
            let dp = self.vec_lane_addr(daddr, &elem, i, span);
            self.store_val(dp, r, &elem, span);
        }
        self.load_val(daddr, &vty, span)
    }

    pub(super) fn eval_expr(&mut self, e: &Expr) -> (ValueId, Type) {
        let span = e.span;
        let ty0 = self.type_of_expr(e);
        if ty0.is_array() && !ty0.is_vector
            && matches!(e.kind, ExprKind::Ident(_) | ExprKind::Member { .. } | ExprKind::Index { .. }
                | ExprKind::Unary { op: UnOp::Deref, .. } | ExprKind::StmtExpr { .. }
                | ExprKind::CompoundLit { .. } | ExprKind::Ternary { .. } | ExprKind::Comma { .. })
        {
            let lv = self.eval_lvalue(e);
            let elem = match &lv.ty.kind {
                TypeKind::Array { elem, .. } => (**elem).clone(),
                _ => Type::int(32, true),
            };
            return (lv.addr, Type::ptr(elem));
        }
        if ty0.is_func() {
            let lv = self.eval_lvalue(e);
            return (lv.addr, Type::ptr(ty0.clone()));
        }
        match &e.kind {
            ExprKind::Num { ty, uval, fval, text } => {
                if ty.is_float() {
                    let v = match text {
                        Some(t) if matches!(ty.kind, TypeKind::Float { bits: 80 }) => {
                            self.emit(InstrKind::ConstLongDouble(t.clone()), ty.clone(), span)
                        }
                        _ => self.const_float(*fval, ty.clone(), span),
                    };
                    (v, ty.clone())
                } else {
                    let bits = ty_bits(ty, &self.model, self.structs());
                    let signed = self.norm(ty).is_signed_int();
                    let v = crate::ast::truncate_int(*uval, bits, signed) as i128;
                    let id = self.const_int(v, ty.clone(), span);
                    (id, ty.clone())
                }
            }
            ExprKind::StrLit { bytes, ty } => {
                let label = self.string_label(bytes, ty);
                let elem = match &ty.kind {
                    TypeKind::Array { elem, .. } => (**elem).clone(),
                    _ => Type::int(8, true),
                };
                let v = self.const_global(&label, 0, Type::ptr(elem.clone()), span);
                (v, Type::ptr(elem))
            }
            ExprKind::Ident(name) => {
                if self.lookup_var(name).is_none() && self.symbols.get(name).map(|s| !s.is_func).unwrap_or(false) == false {
                    if let Some(sym) = self.symbols.get(name).cloned() {
                        if sym.is_func {
                            let v = self.const_global(&sym.emitted, 0, Type::ptr(sym.ty.clone()), span);
                            return (v, Type::ptr(sym.ty.clone()));
                        }
                    }
                }
                if self.lookup_var(name).is_none() && !self.symbols.contains_key(name) {
                    if let Some(ev) = self.enum_const(name) {
                        let v = self.const_int(ev, Type::int(32, true), span);
                        return (v, Type::int(32, true));
                    }
                }
                let lv = self.eval_lvalue(e);
                self.load_lvalue(&lv, span)
            }
            ExprKind::Binary { op, lhs, rhs } => {
                if matches!(op, BinOp::LogAnd | BinOp::LogOr) {
                    return self.eval_logical(*op, lhs, rhs, span);
                }
                if self.complex_elem(&self.type_of_expr(lhs)).is_some() || self.complex_elem(&self.type_of_expr(rhs)).is_some() {
                    return self.eval_complex_binop(*op, lhs, rhs, span);
                }
                if self.norm(&self.type_of_expr(lhs)).is_vector || self.norm(&self.type_of_expr(rhs)).is_vector {
                    return self.eval_vector_binop(*op, lhs, rhs, span);
                }
                let (lvv, lt) = self.eval_expr(lhs);
                let (rvv, rt) = self.eval_expr(rhs);
                self.binary_values(*op, lvv, &lt, rvv, &rt, span)
            }
            ExprKind::Unary { op, expr } => match op {
                UnOp::Deref => {
                    let pointee = match &ty0.kind {
                        _ => ty0.clone(),
                    };
                    if pointee.is_void() {
                        let _ = self.eval_expr(expr);
                        let v = self.const_int(0, Type::int(32, true), span);
                        return (v, pointee);
                    }
                    let (pv, _) = self.eval_expr(expr);
                    self.load_val(pv, &pointee, span)
                }
                UnOp::Addr => {
                    let lv = self.eval_lvalue(expr);
                    let ity = self.type_of_expr(expr);
                    (lv.addr, Type::ptr(ity))
                }
                UnOp::PreInc | UnOp::PreDec | UnOp::PostInc | UnOp::PostDec => self.eval_incdec(*op, expr, span),
                UnOp::Neg | UnOp::BitNot => {
                    if self.complex_elem(&self.type_of_expr(expr)).is_some() {
                        // Neg: negate both parts. BitNot on complex is
                        // conjugation in GNU C (re unchanged, im negated).
                        let vty = self.type_of_expr(expr);
                        let elem = self.complex_elem(&vty).unwrap();
                        let addr = self.eval_lvalue(expr).addr;
                        let daddr = self.alloca_temp(&vty, span);
                        for i in 0..2 {
                            let lp = self.vec_lane_addr(addr, &elem, i, span);
                            let (lv, _) = self.load_val(lp, &elem, span);
                            let r = if matches!(op, UnOp::BitNot) && i == 0 {
                                lv
                            } else {
                                self.emit(InstrKind::UnOp(UnOp::Neg, lv), elem.clone(), span)
                            };
                            let dp = self.vec_lane_addr(daddr, &elem, i, span);
                            self.store_val(dp, r, &elem, span);
                        }
                        return self.load_val(daddr, &vty, span);
                    }
                    if self.norm(&self.type_of_expr(expr)).is_vector {
                        return self.eval_vector_unop(*op, expr, span);
                    }
                    let (v, t) = self.eval_expr(expr);
                    if self.norm(&t).is_float() {
                        let nt = self.norm(&t);
                        let uop = if matches!(op, UnOp::Neg) { UnOp::Neg } else { UnOp::BitNot };
                        let r = self.emit(InstrKind::UnOp(uop, v), nt.clone(), span);
                        (r, nt)
                    } else {
                        let prec = self.bf_precision.get(&v).copied();
                        let (pv, pt) = self.promote(v, &t, span);
                        let uop = if matches!(op, UnOp::Neg) { UnOp::Neg } else { UnOp::BitNot };
                        let r = self.emit(InstrKind::UnOp(uop, pv), pt.clone(), span);
                        let r = match prec {
                            Some((w, sgn)) => self.bf_truncate(r, &pt, w, sgn, span),
                            None => r,
                        };
                        (r, pt)
                    }
                }
                UnOp::Pos => {
                    let (v, t) = self.eval_expr(expr);
                    self.promote(v, &t, span)
                }
                UnOp::Not => {
                    let (v, t) = self.eval_expr(expr);
                    let b = self.to_bool(v, &t, span);
                    let r = self.emit(InstrKind::UnOp(UnOp::Not, b), Type::int(32, true), span);
                    (r, Type::int(32, true))
                }
            },
            ExprKind::Cast { ty, expr } => {
                let (v, t) = self.eval_expr(expr);
                if ty.is_void() {
                    let z = self.const_int(0, ty.clone(), span);
                    return (z, ty.clone());
                }
                let r = self.convert(v, &t, ty, span);
                (r, ty.clone())
            }
            ExprKind::Call { .. } => self.eval_call_node(e, false),
            ExprKind::Member { .. } | ExprKind::Index { .. } => {
                let lv = self.eval_lvalue(e);
                self.load_lvalue(&lv, span)
            }
            ExprKind::Ternary { cond, then_e, else_e, omit_middle } => self.eval_ternary(cond, then_e, else_e, *omit_middle, span),
            ExprKind::Assign { op, lhs, rhs } => self.eval_assign(*op, lhs, rhs, span),
            ExprKind::Comma { lhs, rhs } => {
                let _ = self.eval_expr(lhs);
                self.eval_expr(rhs)
            }
            ExprKind::StmtExpr { body } => self.eval_stmt_expr(body, span),
            ExprKind::CompoundLit { .. } => {
                let lv = self.eval_lvalue(e);
                self.load_lvalue(&lv, span)
            }
            ExprKind::SizeofType(t) => {
                if let Some(v) = self.eval_runtime_size(t, span) {
                    (v, self.size_ty())
                } else {
                    let sz = size_of(t, &self.model, self.structs()).unwrap_or(1) as i128;
                    let v = self.const_int(sz, self.size_ty(), span);
                    (v, self.size_ty())
                }
            }
            ExprKind::AlignofType(t) => {
                let a = align_of(t, &self.model, self.structs()) as i128;
                let v = self.const_int(a, self.size_ty(), span);
                (v, self.size_ty())
            }
            ExprKind::SizeofExpr(inner) => {
                let t = self.type_of_expr(inner);
                if let Some(v) = self.eval_runtime_size(&t, span) {
                    (v, self.size_ty())
                } else {
                    let sz = size_of(&t, &self.model, self.structs()).unwrap_or(1) as i128;
                    let v = self.const_int(sz, self.size_ty(), span);
                    (v, self.size_ty())
                }
            }
            ExprKind::AlignofExpr(inner) => {
                let t = self.type_of_expr(inner);
                let a = align_of(&t, &self.model, self.structs()) as i128;
                let v = self.const_int(a, self.size_ty(), span);
                (v, self.size_ty())
            }
            ExprKind::Generic { controlling, assoc, fallback } => {
                let chosen = self.generic_chosen_expr(controlling, assoc, fallback);
                self.eval_expr(chosen)
            }
            ExprKind::LabelAddr(name) => {
                let blk = self.label_block(name);
                let _ = blk;
                if !self.goto_labels.contains(name) {
                    self.goto_labels.push(name.clone());
                }
                let ty = Type::ptr(Type::void());
                let v = self.emit(
                    InstrKind::ConstBlockAddr(self.cur_fn_name.clone(), name.clone()),
                    ty.clone(),
                    span,
                );
                (v, ty)
            }
            ExprKind::VaArg { ap, ty } => {
                let ty = ty.clone();
                let lv = self.eval_lvalue(ap);
                let apv = self.va_list_ptr(&lv, span);
                let size = if self.type_has_dynamic(&ty, 0) { self.eval_runtime_size(&ty, span) } else { None };
                let v = self.emit(InstrKind::VaArg { ap: apv, size }, ty.clone(), span);
                (v, ty)
            }
            ExprKind::Builtin { name, args } => self.eval_builtin(name, args, span),
            ExprKind::Asm { .. } => self.eval_asm(e, span),
        }
    }

    pub(super) fn generic_chosen_expr<'b>(&self, controlling: &Expr, assoc: &'b [(Option<Type>, Expr)], fallback: &'b Expr) -> &'b Expr {
        // _Generic controlling type: decay + lvalue conversion (strip top quals).
        let mut ct = self.type_of_expr(controlling).decay();
        ct.quals = crate::ast::Quals::default();
        for (ot, ex) in assoc {
            if let Some(ot) = ot {
                if crate::ast::types_compatible_qualified(&ct, ot, self.structs(), &self.model) {
                    return ex;
                }
            }
        }
        for (ot, ex) in assoc {
            if ot.is_none() {
                return ex;
            }
        }
        fallback
    }

    pub(super) fn label_block(&mut self, name: &str) -> BlockId {
        if let Some(&b) = self.labels.get(name) {
            return b;
        }
        let b = self.new_block(Some(name.to_string()));
        self.labels.insert(name.to_string(), b);
        b
    }

    pub(super) fn eval_logical(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, span: Span) -> (ValueId, Type) {
        // Constant short-circuit: do not evaluate/reference the RHS when the
        // LHS alone decides the result (`0 && dead()` / `1 || dead()`), which
        // kernel IS_ENABLED()/lockdep macros rely on at every opt level.
        if let Some(k) = self.const_int_of(lhs) {
            if matches!(op, BinOp::LogAnd) && k == 0 {
                let z = self.const_int(0, Type::int(32, true), span);
                return (z, Type::int(32, true));
            }
            if matches!(op, BinOp::LogOr) && k != 0 {
                let o = self.const_int(1, Type::int(32, true), span);
                return (o, Type::int(32, true));
            }
            // LHS decides nothing: result is the truth value of the RHS.
            let _ = self.eval_expr(lhs);
            let (rv, rt) = self.eval_expr(rhs);
            let rb = self.to_bool(rv, &rt, span);
            return (rb, Type::int(32, true));
        }
        let (lv, lt) = self.eval_expr(lhs);
        let lb = self.to_bool(lv, &lt, span);
        let pre = self.builder.as_ref().unwrap().cur;
        let zero_id = self.const_int(0, Type::int(32, true), span);
        let one_id = self.const_int(1, Type::int(32, true), span);
        let rhs_b = self.new_block(None);
        let merge_b = self.new_block(None);
        if matches!(op, BinOp::LogAnd) {
            self.set_term(Terminator::CondBr { cond: lb, t: rhs_b, f: merge_b });
            self.switch_to_block(rhs_b);
            let (rv, rt) = self.eval_expr(rhs);
            let rb = self.to_bool(rv, &rt, span);
            let rhs_end = self.builder.as_ref().unwrap().cur;
            self.br(merge_b);
            self.switch_to_block(merge_b);
            let phi = self.emit(
                InstrKind::Phi { incoming: vec![(zero_id, pre), (rb, rhs_end)] },
                Type::int(32, true),
                span,
            );
            let _ = one_id;
            (phi, Type::int(32, true))
        } else {
            self.set_term(Terminator::CondBr { cond: lb, t: merge_b, f: rhs_b });
            self.switch_to_block(rhs_b);
            let (rv, rt) = self.eval_expr(rhs);
            let rb = self.to_bool(rv, &rt, span);
            let rhs_end = self.builder.as_ref().unwrap().cur;
            self.br(merge_b);
            self.switch_to_block(merge_b);
            let phi = self.emit(
                InstrKind::Phi { incoming: vec![(one_id, pre), (rb, rhs_end)] },
                Type::int(32, true),
                span,
            );
            let _ = zero_id;
            (phi, Type::int(32, true))
        }
    }

    /// Lower a condition directly into branches. Handles `&&`, `||` and `!`
    /// without materializing intermediate 0/1 values and phis, so conditions
    /// become straight-line compare/test + conditional branches.
    pub(super) fn eval_cond_branch(&mut self, cond: &Expr, t: BlockId, f: BlockId, span: Span) {
        if let Some(k) = self.const_int_of(cond) {
            if k != 0 { self.br(t); } else { self.br(f); }
            return;
        }
        match &cond.kind {
            ExprKind::Binary { op: BinOp::LogAnd, lhs, rhs } => {
                if let Some(k) = self.const_int_of(lhs) {
                    if k == 0 {
                        self.br(f);
                    } else {
                        self.eval_cond_branch(rhs, t, f, span);
                    }
                    return;
                }
                let rhs_b = self.new_block(None);
                self.eval_cond_branch(lhs, rhs_b, f, span);
                self.switch_to_block(rhs_b);
                self.eval_cond_branch(rhs, t, f, span);
            }
            ExprKind::Binary { op: BinOp::LogOr, lhs, rhs } => {
                if let Some(k) = self.const_int_of(lhs) {
                    if k != 0 {
                        self.br(t);
                    } else {
                        self.eval_cond_branch(rhs, t, f, span);
                    }
                    return;
                }
                let rhs_b = self.new_block(None);
                self.eval_cond_branch(lhs, t, rhs_b, span);
                self.switch_to_block(rhs_b);
                self.eval_cond_branch(rhs, t, f, span);
            }
            ExprKind::Unary { op: UnOp::Not, expr } => {
                self.eval_cond_branch(expr, f, t, span);
            }
            _ => {
                let (cv, ct) = self.eval_expr(cond);
                let cb = self.to_bool(cv, &ct, span);
                self.set_term(Terminator::CondBr { cond: cb, t, f });
            }
        }
    }

    pub(super) fn eval_ternary(&mut self, cond: &Expr, then_e: &Expr, else_e: &Expr, omit_middle: bool, span: Span) -> (ValueId, Type) {
        let result_ty = self.type_of_expr(&Expr::new(
            ExprKind::Ternary { cond: Box::new(cond.clone()), then_e: Box::new(then_e.clone()), else_e: Box::new(else_e.clone()), omit_middle },
            span,
        ));
        let (cv, ct) = self.eval_expr(cond);
        let cb = self.to_bool(cv, &ct, span);
        if is_agg(&result_ty) {
            let tmp = self.alloca_temp(&result_ty, span);
            let then_b = self.new_block(None);
            let else_b = self.new_block(None);
            let merge_b = self.new_block(None);
            self.set_term(Terminator::CondBr { cond: cb, t: then_b, f: else_b });
            self.switch_to_block(then_b);
            let src = self.eval_lvalue(then_e).addr;
            if let Some(sz) = size_of(&result_ty, &self.model, self.structs()) {
                self.emit_memcpy(tmp, src, sz as i128, span);
            }
            self.br(merge_b);
            self.switch_to_block(else_b);
            let src2 = self.eval_lvalue(else_e).addr;
            if let Some(sz) = size_of(&result_ty, &self.model, self.structs()) {
                self.emit_memcpy(tmp, src2, sz as i128, span);
            }
            self.br(merge_b);
            self.switch_to_block(merge_b);
            let v = self.load_val(tmp, &result_ty, span).0;
            return (v, result_ty);
        }
        if result_ty.is_void() {
            let then_b = self.new_block(None);
            let else_b = self.new_block(None);
            let merge_b = self.new_block(None);
            self.set_term(Terminator::CondBr { cond: cb, t: then_b, f: else_b });
            self.switch_to_block(then_b);
            let _ = self.eval_expr(then_e);
            self.br(merge_b);
            self.switch_to_block(else_b);
            let _ = self.eval_expr(else_e);
            self.br(merge_b);
            self.switch_to_block(merge_b);
            let z = self.const_int(0, Type::void(), span);
            return (z, Type::void());
        }
        let then_b = self.new_block(None);
        let else_b = self.new_block(None);
        let merge_b = self.new_block(None);
        self.set_term(Terminator::CondBr { cond: cb, t: then_b, f: else_b });
        self.switch_to_block(then_b);
        // GNU omitted-middle ternary (a ?: b): the condition must be evaluated
        // exactly once; reuse its already-computed value for the then branch.
        let (tv, tt) = if omit_middle { (cv, ct.clone()) } else { self.eval_expr(then_e) };
        let tv = self.convert(tv, &tt, &result_ty, span);
        let then_end = self.builder.as_ref().unwrap().cur;
        let then_dead = self.dead();
        self.br(merge_b);
        self.switch_to_block(else_b);
        let (ev, et) = self.eval_expr(else_e);
        let ev = self.convert(ev, &et, &result_ty, span);
        let else_end = self.builder.as_ref().unwrap().cur;
        let else_dead = self.dead();
        self.br(merge_b);
        self.switch_to_block(merge_b);
        let mut incoming: Vec<(ValueId, BlockId)> = Vec::new();
        if !then_dead {
            incoming.push((tv, then_end));
        }
        if !else_dead {
            incoming.push((ev, else_end));
        }
        if incoming.is_empty() {
            let z = self.const_zero(&result_ty, span);
            return (z, result_ty);
        }
        if incoming.len() == 1 {
            return (incoming[0].0, result_ty);
        }
        let phi = self.emit(InstrKind::Phi { incoming }, result_ty.clone(), span);
        (phi, result_ty)
    }

    pub(super) fn stmt_expr_tail_starts_expr(s: &Stmt) -> bool {
        match &s.kind {
            StmtKind::Expr(Some(_)) => true,
            StmtKind::Label { stmt, .. } => Self::stmt_expr_tail_starts_expr(stmt),
            _ => false,
        }
    }

    pub(super) fn lower_stmt_expr_tail_value(&mut self, s: &Stmt) -> (ValueId, Type) {
        match &s.kind {
            StmtKind::Expr(Some(e)) => self.eval_expr(e),
            StmtKind::Label { name, stmt } => {
                // A label on the final expression statement (common in GNU
                // statement-expression macros such as FIND_NEXT_BIT) is still
                // the statement expression's value on every incoming path.
                let b = self.label_block_for(name);
                let name_c = name.clone();
                self.br(b);
                self.switch_to_block(b);
                self.set_label(b, name_c);
                self.lower_stmt_expr_tail_value(stmt)
            }
            _ => unreachable!(),
        }
    }

    pub(super) fn lower_stmt_expr_tail_lvalue(&mut self, s: &Stmt) -> LValue {
        match &s.kind {
            StmtKind::Expr(Some(e)) => self.eval_lvalue(e),
            StmtKind::Label { name, stmt } => {
                let b = self.label_block_for(name);
                let name_c = name.clone();
                self.br(b);
                self.switch_to_block(b);
                self.set_label(b, name_c);
                self.lower_stmt_expr_tail_lvalue(stmt)
            }
            _ => unreachable!(),
        }
    }

    pub(super) fn eval_stmt_expr(&mut self, body: &[Stmt], span: Span) -> (ValueId, Type) {
        self.scopes.push(HashMap::new()); self.nested_scopes.push(HashMap::new());
        let mut result: Option<(ValueId, Type)> = None;
        let n = body.len();
        for (idx, s) in body.iter().enumerate() {
            if idx + 1 == n && Self::stmt_expr_tail_starts_expr(s) {
                result = Some(self.lower_stmt_expr_tail_value(s));
                continue;
            }
            self.lower_stmt(s);
        }
        self.leave_cleanup_scope(self.scopes.len() - 1, span);
        self.scopes.pop(); self.nested_scopes.pop();
        match result {
            Some(r) => r,
            None => {
                let z = self.const_int(0, Type::void(), span);
                (z, Type::void())
            }
        }
    }

    pub(super) fn eval_incdec(&mut self, op: UnOp, inner: &Expr, span: Span) -> (ValueId, Type) {
        let lv = self.eval_lvalue(inner);
        let (old, old_ty) = self.load_lvalue(&lv, span);
        let inc = matches!(op, UnOp::PreInc | UnOp::PostInc);
        let is_post = matches!(op, UnOp::PostInc | UnOp::PostDec);
        let new_val = if lv.ty.is_pointer() {
            let elem = lv.ty.pointee().cloned().unwrap_or_else(Type::void);
            let esz = size_of(&elem, &self.model, self.structs()).unwrap_or(1) as i128;
            let delta = if inc { esz } else { -esz };
            let c = self.const_int(delta, self.long_ty(), span);
            let r = self.emit(InstrKind::PtrAdd(old, c), lv.ty.clone(), span);
            self.store_lvalue(&lv, r, &lv.ty, span);
            r
        } else if lv.ty.is_float() {
            let one = self.const_float(1.0, lv.ty.clone(), span);
            let bop = if inc { BinOp::Add } else { BinOp::Sub };
            let r = self.emit(InstrKind::BinOp(bop, old, one), lv.ty.clone(), span);
            self.store_lvalue(&lv, r, &lv.ty, span);
            r
        } else {
            let (pv, pt) = self.promote(old, &old_ty, span);
            let one = self.const_int(1, pt.clone(), span);
            let bop = if inc { BinOp::Add } else { BinOp::Sub };
            let nv = self.emit(InstrKind::BinOp(bop, pv, one), pt.clone(), span);
            let cv = self.convert(nv, &pt, &lv.ty, span);
            self.store_lvalue(&lv, cv, &lv.ty, span);
            if lv.bf.is_some() {
                // Pre-inc result is the stored (width-truncated) value.
                let (rv2, rt2) = self.load_lvalue(&lv, span);
                self.convert(rv2, &rt2, &lv.ty, span)
            } else {
                cv
            }
        };
        if is_post {
            (old, lv.ty.clone())
        } else {
            (new_val, lv.ty.clone())
        }
    }

    pub(super) fn eval_assign(&mut self, op: AssignOp, lhs: &Expr, rhs: &Expr, span: Span) -> (ValueId, Type) {
        let lv = self.eval_lvalue(lhs);
        if is_agg(&lv.ty) && matches!(op, AssignOp::Eq) {
            let et = self.type_of_expr(rhs);
            if et.unqualified() != lv.ty.unqualified() {
                let (rv, rt) = self.eval_expr(rhs);
                let cv = self.convert(rv, &rt, &lv.ty, span);
                self.store_val(lv.addr, cv, &lv.ty, span);
                let (v, t) = self.load_val(lv.addr, &lv.ty, span);
                return (v, t);
            }
            let src = self.eval_lvalue(rhs).addr;
            if self.type_has_dynamic(&lv.ty, 0) {
                if let Some(sv) = self.eval_runtime_size(&lv.ty, span) {
                    let szv = self.convert(sv, &self.size_ty(), &self.size_ty(), span);
                    let _ = self.call_simple("memcpy", vec![lv.addr, src, szv], Type::ptr(Type::void()), span);
                }
            } else if let Some(sz) = size_of(&lv.ty, &self.model, self.structs()) {
                self.emit_memcpy(lv.addr, src, sz as i128, span);
            }
            let (v, t) = self.load_val(lv.addr, &lv.ty, span);
            return (v, t);
        }
        if !matches!(op, AssignOp::Eq) && self.complex_elem(&lv.ty).is_some() {
            let lelem = self.complex_elem(&lv.ty).unwrap();
            let rty = self.type_of_expr(rhs);
            let relem0 = self.complex_elem(&rty).unwrap_or_else(|| rty.clone());
            let elem = usual_arith_type(&lelem, &relem0, &self.model);
            let p0 = self.vec_lane_addr(lv.addr, &lelem, 0, span);
            let (lre0, lret) = self.load_val(p0, &lelem, span);
            let p1 = self.vec_lane_addr(lv.addr, &lelem, 1, span);
            let (lim0, limt) = self.load_val(p1, &lelem, span);
            let lre = self.convert(lre0, &lret, &elem, span);
            let lim = self.convert(lim0, &limt, &elem, span);
            let (rv, rt) = self.eval_expr(rhs);
            let (rre, rim) = if let Some(relem) = self.complex_elem(&rt) {
                let raddr = self.vec_tmp_from_value(rv, &rt, span);
                let rp0 = self.vec_lane_addr(raddr, &relem, 0, span);
                let (re0, ret) = self.load_val(rp0, &relem, span);
                let rp1 = self.vec_lane_addr(raddr, &relem, 1, span);
                let (im0, imt) = self.load_val(rp1, &relem, span);
                (self.convert(re0, &ret, &elem, span), self.convert(im0, &imt, &elem, span))
            } else {
                let re = self.convert(rv, &rt, &elem, span);
                let im = self.const_zero(&elem, span);
                (re, im)
            };
            let bop = match op {
                AssignOp::Add => BinOp::Add,
                AssignOp::Sub => BinOp::Sub,
                AssignOp::Mul => BinOp::Mul,
                AssignOp::Div => BinOp::Div,
                AssignOp::Mod => BinOp::Mod,
                AssignOp::Shl => BinOp::Shl,
                AssignOp::Shr => BinOp::Shr,
                AssignOp::BitAnd => BinOp::BitAnd,
                AssignOp::BitOr => BinOp::BitOr,
                AssignOp::BitXor => BinOp::BitXor,
                AssignOp::Eq => unreachable!(),
            };
            let bop2 = |lw: &mut Self, o: BinOp, a: ValueId, b: ValueId, span: Span| -> ValueId {
                let (nv, nt) = lw.binary_values(o, a, &elem, b, &elem, span);
                lw.convert(nv, &nt, &elem, span)
            };
            let (re, im) = match bop {
                BinOp::Add | BinOp::Sub => {
                    let ro = if matches!(bop, BinOp::Add) { BinOp::Add } else { BinOp::Sub };
                    (bop2(self, ro, lre, rre, span), bop2(self, ro, lim, rim, span))
                }
                BinOp::Mul => {
                    let ac = bop2(self, BinOp::Mul, lre, rre, span);
                    let bd = bop2(self, BinOp::Mul, lim, rim, span);
                    let re = bop2(self, BinOp::Sub, ac, bd, span);
                    let ad = bop2(self, BinOp::Mul, lre, rim, span);
                    let bc = bop2(self, BinOp::Mul, lim, rre, span);
                    let im = bop2(self, BinOp::Add, ad, bc, span);
                    (re, im)
                }
                BinOp::Div => {
                    let ac = bop2(self, BinOp::Mul, lre, rre, span);
                    let bd = bop2(self, BinOp::Mul, lim, rim, span);
                    let num_re = bop2(self, BinOp::Add, ac, bd, span);
                    let bc = bop2(self, BinOp::Mul, lim, rre, span);
                    let ad = bop2(self, BinOp::Mul, lre, rim, span);
                    let num_im = bop2(self, BinOp::Sub, bc, ad, span);
                    let cc = bop2(self, BinOp::Mul, rre, rre, span);
                    let dd = bop2(self, BinOp::Mul, rim, rim, span);
                    let den = bop2(self, BinOp::Add, cc, dd, span);
                    (bop2(self, BinOp::Div, num_re, den, span), bop2(self, BinOp::Div, num_im, den, span))
                }
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                    (bop2(self, bop, lre, rre, span), bop2(self, bop, lim, rim, span))
                }
                _ => (lre, lim),
            };
            let re_t = self.convert(re, &elem, &lelem, span);
            let im_t = self.convert(im, &elem, &lelem, span);
            let dp0 = self.vec_lane_addr(lv.addr, &lelem, 0, span);
            self.store_val(dp0, re_t, &lelem, span);
            let dp1 = self.vec_lane_addr(lv.addr, &lelem, 1, span);
            self.store_val(dp1, im_t, &lelem, span);
            let (v, t) = self.load_val(lv.addr, &lv.ty, span);
            return (v, t);
        }
        if self.norm(&lv.ty).is_vector && !matches!(op, AssignOp::Eq) {
            let bop = match op {
                AssignOp::Add => BinOp::Add,
                AssignOp::Sub => BinOp::Sub,
                AssignOp::Mul => BinOp::Mul,
                AssignOp::Div => BinOp::Div,
                AssignOp::Mod => BinOp::Mod,
                AssignOp::Shl => BinOp::Shl,
                AssignOp::Shr => BinOp::Shr,
                AssignOp::BitAnd => BinOp::BitAnd,
                AssignOp::BitOr => BinOp::BitOr,
                AssignOp::BitXor => BinOp::BitXor,
                AssignOp::Eq => unreachable!(),
            };
            let vty = lv.ty.clone();
            let elem = vty.vector_elem().unwrap_or_else(|| Type::int(32, true));
            let r_is_vec = self.norm(&self.type_of_expr(rhs)).is_vector;
            let raddr = if r_is_vec { Some(self.eval_lvalue(rhs).addr) } else { None };
            let rscalar = if r_is_vec { None } else { Some(self.eval_expr(rhs)) };
            for i in 0..vty.vector_count() {
                let lp = self.vec_lane_addr(lv.addr, &elem, i, span);
                let (old, ot) = self.load_val(lp, &elem, span);
                let (rv2, rt2): (ValueId, Type) = match (raddr, &rscalar) {
                    (Some(a), _) => {
                        let rp = self.vec_lane_addr(a, &elem, i, span);
                        (self.load_val(rp, &elem, span).0, elem.clone())
                    }
                    (None, Some((sv, st))) => (*sv, st.clone()),
                    _ => unreachable!(),
                };
                let (nv, nt) = self.binary_values(bop, old, &ot, rv2, &rt2, span);
                let cv = self.convert(nv, &nt, &elem, span);
                self.store_val(lp, cv, &elem, span);
            }
            let (v, t) = self.load_val(lv.addr, &lv.ty, span);
            return (v, t);
        }
        let (rv, rt) = self.eval_expr(rhs);
        if matches!(op, AssignOp::Eq) {
            let cv = self.convert(rv, &rt, &lv.ty, span);
            self.store_lvalue(&lv, cv, &lv.ty, span);
            if lv.bf.is_some() {
                // Assignment to a bitfield yields the stored (truncated) value.
                let (lv2, lt2) = self.load_lvalue(&lv, span);
                let cv2 = self.convert(lv2, &lt2, &lv.ty, span);
                return (cv2, lv.ty.clone());
            }
            return (cv, lv.ty.clone());
        }
        let (old, old_ty) = self.load_lvalue(&lv, span);
        let bop = match op {
            AssignOp::Add => BinOp::Add,
            AssignOp::Sub => BinOp::Sub,
            AssignOp::Mul => BinOp::Mul,
            AssignOp::Div => BinOp::Div,
            AssignOp::Mod => BinOp::Mod,
            AssignOp::Shl => BinOp::Shl,
            AssignOp::Shr => BinOp::Shr,
            AssignOp::BitAnd => BinOp::BitAnd,
            AssignOp::BitOr => BinOp::BitOr,
            AssignOp::BitXor => BinOp::BitXor,
            AssignOp::Eq => unreachable!(),
        };
        let (nv, nt) = self.binary_values(bop, old, &old_ty, rv, &rt, span);
        let cv = self.convert(nv, &nt, &lv.ty, span);
        self.store_lvalue(&lv, cv, &lv.ty, span);
        if lv.bf.is_some() {
            let (lv2, lt2) = self.load_lvalue(&lv, span);
            let cv2 = self.convert(lv2, &lt2, &lv.ty, span);
            return (cv2, lv.ty.clone());
        }
        (cv, lv.ty.clone())
    }

}

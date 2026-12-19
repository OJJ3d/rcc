use super::*;

impl<'a> Lowerer<'a> {
    pub(super) fn new(tu: &'a TranslationUnit, map: &'a SourceMap, model: &DataModel, opts: LowerOpts) -> Self {
        // __attribute__((error("..."))) / ((warning("..."))) on functions:
        // enforced at direct call sites in eval_call_node (GCC semantics).
        let mut error_attrs: HashMap<String, String> = HashMap::new();
        let mut warn_attrs: HashMap<String, String> = HashMap::new();
        for d in &tu.decls {
            if let crate::ast::ExtDecl::Func(fd) = d {
                for a in &fd.attrs {
                    let msg = a.args.first().and_then(|x| match x {
                        crate::ast::AttrArg::Str(s) => Some(s.clone()),
                        _ => None,
                    });
                    let (map_to, _): (&mut HashMap<String, String>, ()) = match a.name.as_str() {
                        "error" => (&mut error_attrs, ()),
                        "warning" => (&mut warn_attrs, ()),
                        _ => continue,
                    };
                    if let Some(m) = msg {
                        map_to.insert(fd.name.clone(), m.clone());
                        if let Some(an) = &fd.asm_name { map_to.insert(an.clone(), m); }
                    }
                }
            }
        }
        // __attribute__((always_inline)) function bodies, expanded at direct
        // call sites during lowering (kernel _static_cpu_has pattern: asm
        // "i"-constraint operands that are only constant after inlining).
        let single_call_static = collect_single_call_static_fns(tu);
        let mut inline_defs: HashMap<String, FuncDef> = HashMap::new();
        for d in &tu.decls {
            if let crate::ast::ExtDecl::Func(fd) = d {
                // always_inline always expands; plain static inline expands
                // too (GCC emits no standalone copy for header inlines at
                // optimized kernel builds, and copies in .text would both
                // mismatch sections and bloat). Size budget still applies
                // to the plain-inline class at call sites.
                let always = has_attr_named(&fd.attrs, &["always_inline"]);
                let plain_static_inline = fd.storage == Storage::Static && has_attr_named(&fd.attrs, &["inline"]);
                if fd.body.is_some() && (always || plain_static_inline) {
                    inline_defs.insert(fd.name.clone(), fd.clone());
                    if let Some(an) = &fd.asm_name { inline_defs.insert(an.clone(), fd.clone()); }
                } else if fd.body.is_some()
                    && fd.storage == Storage::Static
                    && single_call_static.contains(&fd.name)
                {
                    // Single-call-site static function: expand at its one
                    // direct call so constant arguments reach existing
                    // folding/DCE passes; the standalone copy becomes dead.
                    inline_defs.insert(fd.name.clone(), fd.clone());
                }
            }
        }
        let inline_sizes: HashMap<String, usize> = inline_defs.iter()
            .map(|(n, fd)| (n.clone(), format!("{:?}", fd.body).len()))
            .collect();
        Self {
            tu,
            map,
            error_attrs,
            warn_attrs,
            inline_defs,
            inline_sizes,
            single_call_static,
            cur_instr_count: 0,
            inline_ctxs: Vec::new(),
            inline_active: Vec::new(),
            model: *model,
            opts,
            out: IrModule::new(),
            symbols: HashMap::new(),
            global_index: HashMap::new(),
            string_pool: HashMap::new(),
            str_counter: 0,
            static_counter: 0,
            static_keys: HashMap::new(),
            cleanups: Vec::new(),
            switch_counter: 0,
            builder: None,
            force_dead: false,
            scopes: Vec::new(),
            scope_floor: 0,
            break_stack: Vec::new(),
            continue_stack: Vec::new(),
            vla_snaps: Vec::new(),
            vla_bound_cache: HashMap::new(),
            vla_size_cache: HashMap::new(),
            switch_stack: Vec::new(),
            labels: HashMap::new(),
            label_depths: HashMap::new(),
            goto_labels: Vec::new(),
            cur_ret: Type::void(),
            cur_fn_name: String::new(),
            cur_param_names: Vec::new(),
            cur_last_param: 0,
            pending_error: None,
            deferred_attr_diags: Vec::new(),
            bf_precision: HashMap::new(),
            nested_scopes: Vec::new(),
            nested_queue: Vec::new(),
            nested_counter: 0,
            cur_chain: None,
        }
    }

    pub(super) fn structs(&self) -> &StructTable {
        &self.tu.structs
    }

    pub(super) fn err(&self, span: Span, msg: &str) -> String {
        self.map.error(span, msg)
    }

    pub(super) fn enum_const(&self, name: &str) -> Option<i128> {
        for e in &self.structs().enums {
            for (n, v) in &e.constants {
                if n == name {
                    return Some(*v);
                }
            }
        }
        None
    }

    // ---------- symbol / env ----------

    /// Emit `__attribute__((cleanup(f)))` handlers registered at depths
    /// greater than `target_depth`, innermost first, without removing them.
    /// The entries stay available for sibling/fallthrough paths until the
    /// scope is lexically left via `leave_cleanup_scope`.
    pub(super) fn run_cleanups_to(&mut self, target_depth: usize, span: Span) {
        if self.dead() {
            return;
        }
        let pending: Vec<(usize, ValueId, Type, String)> = self
            .cleanups
            .iter()
            .rev()
            .take_while(|entry| entry.0 > target_depth)
            .cloned()
            .collect();
        for (_, addr, ty, func) in pending {
            let fty = Type::ptr(Type::func(Type::void(), vec![Type::ptr(ty)], false));
            let callee = self.const_global(&func, 0, fty, span);
            self.emit(InstrKind::Call { callee, args: vec![addr], sizes: vec![None], tail: false, chain: None }, Type::void(), span);
        }
    }

    /// Remove cleanup entries for scopes deeper than `target_depth` after
    /// control has lexically left those scopes.
    pub(super) fn truncate_cleanups_to(&mut self, target_depth: usize) {
        while let Some(depth) = self.cleanups.last().map(|entry| entry.0) {
            if depth <= target_depth {
                break;
            }
            self.cleanups.pop();
        }
    }

    /// Emit cleanups on the current fallthrough path for scopes deeper than
    /// `target_depth`, then drop those entries as the scope is left.
    pub(super) fn leave_cleanup_scope(&mut self, target_depth: usize, span: Span) {
        self.run_cleanups_to(target_depth, span);
        self.truncate_cleanups_to(target_depth);
    }

    pub(super) fn lookup_var(&self, name: &str) -> Option<VarInfo> {
        for scope in self.scopes[self.scope_floor..].iter().rev() {
            if let Some(v) = scope.get(name) {
                return Some(v.clone());
            }
        }
        None
    }

    pub(super) fn lookup_nested(&self, name: &str) -> Option<NestedInfo> {
        for scope in self.nested_scopes[self.scope_floor..].iter().rev() {
            if let Some(v) = scope.get(name) {
                return Some(v.clone());
            }
        }
        None
    }

    /// Load the variable pointer stored in chain slot `idx` of the nested
    /// function currently being lowered (chain snapshot in %r10).
    pub(super) fn capture_ptr(&mut self, idx: u32, var_ty: &Type, span: Span) -> ValueId {
        let chain = self.cur_chain.expect("capture access outside nested function lowering");
        let chain_ty = Type::ptr(Type::ptr(Type::void()));
        let off = self.const_int(idx as i128 * 8, self.long_ty(), span);
        let slot = self.emit(InstrKind::PtrAdd(chain, off), chain_ty, span);
        self.emit(InstrKind::Load { ptr: slot }, Type::ptr(var_ty.clone()), span)
    }

    /// Address (in the current function) of automatic `name`: its alloca
    /// for a plain local, the chain-loaded pointer for an outer capture.
    pub(super) fn automatic_addr(&mut self, name: &str, span: Span) -> Option<ValueId> {
        let var = self.lookup_var(name)?;
        match var.kind {
            VarKind::Local(a, _) => Some(a),
            VarKind::Capture(idx) => Some(self.capture_ptr(idx, &var.ty, span)),
            VarKind::Global(_) => None,
        }
    }

    /// Enclosing automatics visible right now (innermost binding wins).
    pub(super) fn visible_automatics(&self) -> HashMap<String, Type> {
        let mut out: HashMap<String, Type> = HashMap::new();
        for scope in self.scopes[self.scope_floor..].iter().rev() {
            for (n, v) in scope {
                if matches!(v.kind, VarKind::Local(..) | VarKind::Capture(_)) && !out.contains_key(n) {
                    out.insert(n.clone(), v.ty.clone());
                }
            }
        }
        out
    }

    pub(super) fn note_capture(name: &str, automatics: &HashMap<String, Type>, bound: &[HashSet<String>], caps: &mut Vec<String>) {
        if automatics.contains_key(name) && !bound.iter().any(|s| s.contains(name)) && !caps.iter().any(|c| c == name) {
            caps.push(name.to_string());
        }
    }

    pub(super) fn walk_type_sizes(&self, ty: &Type, automatics: &HashMap<String, Type>, bound: &[HashSet<String>], caps: &mut Vec<String>) {
        let mut visited: HashSet<u32> = HashSet::new();
        self.walk_type_sizes_inner(ty, automatics, bound, caps, &mut visited);
    }

    pub(super) fn walk_type_sizes_inner(&self, ty: &Type, automatics: &HashMap<String, Type>, bound: &[HashSet<String>], caps: &mut Vec<String>, visited: &mut HashSet<u32>) {
        match &ty.kind {
            TypeKind::Array { elem, len } => {
                if let ArrayLen::Dynamic(e) = len {
                    self.walk_expr_captures(e, automatics, bound, caps);
                }
                self.walk_type_sizes_inner(elem, automatics, bound, caps, visited);
            }
            TypeKind::Pointer(p) => self.walk_type_sizes_inner(p, automatics, bound, caps, visited),
            TypeKind::Func { ret, params, .. } => {
                self.walk_type_sizes_inner(ret, automatics, bound, caps, visited);
                for p in params.iter() { self.walk_type_sizes_inner(p, automatics, bound, caps, visited); }
            }
            TypeKind::Struct(id) | TypeKind::Union(id) => {
                if visited.insert(*id) {
                    let structs = self.structs();
                    if let Some(info) = structs.structs.get(*id as usize) {
                        for f in &info.fields {
                            let fty = f.ty.clone();
                            self.walk_type_sizes_inner(&fty, automatics, bound, caps, visited);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn walk_initializer_captures(&self, init: &Initializer, automatics: &HashMap<String, Type>, bound: &[HashSet<String>], caps: &mut Vec<String>) {
        match init {
            Initializer::Expr(e) => self.walk_expr_captures(e, automatics, bound, caps),
            Initializer::List(items) => {
                for it in items {
                    self.walk_initializer_captures(&it.value, automatics, bound, caps);
                }
            }
        }
    }

    pub(super) fn walk_expr_captures(&self, e: &Expr, automatics: &HashMap<String, Type>, bound: &[HashSet<String>], caps: &mut Vec<String>) {
        match &e.kind {
            ExprKind::Ident(name) => Self::note_capture(name, automatics, bound, caps),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.walk_expr_captures(lhs, automatics, bound, caps);
                self.walk_expr_captures(rhs, automatics, bound, caps);
            }
            ExprKind::Unary { expr, .. } => self.walk_expr_captures(expr, automatics, bound, caps),
            ExprKind::Cast { ty, expr } => {
                self.walk_type_sizes(ty, automatics, bound, caps);
                self.walk_expr_captures(expr, automatics, bound, caps);
            }
            ExprKind::Call { func, args } => {
                self.walk_expr_captures(func, automatics, bound, caps);
                for a in args { self.walk_expr_captures(a, automatics, bound, caps); }
            }
            ExprKind::Member { obj, .. } => self.walk_expr_captures(obj, automatics, bound, caps),
            ExprKind::Index { base, idx } => {
                self.walk_expr_captures(base, automatics, bound, caps);
                self.walk_expr_captures(idx, automatics, bound, caps);
            }
            ExprKind::Ternary { cond, then_e, else_e, .. } => {
                self.walk_expr_captures(cond, automatics, bound, caps);
                self.walk_expr_captures(then_e, automatics, bound, caps);
                self.walk_expr_captures(else_e, automatics, bound, caps);
            }
            ExprKind::Assign { lhs, rhs, .. } => {
                self.walk_expr_captures(lhs, automatics, bound, caps);
                self.walk_expr_captures(rhs, automatics, bound, caps);
            }
            ExprKind::Comma { lhs, rhs } => {
                self.walk_expr_captures(lhs, automatics, bound, caps);
                self.walk_expr_captures(rhs, automatics, bound, caps);
            }
            ExprKind::StmtExpr { body } => {
                let mut bound2: Vec<HashSet<String>> = bound.to_vec();
                bound2.push(HashSet::new());
                for s in body { self.walk_stmt_captures(s, automatics, &mut bound2, caps); }
            }
            ExprKind::CompoundLit { ty, init } => {
                self.walk_type_sizes(ty, automatics, bound, caps);
                self.walk_initializer_captures(init, automatics, bound, caps);
            }
            ExprKind::SizeofExpr(e) | ExprKind::AlignofExpr(e) => {
                self.walk_expr_captures(e, automatics, bound, caps);
            }
            ExprKind::SizeofType(t) | ExprKind::AlignofType(t) => {
                self.walk_type_sizes(t, automatics, bound, caps);
            }
            ExprKind::Generic { controlling, assoc, fallback } => {
                self.walk_expr_captures(controlling, automatics, bound, caps);
                for (t, e) in assoc {
                    if let Some(t) = t { self.walk_type_sizes(t, automatics, bound, caps); }
                    self.walk_expr_captures(e, automatics, bound, caps);
                }
                self.walk_expr_captures(fallback, automatics, bound, caps);
            }
            ExprKind::VaArg { ap, ty } => {
                self.walk_type_sizes(ty, automatics, bound, caps);
                self.walk_expr_captures(ap, automatics, bound, caps);
            }
            ExprKind::Builtin { args, .. } => {
                for a in args { self.walk_expr_captures(a, automatics, bound, caps); }
            }
            ExprKind::Asm { outputs, inputs, .. } => {
                for o in outputs.iter().chain(inputs.iter()) {
                    self.walk_expr_captures(&o.expr, automatics, bound, caps);
                }
            }
            ExprKind::Num { .. } | ExprKind::StrLit { .. } | ExprKind::LabelAddr(_) => {}
        }
    }

    pub(super) fn walk_stmt_captures(&self, s: &Stmt, automatics: &HashMap<String, Type>, bound: &mut Vec<HashSet<String>>, caps: &mut Vec<String>) {
        match &s.kind {
            StmtKind::Compound(list) => {
                bound.push(HashSet::new());
                for st in list { self.walk_stmt_captures(st, automatics, bound, caps); }
                bound.pop();
            }
            StmtKind::Decl(d) => {
                self.walk_type_sizes(&d.ty, automatics, bound, caps);
                if !d.name.is_empty() {
                    if let Some(top) = bound.last_mut() { top.insert(d.name.clone()); }
                }
                if let Some(init) = &d.init {
                    self.walk_initializer_captures(init, automatics, bound, caps);
                }
            }
            StmtKind::NestedFunc(nfd) => {
                self.walk_nested_def_captures(nfd, automatics, bound, caps);
            }
            StmtKind::Expr(Some(e)) => self.walk_expr_captures(e, automatics, bound, caps),
            StmtKind::If { cond, then_s, else_s } => {
                self.walk_expr_captures(cond, automatics, bound, caps);
                self.walk_stmt_captures(then_s, automatics, bound, caps);
                if let Some(es) = else_s { self.walk_stmt_captures(es, automatics, bound, caps); }
            }
            StmtKind::While { cond, body } => {
                self.walk_expr_captures(cond, automatics, bound, caps);
                self.walk_stmt_captures(body, automatics, bound, caps);
            }
            StmtKind::DoWhile { body, cond } => {
                self.walk_stmt_captures(body, automatics, bound, caps);
                self.walk_expr_captures(cond, automatics, bound, caps);
            }
            StmtKind::For { init, cond, post, body } => {
                bound.push(HashSet::new());
                if let Some(i) = init { self.walk_stmt_captures(i, automatics, bound, caps); }
                if let Some(c) = cond { self.walk_expr_captures(c, automatics, bound, caps); }
                if let Some(p) = post { self.walk_expr_captures(p, automatics, bound, caps); }
                self.walk_stmt_captures(body, automatics, bound, caps);
                bound.pop();
            }
            StmtKind::Switch { cond, body } => {
                self.walk_expr_captures(cond, automatics, bound, caps);
                self.walk_stmt_captures(body, automatics, bound, caps);
            }
            StmtKind::Case { expr, stmt } => {
                self.walk_expr_captures(expr, automatics, bound, caps);
                self.walk_stmt_captures(stmt, automatics, bound, caps);
            }
            StmtKind::CaseRange { lo, hi, stmt } => {
                self.walk_expr_captures(lo, automatics, bound, caps);
                self.walk_expr_captures(hi, automatics, bound, caps);
                self.walk_stmt_captures(stmt, automatics, bound, caps);
            }
            StmtKind::Default(stmt) | StmtKind::Label { stmt, .. } => {
                self.walk_stmt_captures(stmt, automatics, bound, caps);
            }
            StmtKind::Return(Some(e)) => self.walk_expr_captures(e, automatics, bound, caps),
            StmtKind::StaticAssert { cond, .. } => self.walk_expr_captures(cond, automatics, bound, caps),
            StmtKind::Expr(None) | StmtKind::Return(None) | StmtKind::Break | StmtKind::Continue | StmtKind::Goto(_) | StmtKind::GotoExpr(_) => {}
        }
    }

    pub(super) fn walk_nested_def_captures(&self, fd: &FuncDef, automatics: &HashMap<String, Type>, bound: &mut Vec<HashSet<String>>, caps: &mut Vec<String>) {
        bound.push(HashSet::new());
        if let Some(sig) = sig_of(&fd.ty) {
            for (i, pty) in sig.params.iter().enumerate() {
                let pty_c = pty.clone();
                self.walk_type_sizes(&pty_c, automatics, bound, caps);
                let pname = fd.param_names.get(i).cloned().unwrap_or_default();
                if !pname.is_empty() {
                    if let Some(top) = bound.last_mut() { top.insert(pname); }
                }
            }
        }
        if let Some(body) = &fd.body {
            bound.push(HashSet::new());
            for s in body { self.walk_stmt_captures(s, automatics, bound, caps); }
            bound.pop();
        }
        bound.pop();
    }

    /// Build an x86-64 GCC-style nested-function trampoline on the stack:
    ///   movabs $func, %r10 ; movabs $chain, %r11 ; jmp *%r11
    /// Taking the address of a nested function yields this trampoline so
    /// indirect calls through it establish the static chain in %r10.
    pub(super) fn make_nested_trampoline(&mut self, mangled: &str, fty: &Type, chain: ValueId, span: Span) -> ValueId {
        let u8ty = Type::int(8, false);
        let arr_ty = Type { kind: TypeKind::Array { elem: Box::new(u8ty.clone()), len: ArrayLen::Const(24) }, quals: Default::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false };
        let tramp = self.alloca_temp(&arr_ty, span);
        let pty = Type::ptr(u8ty.clone());
        for (off, b) in [(0i64, 0x49u8), (1, 0xba), (10, 0x49), (11, 0xbb), (20, 0x41), (21, 0xff), (22, 0xe3)] {
            let p = self.ptr_add_offset(tramp, off, pty.clone(), span);
            let v = self.const_int(b as i128, u8ty.clone(), span);
            self.emit(InstrKind::Store { ptr: p, val: v }, u8ty.clone(), span);
        }
        let fval = self.const_global(mangled, 0, Type::ptr(fty.clone()), span);
        let p2 = self.ptr_add_offset(tramp, 2, pty.clone(), span);
        self.store_val(p2, chain, &pty, span);
        let p12 = self.ptr_add_offset(tramp, 12, pty.clone(), span);
        self.store_val(p12, fval, &pty, span);
        // The trampoline executes from the stack: mark the output ELF's
        // PT_GNU_STACK executable (as GCC does for nested functions).
        if !self.out.globals.iter().any(|g| g.name == "__rcc_needs_execstack") {
            self.out.globals.push(IrGlobal {
                name: "__rcc_needs_execstack".to_string(),
                ty: u8ty,
                is_static: false,
                weak: true,
                common: false,
                is_thread_local: false,
                section: None,
                init: Some(IrConst::Int(0)),
                alias: None,
                used: false,
                align_override: None,
            });
        }
        tramp
    }

    /// Register a nested function definition encountered in the enclosing
    /// function: analyze captures, build the static chain in the enclosing
    /// IR, register the name for call sites, and queue out-of-line lowering.
    pub(super) fn register_nested(&mut self, fd: &FuncDef) {
        let span = fd.span;
        let automatics = self.visible_automatics();
        let mut bound: Vec<HashSet<String>> = vec![HashSet::new()];
        let mut cap_names: Vec<String> = Vec::new();
        self.walk_nested_def_captures(fd, &automatics, &mut bound, &mut cap_names);
        let captures: Vec<(String, Type)> = cap_names.iter()
            .map(|n| (n.clone(), automatics.get(n).cloned().unwrap_or_else(|| Type::int(32, true))))
            .collect();
        self.nested_counter += 1;
        let mangled = format!("__rcc_nested_{}_{}", self.nested_counter, fd.name);
        // Build the chain: [n]ptr array of addresses of captured variables.
        let elem_ty = Type::ptr(Type::void());
        let n = captures.len().max(1);
        let chain_ty = Type { kind: TypeKind::Array { elem: Box::new(elem_ty.clone()), len: ArrayLen::Const(n) }, quals: Default::default(), align_override: None, is_vector: false, noreturn: false, returns_twice: false };
        let chain = self.alloca_temp(&chain_ty, span);
        for (idx, (cname, _)) in captures.iter().enumerate() {
            if let Some(addr) = self.automatic_addr(cname, span) {
                let off = self.const_int(idx as i128 * 8, self.long_ty(), span);
                let slot = self.emit(InstrKind::PtrAdd(chain, off), Type::ptr(chain_ty.clone()), span);
                self.emit(InstrKind::Store { ptr: slot, val: addr }, elem_ty.clone(), span);
            }
        }
        if let Some(scope) = self.nested_scopes.last_mut() {
            scope.insert(fd.name.clone(), NestedInfo {
                mangled: mangled.clone(),
                sig: sig_of(&fd.ty),
                noreturn: has_attr_named(&fd.attrs, &["noreturn"]),
                chain,
            });
        }
        self.nested_queue.push((fd.clone(), mangled, captures));
    }

    pub(super) fn lookup_type_env(&self, name: &str) -> Option<Type> {
        if let Some(v) = self.lookup_var(name) {
            return Some(v.ty.clone());
        }
        if let Some(s) = self.symbols.get(name) {
            return Some(s.ty.clone());
        }
        None
    }

    pub(super) fn type_of_expr(&self, e: &Expr) -> Type {
        crate::ast::type_of(
            e,
            &|n: &str| self.lookup_type_env(n),
            &|n: &str| self.enum_const(n),
            self.structs(),
            &self.model,
        )
    }

    pub(super) fn const_int_of(&self, e: &Expr) -> Option<i128> {
        const_eval_int(
            e,
            &|n: &str| self.lookup_type_env(n),
            &|n: &str| self.enum_const(n),
            self.structs(),
            &self.model,
        )
    }

    pub(super) fn const_float_of(&self, e: &Expr) -> Option<f64> {
        const_eval_float(
            e,
            &|n: &str| self.lookup_type_env(n),
            &|n: &str| self.enum_const(n),
            self.structs(),
            &self.model,
        )
    }

    // ---------- builder helpers ----------

    pub(super) fn cur_term(&self) -> Terminator {
        let b = self.builder.as_ref().expect("builder");
        b.blocks.iter().find(|x| x.id == b.cur).map(|x| x.term.clone()).unwrap_or(Terminator::Unreachable)
    }

    pub(super) fn dead(&self) -> bool {
        self.builder.is_none() || self.force_dead || !matches!(self.cur_term(), Terminator::Unreachable)
    }

    pub(super) fn ensure_live(&mut self) {
        if self.builder.is_none() {
            return;
        }
        if self.dead() {
            let nb = self.builder.as_mut().unwrap().new_block(None);
            self.builder.as_mut().unwrap().switch_to(nb);
            self.force_dead = false;
        }
    }

    pub(super) fn new_block(&mut self, label: Option<String>) -> BlockId {
        self.builder.as_mut().expect("builder").new_block(label)
    }

    pub(super) fn switch_to_block(&mut self, b: BlockId) {
        self.builder.as_mut().expect("builder").switch_to(b);
        self.force_dead = false;
    }

    pub(super) fn set_label(&mut self, id: BlockId, label: String) {
        let b = self.builder.as_mut().expect("builder");
        if let Some(blk) = b.blocks.iter_mut().find(|x| x.id == id) {
            blk.label = Some(label);
        }
    }

    pub(super) fn set_term(&mut self, t: Terminator) {
        if self.dead() {
            self.ensure_live();
        }
        self.builder.as_mut().expect("builder").terminator(t);
        self.force_dead = true;
    }

    pub(super) fn br(&mut self, target: BlockId) {
        if !self.dead() {
            self.set_term(Terminator::Br(target));
        }
    }

    pub(super) fn emit(&mut self, kind: InstrKind, ty: Type, span: Span) -> ValueId {
        self.ensure_live();
        self.cur_instr_count += 1;
        self.builder.as_mut().expect("builder").emit(kind, ty, span)
    }

    pub(super) fn const_int(&mut self, v: i128, ty: Type, span: Span) -> ValueId {
        self.emit(InstrKind::ConstInt(v), ty, span)
    }

    pub(super) fn const_float(&mut self, v: f64, ty: Type, span: Span) -> ValueId {
        self.emit(InstrKind::ConstFloat(v), ty, span)
    }

    pub(super) fn const_zero(&mut self, ty: &Type, span: Span) -> ValueId {
        if ty.is_float() {
            self.const_float(0.0, ty.clone(), span)
        } else {
            self.const_int(0, ty.clone(), span)
        }
    }

    pub(super) fn const_global(&mut self, name: &str, off: i64, ty: Type, span: Span) -> ValueId {
        self.emit(InstrKind::ConstGlobal(name.to_string(), off), ty, span)
    }

    pub(super) fn size_ty(&self) -> Type {
        Type::int(self.model.long_size as u32 * 8, false)
    }

    pub(super) fn long_ty(&self) -> Type {
        Type::int(self.model.long_size as u32 * 8, true)
    }

    pub(super) fn ptr_int_ty(&self) -> Type {
        Type::int(self.model.ptr_size as u32 * 8, true)
    }

    pub(super) fn ptr_uint_ty(&self) -> Type {
        Type::int(self.model.ptr_size as u32 * 8, false)
    }

    // ---------- conversions ----------

    pub(super) fn norm(&self, ty: &Type) -> Type {
        norm_ty(ty, self.structs())
    }

    pub(super) fn cast_val(&mut self, v: ValueId, kind: CastKind, to: Type, span: Span) -> ValueId {
        self.emit(InstrKind::Cast(kind, v), to, span)
    }

    pub(super) fn to_bool(&mut self, v: ValueId, from: &Type, span: Span) -> ValueId {
        let nf = self.norm(from);
        if let Some(elem) = self.complex_elem(&nf) {
            let addr = self.vec_tmp_from_value(v, &nf, span);
            let p0 = self.vec_lane_addr(addr, &elem, 0, span);
            let (re, rt) = self.load_val(p0, &elem, span);
            let p1 = self.vec_lane_addr(addr, &elem, 1, span);
            let (im, it) = self.load_val(p1, &elem, span);
            let b1 = self.to_bool(re, &rt, span);
            let b2 = self.to_bool(im, &it, span);
            return self.emit(InstrKind::BinOp(BinOp::LogOr, b1, b2), Type::int(32, true), span);
        }
        let zero = if nf.is_float() {
            self.const_float(0.0, nf.clone(), span)
        } else {
            self.const_int(0, nf.clone(), span)
        };
        self.emit(InstrKind::BinOp(BinOp::Ne, v, zero), Type::int(32, true), span)
    }

    pub(super) fn complex_elem(&self, ty: &Type) -> Option<Type> {
        let t = self.norm(ty);
        if let TypeKind::Struct(id) = &t.kind {
            if let Some(info) = self.structs().structs.get(*id as usize) {
                if info.is_complex && info.fields.len() >= 2 {
                    return Some(info.fields[0].ty.clone());
                }
            }
        }
        None
    }

    pub(super) fn vec_tmp_from_value(&mut self, v: ValueId, ty: &Type, span: Span) -> ValueId {
        let addr = self.alloca_temp(ty, span);
        self.store_val(addr, v, ty, span);
        addr
    }
    pub(super) fn vec_lane_addr(&mut self, base: ValueId, elem: &Type, i: usize, span: Span) -> ValueId {
        let esz = size_of(elem, &self.model, self.structs()).unwrap_or(0) as i64;
        self.ptr_add_offset(base, (i as i64) * esz, Type::ptr(elem.clone()), span)
    }

}

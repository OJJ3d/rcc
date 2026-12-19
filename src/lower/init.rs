use super::*;

#[derive(Clone, Debug)]
enum ConstVal {
    Int(i128),
    Addr(String, i64),
}

impl<'a> Lowerer<'a> {
    // ---------- runtime initializer stores ----------

    pub(super) fn init_store(&mut self, addr: ValueId, ty: &Type, init: &Initializer, span: Span) {
        match init {
            Initializer::Expr(e) => {
                // integer array from string literal (char or wide/UTF)
                if let TypeKind::Array { elem, len } = &ty.kind {
                    let ne = norm_ty(elem, self.structs());
                    if ne.is_integer() || matches!(ne.kind, TypeKind::Enum(_)) {
                        if let ExprKind::StrLit { bytes, ty: sty } = &e.kind {
                            let label = self.string_label(bytes, sty);
                            let src = self.const_global(&label, 0, Type::ptr(Type::int(8, true)), span);
                            let esz = size_of(elem, &self.model, self.structs()).unwrap_or(1);
                            let total = match len {
                                ArrayLen::Const(n) => *n * esz,
                                _ => bytes.len(),
                            };
                            let total = size_of(ty, &self.model, self.structs()).unwrap_or(total);
                            if total > 0 {
                                self.emit_memset(addr, total as i128, span);
                            }
                            let n = total.min(bytes.len());
                            if n > 0 {
                                self.emit_memcpy(addr, src, n as i128, span);
                            }
                            return;
                        }
                    }
                }
                if let ExprKind::CompoundLit { ty: cty, init: cinit } = &e.kind {
                    if cty.same_unqualified(&ty) {
                        self.init_store(addr, ty, cinit, span);
                        return;
                    }
                }
                if is_agg(ty) {
                    let et = self.type_of_expr(e);
                    if et.unqualified() != ty.unqualified() {
                        // Differently-typed aggregate/complex initializer:
                        // convert value-wise (e.g. double complex -> float complex).
                        let (v, vt) = self.eval_expr(e);
                        let cv = self.convert(v, &vt, ty, span);
                        self.store_val(addr, cv, ty, span);
                        return;
                    }
                    let src = self.eval_lvalue(e).addr;
                    if let Some(sz) = size_of(ty, &self.model, self.structs()) {
                        self.emit_memcpy(addr, src, sz as i128, span);
                    }
                    return;
                }
                if ty.is_array() {
                    if let Some(sz) = size_of(ty, &self.model, self.structs()) {
                        self.emit_memset(addr, sz as i128, span);
                    }
                    return;
                }
                let (v, t) = self.eval_expr(e);
                let cv = self.convert(v, &t, ty, span);
                self.store_val(addr, cv, ty, span);
            }
            Initializer::List(items) => {
                if let TypeKind::Array { elem, .. } = &ty.kind {
                    let ne = norm_ty(elem, self.structs());
                    if (ne.is_integer() || matches!(ne.kind, TypeKind::Enum(_)))
                        && items.len() == 1
                        && items[0].path.is_empty()
                    {
                        if let Initializer::Expr(e) = &items[0].value {
                            if matches!(e.kind, ExprKind::StrLit { .. }) {
                                let e = e.clone();
                                self.init_store(addr, ty, &Initializer::Expr(e), span);
                                return;
                            }
                        }
                    }
                }
                if !is_agg(ty) && !ty.is_array() {
                    if let Some(first) = items.iter().find(|it| it.path.is_empty()) {
                        self.init_store(addr, ty, &first.value, span);
                    }
                    return;
                }
                if let Some(sz) = size_of(ty, &self.model, self.structs()) {
                    if sz > 0 {
                        self.emit_memset(addr, sz as i128, span);
                    }
                }
                self.store_fill(addr, ty, items, span);
            }
        }
    }

    pub(super) fn store_fill(&mut self, addr: ValueId, ty: &Type, items: &[crate::ast::InitItem], span: Span) {
        if self.complex_elem(ty).is_some() {
            let elem = self.complex_elem(ty).unwrap();
            let esz = size_of(&elem, &self.model, self.structs()).unwrap_or(0) as i64;
            let mut idx = 0usize;
            for item in items {
                if !item.path.is_empty() || idx >= 2 { continue; }
                let taddr = self.ptr_add_offset(addr, (idx as i64) * esz, Type::ptr(elem.clone()), span);
                self.init_store(taddr, &elem, &item.value, span);
                idx += 1;
            }
            return;
        }
        match &ty.kind {
            TypeKind::Array { elem, len } => {
                let elem = (**elem).clone();
                let esz = size_of(&elem, &self.model, self.structs()).unwrap_or(1);
                let known_n = match len {
                    ArrayLen::Const(n) => Some(*n),
                    _ => None,
                };
                let mut leaves: Vec<(Vec<Step>, Type)> = Vec::new();
                flatten_leaves(&elem, self.structs(), &self.model, Vec::new(), &mut leaves, 0);
                let elem_scalar = leaves.len() <= 1;
                let mut cursor = 0usize;
                let mut elide_elem: Option<usize> = None;
                let mut elide_leaf = 0usize;
                for item in items {
                    if !item.path.is_empty() {
                        if let Designator::Index(i) = item.path[0] {
                            let taddr = self.ptr_add_offset(addr, (i * esz) as i64, Type::ptr(elem.clone()), span);
                            let rest = designator_steps(&item.path[1..]);
                            self.store_at_path(taddr, &elem, &rest, &item.value, span);
                            cursor = i + 1;
                            elide_elem = None;
                            elide_leaf = 0;
                        }
                        continue;
                    }
                    match &item.value {
                        Initializer::List(_) => {
                            if known_n.map(|n| cursor < n).unwrap_or(true) {
                                let taddr = self.ptr_add_offset(addr, (cursor * esz) as i64, Type::ptr(elem.clone()), span);
                                self.init_store(taddr, &elem, &item.value, span);
                            }
                            cursor += 1;
                            elide_elem = None;
                            elide_leaf = 0;
                        }
                        Initializer::Expr(e) if matches!(elem.kind, TypeKind::Array { .. })
                            && matches!(e.kind, ExprKind::StrLit { .. } | ExprKind::CompoundLit { .. }) => {
                            // String/compound-literal initializes the whole subarray element.
                            if known_n.map(|n| cursor < n).unwrap_or(true) {
                                let taddr = self.ptr_add_offset(addr, (cursor * esz) as i64, Type::ptr(elem.clone()), span);
                                self.init_store(taddr, &elem, &item.value, span);
                            }
                            cursor += 1;
                            elide_elem = None;
                            elide_leaf = 0;
                        }
                        Initializer::Expr(e) if is_agg(&elem) && self.type_of_expr(e).same_unqualified(&elem) => {
                            // Whole-element struct initializer (no brace elision).
                            if known_n.map(|n| cursor < n).unwrap_or(true) {
                                let taddr = self.ptr_add_offset(addr, (cursor * esz) as i64, Type::ptr(elem.clone()), span);
                                self.init_store(taddr, &elem, &item.value, span);
                            }
                            cursor += 1;
                            elide_elem = None;
                            elide_leaf = 0;
                        }
                        Initializer::Expr(_) => {
                            if elem_scalar {
                                if known_n.map(|n| cursor < n).unwrap_or(true) {
                                    let taddr = self.ptr_add_offset(addr, (cursor * esz) as i64, Type::ptr(elem.clone()), span);
                                    self.init_store(taddr, &elem, &item.value, span);
                                }
                                cursor += 1;
                            } else {
                                let idx = *elide_elem.get_or_insert(cursor);
                                if known_n.map(|n| idx < n).unwrap_or(true) {
                                    let base = self.ptr_add_offset(addr, (idx * esz) as i64, Type::ptr(elem.clone()), span);
                                    if elide_leaf < leaves.len() {
                                        let leaf_path = leaves[elide_leaf].0.clone();
                                        self.store_at_path(base, &elem, &leaf_path, &item.value, span);
                                        elide_leaf += 1;
                                        if let Initializer::Expr(e) = &item.value {
                                            if matches!(e.kind, ExprKind::StrLit { .. }) {
                                                if let Some(pl) = self.str_array_prefix_len(&elem, &leaf_path) {
                                                    let prefix: Vec<Step> = leaf_path[..pl].to_vec();
                                                    while elide_leaf < leaves.len() && leaves[elide_leaf].0.len() >= pl && leaves[elide_leaf].0[..pl] == prefix[..] {
                                                        elide_leaf += 1;
                                                    }
                                                }
                                            }
                                        }
                                    } else {
                                        elide_leaf += 1;
                                    }
                                }
                                if elide_leaf >= leaves.len() {
                                    cursor = idx + 1;
                                    elide_elem = None;
                                    elide_leaf = 0;
                                }
                            }
                        }
                    }
                }
            }
            TypeKind::Struct(id) => {
                let info = self.structs().structs.get(*id as usize).cloned();
                let fields = match info {
                    Some(inf) => inf.fields,
                    None => Vec::new(),
                };
                let mut leaves: Vec<(Vec<Step>, Type)> = Vec::new();
                flatten_leaves(ty, self.structs(), &self.model, Vec::new(), &mut leaves, 0);
                let mut leaf_cursor = 0usize;
                let mut field_cursor = 0usize;
                for item in items {
                    if !item.path.is_empty() {
                        let steps = designator_steps(&item.path);
                        self.store_at_path(addr, ty, &steps, &item.value, span);
                        if let Designator::Field(name) = &item.path[0] {
                            if let Some((_, path)) = struct_field_info(ty, name, self.structs()) {
                                let top = path[0];
                                // advance leaf cursor past this field's leaves
                                leaf_cursor = leaves
                                    .iter()
                                    .rposition(|(p, _)| p.first() == Some(&Step::FieldIdx(top)))
                                    .map(|x| x + 1)
                                    .unwrap_or(leaf_cursor);
                                field_cursor = top + 1;
                            }
                        }
                        continue;
                    }
                    match &item.value {
                        Initializer::List(_) => {
                            if field_cursor < fields.len() {
                                let f = &fields[field_cursor];
                                let taddr = self.ptr_add_offset(addr, f.offset as i64, Type::ptr(f.ty.clone()), span);
                                if f.bitfield.is_some() {
                                    // list for a bitfield field: store first scalar-ish via init_store on container is wrong; use store_at_path
                                    self.store_at_path(addr, ty, &[Step::FieldIdx(field_cursor)], &item.value, span);
                                } else {
                                    self.init_store(taddr, &f.ty, &item.value, span);
                                }
                                field_cursor += 1;
                                leaf_cursor = leaves
                                    .iter()
                                    .position(|(p, _)| p.first().map(|s| matches!(s, Step::FieldIdx(i) if *i >= field_cursor)).unwrap_or(false))
                                    .unwrap_or(leaves.len());
                            }
                        }
                        Initializer::Expr(e) => {
                            // A struct/union-valued item initializes the whole
                            // subobject at the current field (brace elision
                            // stops there), not a single scalar leaf.
                            let whole_field = if leaf_cursor < leaves.len() {
                                match &leaves[leaf_cursor].0.first() {
                                    Some(Step::FieldIdx(fi)) if *fi < fields.len() => {
                                        let fty = &fields[*fi].ty;
                                        let ety = self.type_of_expr(e);
                                        if is_agg(fty) && ety.same_unqualified(&fty) {
                                            Some(*fi)
                                        } else { None }
                                    }
                                    _ => None,
                                }
                            } else { None };
                            if let Some(fi) = whole_field {
                                let f = &fields[fi];
                                let taddr = self.ptr_add_offset(addr, f.offset as i64, Type::ptr(f.ty.clone()), span);
                                if f.bitfield.is_some() {
                                    self.store_at_path(addr, ty, &[Step::FieldIdx(fi)], &item.value, span);
                                } else {
                                    self.init_store(taddr, &f.ty, &item.value, span);
                                }
                                leaf_cursor = leaves
                                    .iter()
                                    .position(|(p, _)| p.first().map(|s| matches!(s, Step::FieldIdx(i) if *i > fi)).unwrap_or(false))
                                    .unwrap_or(leaves.len());
                                field_cursor = fi + 1;
                                continue;
                            }
                            if leaf_cursor < leaves.len() {
                                let leaf_path = leaves[leaf_cursor].0.clone();
                                self.store_at_path(addr, ty, &leaf_path, &item.value, span);
                                leaf_cursor += 1;
                                if let Initializer::Expr(e) = &item.value {
                                    if matches!(e.kind, ExprKind::StrLit { .. }) {
                                        if let Some(pl) = self.str_array_prefix_len(ty, &leaf_path) {
                                            let prefix: Vec<Step> = leaf_path[..pl].to_vec();
                                            while leaf_cursor < leaves.len() && leaves[leaf_cursor].0.len() >= pl && leaves[leaf_cursor].0[..pl] == prefix[..] {
                                                leaf_cursor += 1;
                                            }
                                        }
                                    }
                                }
                                if let Some(Step::FieldIdx(fi)) = leaves.get(leaf_cursor).and_then(|l| l.0.first()) {
                                    field_cursor = *fi;
                                } else if leaf_cursor >= leaves.len() {
                                    field_cursor = fields.len();
                                } else if let Some(Step::FieldIdx(fi)) = leaf_path.first() {
                                    field_cursor = fi + 1;
                                }
                            }
                        }
                    }
                }
            }
            TypeKind::Union(id) => {
                let fields = self.structs().structs.get(*id as usize).map(|s| s.fields.clone()).unwrap_or_default();
                let mut positional_done = false;
                for item in items {
                    if !item.path.is_empty() {
                        let steps = designator_steps(&item.path);
                        self.store_at_path(addr, ty, &steps, &item.value, span);
                    } else if !positional_done {
                        if let Some(f0) = fields.first() {
                            self.init_store(addr, &f0.ty, &item.value, span);
                        }
                        positional_done = true;
                    }
                }
            }
            _ => {
                if let Some(first) = items.iter().find(|it| it.path.is_empty()) {
                    self.init_store(addr, ty, &first.value, span);
                }
            }
        }
    }

    /// Length of the path prefix naming a character array (the part a
    /// string literal initializes whole), if any along `path`.
    pub(super) fn str_array_prefix_len(&self, root: &Type, path: &[Step]) -> Option<usize> {
        let mut cur_ty = root.clone();
        for (si, step) in path.iter().enumerate() {
            match step {
                Step::FieldIdx(fi) => {
                    if let TypeKind::Struct(id) | TypeKind::Union(id) = &cur_ty.kind {
                        if let Some(f) = self.structs().structs.get(*id as usize).and_then(|s| s.fields.get(*fi)) {
                            cur_ty = f.ty.clone();
                        }
                    }
                }
                Step::Index(_) => {
                    if let TypeKind::Array { elem, .. } = &cur_ty.kind {
                        cur_ty = (**elem).clone();
                    }
                }
                _ => {}
            }
            if let TypeKind::Array { elem, .. } = &cur_ty.kind {
                let ne = self.norm(elem);
                if ne.is_integer() {
                    return Some(si + 1);
                }
            }
        }
        None
    }

    pub(super) fn store_at_path(&mut self, addr: ValueId, ty: &Type, steps: &[Step], init: &Initializer, span: Span) {
        // A string literal initializes a whole character array, not one leaf.
        if let Initializer::Expr(e) = init {
            if matches!(e.kind, ExprKind::StrLit { .. }) {
                if let TypeKind::Array { elem, .. } = &ty.kind {
                    let ne = self.norm(elem);
                    if ne.is_integer() {
                        self.init_store(addr, ty, init, span);
                        return;
                    }
                }
            }
        }
        if steps.is_empty() {
            self.init_store(addr, ty, init, span);
            return;
        }
        match &steps[0] {
            Step::Index(i) => {
                let elem = match &ty.kind {
                    TypeKind::Array { elem, .. } => (**elem).clone(),
                    _ => Type::int(32, true),
                };
                let esz = size_of(&elem, &self.model, self.structs()).unwrap_or(1);
                let taddr = self.ptr_add_offset(addr, (*i * esz) as i64, Type::ptr(elem.clone()), span);
                self.store_at_path(taddr, &elem, &steps[1..], init, span);
            }
            Step::FieldName(name) => {
                let (off, fty, bf) = field_byte_offset(ty, name, self.structs()).unwrap_or((0, Type::int(32, true), None));
                let taddr = self.ptr_add_offset(addr, off as i64, Type::ptr(fty.clone()), span);
                if steps.len() == 1 {
                    if let Some(bf) = bf {
                        match init {
                            Initializer::Expr(e) => {
                                let (v, t) = self.eval_expr(e);
                                self.store_bitfield(taddr, v, &t, &bf, span);
                            }
                            Initializer::List(items) => {
                                if let Some(first) = items.iter().find(|it| it.path.is_empty()) {
                                    if let Initializer::Expr(e) = &first.value {
                                        let (v, t) = self.eval_expr(e);
                                        self.store_bitfield(taddr, v, &t, &bf, span);
                                    }
                                }
                            }
                        }
                        return;
                    }
                }
                self.store_at_path(taddr, &fty, &steps[1..], init, span);
            }
            Step::FieldIdx(fi) => {
                let id = match &ty.kind {
                    TypeKind::Struct(id) | TypeKind::Union(id) => *id as usize,
                    _ => usize::MAX,
                };
                let field = self.structs().structs.get(id).and_then(|s| s.fields.get(*fi)).cloned();
                if let Some(f) = field {
                    let taddr = self.ptr_add_offset(addr, f.offset as i64, Type::ptr(f.ty.clone()), span);
                    if steps.len() == 1 {
                        if let Some(bf) = &f.bitfield {
                            match init {
                                Initializer::Expr(e) => {
                                    let (v, t) = self.eval_expr(e);
                                    self.store_bitfield(taddr, v, &t, bf, span);
                                }
                                Initializer::List(items) => {
                                    if let Some(first) = items.iter().find(|it| it.path.is_empty()) {
                                        if let Initializer::Expr(e) = &first.value {
                                            let (v, t) = self.eval_expr(e);
                                            self.store_bitfield(taddr, v, &t, bf, span);
                                        }
                                    }
                                }
                            }
                            return;
                        }
                    }
                    self.store_at_path(taddr, &f.ty, &steps[1..], init, span);
                }
            }
        }
    }

    // ---------- const evaluation for globals ----------

    pub(super) fn zero_for(&self, ty: &Type) -> IrConst {
        match &ty.kind {
            TypeKind::Struct(id) => {
                if let Some(info) = self.structs().structs.get(*id as usize) {
                    IrConst::Struct(info.fields.iter().map(|f| self.zero_for(&f.ty)).collect())
                } else {
                    IrConst::Zero
                }
            }
            TypeKind::Union(id) => {
                // Struct form (like union_init_to_const returns) so that
                // set_path_into can place address constants (relocations)
                // into members instead of dropping them into Bytes zeros.
                if let Some(info) = self.structs().structs.get(*id as usize) {
                    IrConst::Struct(info.fields.iter().map(|f| self.zero_for(&f.ty)).collect())
                } else {
                    IrConst::Zero
                }
            }
            TypeKind::Array { elem, len } => {
                if let ArrayLen::Const(n) = len {
                    let total = size_of(ty, &self.model, self.structs()).unwrap_or(0);
                    if total > 16_000_000 {
                        return IrConst::Bytes(vec![0u8; total]);
                    }
                    IrConst::Array((0..*n).map(|_| self.zero_for(elem)).collect())
                } else {
                    IrConst::Array(Vec::new())
                }
            }
            _ => IrConst::Zero,
        }
    }

    pub(super) fn const_to_bytes(&self, ty: &Type, c: &IrConst) -> Vec<u8> {
        let size = size_of(ty, &self.model, self.structs()).unwrap_or(0);
        match c {
            IrConst::Zero => vec![0u8; size],
            IrConst::Int(v) => int_le_bytes(*v as u128, size),
            IrConst::Float(f) => {
                let mut b = match &self.norm(ty).kind {
                    TypeKind::Float { bits: 32 } => (*f as f32).to_le_bytes().to_vec(),
                    TypeKind::Float { bits: 80 } => crate::codegen::f64_to_x80(*f).to_vec(),
                    _ => f.to_le_bytes().to_vec(),
                };
                b.resize(size, 0);
                b.truncate(size);
                b
            }
            IrConst::Bytes(b) => {
                let mut v = b.clone();
                v.resize(size, 0);
                v.truncate(size);
                v
            }
            IrConst::Global(..) | IrConst::BlockAddr(..) => vec![0u8; size],
            IrConst::Array(elems) => {
                let mut buf = vec![0u8; size];
                if let TypeKind::Array { elem, .. } = &ty.kind {
                    let esz = size_of(elem, &self.model, self.structs()).unwrap_or(0);
                    for (i, e) in elems.iter().enumerate() {
                        let b = self.const_to_bytes(elem, e);
                        pack_into(&mut buf, i * esz, &b);
                    }
                }
                buf
            }
            IrConst::Struct(vals) => {
                let mut buf = vec![0u8; size];
                let id = match &ty.kind {
                    TypeKind::Struct(id) | TypeKind::Union(id) => *id as usize,
                    _ => return buf,
                };
                // Union: only the chosen (first nonzero) field's bytes count;
                // packing every field at offset 0 would let zero fields
                // clobber the chosen one.
                if matches!(ty.kind, TypeKind::Union(_)) {
                    if let Some(info) = self.structs().structs.get(id) {
                        fn is_zero_c(c: &IrConst) -> bool {
                            match c {
                                IrConst::Zero => true,
                                IrConst::Int(v) => *v == 0,
                                IrConst::Float(f) => *f == 0.0,
                                IrConst::Bytes(b) => b.iter().all(|x| *x == 0),
                                IrConst::Array(a) => a.iter().all(is_zero_c),
                                IrConst::Struct(a) => a.iter().all(is_zero_c),
                                _ => false,
                            }
                        }
                        for (f, v) in info.fields.iter().zip(vals.iter()) {
                            if !is_zero_c(v) {
                                let b = self.const_to_bytes(&f.ty, v);
                                pack_into(&mut buf, 0, &b);
                                break;
                            }
                        }
                    }
                    return buf;
                }
                if let Some(info) = self.structs().structs.get(id) {
                    for (f, v) in info.fields.iter().zip(vals.iter()) {
                        if let Some(bf) = &f.bitfield {
                            let iv = match v {
                                IrConst::Int(x) => *x as u128,
                                _ => 0,
                            };
                            let width = bf.width;
                            let masked = if width >= 128 { iv } else { iv & ((1u128 << width) - 1) };
                            let shifted = masked << bf.bit_offset;
                            for k in 0..bf.container_size {
                                let byte = ((shifted >> (8 * k)) & 0xff) as u8;
                                if bf.container_offset + k < buf.len() {
                                    buf[bf.container_offset + k] |= byte;
                                }
                            }
                        } else {
                            let b = self.const_to_bytes(&f.ty, v);
                            pack_into(&mut buf, f.offset, &b);
                        }
                    }
                }
                buf
            }
        }
    }

    pub(super) fn set_path_into(&mut self, node: &mut IrConst, ty: &Type, steps: &[Step], init: &Initializer) {
        // A string literal initializes a whole character array, not one leaf.
        if let Initializer::Expr(e) = init {
            if matches!(e.kind, ExprKind::StrLit { .. }) {
                if let TypeKind::Array { elem, .. } = &ty.kind {
                    let ne = self.norm(elem);
                    if ne.is_integer() {
                        *node = self.init_to_const(ty, init);
                        return;
                    }
                }
            }
        }
        if steps.is_empty() {
            *node = self.init_to_const(ty, init);
            return;
        }
        match &steps[0] {
            Step::FieldName(name) => {
                if let Some((_, path)) = struct_field_info(ty, name, self.structs()) {
                    let mut new_steps: Vec<Step> = path.iter().map(|i| Step::FieldIdx(*i)).collect();
                    new_steps.extend(steps[1..].iter().cloned());
                    self.set_path_into(node, ty, &new_steps, init);
                }
            }
            Step::FieldIdx(fi) => {
                let id = match &ty.kind {
                    TypeKind::Struct(id) | TypeKind::Union(id) => *id as usize,
                    _ => return,
                };
                let field = match self.structs().structs.get(id).and_then(|s| s.fields.get(*fi)) {
                    Some(f) => f.clone(),
                    None => return,
                };
                match node {
                    IrConst::Struct(vals) => {
                        while vals.len() <= *fi {
                            vals.push(self.zero_for(&field.ty));
                        }
                        let sub_ty = field.ty.clone();
                        self.set_path_into(&mut vals[*fi], &sub_ty, &steps[1..], init);
                    }
                    IrConst::Bytes(buf) => {
                        if steps.len() == 1 {
                            let c = self.init_to_const(&field.ty, init);
                            if let Some(bf) = &field.bitfield {
                                let iv = match &c {
                                    IrConst::Int(x) => *x as u128,
                                    _ => 0,
                                };
                                let masked = if bf.width >= 128 { iv } else { iv & ((1u128 << bf.width) - 1) };
                                let shifted = masked << bf.bit_offset;
                                for k in 0..bf.container_size {
                                    let byte = ((shifted >> (8 * k)) & 0xff) as u8;
                                    if bf.container_offset + k < buf.len() {
                                        buf[bf.container_offset + k] |= byte;
                                    }
                                }
                            } else {
                                let b = self.const_to_bytes(&field.ty, &c);
                                pack_into(buf, field.offset, &b);
                            }
                        } else {
                            let mut sub = self.zero_for(&field.ty);
                            let sub_ty = field.ty.clone();
                            self.set_path_into(&mut sub, &sub_ty, &steps[1..], init);
                            let b = self.const_to_bytes(&field.ty, &sub);
                            pack_into(buf, field.offset, &b);
                        }
                    }
                    IrConst::Zero => {
                        let mut sub = self.zero_for(ty);
                        let tyc = ty.clone();
                        self.set_path_into(&mut sub, &tyc, steps, init);
                        *node = sub;
                    }
                    _ => {}
                }
            }
            Step::Index(i) => {
                let elem_ty = match &ty.kind {
                    TypeKind::Array { elem, .. } => (**elem).clone(),
                    _ => Type::int(32, true),
                };
                match node {
                    IrConst::Array(vals) => {
                        while vals.len() <= *i {
                            vals.push(self.zero_for(&elem_ty));
                        }
                        self.set_path_into(&mut vals[*i], &elem_ty, &steps[1..], init);
                    }
                    IrConst::Bytes(buf) => {
                        let esz = size_of(&elem_ty, &self.model, self.structs()).unwrap_or(1);
                        if steps.len() == 1 {
                            let c = self.init_to_const(&elem_ty, init);
                            let b = self.const_to_bytes(&elem_ty, &c);
                            pack_into(buf, i * esz, &b);
                        } else {
                            let mut sub = self.zero_for(&elem_ty);
                            self.set_path_into(&mut sub, &elem_ty, &steps[1..], init);
                            let b = self.const_to_bytes(&elem_ty, &sub);
                            pack_into(buf, i * esz, &b);
                        }
                    }
                    IrConst::Zero => {
                        let mut sub = self.zero_for(ty);
                        let tyc = ty.clone();
                        self.set_path_into(&mut sub, &tyc, steps, init);
                        *node = sub;
                    }
                    _ => {}
                }
            }
        }
    }

    pub(super) fn trunc_to(&self, v: i128, ty: &Type) -> i128 {
        let nt = self.norm(ty);
        if matches!(nt.kind, TypeKind::Bool) {
            return if v != 0 { 1 } else { 0 };
        }
        let bits = ty_bits(&nt, &self.model, self.structs());
        crate::ast::truncate_int(v as u128, bits, nt.is_signed_int()) as i128
    }

    pub(super) fn convert_const(&self, c: IrConst, to: &Type) -> IrConst {
        let nt = self.norm(to);
        match c {
            IrConst::Int(v) => {
                if nt.is_float() {
                    IrConst::Float(v as f64)
                } else if nt.is_integer() {
                    IrConst::Int(self.trunc_to(v, &nt))
                } else {
                    IrConst::Int(v)
                }
            }
            IrConst::Float(f) => {
                if nt.is_float() {
                    IrConst::Float(f)
                } else if matches!(nt.kind, TypeKind::Bool) {
                    IrConst::Int(if f != 0.0 { 1 } else { 0 })
                } else if nt.is_integer() {
                    IrConst::Int(self.trunc_to(f as i128, &nt))
                } else {
                    IrConst::Float(f)
                }
            }
            IrConst::Zero => {
                if nt.is_float() {
                    IrConst::Float(0.0)
                } else {
                    IrConst::Int(0)
                }
            }
            IrConst::Struct(vals) if !matches!(nt.kind, TypeKind::Struct(_) | TypeKind::Union(_) | TypeKind::Array { .. }) => {
                // Complex (or aggregate) constant cast to scalar: real part.
                match vals.into_iter().next() {
                    Some(first) => self.convert_const(first, to),
                    None => IrConst::Zero,
                }
            }
            other => other,
        }
    }

    pub(super) fn addr_const(&mut self, e: &Expr) -> Option<(String, i64)> {
        match &e.kind {
            ExprKind::Ident(name) => {
                // Local scope bindings shadow file-scope symbols. Block-scope
                // statics are mangled and live only in the local scope map; a
                // static initializer (including a self-reference or a reference
                // to an earlier block static) must resolve to that object.
                if let Some(vi) = self.lookup_var(name) {
                    return match vi.kind {
                        VarKind::Global(g) => Some((g, 0)),
                        _ => None,
                    };
                }
                if let Some(sym) = self.symbols.get(name) {
                    return Some((sym.emitted.clone(), 0));
                }
                None
            }
            ExprKind::StrLit { bytes, ty } => {
                let label = self.string_label(bytes, ty);
                Some((label, 0))
            }
            ExprKind::Unary { op: UnOp::Addr, expr } => self.addr_const(expr),
            ExprKind::Unary { op: UnOp::Deref, expr } => self.addr_const(expr),
            ExprKind::Cast { expr, .. } => self.addr_const(expr),
            ExprKind::Index { base, idx } => {
                let (sym, off) = self.addr_const(base)?;
                let iv = self.const_int_of(idx)?;
                let bt = self.type_of_expr(base);
                let elem = match &self.type_of_expr(base).decay().kind {
                    TypeKind::Pointer(p) => (**p).clone(),
                    _ => match &bt.kind {
                        TypeKind::Array { elem, .. } => (**elem).clone(),
                        _ => Type::int(32, true),
                    },
                };
                let esz = size_of(&elem, &self.model, self.structs()).unwrap_or(1) as i64;
                Some((sym, off + iv as i64 * esz))
            }
            ExprKind::Member { obj, field, arrow } => {
                let (sym, off) = self.addr_const(obj)?;
                let bt = self.type_of_expr(obj);
                let base_ty = if *arrow {
                    match &bt.kind {
                        TypeKind::Pointer(_) => bt.pointee().cloned().unwrap_or_else(|| Type::int(32, true)),
                        TypeKind::Array { elem, .. } => (**elem).clone(),
                        _ => bt.clone(),
                    }
                } else {
                    bt.clone()
                };
                let (foff, _, _) = field_byte_offset(&base_ty, field, self.structs())?;
                Some((sym, off + foff as i64))
            }
            ExprKind::CompoundLit { ty, init } => {
                // Static-context compound literal: materialize as a static
                // global (its storage duration here is static).
                let label = format!(".L.comp.{}.{}", e.span.file, self.static_counter);
                self.static_counter += 1;
                let c = self.init_to_const(ty, init);
                self.out.globals.push(IrGlobal {
                    name: label.clone(),
                    ty: ty.clone(),
                    is_static: true,
                    weak: false,
                    common: false,
                    is_thread_local: false,
                    section: None,
                    init: Some(c),
                    alias: None,
                    used: false,
                    align_override: ty.align_override,
                });
                Some((label, 0))
            }
            ExprKind::Binary { op, lhs, rhs } => match op {
                BinOp::Add => {
                    if let Some((sym, off)) = self.addr_const(lhs) {
                        let iv = self.const_int_of(rhs)?;
                        let lt = self.type_of_expr(lhs);
                        let esz = match &lt.decay().kind {
                            TypeKind::Pointer(p) => size_of(p, &self.model, self.structs()).unwrap_or(1) as i64,
                            TypeKind::Array { elem, .. } => size_of(elem, &self.model, self.structs()).unwrap_or(1) as i64,
                            _ => 1,
                        };
                        return Some((sym, off + iv as i64 * esz));
                    }
                    if let Some((sym, off)) = self.addr_const(rhs) {
                        let iv = self.const_int_of(lhs)?;
                        let rt = self.type_of_expr(rhs);
                        let esz = match &rt.decay().kind {
                            TypeKind::Pointer(p) => size_of(p, &self.model, self.structs()).unwrap_or(1) as i64,
                            TypeKind::Array { elem, .. } => size_of(elem, &self.model, self.structs()).unwrap_or(1) as i64,
                            _ => 1,
                        };
                        return Some((sym, off + iv as i64 * esz));
                    }
                    None
                }
                BinOp::Sub => {
                    let (sym, off) = self.addr_const(lhs)?;
                    let iv = self.const_int_of(rhs)?;
                    let lt = self.type_of_expr(lhs);
                    let esz = match &lt.decay().kind {
                        TypeKind::Pointer(p) => size_of(p, &self.model, self.structs()).unwrap_or(1) as i64,
                        TypeKind::Array { elem, .. } => size_of(elem, &self.model, self.structs()).unwrap_or(1) as i64,
                        _ => 1,
                    };
                    Some((sym, off - iv as i64 * esz))
                }
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn const_complex_parts(&mut self, e: &Expr) -> Option<ComplexParts> {
        match &e.kind {
            ExprKind::Binary { op, lhs, rhs } => {
                let lp = self.const_complex_parts(lhs)?;
                let rp = self.const_complex_parts(rhs)?;
                Some(combine_complex_parts(&lp, &rp, *op))
            }
            ExprKind::Unary { op: UnOp::Neg, expr } => {
                let p = self.const_complex_parts(expr)?;
                Some(p.neg())
            }
            ExprKind::Unary { op: UnOp::Pos, expr } => self.const_complex_parts(expr),
            ExprKind::Cast { ty, expr } => {
                let inner_ty = self.type_of_expr(expr);
                if self.complex_elem(&inner_ty).is_some() {
                    let p = self.const_complex_parts(expr)?;
                    let target_elem = self.complex_elem(ty).or_else(|| if ty.is_scalar() { Some(ty.clone()) } else { None })?;
                    Some(p.convert_to(&target_elem))
                } else {
                    // scalar -> complex (imag 0) or scalar value
                    let elem = self.complex_elem(ty).unwrap_or_else(|| ty.clone());
                    if elem.is_float() {
                        let v = self.const_float_of(expr)?;
                        Some(ComplexParts::F(v, 0.0))
                    } else {
                        let v = self.const_int_of(expr)?;
                        Some(ComplexParts::I(v, 0))
                    }
                }
            }
            ExprKind::CompoundLit { ty, init } => {
                self.complex_elem(ty)?;
                let c = self.init_to_const(ty, init);
                if let IrConst::Struct(vals) = &c {
                    if vals.len() >= 2 {
                        let tof = |v: &IrConst| -> Option<ComplexParts> {
                            match v {
                                IrConst::Float(f) => Some(ComplexParts::F(*f, 0.0)),
                                IrConst::Int(i) => Some(ComplexParts::I(*i, 0)),
                                _ => None,
                            }
                        };
                        let a = tof(&vals[0])?;
                        let b = tof(&vals[1])?;
                        return Some(match (a, b) {
                            (ComplexParts::F(x, _), ComplexParts::F(y, _)) => ComplexParts::F(x, y),
                            (ComplexParts::I(x, _), ComplexParts::I(y, _)) => ComplexParts::I(x, y),
                            (ComplexParts::F(x, _), ComplexParts::I(y, _)) => ComplexParts::F(x, y as f64),
                            (ComplexParts::I(x, _), ComplexParts::F(y, _)) => ComplexParts::F(x as f64, y),
                        });
                    }
                }
                None
            }
            ExprKind::Member { obj, field, .. } => {
                if field == "__rcc_real" || field == "__rcc_imag" {
                    let p = self.const_complex_parts(obj)?;
                    Some(if field == "__rcc_real" { p.real_only() } else { p.imag_only() })
                } else {
                    None
                }
            }
            ExprKind::Ternary { cond, then_e, else_e, .. } => {
                let c = self.const_int_of(cond)?;
                if c != 0 { self.const_complex_parts(then_e) } else { self.const_complex_parts(else_e) }
            }
            _ => {
                if let Some(f) = self.const_float_of(e) {
                    Some(ComplexParts::F(f, 0.0))
                } else if let Some(i) = self.const_int_of(e) {
                    Some(ComplexParts::I(i, 0))
                } else {
                    None
                }
            }
        }
    }

    pub(super) fn complex_parts_to_const(&mut self, p: &ComplexParts, elem: &Type) -> IrConst {
        let (re_c, im_c) = p.pair();
        let re = self.convert_const(re_c, elem);
        let im = self.convert_const(im_c, elem);
        IrConst::Struct(vec![re, im])
    }

    /// Evaluate a static-initializer expression as an integer constant or an
    /// address constant (symbol + byte offset). Extends `const_int_of` with
    /// address-constant truthiness/comparisons needed to fold static
    /// ternaries such as `(fn == (fn_t)0) ? fn : fn`.
    fn const_val(&mut self, e: &Expr) -> Option<ConstVal> {
        if let Some(v) = self.const_int_of(e) {
            return Some(ConstVal::Int(v));
        }
        match &e.kind {
            ExprKind::Cast { expr, .. } => self.const_val(expr),
            ExprKind::Ident(name) => {
                let ty = self.type_of_expr(e);
                let decays = matches!(ty.kind, TypeKind::Func { .. } | TypeKind::Array { .. })
                    || self.symbols.get(name).map(|s| s.is_func).unwrap_or(false);
                if decays {
                    self.addr_const(e).map(|(s, o)| ConstVal::Addr(s, o))
                } else {
                    None
                }
            }
            ExprKind::StrLit { .. } | ExprKind::CompoundLit { .. } => {
                self.addr_const(e).map(|(s, o)| ConstVal::Addr(s, o))
            }
            ExprKind::Unary { op: UnOp::Addr, .. } | ExprKind::Unary { op: UnOp::Deref, .. } => {
                self.addr_const(e).map(|(s, o)| ConstVal::Addr(s, o))
            }
            ExprKind::Unary { op: UnOp::Not, expr } => {
                let b = self.const_bool(expr)?;
                Some(ConstVal::Int(if b { 0 } else { 1 }))
            }
            ExprKind::Unary { .. } => None,
            ExprKind::Binary { op, lhs, rhs } => match op {
                BinOp::Eq | BinOp::Ne => {
                    let l = self.const_val(lhs)?;
                    let r = self.const_val(rhs)?;
                    let eq = match (&l, &r) {
                        (ConstVal::Int(a), ConstVal::Int(b)) => a == b,
                        (ConstVal::Addr(s1, o1), ConstVal::Addr(s2, o2)) => s1 == s2 && o1 == o2,
                        (ConstVal::Addr(..), ConstVal::Int(0)) | (ConstVal::Int(0), ConstVal::Addr(..)) => false,
                        _ => return None,
                    };
                    let result = if matches!(op, BinOp::Eq) { eq } else { !eq };
                    Some(ConstVal::Int(result as i128))
                }
                BinOp::LogAnd | BinOp::LogOr => {
                    let l = self.const_bool(lhs)?;
                    if matches!(op, BinOp::LogAnd) && !l {
                        return Some(ConstVal::Int(0));
                    }
                    if matches!(op, BinOp::LogOr) && l {
                        return Some(ConstVal::Int(1));
                    }
                    let r = self.const_bool(rhs)?;
                    Some(ConstVal::Int(r as i128))
                }
                BinOp::Add | BinOp::Sub => self.addr_const(e).map(|(s, o)| ConstVal::Addr(s, o)),
                _ => None,
            },
            ExprKind::Ternary { cond, then_e, else_e, .. } => {
                let c = self.const_bool(cond)?;
                self.const_val(if c { then_e } else { else_e })
            }
            ExprKind::Comma { rhs, .. } => self.const_val(rhs),
            ExprKind::Generic { controlling, assoc, fallback } => {
                let chosen = self.generic_chosen_expr(controlling, assoc, fallback).clone();
                self.const_val(&chosen)
            }
            _ => None,
        }
    }

    fn const_bool(&mut self, e: &Expr) -> Option<bool> {
        match self.const_val(e)? {
            ConstVal::Int(v) => Some(v != 0),
            ConstVal::Addr(..) => Some(true),
        }
    }

    pub(super) fn const_eval_expr(&mut self, e: &Expr, expected: Option<&Type>) -> IrConst {
        // Constant complex arithmetic (static initializers).
        if let Some(elem) = self.complex_elem(&self.type_of_expr(e)) {
            if let Some(parts) = self.const_complex_parts(e) {
                return self.complex_parts_to_const(&parts, &elem);
            }
        }
        // pointer-valued address constants first (also integer casts of
        // addresses, e.g. `.address = (unsigned long)idt_table`).
        let allow_addr = expected.map(|t| t.is_pointer() || t.is_integer()).unwrap_or(true);
        if allow_addr {
            if let ExprKind::StrLit { bytes, ty } = &e.kind {
                let label = self.string_label(bytes, ty);
                return IrConst::Global(label, 0);
            }
            if let Some((sym, off)) = self.addr_const(e) {
                // only treat as address-of when the expr is an address form, not a plain variable value;
                // array/function identifiers decay to their address and are address constants.
                let ident_addr = match &e.kind {
                    ExprKind::Ident(n) => {
                        self.symbols.get(n).map(|s| s.is_func).unwrap_or(false)
                            || matches!(self.type_of_expr(e).kind, TypeKind::Array { .. } | TypeKind::Func { .. })
                    }
                    _ => false,
                };
                if !matches!(e.kind, ExprKind::Ident(_)) || ident_addr {
                    return IrConst::Global(sym, off);
                }
            }
        }
        match &e.kind {
            ExprKind::Num { ty, uval, fval, .. } => {
                let exp_float = expected.map(|t| t.is_float()).unwrap_or(false);
                if ty.is_float() || exp_float {
                    if ty.is_float() {
                        let v = if matches!(ty.kind, TypeKind::Float { bits: 32 }) { (*fval as f32) as f64 } else { *fval };
                        return IrConst::Float(v);
                    }
                    return IrConst::Float(*uval as i128 as f64);
                }
                let v = *uval as i128;
                match expected {
                    Some(et) => IrConst::Int(self.trunc_to(v, et)),
                    None => IrConst::Int(v),
                }
            }
            ExprKind::StrLit { bytes, .. } => IrConst::Bytes(bytes.clone()),
            ExprKind::LabelAddr(name) => {
                if !self.cur_fn_name.is_empty() {
                    if !self.goto_labels.contains(name) {
                        self.goto_labels.push(name.clone());
                    }
                    IrConst::BlockAddr(self.cur_fn_name.clone(), name.clone())
                } else {
                    IrConst::Zero
                }
            }
            ExprKind::Ident(name) => {
                if let Some(ev) = self.enum_const(name) {
                    return match expected {
                        Some(et) => IrConst::Int(self.trunc_to(ev, et)),
                        None => IrConst::Int(ev),
                    };
                }
                if let Some(sym) = self.symbols.get(name) {
                    if sym.is_func {
                        return IrConst::Global(sym.emitted.clone(), 0);
                    }
                }
                IrConst::Zero
            }
            ExprKind::Cast { ty, expr } => {
                let inner = self.const_eval_expr(expr, Some(ty));
                self.convert_const(inner, ty)
            }
            ExprKind::Unary { op: UnOp::Addr, .. } => match self.addr_const(e) {
                Some((sym, off)) => IrConst::Global(sym, off),
                None => IrConst::Zero,
            },
            ExprKind::CompoundLit { ty, init } => self.init_to_const(ty, init),
            ExprKind::Ternary { cond, then_e, else_e, .. } => {
                if let Some(c) = self.const_bool(cond) {
                    let chosen = if c { then_e } else { else_e };
                    return self.const_eval_expr(chosen, expected);
                }
                IrConst::Zero
            }
            ExprKind::Unary { op: UnOp::Not, expr } => {
                if let Some(b) = self.const_bool(expr) {
                    let v = if b { 0 } else { 1 };
                    if expected.map(|t| t.is_float()).unwrap_or(false) {
                        return IrConst::Float(v as f64);
                    }
                    return match expected {
                        Some(et) => IrConst::Int(self.trunc_to(v, et)),
                        None => IrConst::Int(v),
                    };
                }
                IrConst::Zero
            }
            ExprKind::Comma { rhs, .. } => self.const_eval_expr(rhs, expected),
            ExprKind::Generic { controlling, assoc, fallback } => {
                let chosen = {
                    let ct = self.type_of_expr(controlling).decay();
                    let mut found: Option<&Expr> = None;
                    for (ot, ex) in assoc {
                        if let Some(ot) = ot {
                            if types_compatible(&ct, ot, self.structs(), &self.model) {
                                found = Some(ex);
                                break;
                            }
                        }
                    }
                    if found.is_none() {
                        for (ot, ex) in assoc {
                            if ot.is_none() {
                                found = Some(ex);
                                break;
                            }
                        }
                    }
                    found.unwrap_or(fallback)
                };
                let chosen = chosen.clone();
                self.const_eval_expr(&chosen, expected)
            }
            ExprKind::Binary { op, .. } => {
                // pointer arithmetic on address constants
                if matches!(op, BinOp::Add | BinOp::Sub) {
                    if let ExprKind::Binary { lhs, rhs, .. } = &e.kind {
                        if let Some((sym, off)) = self.addr_const(lhs) {
                            if let Some(iv) = self.const_int_of(rhs) {
                                let allow = expected.map(|t| t.is_pointer() || t.is_integer()).unwrap_or(true);
                                if allow {
                                    let lt = self.type_of_expr(lhs);
                                    let esz = match &lt.decay().kind {
                                        TypeKind::Pointer(p) => size_of(p, &self.model, self.structs()).unwrap_or(1) as i64,
                                        TypeKind::Array { elem, .. } => size_of(elem, &self.model, self.structs()).unwrap_or(1) as i64,
                                        _ => 1,
                                    };
                                    let d = iv as i64 * esz;
                                    return IrConst::Global(sym, if matches!(op, BinOp::Add) { off + d } else { off - d });
                                }
                            }
                        }
                    }
                }
                if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::LogAnd | BinOp::LogOr) {
                    if let Some(b) = self.const_bool(e) {
                        let v = if b { 1 } else { 0 };
                        if expected.map(|t| t.is_float()).unwrap_or(false) {
                            return IrConst::Float(v as f64);
                        }
                        return match expected {
                            Some(et) => IrConst::Int(self.trunc_to(v, et)),
                            None => IrConst::Int(v),
                        };
                    }
                }
                // Float-typed expressions must fold as floats, never via the
                // integer evaluator (which would truncate operands to i128).
                if self.type_of_expr(e).is_float() {
                    return match self.const_float_of(e) {
                        Some(f) => IrConst::Float(f),
                        None => IrConst::Zero,
                    };
                }
                if let Some(v) = self.const_int_of(e) {
                    if expected.map(|t| t.is_float()).unwrap_or(false) {
                        return IrConst::Float(v as f64);
                    }
                    return match expected {
                        Some(et) => IrConst::Int(self.trunc_to(v, et)),
                        None => IrConst::Int(v),
                    };
                }
                if let Some(f) = self.const_float_of(e) {
                    return IrConst::Float(f);
                }
                IrConst::Zero
            }
            _ => {
                if self.type_of_expr(e).is_float() {
                    if let Some(f) = self.const_float_of(e) {
                        return IrConst::Float(f);
                    }
                    if !matches!(e.kind, ExprKind::Unary { op: UnOp::Addr, .. }) {
                        return IrConst::Zero;
                    }
                }
                if let Some(v) = self.const_int_of(e) {
                    if expected.map(|t| t.is_float()).unwrap_or(false) {
                        return IrConst::Float(v as f64);
                    }
                    return match expected {
                        Some(et) => IrConst::Int(self.trunc_to(v, et)),
                        None => IrConst::Int(v),
                    };
                }
                if let Some(f) = self.const_float_of(e) {
                    return IrConst::Float(f);
                }
                if matches!(e.kind, ExprKind::Unary { op: UnOp::Addr, .. }) {
                    if let Some((sym, off)) = self.addr_const(e) {
                        return IrConst::Global(sym, off);
                    }
                }
                IrConst::Zero
            }
        }
    }

    pub(super) fn init_to_const(&mut self, ty: &Type, init: &Initializer) -> IrConst {
        // integer array from string literal (char or wide/UTF strings);
        // braces around the literal (`char a[] = { "rip" };`) are
        // equivalent to the unbraced form.
        if let TypeKind::Array { elem, len } = &ty.kind {
            let ne = self.norm(elem);
            if ne.is_integer() || matches!(ne.kind, TypeKind::Enum(_)) {
                let str_e = match init {
                    Initializer::Expr(e) => Some(e),
                    Initializer::List(items) if items.len() == 1 && items[0].path.is_empty() => {
                        match &items[0].value {
                            Initializer::Expr(e) => Some(e),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some(e) = str_e {
                    if let ExprKind::StrLit { bytes, .. } = &e.kind {
                        let esz = size_of(elem, &self.model, self.structs()).unwrap_or(1);
                        let total = match len {
                            ArrayLen::Const(n) => *n * esz,
                            _ => bytes.len(),
                        };
                        let mut b = vec![0u8; total];
                        let take = total.min(bytes.len());
                        b[..take].copy_from_slice(&bytes[..take]);
                        return IrConst::Bytes(b);
                    }
                }
            }
        }
        match &ty.kind {
            TypeKind::Union(id) => self.union_init_to_const(ty, *id, init),
            TypeKind::Struct(_) => {
                let c = self.fill_struct_const(ty, init);
                if has_bitfield(ty, self.structs(), 0) && !contains_global(&c) {
                    IrConst::Bytes(self.const_to_bytes(ty, &c))
                } else {
                    c
                }
            }
            TypeKind::Array { elem, len } => self.fill_array_const(ty, elem, len.clone(), init),
            _ => match init {
                Initializer::Expr(e) => self.const_eval_expr(e, Some(ty)),
                Initializer::List(items) => {
                    for it in items {
                        if it.path.is_empty() {
                            return self.init_to_const(ty, &it.value);
                        }
                    }
                    IrConst::Zero
                }
            },
        }
    }

    pub(super) fn union_init_to_const(&mut self, ty: &Type, id: u32, init: &Initializer) -> IrConst {
        let fields: Vec<Field> = self
            .structs()
            .structs
            .get(id as usize)
            .map(|s| s.fields.clone())
            .unwrap_or_default();
        let size = size_of(ty, &self.model, self.structs()).unwrap_or(0);
        match init {
            Initializer::Expr(e) => {
                if let ExprKind::CompoundLit { ty: cty, init: cinit } = &e.kind {
                    if cty.same_unqualified(&ty) {
                        return self.init_to_const(ty, cinit);
                    }
                }
                let f0 = fields.first().map(|f| f.ty.clone()).unwrap_or_else(|| Type::int(32, true));
                let c = self.init_to_const(&f0, init);
                if contains_global(&c) {
                    let mut vals: Vec<IrConst> = fields.iter().map(|f| self.zero_for(&f.ty)).collect();
                    if !vals.is_empty() {
                        vals[0] = c;
                    }
                    return IrConst::Struct(vals);
                }
                let mut buf = vec![0u8; size];
                let b = self.const_to_bytes(&f0, &c);
                pack_into(&mut buf, 0, &b);
                IrConst::Bytes(buf)
            }
            Initializer::List(items) => {
                let mut node = self.zero_for(ty);
                let mut active_top: Option<usize> = None;
                let mut saw_designator = false;
                let mut positional_done = false;
                for it in items {
                    if !it.path.is_empty() {
                        saw_designator = true;
                        let steps = designator_steps(&it.path);
                        let top = match steps.first() {
                            Some(Step::FieldName(name)) => {
                                struct_field_info(ty, name, self.structs()).map(|(_, p)| p[0])
                            }
                            Some(Step::FieldIdx(i)) => Some(*i),
                            _ => None,
                        };
                        // A designator for a different top-level union member
                        // replaces the previously initialized member; multiple
                        // designators into the same member's nested fields merge.
                        if active_top.is_some() && active_top != top {
                            node = self.zero_for(ty);
                        }
                        active_top = top;
                        self.set_path_into(&mut node, ty, &steps, &it.value);
                    } else if !positional_done && !saw_designator {
                        if let Some(f0) = fields.first() {
                            let c = self.init_to_const(&f0.ty, &it.value);
                            if let IrConst::Struct(mut vals) = node {
                                if !vals.is_empty() {
                                    vals[0] = c;
                                }
                                node = IrConst::Struct(vals);
                            }
                        }
                        active_top = Some(0);
                        positional_done = true;
                    }
                }
                if saw_designator || positional_done {
                    if contains_global(&node) {
                        return node;
                    }
                    return IrConst::Bytes(self.const_to_bytes(ty, &node));
                }
                IrConst::Bytes(vec![0u8; size])
            }
        }
    }

    pub(super) fn field_index_of(&self, ty: &Type, name: &str) -> Option<(usize, Vec<usize>)> {
        let (f, path) = struct_field_info(ty, name, self.structs())?;
        let _ = f;
        Some((path[0], path))
    }

    pub(super) fn fill_array_const(&mut self, ty: &Type, elem: &Type, len: ArrayLen, init: &Initializer) -> IrConst {
        let known_n = match &len {
            ArrayLen::Const(n) => Some(*n),
            _ => None,
        };
        match init {
            Initializer::Expr(e) => {
                if let ExprKind::CompoundLit { init: cinit, .. } = &e.kind {
                    return self.fill_array_const(ty, elem, len, cinit);
                }
                let n = known_n.unwrap_or(0);
                IrConst::Array((0..n).map(|_| self.zero_for(elem)).collect())
            }
            Initializer::List(items) => {
                let mut leaves: Vec<(Vec<Step>, Type)> = Vec::new();
                flatten_leaves(elem, self.structs(), &self.model, Vec::new(), &mut leaves, 0);
                let elem_scalar = leaves.len() <= 1 && !is_agg(elem);
                let mut elems: Vec<IrConst> = Vec::new();
                let ensure = |elems: &mut Vec<IrConst>, i: usize, lw: &Lowerer| {
                    while elems.len() <= i {
                        elems.push(lw.zero_for(elem));
                    }
                };
                let mut cursor = 0usize;
                let mut elide_elem: Option<usize> = None;
                let mut elide_leaf = 0usize;
                for item in items {
                    if !item.path.is_empty() {
                        if let Designator::Index(i) = item.path[0] {
                            ensure(&mut elems, i, self);
                            let rest = designator_steps(&item.path[1..]);
                            let et = elem.clone();
                            self.set_path_into(&mut elems[i], &et, &rest, &item.value);
                            cursor = i + 1;
                            elide_elem = None;
                            elide_leaf = 0;
                        }
                        continue;
                    }
                    match &item.value {
                        Initializer::List(_) => {
                            ensure(&mut elems, cursor, self);
                            let et = elem.clone();
                            elems[cursor] = self.init_to_const(&et, &item.value);
                            cursor += 1;
                            elide_elem = None;
                            elide_leaf = 0;
                        }
                        Initializer::Expr(e) if matches!(elem.kind, TypeKind::Array { .. })
                            && matches!(e.kind, ExprKind::StrLit { .. } | ExprKind::CompoundLit { .. }) => {
                            // String/compound-literal initializes the whole subarray element.
                            ensure(&mut elems, cursor, self);
                            let et = elem.clone();
                            elems[cursor] = self.init_to_const(&et, &item.value);
                            cursor += 1;
                            elide_elem = None;
                            elide_leaf = 0;
                        }
                        Initializer::Expr(e)
                            if is_agg(&elem)
                                && self.type_of_expr(e).same_unqualified(&elem) =>
                        {
                            // Whole-element aggregate expression (e.g. GUID_INIT
                            // compound literal): do not brace-elide into leaves.
                            ensure(&mut elems, cursor, self);
                            let et = elem.clone();
                            elems[cursor] = self.init_to_const(&et, &item.value);
                            cursor += 1;
                            elide_elem = None;
                            elide_leaf = 0;
                        }
                        Initializer::Expr(_) => {
                            if elem_scalar {
                                ensure(&mut elems, cursor, self);
                                let et = elem.clone();
                                elems[cursor] = self.init_to_const(&et, &item.value);
                                cursor += 1;
                            } else {
                                let idx = *elide_elem.get_or_insert(cursor);
                                ensure(&mut elems, idx, self);
                                if elide_leaf < leaves.len() {
                                    let lp = leaves[elide_leaf].0.clone();
                                    let et = elem.clone();
                                    self.set_path_into(&mut elems[idx], &et, &lp, &item.value);
                                    elide_leaf += 1;
                                    // String literal consumed a whole char array.
                                    if let Initializer::Expr(e) = &item.value {
                                        if matches!(e.kind, ExprKind::StrLit { .. }) {
                                            if let Some(pl) = self.str_array_prefix_len(&elem, &lp) {
                                                let prefix: Vec<Step> = lp[..pl].to_vec();
                                                while elide_leaf < leaves.len() && leaves[elide_leaf].0.len() >= pl && leaves[elide_leaf].0[..pl] == prefix[..] {
                                                    elide_leaf += 1;
                                                }
                                            }
                                        }
                                    }
                                } else {
                                    elide_leaf += 1;
                                }
                                if elide_leaf >= leaves.len() {
                                    cursor = idx + 1;
                                    elide_elem = None;
                                    elide_leaf = 0;
                                }
                            }
                        }
                    }
                }
                if let Some(n) = known_n {
                    while elems.len() < n {
                        elems.push(self.zero_for(elem));
                    }
                    elems.truncate(n);
                }
                IrConst::Array(elems)
            }
        }
    }

    pub(super) fn fill_struct_const(&mut self, ty: &Type, init: &Initializer) -> IrConst {
        if let Initializer::List(items) = init {
            if self.complex_elem(ty).is_some() {
                let mut node = self.zero_for(ty);
                let mut idx = 0usize;
                for item in items {
                    if !item.path.is_empty() || idx >= 2 { continue; }
                    self.set_path_into(&mut node, ty, &[Step::FieldIdx(idx)], &item.value);
                    idx += 1;
                }
                return node;
            }
        }
        match init {
            Initializer::Expr(e) => {
                if let ExprKind::CompoundLit { ty: cty, init: cinit } = &e.kind {
                    if cty.same_unqualified(&ty) {
                        return self.fill_struct_const(ty, cinit);
                    }
                }
                if let Some(elem) = self.complex_elem(ty) {
                    if let Some(parts) = self.const_complex_parts(e) {
                        return self.complex_parts_to_const(&parts, &elem);
                    }
                }
                self.zero_for(ty)
            }
            Initializer::List(items) => {
                let mut node = self.zero_for(ty);
                let id = match &ty.kind {
                    TypeKind::Struct(id) => *id as usize,
                    _ => return node,
                };
                let fields: Vec<Field> = self.structs().structs.get(id).map(|s| s.fields.clone()).unwrap_or_default();
                let mut leaves: Vec<(Vec<Step>, Type)> = Vec::new();
                flatten_leaves(ty, self.structs(), &self.model, Vec::new(), &mut leaves, 0);
                let mut leaf_cursor = 0usize;
                let mut field_cursor = 0usize;
                for item in items {
                    if !item.path.is_empty() {
                        let steps = designator_steps(&item.path);
                        self.set_path_into(&mut node, ty, &steps, &item.value);
                        if let Designator::Field(name) = &item.path[0] {
                            if let Some((top, _)) = self.field_index_of(ty, name) {
                                leaf_cursor = leaves
                                    .iter()
                                    .rposition(|(p, _)| p.first() == Some(&Step::FieldIdx(top)))
                                    .map(|x| x + 1)
                                    .unwrap_or(leaf_cursor);
                                field_cursor = top + 1;
                            }
                        }
                        continue;
                    }
                    match &item.value {
                        Initializer::List(_) => {
                            if field_cursor < fields.len() {
                                let tyc = ty.clone();
                                self.set_path_into(&mut node, &tyc, &[Step::FieldIdx(field_cursor)], &item.value);
                                field_cursor += 1;
                                leaf_cursor = leaves
                                    .iter()
                                    .position(|(p, _)| p.first().map(|s| matches!(s, Step::FieldIdx(i) if *i >= field_cursor)).unwrap_or(false))
                                    .unwrap_or(leaves.len());
                            }
                        }
                        Initializer::Expr(e) => {
                            let mut whole_field = false;
                            if leaf_cursor < leaves.len() {
                                if let Some(Step::FieldIdx(fi)) = leaves[leaf_cursor].0.first() {
                                    if *fi < fields.len() {
                                        let fty = &fields[*fi].ty;
                                        let ety = self.type_of_expr(e);
                                        if (is_agg(fty) || fty.is_array())
                                            && ety.same_unqualified(&fty)
                                        {
                                            // A compatible whole aggregate expression
                                            // initializes the field itself rather than
                                            // brace-eliding into its first byte leaf.
                                            let tyc = ty.clone();
                                            let fi = *fi;
                                            self.set_path_into(
                                                &mut node,
                                                &tyc,
                                                &[Step::FieldIdx(fi)],
                                                &item.value,
                                            );
                                            field_cursor = fi + 1;
                                            leaf_cursor = leaves
                                                .iter()
                                                .position(|(p, _)| {
                                                    p.first().map(|s| matches!(s, Step::FieldIdx(i) if *i >= field_cursor)).unwrap_or(false)
                                                })
                                                .unwrap_or(leaves.len());
                                            whole_field = true;
                                        }
                                    }
                                }
                            }
                            if !whole_field && leaf_cursor < leaves.len() {
                                let lp = leaves[leaf_cursor].0.clone();
                                let tyc = ty.clone();
                                self.set_path_into(&mut node, &tyc, &lp, &item.value);
                                leaf_cursor += 1;
                                // A string literal consumed a whole char array:
                                // skip its remaining leaves.
                                if let Initializer::Expr(e) = &item.value {
                                    if matches!(e.kind, ExprKind::StrLit { .. }) {
                                        let mut cur_ty = ty.clone();
                                        let mut plen: Option<usize> = None;
                                        for (si, step) in lp.iter().enumerate() {
                                            match step {
                                                Step::FieldIdx(fi) => {
                                                    if let TypeKind::Struct(id) | TypeKind::Union(id) = &cur_ty.kind {
                                                        if let Some(f) = self.structs().structs.get(*id as usize).and_then(|s| s.fields.get(*fi)) {
                                                            cur_ty = f.ty.clone();
                                                        }
                                                    }
                                                }
                                                Step::Index(_) => {
                                                    if let TypeKind::Array { elem, .. } = &cur_ty.kind {
                                                        cur_ty = (**elem).clone();
                                                    }
                                                }
                                                _ => {}
                                            }
                                            if let TypeKind::Array { elem, .. } = &cur_ty.kind {
                                                let ne = self.norm(elem);
                                                if ne.is_integer() { plen = Some(si + 1); break; }
                                            }
                                        }
                                        if let Some(pl) = plen {
                                            let prefix: Vec<Step> = lp[..pl].to_vec();
                                            while leaf_cursor < leaves.len() && leaves[leaf_cursor].0.len() >= pl && leaves[leaf_cursor].0[..pl] == prefix[..] {
                                                leaf_cursor += 1;
                                            }
                                        }
                                    }
                                }
                                if leaf_cursor < leaves.len() {
                                    if let Some(Step::FieldIdx(fi)) = leaves[leaf_cursor].0.first() {
                                        field_cursor = *fi;
                                    }
                                }
                            }
                        }
                    }
                }
                node
            }
        }
    }

    pub(super) fn infer_array_ty(&self, ty: &Type, init: &Initializer) -> Type {
        if let TypeKind::Array { elem, len: ArrayLen::Incomplete } = &ty.kind {
            let elem = (**elem).clone();
            let n = self.estimate_incomplete(init, &elem);
            return Type::array(elem, ArrayLen::Const(n));
        }
        ty.clone()
    }

    pub(super) fn estimate_incomplete(&self, init: &Initializer, elem: &Type) -> usize {
        let mut leaves: Vec<(Vec<Step>, Type)> = Vec::new();
        flatten_leaves(elem, self.structs(), &self.model, Vec::new(), &mut leaves, 0);
        let per = leaves.len().max(1);
        match init {
            Initializer::Expr(e) => {
                if let ExprKind::StrLit { bytes, .. } = &e.kind {
                    return bytes.len();
                }
                1
            }
            Initializer::List(items) => {
                if items.len() == 1 && items[0].path.is_empty() {
                    if let Initializer::Expr(e) = &items[0].value {
                        if let ExprKind::StrLit { ty: sty, .. } = &e.kind {
                            let ne = self.norm(elem);
                            if ne.is_integer() || matches!(ne.kind, TypeKind::Enum(_)) {
                                if let TypeKind::Array { len: ArrayLen::Const(n), .. } = &sty.kind {
                                    return *n;
                                }
                            }
                        }
                    }
                }
                let mut total_leaves = 0usize;
                let mut max_idx = 0usize;
                let mut direct_elems = 0usize;
                for it in items {
                    if let Some(Designator::Index(i)) = it.path.first() {
                        max_idx = max_idx.max(i + 1);
                        continue;
                    }
                    if !it.path.is_empty() {
                        continue;
                    }
                    match &it.value {
                        Initializer::List(_) => {
                            direct_elems += 1;
                        }
                        Initializer::Expr(_) => {
                            total_leaves += 1;
                        }
                    }
                }
                let by_leaves = (total_leaves + per - 1) / per;
                max_idx.max(by_leaves).max(direct_elems)
            }
        }
    }

    // ---------- global registration ----------

    fn record_visibility(&mut self, attrs: &[crate::ast::Attr], emitted: &str) {
        if attr_str_arg(attrs, &["visibility"]).as_deref() == Some("hidden") {
            self.out.hidden_symbols.insert(emitted.to_owned());
        }
    }

    pub(super) fn note_weak_extern(&mut self, emitted: &str) {
        let line = format!(".weak {}", emitted);
        if !self.out.top_asm.iter().any(|l| l == &line) {
            self.out.top_asm.push(line);
        }
    }

    pub(super) fn record_func_symbol(&mut self, name: String, ty: Type, emitted: String, sig: Option<FuncSig>, noreturn: bool) {
        // Attributes from any declaration or the definition accumulate; a
        // redeclaration without the attribute must not drop it.
        let noreturn = noreturn || ty.is_noreturn_func();
        let inherited = self.symbols.get(&name).map(|s| s.is_func && s.noreturn).unwrap_or(false);
        self.symbols.insert(
            name,
            GlobalSym { ty, emitted, is_func: true, sig, noreturn: noreturn || inherited, reg_asm: None, tls: false },
        );
    }

    pub(super) fn register_globals(&mut self, _tu: &TranslationUnit) -> Result<(), String> {
        let decls: Vec<ExtDecl> = self.tu.decls.clone();
        for d in &decls {
            match d {
                ExtDecl::Func(fd) => {
                    let sig = sig_of(&fd.ty);
                    let emitted = fd.asm_name.clone().unwrap_or_else(|| fd.name.clone());
                    self.record_visibility(&fd.attrs, &emitted);
                    if fd.body.is_none() && has_attr_named(&fd.attrs, &["weak"]) {
                        self.note_weak_extern(&emitted);
                    }
                    self.record_func_symbol(fd.name.clone(), fd.ty.clone(), emitted, sig, has_attr_named(&fd.attrs, &["noreturn"]));
                }
                ExtDecl::Var(decl) => {
                    if decl.storage == Storage::Typedef {
                        continue;
                    }
                    if decl.ty.is_func() {
                        let sig = sig_of(&decl.ty);
                        let emitted = decl.asm_name.clone().unwrap_or_else(|| decl.name.clone());
                        self.record_visibility(&decl.attrs, &emitted);
                        if decl.init.is_none()
                            && (decl.storage == Storage::Extern || decl.storage == Storage::ExternThreadLocal)
                            && has_attr_named(&decl.attrs, &["weak"])
                        {
                            self.note_weak_extern(&emitted);
                        }
                        self.record_func_symbol(decl.name.clone(), decl.ty.clone(), emitted, sig, has_attr_named(&decl.attrs, &["noreturn"]));
                        continue;
                    }
                    // File-scope `register T x asm("reg")`: no storage is
                    // emitted (the variable lives in the register); reads
                    // materialize via ConstReg. The asm name must NOT become
                    // the emitted symbol name.
                    let reg_asm = if decl.storage == Storage::Register { decl.asm_name.clone() } else { None };
                    let emitted = if reg_asm.is_some() { decl.name.clone() } else { decl.asm_name.clone().unwrap_or_else(|| decl.name.clone()) };
                    self.record_visibility(&decl.attrs, &emitted);
                    if (decl.storage == Storage::Extern || decl.storage == Storage::ExternThreadLocal)
                        && decl.init.is_none()
                        && has_attr_named(&decl.attrs, &["weak"])
                    {
                        self.note_weak_extern(&emitted);
                    }
                    let is_tls = decl.storage == Storage::ThreadLocal
                        || decl.storage == Storage::StaticThreadLocal
                        || decl.storage == Storage::ExternThreadLocal;
                    self.symbols.insert(
                        decl.name.clone(),
                        GlobalSym {
                            ty: decl.ty.clone(), emitted: emitted.clone(), is_func: false, sig: None,
                            noreturn: decl.ty.is_noreturn_func(), reg_asm, tls: is_tls,
                        },
                    );
                    let is_extern = ((decl.storage == Storage::Extern
                        || decl.storage == Storage::ExternThreadLocal)
                        && decl.init.is_none()
                        && attr_str_arg(&decl.attrs, &["alias"]).is_none())
                        || decl.storage == Storage::Register;
                    if is_extern {
                        continue;
                    }
                    if !self.global_index.contains_key(&decl.name) {
                        let idx = self.out.globals.len();
                        let is_static_storage = decl.storage == Storage::Static
                            || decl.storage == Storage::StaticThreadLocal;
                        let common = decl.init.is_none()
                            && self.opts.common
                            && !is_static_storage
                            && !is_tls;
                        self.out.globals.push(IrGlobal {
                            name: emitted,
                            ty: decl.ty.clone(),
                            is_static: is_static_storage,
                            weak: has_attr_named(&decl.attrs, &["weak"]),
                            common,
                            is_thread_local: is_tls,
                            section: attr_str_arg(&decl.attrs, &["section"]),
                            init: None,
                            alias: attr_str_arg(&decl.attrs, &["alias"]),
                            used: has_attr_named(&decl.attrs, &["used"]),
                            align_override: decl.ty.align_override.or_else(|| attr_aligned(&decl.attrs)),
                        });
                        self.global_index.insert(decl.name.clone(), idx);
                    }
                }
                ExtDecl::Typedef(_) | ExtDecl::AsmTop { .. } => {}
                ExtDecl::StaticAssert { .. } => {}
            }
        }
        Ok(())
    }

    pub(super) fn fill_global_inits(&mut self) -> Result<(), String> {
        let decls: Vec<ExtDecl> = self.tu.decls.clone();
        for d in &decls {
            match d {
                ExtDecl::StaticAssert { cond, msg, span } => {
                    if let Some(v) = self.const_int_of(cond) {
                        if v == 0 {
                            let m = msg.clone().unwrap_or_else(|| "static assertion failed".to_string());
                            return Err(self.err(*span, &m));
                        }
                    }
                }
                ExtDecl::Var(decl) => {
                    if let Some(init) = &decl.init {
                        if decl.storage == Storage::Typedef {
                            continue;
                        }
                        if let Some(&idx) = self.global_index.get(&decl.name) {
                            let eff_ty = self.infer_array_ty(&decl.ty, init);
                            let init2 = init.clone();
                            let c = self.init_to_const(&eff_ty, &init2);
                            let g = &mut self.out.globals[idx];
                            g.init = Some(c);
                            g.common = false;
                            g.ty = eff_ty.clone();
                            // A prior tentative definition (e.g. fair.c's
                            // `const struct sched_class fair_sched_class;`)
                            // created the global without the real definition's
                            // attributes; carry them over now.
                            if let Some(sec) = attr_str_arg(&decl.attrs, &["section"]) {
                                g.section = Some(sec);
                            }
                            if let Some(alias) = attr_str_arg(&decl.attrs, &["alias"]) {
                                g.alias = Some(alias);
                            }
                            if has_attr_named(&decl.attrs, &["weak"]) { g.weak = true; }
                            if has_attr_named(&decl.attrs, &["used"]) { g.used = true; }
                            if let Some(al) = decl.ty.align_override.or_else(|| attr_aligned(&decl.attrs)) {
                                g.align_override = Some(al);
                            }
                            if let Some(sym) = self.symbols.get_mut(&decl.name) {
                                sym.ty = eff_ty;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub(super) fn ensure_static_global(&mut self, decl: &Decl) -> (String, Type) {
        // Same declaration site reached again (inlined instances of the same
        // function) must share one storage object; distinct functions whose
        // statics share a macro-expansion span must not.
        let fn_key = self.inline_active.last().cloned().unwrap_or_else(|| self.cur_fn_name.clone());
        let key = (decl.name.clone(), fn_key, decl.span.file, decl.span.line, decl.span.col);
        if let Some(existing) = self.static_keys.get(&key) {
            return existing.clone();
        }
        let mangled = format!("{}.{}.{}", decl.name, decl.span.file, self.static_counter);
        self.static_counter += 1;
        let eff_ty = match &decl.init {
            Some(init) => self.infer_array_ty(&decl.ty, init),
            None => decl.ty.clone(),
        };
        // Point of declaration precedes the initializer: register the mangled
        // binding before evaluating it so self-references resolve.
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(decl.name.clone(), VarInfo { ty: eff_ty.clone(), kind: VarKind::Global(mangled.clone()) });
        }
        let is_tls = decl.storage == Storage::ThreadLocal
            || decl.storage == Storage::StaticThreadLocal
            || decl.storage == Storage::ExternThreadLocal;
        self.symbols.insert(
            mangled.clone(),
            GlobalSym {
                ty: eff_ty.clone(), emitted: mangled.clone(), is_func: false, sig: None,
                noreturn: eff_ty.is_noreturn_func(), reg_asm: None, tls: is_tls,
            },
        );
        let idx = self.out.globals.len();
        self.out.globals.push(IrGlobal {
            name: mangled.clone(),
            ty: eff_ty.clone(),
            is_static: true,
            weak: has_attr_named(&decl.attrs, &["weak"]),
            common: false,
            is_thread_local: is_tls,
            section: attr_str_arg(&decl.attrs, &["section"]),
            init: None,
            alias: None,
            used: has_attr_named(&decl.attrs, &["used"]),
            align_override: decl.ty.align_override.or_else(|| attr_aligned(&decl.attrs)),
        });
        self.global_index.insert(mangled.clone(), idx);
        let init_c = decl.init.as_ref().map(|init| self.init_to_const(&eff_ty, init));
        self.out.globals[idx].init = init_c;
        self.static_keys.insert(key, (mangled.clone(), eff_ty.clone()));
        (mangled, eff_ty)
    }

}

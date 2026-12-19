use super::*;

impl<'a> Lowerer<'a> {
    pub(super) fn eval_builtin(&mut self, name: &str, args: &[Expr], span: Span) -> (ValueId, Type) {
        // atomic forms arriving as __builtin_atomic_*
        let atomic_name: Option<String> = if let Some(rest) = name.strip_prefix("__builtin_atomic_") {
            Some(format!("__atomic_{}", rest))
        } else if name.starts_with("__atomic_") || name.starts_with("__sync_") {
            Some(name.to_string())
        } else {
            None
        };
        if let Some(an) = atomic_name {
            if let Some(r) = self.atomic_builtin(&an, args, span) {
                return r;
            }
        }
        let key: &str = name.strip_prefix("__builtin_").unwrap_or(name);
        match key {
            "expect" => {
                if args.is_empty() {
                    let z = self.const_int(0, self.long_ty(), span);
                    return (z, self.long_ty());
                }
                let (v, t) = self.eval_expr(&args[0]);
                // The likelihood hint is evaluated for side effects too.
                if args.len() > 1 {
                    let _ = self.eval_expr(&args[1]);
                }
                let lt = self.long_ty();
                let r = self.convert(v, &t, &lt, span);
                (r, lt)
            }
            "constant_p" => {
                let v = if !args.is_empty() && crate::ast::is_compile_time_constant(&args[0], &|n: &str| self.lookup_type_env(n), &|n: &str| self.enum_const(n), self.structs(), &self.model) { 1 } else { 0 };
                let id = self.const_int(v, Type::int(32, true), span);
                (id, Type::int(32, true))
            }
            "object_size" => {
                // Known-size cases only (whole object); unknown remains (size_t)-1,
                // the conservative answer fortified-code checks are built around.
                fn obj_size(lw: &Lowerer, e: &Expr) -> Option<i128> {
                    match &e.kind {
                        ExprKind::Ident(name) => {
                            if let Some(v) = lw.lookup_var(name) {
                                if v.ty.is_pointer() { return None; }
                                return size_of(&v.ty, &lw.model, lw.structs()).map(|s| s as i128);
                            }
                            if let Some(s) = lw.symbols.get(name) {
                                if s.ty.is_pointer() { return None; }
                                return size_of(&s.ty, &lw.model, lw.structs()).map(|x| x as i128);
                            }
                            None
                        }
                        ExprKind::Unary { op: crate::ast::UnOp::Addr, expr } => obj_size(lw, expr),
                        ExprKind::StrLit { ty, .. } => size_of(ty, &lw.model, lw.structs()).map(|s| s as i128),
                        ExprKind::Member { .. } | ExprKind::Index { .. } => {
                            let t = lw.type_of_expr(e);
                            size_of(&t, &lw.model, lw.structs()).map(|s| s as i128)
                        }
                        _ => None,
                    }
                }
                let sz: i128 = args.get(0).and_then(|a0| obj_size(self, a0)).unwrap_or(-1);
                let id = self.const_int(sz, self.size_ty(), span);
                (id, self.size_ty())
            }
            "choose_expr" => {
                if args.len() >= 3 {
                    if let Some(c) = self.const_int_of(&args[0]) {
                        let chosen = if c != 0 { &args[1] } else { &args[2] };
                        return self.eval_expr(chosen);
                    }
                    let (cv, ct) = self.eval_expr(&args[0]);
                    let cb = self.to_bool(cv, &ct, span);
                    let (av, at) = self.eval_expr(&args[1]);
                    let (bv, bt) = self.eval_expr(&args[2]);
                    let rt = if at.is_pointer() { at.clone() } else { usual_arith_type(&at, &bt, &self.model) };
                    let a2 = self.convert(av, &at, &rt, span);
                    let b2 = self.convert(bv, &bt, &rt, span);
                    let s = self.emit(InstrKind::Select { cond: cb, a: a2, b: b2 }, rt.clone(), span);
                    return (s, rt);
                }
                let z = self.const_int(0, Type::int(32, true), span);
                (z, Type::int(32, true))
            }
            "types_compatible" | "types_compatible_p" => {
                // parser usually folds; fall back to evaluating second arg
                if args.len() >= 2 {
                    self.eval_expr(&args[1])
                } else {
                    let z = self.const_int(0, Type::int(32, true), span);
                    (z, Type::int(32, true))
                }
            }
            "launder" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    (z, Type::int(32, true))
                } else {
                    self.eval_expr(&args[0])
                }
            }
            "bswap16" | "bswap32" | "bswap64" => {
                let bits: u32 = match key {
                    "bswap16" => 16,
                    "bswap32" => 32,
                    _ => 64,
                };
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(bits, false), span);
                    return (z, Type::int(bits, false));
                }
                let (v, t) = self.eval_expr(&args[0]);
                let uty = Type::int(bits, false);
                let acc = self.convert(v, &t, &uty, span);
                let nbytes = bits / 8;
                for i in 0..nbytes {
                    let sh = self.const_int((i * 8) as i128, uty.clone(), span);
                    let byte = self.emit(InstrKind::BinOp(BinOp::Shr, acc, sh), uty.clone(), span);
                    let _ = byte;
                }
                // recompute properly from the converted input
                let input = acc;
                let zero = self.const_int(0, uty.clone(), span);
                let mut result = zero;
                for i in 0..nbytes {
                    let sh = self.const_int((i * 8) as i128, uty.clone(), span);
                    let byte = self.emit(InstrKind::BinOp(BinOp::Shr, input, sh), uty.clone(), span);
                    let mask = self.const_int(0xff, uty.clone(), span);
                    let byte = self.emit(InstrKind::BinOp(BinOp::BitAnd, byte, mask), uty.clone(), span);
                    let tsh = ((nbytes - 1 - i) * 8) as i128;
                    let shifted = if tsh == 0 {
                        byte
                    } else {
                        let c = self.const_int(tsh, uty.clone(), span);
                        self.emit(InstrKind::BinOp(BinOp::Shl, byte, c), uty.clone(), span)
                    };
                    result = self.emit(InstrKind::BinOp(BinOp::BitOr, result, shifted), uty.clone(), span);
                }
                (result, uty)
            }
            "ctz" | "clz" | "popcount" | "parity" | "ffs" | "ctzl" | "clzl" | "popcountl" | "parityl" | "ffsl"
            | "ctzll" | "clzll" | "popcountll" | "parityll" | "ffsll"
            | "clrsb" | "clrsbl" | "clrsbll" => {
                let width: u32 = if key.ends_with("ll") {
                    64
                } else if key.ends_with('l') && key.len() > 3 {
                    self.model.long_size as u32 * 8
                } else {
                    32
                };
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let (v, t) = self.eval_expr(&args[0]);
                let uty = Type::int(width, false);
                let cv = self.convert(v, &t, &uty, span);
                if key.starts_with("clrsb") {
                    // clrsb(x) = clz(x ^ (x >>arith (width-1))) - 1
                    let sty = Type::int(width, true);
                    let sv = self.convert(cv, &uty, &sty, span);
                    let shc = self.const_int((width - 1) as i128, sty.clone(), span);
                    let shifted = self.emit(InstrKind::BinOp(BinOp::Shr, sv, shc), sty.clone(), span);
                    let shifted_u = self.convert(shifted, &sty, &uty, span);
                    let xored = self.emit(InstrKind::BinOp(BinOp::BitXor, cv, shifted_u), uty.clone(), span);
                    let clzkey = if width == 64 { "clzll" } else { "clz" };
                    let (lz, lt) = self.pseudo_call(clzkey, xored, Type::int(32, true), span);
                    let one = self.const_int(1, lt.clone(), span);
                    let r = self.emit(InstrKind::BinOp(BinOp::Sub, lz, one), lt.clone(), span);
                    return (r, lt);
                }
                self.pseudo_call(key, cv, Type::int(32, true), span)
            }
            "extract_return_addr" => {
                // x86 stores call return addresses unmodified (unlike s390
                // which clears the top bit); the builtin is the identity.
                if args.is_empty() {
                    let z = self.const_int(0, Type::ptr(Type::void()), span);
                    (z, Type::ptr(Type::void()))
                } else {
                    let (v, t) = self.eval_expr(&args[0]);
                    let rty = if t.is_pointer() { t } else { Type::ptr(Type::void()) };
                    (v, rty)
                }
            }
            "frame_address" | "return_address" => {
                let a = if args.is_empty() {
                    self.const_int(0, Type::int(32, true), span)
                } else {
                    let (v, t) = self.eval_expr(&args[0]);
                    self.convert(v, &t, &Type::int(32, true), span)
                };
                self.pseudo_call(key, a, Type::ptr(Type::void()), span)
            }
            "alloca" => {
                let (v, t) = if args.is_empty() {
                    (self.const_int(0, self.size_ty(), span), self.size_ty())
                } else {
                    self.eval_expr(&args[0])
                };
                let cv = self.convert(v, &t, &self.size_ty(), span);
                let a = self.emit(InstrKind::Alloca { count: Some(cv) }, Type::ptr(Type::void()), span);
                (a, Type::ptr(Type::void()))
            }
            "va_start" | "stdarg_start" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::void(), span);
                    return (z, Type::void());
                }
                let lv = self.eval_lvalue(&args[0]);
                let mut last = self.cur_last_param;
                if args.len() > 1 {
                    if let ExprKind::Ident(n) = &args[1].kind {
                        if let Some(pos) = self.cur_param_names.iter().position(|x| x == n) {
                            last = pos;
                        } else if let Some(c) = self.const_int_of(&args[1]) {
                            last = c.max(0) as usize;
                        }
                    } else if let Some(c) = self.const_int_of(&args[1]) {
                        last = c.max(0) as usize;
                    }
                }
                let apv = self.va_list_ptr(&lv, span);
                let v = self.emit(InstrKind::VaStart { ap: apv, last_param: last }, Type::void(), span);
                (v, Type::void())
            }
            "va_end" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::void(), span);
                    return (z, Type::void());
                }
                let lv = self.eval_lvalue(&args[0]);
                let v = self.emit(InstrKind::VaEnd { ap: lv.addr }, Type::void(), span);
                (v, Type::void())
            }
            "va_copy" => {
                if args.len() < 2 {
                    let z = self.const_int(0, Type::void(), span);
                    return (z, Type::void());
                }
                let d = self.eval_lvalue(&args[0]);
                let s = self.eval_lvalue(&args[1]);
                let dv = self.va_list_ptr(&d, span);
                let sv = self.va_list_ptr(&s, span);
                let v = self.emit(InstrKind::VaCopy { dst: dv, src: sv }, Type::void(), span);
                (v, Type::void())
            }
            "va_arg" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let lv = self.eval_lvalue(&args[0]);
                let ty = if args.len() > 1 {
                    match &args[1].kind {
                        ExprKind::Cast { ty, .. } => ty.clone(),
                        _ => self.type_of_expr(&args[1]),
                    }
                } else {
                    Type::int(32, true)
                };
                let apv = self.va_list_ptr(&lv, span);
                let size = if self.type_has_dynamic(&ty, 0) { self.eval_runtime_size(&ty, span) } else { None };
                let v = self.emit(InstrKind::VaArg { ap: apv, size }, ty.clone(), span);
                (v, ty)
            }
            "unreachable" => {
                // GCC emits no instruction for __builtin_unreachable: it is
                // an optimization assumption, so `if (!(x)) __builtin_unreachable()`
                // falls through like a no-op at -O0 rather than trapping
                // (QEMU's tcg_debug_assert relies on this in release builds).
                let z = self.const_int(0, Type::void(), span);
                (z, Type::void())
            }
            "trap" => {
                let v = self.emit(
                    InstrKind::InlineAsm {
                        template: "ud2".to_string(),
                        outputs: Vec::new(),
                        inputs: Vec::new(),
                        clobbers: Vec::new(),
                        volatile_: true,
                        targets: Vec::new(),
                    },
                    Type::void(),
                    span,
                );
                (v, Type::void())
            }
            "abs" | "labs" | "llabs" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let (v, t) = self.eval_expr(&args[0]);
                let nt = self.norm(&t);
                let zero = self.const_int(0, nt.clone(), span);
                let neg = self.emit(InstrKind::BinOp(BinOp::Sub, zero, v), nt.clone(), span);
                let z2 = self.const_int(0, nt.clone(), span);
                let isneg_c = self.emit(InstrKind::BinOp(BinOp::Lt, v, z2), Type::int(32, true), span);
                let s = self.emit(InstrKind::Select { cond: isneg_c, a: neg, b: v }, nt.clone(), span);
                (s, nt)
            }
            "classify_type" => {
                // GCC codes (probed against gcc): 0 void, 1 integer (all
                // widths/signs incl. _Bool/enum), 5 pointer, 8 float (all
                // widths), 12 struct/union aggregates.
                let code: i128 = if args.is_empty() {
                    0
                } else {
                    let t = self.type_of_expr(&args[0]);
                    match &t.kind {
                        TypeKind::Void => 0,
                        TypeKind::Bool | TypeKind::Int { .. } | TypeKind::Enum(_) => 1,
                        TypeKind::Float { .. } => 8,
                        TypeKind::Pointer(_) | TypeKind::Func { .. } => 5,
                        TypeKind::Struct(_) | TypeKind::Union(_) => 12,
                        TypeKind::Array { .. } => 5,
                    }
                };
                let z = self.const_int(code, Type::int(32, true), span);
                (z, Type::int(32, true))
            }
            "inf" | "inff" | "infl" => {
                let ty = match key { "inff" => Type::float_ty(32), "infl" => Type::float_ty(80), _ => Type::float_ty(64) };
                let z = self.const_float(f64::INFINITY, ty.clone(), span);
                (z, ty)
            }
            "nan" | "nanf" | "nanl" => {
                let ty = match key { "nanf" => Type::float_ty(32), "nanl" => Type::float_ty(80), _ => Type::float_ty(64) };
                let z = self.const_float(f64::NAN, ty.clone(), span);
                (z, ty)
            }
            "huge_val" | "huge_valf" | "huge_vall" => {
                // HUGE_VAL is an infinite value on IEEE targets (glibc).
                let ty = match key { "huge_valf" => Type::float_ty(32), "huge_vall" => Type::float_ty(80), _ => Type::float_ty(64) };
                let z = self.const_float(f64::INFINITY, ty.clone(), span);
                (z, ty)
            }
            "isfinite" | "isinf" | "isnan" | "isfinitef" | "isfinitel" | "isinff" | "isinfl" | "isnanf" | "isnanl" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                if let Some(cf) = self.const_float_of(&args[0]) {
                    let r = if key.starts_with("isnan") {
                        cf.is_nan()
                    } else if key.starts_with("isinf") {
                        cf.is_infinite()
                    } else {
                        cf.is_finite()
                    } as i128;
                    let z = self.const_int(r, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let (v, t) = self.eval_expr(&args[0]);
                // Compare in double (float32 inf/nan preserved), but keep
                // long double in its own precision (finite LD can exceed
                // DBL_MAX). Note: __builtin_isinff/isinfl reach here too.
                let dt = if matches!(self.norm(&t).kind, TypeKind::Float { bits: 80 }) { t.clone() } else { Type::float_ty(64) };
                let x = self.convert(v, &t, &dt, span);
                let inf = self.const_float(f64::INFINITY, dt.clone(), span);
                let ninf = self.const_float(f64::NEG_INFINITY, dt.clone(), span);
                let ity = Type::int(32, true);
                let r = if key.starts_with("isnan") {
                    self.emit(InstrKind::BinOp(BinOp::Ne, x, x), ity.clone(), span)
                } else if key.starts_with("isinf") {
                        let a = self.emit(InstrKind::BinOp(BinOp::Eq, x, inf), ity.clone(), span);
                        let b = self.emit(InstrKind::BinOp(BinOp::Eq, x, ninf), ity.clone(), span);
                        self.emit(InstrKind::BinOp(BinOp::BitOr, a, b), ity.clone(), span)
                    } else {
                        let a = self.emit(InstrKind::BinOp(BinOp::Eq, x, x), ity.clone(), span);
                        let b = self.emit(InstrKind::BinOp(BinOp::Ne, x, inf), ity.clone(), span);
                        let c = self.emit(InstrKind::BinOp(BinOp::Ne, x, ninf), ity.clone(), span);
                        let ab = self.emit(InstrKind::BinOp(BinOp::BitAnd, a, b), ity.clone(), span);
                        self.emit(InstrKind::BinOp(BinOp::BitAnd, ab, c), ity.clone(), span)
                    };
                (r, ity)
            }
            "isinf_sign" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                if let Some(cf) = self.const_float_of(&args[0]) {
                    let v: i128 = if cf == f64::INFINITY { 1 } else if cf == f64::NEG_INFINITY { -1 } else { 0 };
                    let z = self.const_int(v, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let (v, t) = self.eval_expr(&args[0]);
                let dt = Type::float_ty(64);
                let x = self.convert(v, &t, &dt, span);
                let ity = Type::int(32, true);
                let inf = self.const_float(f64::INFINITY, dt.clone(), span);
                let ninf = self.const_float(f64::NEG_INFINITY, dt.clone(), span);
                let is_pos = self.emit(InstrKind::BinOp(BinOp::Eq, x, inf), ity.clone(), span);
                let is_neg = self.emit(InstrKind::BinOp(BinOp::Eq, x, ninf), ity.clone(), span);
                let one = self.const_int(1, ity.clone(), span);
                let mone = self.const_int(-1, ity.clone(), span);
                let zero = self.const_int(0, ity.clone(), span);
                let a = self.emit(InstrKind::Select { cond: is_pos, a: one, b: zero }, ity.clone(), span);
                let r = self.emit(InstrKind::Select { cond: is_neg, a: mone, b: a }, ity.clone(), span);
                (r, ity)
            }
            "fpclassify" => {
                // glibc macro form: __builtin_fpclassify(FP_NAN, FP_INFINITE,
                // FP_ZERO, FP_SUBNORMAL, FP_NORMAL, x); plain form: (x).
                // Category order matches glibc codes 0..4.
                let ity = Type::int(32, true);
                let xarg: &Expr = match args.len() {
                    0 => {
                        let z = self.const_int(0, ity.clone(), span);
                        return (z, ity);
                    }
                    n if n >= 6 => &args[5],
                    n => &args[n - 1],
                };
                let cat_of = |cf: f64, is_float32: bool| -> i128 {
                    if cf.is_nan() { return 0; }
                    if cf.is_infinite() { return 1; }
                    if cf == 0.0 { return 2; }
                    let min_normal = if is_float32 { 1.17549435e-38f64 } else { 2.2250738585072014e-308 };
                    if cf.abs() < min_normal { 3 } else { 4 }
                };
                // GNUC __builtin_fpclassify order: (nan, infinite, normal,
                // subnormal, zero, x) -- verified against gcc.
                let arg_for_cat = |cat: i128| -> usize {
                    match cat { 0 => 0, 1 => 1, 2 => 4, 3 => 3, _ => 2 }
                };
                if let Some(cf) = self.const_float_of(xarg) {
                    let xt = self.type_of_expr(xarg);
                    let is32 = matches!(xt.kind, TypeKind::Float { bits: 32 });
                    let cat = cat_of(cf, is32);
                    let v: i128 = if args.len() >= 6 {
                        self.const_int_of(&args[arg_for_cat(cat)]).unwrap_or(cat)
                    } else { cat };
                    let z = self.const_int(v, ity.clone(), span);
                    return (z, ity);
                }
                let (v, t) = self.eval_expr(xarg);
                let dt = Type::float_ty(64);
                let x = self.convert(v, &t, &dt, span);
                let inf = self.const_float(f64::INFINITY, dt.clone(), span);
                let ninf = self.const_float(f64::NEG_INFINITY, dt.clone(), span);
                let is_nan_c = self.emit(InstrKind::BinOp(BinOp::Ne, x, x), ity.clone(), span);
                let is_inf_c = {
                    let a = self.emit(InstrKind::BinOp(BinOp::Eq, x, inf), ity.clone(), span);
                    let b = self.emit(InstrKind::BinOp(BinOp::Eq, x, ninf), ity.clone(), span);
                    self.emit(InstrKind::BinOp(BinOp::BitOr, a, b), ity.clone(), span)
                };
                let zero_c = self.const_int(0, ity.clone(), span);
                let is_zero_c = {
                    let zc = self.const_float(0.0, dt.clone(), span);
                    self.emit(InstrKind::BinOp(BinOp::Eq, x, zc), ity.clone(), span)
                };
                let is32 = matches!(t.kind, TypeKind::Float { bits: 32 });
                let min_normal = if is32 { 1.17549435e-38f64 } else { 2.2250738585072014e-308 };
                let absx = {
                    // fabs via bitcast mask on the double value
                    let iv = self.emit(InstrKind::Cast(CastKind::BitCast, x), Type::int(64, false), span);
                    let mask = self.const_int(0x7fff_ffff_ffff_ffffi128, Type::int(64, false), span);
                    let av = self.emit(InstrKind::BinOp(BinOp::BitAnd, iv, mask), Type::int(64, false), span);
                    self.emit(InstrKind::Cast(CastKind::BitCast, av), dt.clone(), span)
                };
                let minc = self.const_float(min_normal, dt.clone(), span);
                let is_sub_c = self.emit(InstrKind::BinOp(BinOp::Lt, absx, minc), ity.clone(), span);
                let consts: Vec<i128> = (0..5i128).map(|cat| {
                    if args.len() >= 6 { self.const_int_of(&args[arg_for_cat(cat)]).unwrap_or(cat) } else { cat }
                }).collect();
                let c0 = self.const_int(consts[0], ity.clone(), span);
                let c1 = self.const_int(consts[1], ity.clone(), span);
                let c2 = self.const_int(consts[2], ity.clone(), span);
                let c3 = self.const_int(consts[3], ity.clone(), span);
                let c4 = self.const_int(consts[4], ity.clone(), span);
                let r3 = self.emit(InstrKind::Select { cond: is_sub_c, a: c3, b: c4 }, ity.clone(), span);
                let r2 = self.emit(InstrKind::Select { cond: is_zero_c, a: c2, b: r3 }, ity.clone(), span);
                let r1 = self.emit(InstrKind::Select { cond: is_inf_c, a: c1, b: r2 }, ity.clone(), span);
                let r0 = self.emit(InstrKind::Select { cond: is_nan_c, a: c0, b: r1 }, ity.clone(), span);
                let _ = zero_c;
                (r0, ity)
            }
            "signbit" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                if let Some(cf) = self.const_float_of(&args[0]) {
                    let z = self.const_int(cf.is_sign_negative() as i128, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let (v, t) = self.eval_expr(&args[0]);
                let ity = Type::int(32, true);
                if matches!(t.kind, TypeKind::Float { bits: 80 }) {
                    let dt = Type::float_ty(64);
                    let dv = self.convert(v, &t, &dt, span);
                    let iv = self.emit(InstrKind::Cast(CastKind::BitCast, dv), Type::int(64, false), span);
                    let sh = self.const_int(63, Type::int(64, false), span);
                    let top = self.emit(InstrKind::BinOp(BinOp::Shr, iv, sh), Type::int(64, false), span);
                    let r = self.convert(top, &Type::int(64, false), &ity, span);
                    return (r, ity);
                }
                let fb = if matches!(t.kind, TypeKind::Float { bits: 32 }) { 32 } else { 64 };
                let fty = Type::float_ty(fb);
                let fv = self.convert(v, &t, &fty, span);
                let iut = Type::int(fb, false);
                let iv = self.emit(InstrKind::Cast(CastKind::BitCast, fv), iut.clone(), span);
                let sh = self.const_int((fb - 1) as i128, iut.clone(), span);
                let top = self.emit(InstrKind::BinOp(BinOp::Shr, iv, sh), iut.clone(), span);
                let r = self.convert(top, &iut, &ity, span);
                (r, ity)
            }
            "shuffle" => {
                // __builtin_shuffle(v1, v2?, mask): lane indices from mask.
                if args.len() < 2 {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let (has_v2, mask_idx) = if args.len() >= 3 { (true, 2) } else { (false, 1) };
                let v1ty = self.type_of_expr(&args[0]);
                let elem = v1ty.vector_elem().unwrap_or_else(|| Type::int(32, true));
                let c1 = v1ty.vector_count().max(1);
                let v1addr = self.eval_lvalue(&args[0]).addr;
                let v2addr = if has_v2 { Some(self.eval_lvalue(&args[1]).addr) } else { None };
                let mask_ty = self.type_of_expr(&args[mask_idx]);
                let mask_elem = mask_ty.vector_elem().unwrap_or_else(|| Type::int(32, true));
                let mcount = mask_ty.vector_count().max(1);
                let mask_addr = self.eval_lvalue(&args[mask_idx]).addr;
                let esz = size_of(&elem, &self.model, self.structs()).unwrap_or(4);
                let rty = Type::vector(elem.clone(), mcount, mcount * esz);
                let daddr = self.alloca_temp(&rty, span);
                let ity = Type::int(64, true);
                for i in 0..mcount {
                    let mp = self.vec_lane_addr(mask_addr, &mask_elem, i, span);
                    let (mv0, mt) = self.load_val(mp, &mask_elem, span);
                    let mv = self.convert(mv0, &mt, &ity, span);
                    // addr1 = v1 + mv*esz ; addr2 = v2 + (mv-c1)*esz
                    let c_es = self.const_int(esz as i128, ity.clone(), span);
                    let off1 = self.emit(InstrKind::BinOp(BinOp::Mul, mv, c_es), ity.clone(), span);
                    let a1 = self.emit(InstrKind::PtrAdd(v1addr, off1), Type::ptr(elem.clone()), span);
                    let lane_ptr = match v2addr {
                        Some(a2base) => {
                            let c1v = self.const_int(c1 as i128, ity.clone(), span);
                            let rel = self.emit(InstrKind::BinOp(BinOp::Sub, mv, c1v), ity.clone(), span);
                            let off2 = self.emit(InstrKind::BinOp(BinOp::Mul, rel, c_es), ity.clone(), span);
                            let a2 = self.emit(InstrKind::PtrAdd(a2base, off2), Type::ptr(elem.clone()), span);
                            let c1c = self.const_int(c1 as i128, ity.clone(), span);
                            let cond = self.emit(InstrKind::BinOp(BinOp::Lt, mv, c1c), Type::int(32, true), span);
                            self.emit(InstrKind::Select { cond, a: a1, b: a2 }, Type::ptr(elem.clone()), span)
                        }
                        None => a1,
                    };
                    let (lv, _) = self.load_val(lane_ptr, &elem, span);
                    let dp = self.vec_lane_addr(daddr, &elem, i, span);
                    self.store_val(dp, lv, &elem, span);
                }
                let (rv, _) = self.load_val(daddr, &rty, span);
                (rv, rty)
            }
            "prefetch" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::void(), span);
                    return (z, Type::void());
                }
                let (v, t) = self.eval_expr(&args[0]);
                let pv = self.convert(v, &t, &Type::ptr(Type::void()), span);
                let rw = args.get(1).and_then(|a| self.const_int_of(a)).unwrap_or(0);
                let loc = args.get(2).and_then(|a| self.const_int_of(a)).unwrap_or(3);
                let tmpl = match (rw != 0, loc) {
                    (true, _) => "prefetchw (%0)",
                    (false, 0) => "prefetchnta (%0)",
                    (false, 1) => "prefetcht1 (%0)",
                    (false, 2) => "prefetcht2 (%0)",
                    _ => "prefetcht0 (%0)",
                };
                let v = self.emit(
                    InstrKind::InlineAsm {
                        template: tmpl.to_string(),
                        outputs: Vec::new(),
                        inputs: vec![("r".to_string(), None, pv)],
                        clobbers: Vec::new(),
                        volatile_: true,
                        targets: Vec::new(),
                    },
                    Type::void(),
                    span,
                );
                (v, Type::void())
            }
            "conj" | "conjf" | "conjl" => {
                if args.is_empty() {
                    let z = self.const_int(0, Type::int(32, true), span);
                    return (z, Type::int(32, true));
                }
                let (v, t) = self.eval_expr(&args[0]);
                match self.complex_elem(&t) {
                    Some(elem) => {
                        let addr = self.vec_tmp_from_value(v, &t, span);
                        let p0 = self.vec_lane_addr(addr, &elem, 0, span);
                        let (re, _) = self.load_val(p0, &elem, span);
                        let p1 = self.vec_lane_addr(addr, &elem, 1, span);
                        let (im, _) = self.load_val(p1, &elem, span);
                        let neg_im = self.emit(InstrKind::UnOp(UnOp::Neg, im), elem.clone(), span);
                        let daddr = self.alloca_temp(&t, span);
                        let dp0 = self.vec_lane_addr(daddr, &elem, 0, span);
                        self.store_val(dp0, re, &elem, span);
                        let dp1 = self.vec_lane_addr(daddr, &elem, 1, span);
                        self.store_val(dp1, neg_im, &elem, span);
                        self.load_val(daddr, &t, span)
                    }
                    None => (v, t),
                }
            }
            "copysign" | "copysignf" | "copysignl" => {
                let rty = match key { "copysignf" => Type::float_ty(32), "copysignl" => Type::float_ty(80), _ => Type::float_ty(64) };
                if args.len() < 2 {
                    let z = self.const_float(0.0, rty.clone(), span);
                    return (z, rty);
                }
                if matches!(rty.kind, TypeKind::Float { bits: 32 } | TypeKind::Float { bits: 64 }) {
                    if let (Some(ca), Some(cb)) = (self.const_float_of(&args[0]), self.const_float_of(&args[1])) {
                        let z = self.const_float(ca.copysign(cb), rty.clone(), span);
                        return (z, rty);
                    }
                }
                let (av, at) = self.eval_expr(&args[0]);
                let (bv, bt) = self.eval_expr(&args[1]);
                let bits = match rty.kind { TypeKind::Float { bits } => bits, _ => 64 };
                if bits == 80 {
                    let dt = Type::float_ty(64);
                    let da = self.convert(av, &at, &dt, span);
                    let db = self.convert(bv, &bt, &dt, span);
                    let ia = self.emit(InstrKind::Cast(CastKind::BitCast, da), Type::int(64, false), span);
                    let ib = self.emit(InstrKind::Cast(CastKind::BitCast, db), Type::int(64, false), span);
                    let mag_mask = self.const_int(0x7fff_ffff_ffff_ffffi128, Type::int(64, false), span);
                    let mag = self.emit(InstrKind::BinOp(BinOp::BitAnd, ia, mag_mask), Type::int(64, false), span);
                    let sign_c = self.const_int(i64::MIN as i128, Type::int(64, false), span);
                    let sign = self.emit(InstrKind::BinOp(BinOp::BitAnd, ib, sign_c), Type::int(64, false), span);
                    let bits_v = self.emit(InstrKind::BinOp(BinOp::BitOr, mag, sign), Type::int(64, false), span);
                    let back = self.emit(InstrKind::Cast(CastKind::BitCast, bits_v), dt.clone(), span);
                    let r = self.convert(back, &dt, &rty, span);
                    return (r, rty);
                }
                let fa = self.convert(av, &at, &rty, span);
                let fb = self.convert(bv, &bt, &rty, span);
                let ity = Type::int(bits, false);
                let ia = self.emit(InstrKind::Cast(CastKind::BitCast, fa), ity.clone(), span);
                let ib = self.emit(InstrKind::Cast(CastKind::BitCast, fb), ity.clone(), span);
                let sign_bit: i128 = if bits == 32 { 0x8000_0000 } else { i64::MIN as i128 };
                let sign_c = self.const_int(sign_bit, ity.clone(), span);
                let sgn = self.emit(InstrKind::BinOp(BinOp::BitAnd, ib, sign_c), ity.clone(), span);
                let mag_mask: i128 = if bits == 32 { 0x7fff_ffff } else { 0x7fff_ffff_ffff_ffff };
                let mag_c = self.const_int(mag_mask, ity.clone(), span);
                let mag = self.emit(InstrKind::BinOp(BinOp::BitAnd, ia, mag_c), ity.clone(), span);
                let bits_v = self.emit(InstrKind::BinOp(BinOp::BitOr, mag, sgn), ity.clone(), span);
                let r = self.emit(InstrKind::Cast(CastKind::BitCast, bits_v), rty.clone(), span);
                (r, rty)
            }
            "fabs" | "fabsf" | "fabsl" => {
                let rty = match key { "fabsf" => Type::float_ty(32), "fabsl" => Type::float_ty(80), _ => Type::float_ty(64) };
                if args.is_empty() {
                    let z = self.const_float(0.0, rty.clone(), span);
                    return (z, rty);
                }
                if let Some(cf) = self.const_float_of(&args[0]) {
                    let z = self.const_float(cf.abs(), rty.clone(), span);
                    return (z, rty);
                }
                let (v, t) = self.eval_expr(&args[0]);
                let fv = self.convert(v, &t, &rty, span);
                let bits = match rty.kind { TypeKind::Float { bits } => bits, _ => 64 };
                if bits == 80 {
                    // No direct bitcast for x87 80-bit; go via double.
                    let dt = Type::float_ty(64);
                    let dv = self.convert(fv, &rty, &dt, span);
                    let iv = self.emit(InstrKind::Cast(CastKind::BitCast, dv), Type::int(64, false), span);
                    let mask = self.const_int(0x7fff_ffff_ffff_ffffi128, Type::int(64, false), span);
                    let av = self.emit(InstrKind::BinOp(BinOp::BitAnd, iv, mask), Type::int(64, false), span);
                    let back = self.emit(InstrKind::Cast(CastKind::BitCast, av), dt.clone(), span);
                    let r = self.convert(back, &dt, &rty, span);
                    return (r, rty);
                }
                let ity = Type::int(bits, false);
                let iv = self.emit(InstrKind::Cast(CastKind::BitCast, fv), ity.clone(), span);
                let maskv: i128 = if bits == 32 { 0x7fff_ffff } else { 0x7fff_ffff_ffff_ffff };
                let mask = self.const_int(maskv, ity.clone(), span);
                let av = self.emit(InstrKind::BinOp(BinOp::BitAnd, iv, mask), ity.clone(), span);
                let r = self.emit(InstrKind::Cast(CastKind::BitCast, av), rty.clone(), span);
                (r, rty)
            }
            "va_arg_pack_len" => {
                let n: i128 = self.inline_ctxs.iter().rev()
                    .find_map(|c| c.va_pack.as_ref())
                    .map(|p| p.len() as i128)
                    .unwrap_or(-1);
                let z = self.const_int(n, Type::int(32, true), span);
                (z, Type::int(32, true))
            }
            "va_arg_pack" => {
                let z = self.const_int(0, Type::int(32, true), span);
                (z, Type::int(32, true))
            }
            "assume_aligned" => {
                if args.is_empty() {
                    let z = self.const_int(0, self.ptr_uint_ty(), span);
                    return (z, self.ptr_uint_ty());
                }
                let (v, t) = self.eval_expr(&args[0]);
                let rty = if t.is_pointer() { t.clone() } else { Type::ptr(Type::void()) };
                let pv = self.convert(v, &t, &rty, span);
                if args.len() >= 3 {
                    if let Some(off) = self.const_int_of(&args[2]) {
                        if off != 0 {
                            let r = self.ptr_add_offset(pv, off as i64, rty.clone(), span);
                            return (r, rty);
                        }
                    }
                }
                (pv, rty)
            }
            "isgreater" | "isgreaterequal" | "isless" | "islessequal" | "islessgreater" | "isunordered" => {
                let ity = Type::int(32, true);
                if args.len() < 2 {
                    let z = self.const_int(0, ity.clone(), span);
                    return (z, ity);
                }
                let (av, at) = self.eval_expr(&args[0]);
                let (bv, bt) = self.eval_expr(&args[1]);
                let ct = usual_arith_type(&at, &bt, &self.model);
                let a2 = self.convert(av, &at, &ct, span);
                let b2 = self.convert(bv, &bt, &ct, span);
                let v = match key {
                    "isgreater" => self.emit(InstrKind::BinOp(BinOp::Gt, a2, b2), ity.clone(), span),
                    "isgreaterequal" => self.emit(InstrKind::BinOp(BinOp::Ge, a2, b2), ity.clone(), span),
                    "isless" => self.emit(InstrKind::BinOp(BinOp::Lt, a2, b2), ity.clone(), span),
                    "islessequal" => self.emit(InstrKind::BinOp(BinOp::Le, a2, b2), ity.clone(), span),
                    "islessgreater" => {
                        let lt = self.emit(InstrKind::BinOp(BinOp::Lt, a2, b2), ity.clone(), span);
                        let gt = self.emit(InstrKind::BinOp(BinOp::Gt, a2, b2), ity.clone(), span);
                        self.emit(InstrKind::BinOp(BinOp::BitOr, lt, gt), ity.clone(), span)
                    }
                    _ => {
                        let na = self.emit(InstrKind::BinOp(BinOp::Ne, a2, a2), ity.clone(), span);
                        let nb = self.emit(InstrKind::BinOp(BinOp::Ne, b2, b2), ity.clone(), span);
                        self.emit(InstrKind::BinOp(BinOp::BitOr, na, nb), ity.clone(), span)
                    }
                };
                (v, ity)
            }
            "ia32_aesdec128" | "ia32_aesdeclast128" | "ia32_aesenc128" | "ia32_aesenclast128"
            | "ia32_aesimc128" | "ia32_aeskeygenassist128" | "ia32_pclmulqdq128"
            | "ia32_pmovmskb128" | "ia32_psubusb128" => {
                self.eval_x86_vec_builtin(key, args, span)
            }
            k if k.ends_with("_overflow") || k.ends_with("_overflow_p") => self.eval_overflow(k, args, span),
            _ => {
                // ordinary libcall under the stripped name
                let ret_ty = match key {
                    "memcpy" | "memmove" | "memset" | "strcpy" | "strcat" | "strncpy" | "strncat" => Type::ptr(Type::void()),
                    "stpcpy" | "stpncpy" => Type::ptr(Type::int(8, true)),
                    "strlen" | "strnlen" => self.size_ty(),
                    _ => Type::int(32, true),
                };
                let mut vals = Vec::new();
                for a in args {
                    let (v, t) = self.eval_expr(a);
                    let (pv, _) = self.default_promote(v, &t, span);
                    vals.push(pv);
                }
                // These libcalls are fixed-arity builtins. Marking the callee
                // variadic would force stack arguments under -mregparm=3.
                let callee = self.const_global(key, 0, Type::ptr(Type::func(ret_ty.clone(), vec![], false)), span);
                let sizes = vec![None; vals.len()];
                let c = self.emit(InstrKind::Call { callee, args: vals, sizes, tail: false, chain: None }, ret_ty.clone(), span);
                (c, ret_ty)
            }
        }
    }

    pub(super) fn eval_x86_vec_builtin(&mut self, key: &str, args: &[Expr], span: Span) -> (ValueId, Type) {
        // x86 SSE/AES/PCLMUL vector intrinsics lowered to memory-backed
        // inline asm so the 16-byte operands never go through the scalar
        // register-constraint paths: each arg is stored in a stack temp and
        // the template loads/operates/stores with explicit XMM registers.
        let default_vty = Type::vector(Type::int(64, false), 2, 16);
        let imm_arg: Option<Expr> = if key == "ia32_pclmulqdq128" {
            args.get(2).cloned()
        } else if key == "ia32_aeskeygenassist128" {
            args.get(1).cloned()
        } else {
            None
        };
        let vec_args: Vec<&Expr> = match key {
            "ia32_aesdec128" | "ia32_aesdeclast128" | "ia32_aesenc128" | "ia32_aesenclast128" | "ia32_pclmulqdq128" | "ia32_psubusb128" => args.iter().take(2).collect(),
            _ => args.iter().take(1).collect(),
        };
        let mut vty = default_vty.clone();
        let mut arg_vals: Vec<(ValueId, Type)> = Vec::new();
        for e in &vec_args {
            let (v, t) = self.eval_expr(e);
            let nt = if self.norm(&t).is_vector { self.norm(&t) } else { default_vty.clone() };
            if arg_vals.is_empty() { vty = nt.clone(); }
            let cv = self.convert(v, &t, &nt, span);
            arg_vals.push((cv, nt));
        }
        let mut ptrs: Vec<ValueId> = Vec::new();
        for (v, t) in &arg_vals {
            let p = self.alloca_temp(t, span);
            self.store_val(p, *v, t, span);
            ptrs.push(p);
        }
        // pmovmskb produces a scalar mask, every other intrinsic produces a
        // vector of the first argument's type.
        let rty = if key == "ia32_pmovmskb128" { Type::int(32, true) } else { vty.clone() };
        let out = self.alloca_temp(&rty, span);
        ptrs.push(out);
        let imm: i64 = imm_arg.as_ref().and_then(|e| self.const_int_of(e)).unwrap_or(0) as i64;
        let template = match key {
            "ia32_aesdec128" | "ia32_aesdeclast128" | "ia32_aesenc128" | "ia32_aesenclast128" => {
                let ins = match key {
                    "ia32_aesdec128" => "aesdec",
                    "ia32_aesdeclast128" => "aesdeclast",
                    "ia32_aesenc128" => "aesenc",
                    _ => "aesenclast",
                };
                format!("movups %0, %%xmm0\n\tmovups %1, %%xmm1\n\t{} %%xmm1, %%xmm0\n\tmovups %%xmm0, %2", ins)
            }
            "ia32_aesimc128" => "movups %0, %%xmm0\n\taesimc %%xmm0, %%xmm0\n\tmovups %%xmm0, %1".to_string(),
            "ia32_aeskeygenassist128" => format!("movups %0, %%xmm0\n\taeskeygenassist ${}, %%xmm0, %%xmm0\n\tmovups %%xmm0, %1", imm),
            "ia32_pclmulqdq128" => format!("movups %0, %%xmm0\n\tmovups %1, %%xmm1\n\tpclmulqdq ${}, %%xmm1, %%xmm0\n\tmovups %%xmm0, %2", imm),
            "ia32_psubusb128" => "movups %0, %%xmm0\n\tmovups %1, %%xmm1\n\tpsubusb %%xmm1, %%xmm0\n\tmovups %%xmm0, %2".to_string(),
            "ia32_pmovmskb128" => "movups %0, %%xmm0\n\tpmovmskb %%xmm0, %%eax\n\tmovl %%eax, %1".to_string(),
            _ => String::new(),
        };
        let inputs: Vec<(String, Option<String>, ValueId)> =
            ptrs.iter().map(|p| ("m".to_string(), None, *p)).collect();
        self.emit(
            InstrKind::InlineAsm {
                template,
                outputs: Vec::new(),
                inputs,
                clobbers: vec!["xmm0".to_string(), "xmm1".to_string()],
                volatile_: true,
                targets: Vec::new(),
            },
            Type::void(),
            span,
        );
        self.load_val(out, &rty, span)
    }

    pub(super) fn eval_overflow(&mut self, key: &str, args: &[Expr], span: Span) -> (ValueId, Type) {
        let p_variant = key.ends_with("_p");
        let base = key.trim_end_matches("_p").trim_end_matches("_overflow");
        if args.len() < 3 {
            let z = self.const_int(0, Type::int(32, true), span);
            return (z, Type::int(32, true));
        }
        let (av, at) = self.eval_expr(&args[0]);
        let (bv, bt) = self.eval_expr(&args[1]);
        let result_ty: Type = if p_variant {
            match &args[2].kind {
                ExprKind::Cast { ty, .. } => ty.clone(),
                _ => self.type_of_expr(&args[2]),
            }
        } else {
            let dt = self.type_of_expr(&args[2]).decay();
            dt.pointee().cloned().unwrap_or_else(|| usual_arith_type(&at, &bt, &self.model))
        };
        let rt = self.norm(&result_ty);
        let signed = rt.is_signed_int();
        let rt_bits = ty_bits(&rt, &self.model, self.structs());
        // GCC semantics: the mathematical result of the usual-converted
        // operands (computed exactly in a widened accumulator) overflows
        // iff it does not fit in the result type.
        let use_acc = rt.is_integer() && rt_bits < 128 && at.is_integer() && bt.is_integer();
        let aw;
        let bw;
        let wrapped;
        let mut precomputed: Option<ValueId> = None;
        if use_acc {
            // Widen each operand preserving its own signedness (mathematical
            // value), so mixed signed/unsigned operands like 2u * INT_MIN/2
            // do not get converted to unsigned before the overflow check.
            let acc_ty = Type::int(128, at.is_signed_int() || bt.is_signed_int());
            let a_acc = self.convert(av, &at, &acc_ty, span);
            let b_acc = self.convert(bv, &bt, &acc_ty, span);
            let res_acc = match base {
                "sub" => self.emit(InstrKind::BinOp(BinOp::Sub, a_acc, b_acc), acc_ty.clone(), span),
                "mul" => self.emit(InstrKind::BinOp(BinOp::Mul, a_acc, b_acc), acc_ty.clone(), span),
                _ => self.emit(InstrKind::BinOp(BinOp::Add, a_acc, b_acc), acc_ty.clone(), span),
            };
            wrapped = self.convert(res_acc, &acc_ty, &rt, span);
            let back = self.convert(wrapped, &rt, &acc_ty, span);
            precomputed = Some(self.emit(InstrKind::BinOp(BinOp::Ne, res_acc, back), Type::int(32, true), span));
            aw = wrapped;
            bw = wrapped;
        } else {
            aw = self.convert(av, &at, &rt, span);
            bw = self.convert(bv, &bt, &rt, span);
            wrapped = match base {
                "sub" => self.emit(InstrKind::BinOp(BinOp::Sub, aw, bw), rt.clone(), span),
                "mul" => self.emit(InstrKind::BinOp(BinOp::Mul, aw, bw), rt.clone(), span),
                _ => self.emit(InstrKind::BinOp(BinOp::Add, aw, bw), rt.clone(), span),
            };
        }
        let overflow: ValueId = if let Some(ov) = precomputed { ov } else if base == "mul" {
            let bits = ty_bits(&rt, &self.model, self.structs());
            if bits <= 32 {
                let wty = Type::int(64, signed);
                let a64 = self.convert(aw, &rt, &wty, span);
                let b64 = self.convert(bw, &rt, &wty, span);
                let prod = self.emit(InstrKind::BinOp(BinOp::Mul, a64, b64), wty.clone(), span);
                let wext = self.convert(wrapped, &rt, &wty, span);
                self.emit(InstrKind::BinOp(BinOp::Ne, prod, wext), Type::int(32, true), span)
            } else {
                // guarded div check in blocks
                let zero = self.const_int(0, rt.clone(), span);
                let anez = self.emit(InstrKind::BinOp(BinOp::Ne, aw, zero), Type::int(32, true), span);
                let check_b = self.new_block(None);
                let zero_b = self.new_block(None);
                let merge_b = self.new_block(None);
                self.set_term(Terminator::CondBr { cond: anez, t: check_b, f: zero_b });
                self.switch_to_block(zero_b);
                let z0 = self.const_int(0, Type::int(32, true), span);
                let zend = self.builder.as_ref().unwrap().cur;
                self.br(merge_b);
                self.switch_to_block(check_b);
                let q = self.emit(InstrKind::BinOp(BinOp::Div, wrapped, aw), rt.clone(), span);
                let ov = self.emit(InstrKind::BinOp(BinOp::Ne, q, bw), Type::int(32, true), span);
                let cend = self.builder.as_ref().unwrap().cur;
                self.br(merge_b);
                self.switch_to_block(merge_b);
                self.emit(InstrKind::Phi { incoming: vec![(z0, zend), (ov, cend)] }, Type::int(32, true), span)
            }
        } else if signed {
            let zero = self.const_int(0, rt.clone(), span);
            let la = self.emit(InstrKind::BinOp(BinOp::Lt, aw, zero), Type::int(32, true), span);
            let zero2 = self.const_int(0, rt.clone(), span);
            let lb = self.emit(InstrKind::BinOp(BinOp::Lt, bw, zero2), Type::int(32, true), span);
            let zero3 = self.const_int(0, rt.clone(), span);
            let lr = self.emit(InstrKind::BinOp(BinOp::Lt, wrapped, zero3), Type::int(32, true), span);
            if base == "sub" {
                let d1 = self.emit(InstrKind::BinOp(BinOp::Ne, la, lb), Type::int(32, true), span);
                let d2 = self.emit(InstrKind::BinOp(BinOp::Ne, lr, la), Type::int(32, true), span);
                self.emit(InstrKind::BinOp(BinOp::BitAnd, d1, d2), Type::int(32, true), span)
            } else {
                let d1 = self.emit(InstrKind::BinOp(BinOp::Eq, la, lb), Type::int(32, true), span);
                let d2 = self.emit(InstrKind::BinOp(BinOp::Ne, lr, la), Type::int(32, true), span);
                self.emit(InstrKind::BinOp(BinOp::BitAnd, d1, d2), Type::int(32, true), span)
            }
        } else {
            let zero = self.const_int(0, rt.clone(), span);
            let _ = zero;
            if base == "sub" {
                self.emit(InstrKind::BinOp(BinOp::Lt, aw, bw), Type::int(32, true), span)
            } else {
                self.emit(InstrKind::BinOp(BinOp::Lt, wrapped, aw), Type::int(32, true), span)
            }
        };
        if !p_variant {
            // Third arg is the resultpointer expression (usually `&var`):
            // evaluate it as a value and store through it (eval_lvalue on
            // an Addr expr would alloca a throwaway temp instead).
            let (pv, pt) = self.eval_expr(&args[2]);
            let pointee = pt.pointee().cloned().unwrap_or_else(|| rt.clone());
            let cv = self.convert(wrapped, &rt, &pointee, span);
            self.store_val(pv, cv, &pointee, span);
        }
        (overflow, Type::int(32, true))
    }

    // ---------- atomics ----------

    pub(super) fn order_from(&self, e: &Expr) -> AtomicOrder {
        match self.const_int_of(e) {
            Some(0) => AtomicOrder::Relaxed,
            Some(1) | Some(2) => AtomicOrder::Acquire,
            Some(3) => AtomicOrder::Release,
            Some(4) => AtomicOrder::AcqRel,
            _ => AtomicOrder::SeqCst,
        }
    }

    pub(super) fn atomic_ptr_arg(&mut self, e: &Expr, _span: Span) -> (ValueId, Type) {
        let (v, t) = self.eval_expr(e);
        let td = t.decay();
        let pointee = td.pointee().cloned().unwrap_or_else(|| Type::int(32, true));
        (v, pointee)
    }

    pub(super) fn atomic_val_arg(&mut self, e: &Expr, pointee: &Type, span: Span) -> ValueId {
        let (v, t) = self.eval_expr(e);
        self.convert(v, &t, pointee, span)
    }

    pub(super) fn atomic_builtin(&mut self, name: &str, args: &[Expr], span: Span) -> Option<(ValueId, Type)> {
        let is_sync = name.starts_with("__sync_");
        let base_full = if is_sync {
            name.strip_prefix("__sync_").unwrap_or(name)
        } else {
            name.strip_prefix("__atomic_").unwrap_or(name)
        };
        let order_of = |lw: &Self, idx: usize, default_seq: bool| -> AtomicOrder {
            let _ = default_seq;
            args.get(idx).map(|e| lw.order_from(e)).unwrap_or(AtomicOrder::SeqCst)
        };
        if is_sync {
            return self.sync_builtin_impl(base_full, args, span);
        }
        // __atomic_*
        let (base_name, is_n) = if let Some(b) = base_full.strip_suffix("_n") {
            (b, true)
        } else {
            (base_full, false)
        };
        match base_name {
            "load" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let order = if is_n { order_of(self, 1, true) } else { order_of(self, 2, true) };
                let loaded = self.emit(InstrKind::AtomicLoad { ptr: pv, order }, pt.clone(), span);
                if is_n {
                    Some((loaded, pt))
                } else {
                    let a1 = args.get(1)?;
                    let (rv, _) = self.eval_expr(a1);
                    self.store_val(rv, loaded, &pt, span);
                    Some((loaded, Type::void()))
                }
            }
            "store" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let order = if is_n { order_of(self, 2, true) } else { order_of(self, 2, true) };
                let val = if is_n {
                    self.atomic_val_arg(args.get(1)?, &pt, span)
                } else {
                    let (vv, _) = self.eval_expr(args.get(1)?);
                    self.load_val(vv, &pt, span).0
                };
                let v = self.emit(InstrKind::AtomicStore { ptr: pv, val, order }, pt.clone(), span);
                Some((v, Type::void()))
            }
            "exchange" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let order = if is_n { order_of(self, 2, true) } else { order_of(self, 2, true) };
                let val = if is_n {
                    self.atomic_val_arg(args.get(1)?, &pt, span)
                } else {
                    let (vv, _) = self.eval_expr(args.get(1)?);
                    self.load_val(vv, &pt, span).0
                };
                let v = self.emit(InstrKind::AtomicRmw { op: AtomicRmwOp::Xchg, ptr: pv, val, order }, pt.clone(), span);
                Some((v, pt))
            }
            "compare_exchange" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let (ev, _) = self.eval_expr(args.get(1)?);
                let desired = self.atomic_val_arg(args.get(2)?, &pt, span);
                let order = if args.len() > 4 {
                    order_of(self, 4, true)
                } else if args.len() > 2 {
                    order_of(self, 2, true)
                } else {
                    AtomicOrder::SeqCst
                };
                let v = self.emit(
                    InstrKind::AtomicCmpXchg { ptr: pv, expected_ptr: ev, new_val: desired, order },
                    Type::int(32, true),
                    span,
                );
                Some((v, Type::int(32, true)))
            }
            "thread_fence" | "signal_fence" => {
                let order = args.get(0).map(|e| self.order_from(e)).unwrap_or(AtomicOrder::SeqCst);
                let v = self.emit(InstrKind::Fence { order }, Type::void(), span);
                Some((v, Type::void()))
            }
            "always_lock_free" | "is_lock_free" => {
                let v = self.const_int(1, Type::int(32, true), span);
                Some((v, Type::int(32, true)))
            }
            "test_and_set" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let order = order_of(self, 1, true);
                let oc = self.const_int(1, Type::int(32, true), span);
                let one = self.convert(oc, &Type::int(32, true), &pt, span);
                let old = self.emit(InstrKind::AtomicRmw { op: AtomicRmwOp::Xchg, ptr: pv, val: one, order }, pt.clone(), span);
                Some((old, pt))
            }
            other => {
                // fetch forms
                let (rmw_op, new_val, bop) = parse_fetch(other)?;
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let order_idx = if is_n { 2 } else { 2 };
                let order = order_of(self, order_idx, true);
                // Both __atomic_fetch_op and __atomic_op_fetch (and _n forms) take
                // the operand by value; load_val here would dereference it.
                let mut val = self.atomic_val_arg(args.get(1)?, &pt, span);
                if pt.is_pointer() && matches!(rmw_op, AtomicRmwOp::Add | AtomicRmwOp::Sub) {
                    let elem = pt.pointee().cloned().unwrap_or_else(Type::void);
                    let vt = self.type_of_expr(args.get(1)?);
                    val = self.scale_index(val, &vt, &elem, span);
                }
                let old = self.emit(InstrKind::AtomicRmw { op: rmw_op, ptr: pv, val, order }, pt.clone(), span);
                if new_val {
                    if pt.is_pointer() && matches!(bop, BinOp::Add | BinOp::Sub) {
                        let r = self.emit(InstrKind::PtrAdd(old, val), pt.clone(), span);
                        // for Sub, val was scaled positive; adjust by negate via BinOp on ptr ints is wrong for ptr+neg handled below
                        if matches!(bop, BinOp::Sub) {
                            // old - val: ptrdiff via PtrAdd with negative
                            let zero = self.const_int(0, self.long_ty(), span);
                            let neg = self.emit(InstrKind::BinOp(BinOp::Sub, zero, val), self.long_ty(), span);
                            let r2 = self.emit(InstrKind::PtrAdd(old, neg), pt.clone(), span);
                            let _ = r;
                            Some((r2, pt))
                        } else {
                            Some((r, pt))
                        }
                    } else {
                        let r = self.emit(InstrKind::BinOp(bop, old, val), pt.clone(), span);
                        Some((r, pt))
                    }
                } else {
                    Some((old, pt))
                }
            }
        }
    }

    pub(super) fn sync_builtin_impl(&mut self, base: &str, args: &[Expr], span: Span) -> Option<(ValueId, Type)> {
        // GCC's sized __sync_* forms carry a byte-size suffix
        // (e.g. __sync_val_compare_and_swap_16 for 16-byte operands).
        let base = base.strip_suffix("_16").unwrap_or(base);
        match base {
            "synchronize" => {
                let v = self.emit(InstrKind::Fence { order: AtomicOrder::SeqCst }, Type::void(), span);
                Some((v, Type::void()))
            }
            "lock_release" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let zc = self.const_int(0, Type::int(32, true), span);
                let zero = self.convert(zc, &Type::int(32, true), &pt, span);
                let v = self.emit(InstrKind::AtomicStore { ptr: pv, val: zero, order: AtomicOrder::Release }, pt.clone(), span);
                Some((v, Type::void()))
            }
            "lock_test_and_set" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let val = self.atomic_val_arg(args.get(1)?, &pt, span);
                let v = self.emit(InstrKind::AtomicRmw { op: AtomicRmwOp::Xchg, ptr: pv, val, order: AtomicOrder::SeqCst }, pt.clone(), span);
                Some((v, pt))
            }
            "bool_compare_and_swap" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let expected = self.atomic_val_arg(args.get(1)?, &pt, span);
                let desired = self.atomic_val_arg(args.get(2)?, &pt, span);
                let tmp = self.alloca_temp(&pt, span);
                self.store_val(tmp, expected, &pt, span);
                let v = self.emit(
                    InstrKind::AtomicCmpXchg { ptr: pv, expected_ptr: tmp, new_val: desired, order: AtomicOrder::SeqCst },
                    Type::int(32, true),
                    span,
                );
                Some((v, Type::int(32, true)))
            }
            "val_compare_and_swap" => {
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let expected = self.atomic_val_arg(args.get(1)?, &pt, span);
                let desired = self.atomic_val_arg(args.get(2)?, &pt, span);
                let tmp = self.alloca_temp(&pt, span);
                self.store_val(tmp, expected, &pt, span);
                let ok = self.emit(
                    InstrKind::AtomicCmpXchg { ptr: pv, expected_ptr: tmp, new_val: desired, order: AtomicOrder::SeqCst },
                    Type::int(32, true),
                    span,
                );
                let cur = self.load_val(tmp, &pt, span).0;
                let sel = self.emit(InstrKind::Select { cond: ok, a: expected, b: cur }, pt.clone(), span);
                Some((sel, pt))
            }
            other => {
                let (rmw_op, new_val, bop) = parse_sync_fetch(other)?;
                let (pv, pt) = self.atomic_ptr_arg(args.get(0)?, span);
                let mut val = self.atomic_val_arg(args.get(1)?, &pt, span);
                if pt.is_pointer() && matches!(rmw_op, AtomicRmwOp::Add | AtomicRmwOp::Sub) {
                    let elem = pt.pointee().cloned().unwrap_or_else(Type::void);
                    let vt = self.type_of_expr(args.get(1)?);
                    val = self.scale_index(val, &vt, &elem, span);
                }
                let old = self.emit(InstrKind::AtomicRmw { op: rmw_op, ptr: pv, val, order: AtomicOrder::SeqCst }, pt.clone(), span);
                if new_val {
                    if pt.is_pointer() && matches!(bop, BinOp::Add) {
                        let r = self.emit(InstrKind::PtrAdd(old, val), pt.clone(), span);
                        Some((r, pt))
                    } else if pt.is_pointer() && matches!(bop, BinOp::Sub) {
                        let zero = self.const_int(0, self.long_ty(), span);
                        let neg = self.emit(InstrKind::BinOp(BinOp::Sub, zero, val), self.long_ty(), span);
                        let r = self.emit(InstrKind::PtrAdd(old, neg), pt.clone(), span);
                        Some((r, pt))
                    } else {
                        let r = self.emit(InstrKind::BinOp(bop, old, val), pt.clone(), span);
                        Some((r, pt))
                    }
                } else {
                    Some((old, pt))
                }
            }
        }
    }

    // ---------- inline asm ----------

    fn asm_mem_constraint_char(arch: crate::target::Arch, ch: char) -> bool {
        match ch {
            'm' | 'o' | 'V' | 's' => true,
            // On AArch64, "Q" is a memory operand with a single-register
            // address. On x86 "Q" is a register class, so keep it target-gated.
            'Q' => arch == crate::target::Arch::Aarch64,
            _ => false,
        }
    }

    fn asm_constraint(&self, expr: &Expr, constraint: &str) -> String {
        use crate::target::Arch;
        if matches!(self.opts.arch, Arch::X86_64 | Arch::I686 | Arch::X86_16) && constraint.contains('r') {
            if let ExprKind::Ident(name) = &expr.kind {
                if let Some(VarInfo { kind: VarKind::Local(_, Some(reg)), .. }) = self.lookup_var(name) {
                    return constraint.replace('r', &format!("{{{}}}", reg.trim_start_matches('%')));
                }
            }
        }
        if constraint.contains('m') {
            if let Some(seg) = self.type_of_expr(expr).quals.segment {
                return format!("{}:{}", constraint, seg);
            }
        }
        constraint.to_owned()
    }

    pub(super) fn eval_asm(&mut self, e: &Expr, span: Span) -> (ValueId, Type) {
        let (volatile_, goto_, template, outputs, inputs, clobbers, labels) = match &e.kind {
            ExprKind::Asm { volatile_, goto_, template, outputs, inputs, clobbers, labels } => {
                (*volatile_, *goto_, template.clone(), outputs.clone(), inputs.clone(), clobbers.clone(), labels.clone())
            }
            _ => unreachable!(),
        };
        let arch = self.opts.arch;
        // evaluate inputs (address for memory constraints, value otherwise)
        let mut input_entries: Vec<(String, Option<String>, ValueId)> = Vec::new();
        for inp in inputs.iter() {
            let c = &inp.constraint;
            // Codegen picks the first supported class in its priority order
            // (specific/float/xmm/gp before memory). A multi-alternative
            // constraint like "rm" therefore becomes a register operand and
            // needs the value, not the lvalue's address.
            let has_mem = c.chars().any(|ch| Self::asm_mem_constraint_char(arch, ch));
            let has_other_class = c.chars().any(|ch| matches!(ch,
                'a' | 'b' | 'c' | 'd' | 'S' | 'D'
                | 'f' | 't' | 'u'
                | 'x' | 'v' | 'w'
                | 'r' | 'q' | 'l'
                | 'i' | 'n'
            ));
            let wants_addr = has_mem && !has_other_class;
            // Immediate constraints must reach codegen as a ConstInt: codegen
            // extracts immediate text from the defining instruction, and a
            // lowered arithmetic expression (e.g. jump-label key+1) otherwise
            // loses its addend or prints 0.
            let wants_imm = !c.contains('m')
                && (c.contains('i')
                    || c.contains('n')
                    || c.chars().any(|ch| matches!(ch, 'I' | 'J' | 'K' | 'L' | 'M' | 'N')));
            let v = if wants_imm {
                if let Some(cv) = self.const_int_of(&inp.expr) {
                    self.const_int(cv, self.type_of_expr(&inp.expr), span)
                } else if wants_addr && is_lvalue_kind(&inp.expr.kind) {
                    self.eval_lvalue(&inp.expr).addr
                } else {
                    self.eval_expr(&inp.expr).0
                }
            } else if wants_addr && is_lvalue_kind(&inp.expr.kind) {
                self.eval_lvalue(&inp.expr).addr
            } else {
                self.eval_expr(&inp.expr).0
            };
            // Make memory operands explicitly carry 'm' in the IR, matching
            // output constraints and letting backends classify them uniformly.
            let mut cons = self.asm_constraint(&inp.expr, &inp.constraint);
            if wants_addr && !cons.contains('m') {
                cons.push('m');
            }
            input_entries.push((cons, inp.name.clone(), v));
        }
        // output lvalues and temps
        let mut out_addrs: Vec<ValueId> = Vec::new();
        let mut out_tys: Vec<Type> = Vec::new();
        let mut temps: Vec<ValueId> = Vec::new();
        let mut augmented: Vec<(String, Option<String>, ValueId)> = Vec::new();
        for out in outputs.iter() {
            let oty = self.type_of_expr(&out.expr);
            let lv = self.eval_lvalue(&out.expr);
            // Pure memory outputs ("=m", "=Q", "+o", ...) address the lvalue
            // directly, like GCC: no temp copy-back (an empty asm must leave
            // the variable untouched, not overwrite it with temp garbage).
            let pure_mem = out.constraint.chars().all(|c| {
                matches!(c, '=' | '&' | '+' | '%' | '*' | '?') || Self::asm_mem_constraint_char(arch, c)
            }) && out.constraint.chars().any(|c| Self::asm_mem_constraint_char(arch, c));
            let tmp = if pure_mem { lv.addr } else { self.alloca_temp(&oty, span) };
            if out.constraint.contains('+') && tmp != lv.addr {
                let (cur, _) = self.load_lvalue(&lv, span);
                self.store_val(tmp, cur, &oty, span);
            }
            let mut cons = out.constraint.clone();
            if !cons.contains('m') {
                cons.push('m');
            }
            augmented.push((cons, None, tmp));
            out_addrs.push(lv.addr);
            out_tys.push(oty);
            temps.push(tmp);
        }
        let mut all_inputs = augmented;
        all_inputs.extend(input_entries);
        let outs: Vec<AsmOut> = outputs.iter().map(|o| AsmOut { constraint: self.asm_constraint(&o.expr, &o.constraint), name: o.name.clone() }).collect();
        // asm goto targets: resolve label names to blocks (pre-created at fn entry).
        let targets: Vec<(String, crate::ir::BlockId)> = labels.iter().map(|name| {
            let b = if let Some(&b) = self.labels.get(name) {
                b
            } else {
                let b = self.new_block(Some(name.clone()));
                self.labels.insert(name.clone(), b);
                b
            };
            (name.clone(), b)
        }).collect();
        let asm_id = self.emit(
            InstrKind::InlineAsm { template, outputs: outs, inputs: all_inputs, clobbers: clobbers.clone(), volatile_, targets },
            Type::void(),
            span,
        );
        for (i, oty) in out_tys.iter().enumerate() {
            // Vector types are represented as Array but, unlike C arrays,
            // are values and must be copied back from the output temp.
            if (oty.is_array() && !oty.is_vector) || oty.is_void() || temps[i] == out_addrs[i] {
                continue;
            }
            let (v, _) = self.load_val(temps[i], oty, span);
            self.store_val(out_addrs[i], v, oty, span);
        }
        if goto_ {
            // asm goto never falls through in GCC semantics: the template jumps
            // to one of the %l targets. Terminate this block with a branch to a
            // fresh continuation block (reached only if the template falls
            // through); subsequent code is lowered there. Codegen emits the
            // template (with %l[i] substituted by target block labels) followed
            // by this branch, which is unreachable when the template jumps.
            let after_b = self.new_block(None);
            self.br(after_b);
            self.switch_to_block(after_b);
        }
        (asm_id, Type::void())
    }

}

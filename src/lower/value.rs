use super::*;

impl<'a> Lowerer<'a> {
    pub(super) fn convert(&mut self, v: ValueId, from: &Type, to: &Type, span: Span) -> ValueId {
        if to.is_void() {
            return v;
        }
        let nf = self.norm(from);
        let nt = self.norm(to);
        if nf.same_unqualified(&nt) {
            return v;
        }
        // GNU vector conversions: lane-wise convert, scalar splat, lane 0.
        if nf.is_vector && nt.is_vector {
            // Same-size vector casts are bitcasts (VIEW_CONVERT); only
            // size-changing casts convert lane by lane.
            let ssz = size_of(&nf, &self.model, self.structs()).unwrap_or(0);
            let dsz = size_of(&nt, &self.model, self.structs()).unwrap_or(0);
            if ssz > 0 && ssz == dsz {
                let saddr = self.vec_tmp_from_value(v, &nf, span);
                let daddr = self.alloca_temp(&nt, span);
                self.emit_memcpy(daddr, saddr, ssz as i128, span);
                let (rv, _) = self.load_val(daddr, &nt, span);
                return rv;
            }
            let se = nf.vector_elem().unwrap_or_else(|| Type::int(32, true));
            let de = nt.vector_elem().unwrap_or_else(|| Type::int(32, true));
            let saddr = self.vec_tmp_from_value(v, &nf, span);
            let daddr = self.alloca_temp(&nt, span);
            for i in 0..nt.vector_count() {
                let lp = self.vec_lane_addr(saddr, &se, i, span);
                let (lv, lt) = self.load_val(lp, &se, span);
                let cv = self.convert(lv, &lt, &de, span);
                let dp = self.vec_lane_addr(daddr, &de, i, span);
                self.store_val(dp, cv, &de, span);
            }
            let (rv, _) = self.load_val(daddr, &nt, span);
            return rv;
        }
        if nt.is_vector && !nf.is_vector {
            // Equal-size scalar -> vector is a bitcast, not a splat.
            let ssz = size_of(&nf, &self.model, self.structs()).unwrap_or(0);
            let dsz = size_of(&nt, &self.model, self.structs()).unwrap_or(0);
            if ssz > 0 && ssz == dsz {
                let saddr = self.vec_tmp_from_value(v, &nf, span);
                let daddr = self.alloca_temp(&nt, span);
                self.emit_memcpy(daddr, saddr, ssz as i128, span);
                let (rv, _) = self.load_val(daddr, &nt, span);
                return rv;
            }
            let de = nt.vector_elem().unwrap_or_else(|| Type::int(32, true));
            let cv = self.convert(v, &nf, &de, span);
            let daddr = self.alloca_temp(&nt, span);
            for i in 0..nt.vector_count() {
                let dp = self.vec_lane_addr(daddr, &de, i, span);
                self.store_val(dp, cv, &de, span);
            }
            let (rv, _) = self.load_val(daddr, &nt, span);
            return rv;
        }
        if nf.is_vector && !nt.is_vector {
            // Equal-size vector -> scalar is a bitcast; smaller scalars
            // take lane 0 converted.
            let ssz = size_of(&nf, &self.model, self.structs()).unwrap_or(0);
            let dsz = size_of(&nt, &self.model, self.structs()).unwrap_or(0);
            if ssz > 0 && ssz == dsz {
                let saddr = self.vec_tmp_from_value(v, &nf, span);
                let daddr = self.alloca_temp(&nt, span);
                self.emit_memcpy(daddr, saddr, ssz as i128, span);
                let (rv, _) = self.load_val(daddr, &nt, span);
                return rv;
            }
            let se = nf.vector_elem().unwrap_or_else(|| Type::int(32, true));
            let saddr = self.vec_tmp_from_value(v, &nf, span);
            let lp = self.vec_lane_addr(saddr, &se, 0, span);
            let (lv, lt) = self.load_val(lp, &se, span);
            return self.convert(lv, &lt, &nt, span);
        }
        // Complex conversions (synthetic two-field structs).
        {
            let c_from = self.complex_elem(&nf);
            let c_to = self.complex_elem(&nt);
            if let (Some(se), Some(de)) = (&c_from, &c_to) {
                let saddr = self.vec_tmp_from_value(v, &nf, span);
                let daddr = self.alloca_temp(&nt, span);
                for i in 0..2 {
                    let lp = self.vec_lane_addr(saddr, se, i, span);
                    let (lv, lt) = self.load_val(lp, se, span);
                    let cv = self.convert(lv, &lt, de, span);
                    let dp = self.vec_lane_addr(daddr, de, i, span);
                    self.store_val(dp, cv, de, span);
                }
                let (rv, _) = self.load_val(daddr, &nt, span);
                return rv;
            }
            if let Some(de) = &c_to {
                if c_from.is_none() {
                    let sre = self.convert(v, &nf, de, span);
                    let sim = self.const_zero(de, span);
                    let daddr = self.alloca_temp(&nt, span);
                    let dp0 = self.vec_lane_addr(daddr, de, 0, span);
                    self.store_val(dp0, sre, de, span);
                    let dp1 = self.vec_lane_addr(daddr, de, 1, span);
                    self.store_val(dp1, sim, de, span);
                    let (rv, _) = self.load_val(daddr, &nt, span);
                    return rv;
                }
            }
            if let Some(se) = &c_from {
                if c_to.is_none() {
                    let saddr = self.vec_tmp_from_value(v, &nf, span);
                    let lp0 = self.vec_lane_addr(saddr, se, 0, span);
                    let (re, ret) = self.load_val(lp0, se, span);
                    if matches!(nt.kind, TypeKind::Bool) {
                        let b1 = self.to_bool(re, &ret, span);
                        let lp1 = self.vec_lane_addr(saddr, se, 1, span);
                        let (im, imt) = self.load_val(lp1, se, span);
                        let b2 = self.to_bool(im, &imt, span);
                        let r = self.emit(InstrKind::BinOp(BinOp::LogOr, b1, b2), Type::int(32, true), span);
                        return self.cast_val(r, CastKind::Trunc, Type::bool(), span);
                    }
                    return self.convert(re, &ret, &nt, span);
                }
            }
        }
        if matches!(nt.kind, TypeKind::Bool) {
            let b = self.to_bool(v, &nf, span);
            return self.cast_val(b, CastKind::Trunc, Type::bool(), span);
        }
        let nf_float = nf.is_float();
        let nt_float = nt.is_float();
        let nf_int = nf.is_integer();
        let nt_int = nt.is_integer();
        let nf_ptr = nf.is_pointer();
        let nt_ptr = nt.is_pointer();
        if nf_float && nt_float {
            return self.cast_val(v, CastKind::FPToFP, nt, span);
        }
        if nf_float && nt_int {
            return self.cast_val(v, CastKind::FPToInt, nt, span);
        }
        if nf_float && nt_ptr {
            let t = self.cast_val(v, CastKind::FPToInt, self.ptr_uint_ty(), span);
            return self.cast_val(t, CastKind::IntToPtr, nt, span);
        }
        if nf_int && nt_float {
            return self.cast_val(v, CastKind::IntToFP, nt, span);
        }
        if nf_int && nt_int {
            let fb = ty_bits(&nf, &self.model, self.structs());
            let tb = ty_bits(&nt, &self.model, self.structs());
            let kind = if tb < fb {
                CastKind::Trunc
            } else if tb > fb {
                if nf.is_signed_int() {
                    CastKind::ExtS
                } else {
                    CastKind::ExtU
                }
            } else {
                CastKind::BitCast
            };
            return self.cast_val(v, kind, nt, span);
        }
        if nf_int && nt_ptr {
            return self.cast_val(v, CastKind::IntToPtr, nt, span);
        }
        if nf_ptr && nt_int {
            return self.cast_val(v, CastKind::PtrToInt, nt, span);
        }
        if nf_ptr && nt_float {
            let t = self.cast_val(v, CastKind::PtrToInt, self.ptr_uint_ty(), span);
            return self.cast_val(t, CastKind::IntToFP, nt, span);
        }
        if nf_ptr && nt_ptr {
            return self.cast_val(v, CastKind::BitCast, nt, span);
        }
        // aggregate<->aggregate (union punning / struct cast) and anything else odd
        self.cast_val(v, CastKind::BitCast, nt, span)
    }

    pub(super) fn promote(&mut self, v: ValueId, from: &Type, span: Span) -> (ValueId, Type) {
        let nf = self.norm(from);
        let pt = promote_int(&nf, &self.model);
        if pt.same_unqualified(&nf) {
            return (v, from.clone());
        }
        let r = self.convert(v, from, &pt, span);
        (r, pt)
    }

    // ---------- load/store ----------

    pub(super) fn load_val(&mut self, addr: ValueId, ty: &Type, span: Span) -> (ValueId, Type) {
        if ty.is_void() {
            let z = self.const_int(0, Type::int(32, true), span);
            return (z, ty.clone());
        }
        if ty.is_func() {
            return (addr, Type::ptr(ty.clone()));
        }
        if let Some(seg) = ty.quals.segment {
            let plain = ty.unqualified();
            let tmp = self.alloca_temp(&plain, span);
            self.emit(InstrKind::InlineAsm {
                template: format!("mov %%{}:(%1), %0", seg),
                outputs: vec![AsmOut { constraint: "=r".into(), name: None }],
                inputs: vec![("=rm".into(), None, tmp), ("r".into(), None, addr)],
                clobbers: vec!["memory".into()], volatile_: true, targets: vec![],
            }, Type::void(), span);
            return self.load_val(tmp, &plain, span);
        }
        let v = self.emit(InstrKind::Load { ptr: addr }, ty.clone(), span);
        (v, ty.clone())
    }

    pub(super) fn store_val(&mut self, addr: ValueId, val: ValueId, ty: &Type, span: Span) {
        if let Some(seg) = ty.quals.segment {
            self.emit(InstrKind::InlineAsm {
                template: format!("mov %0, %%{}:(%1)", seg), outputs: vec![],
                inputs: vec![("r".into(), None, val), ("r".into(), None, addr)],
                clobbers: vec!["memory".into()], volatile_: true, targets: vec![],
            }, Type::void(), span);
            return;
        }
        self.emit(InstrKind::Store { ptr: addr, val }, ty.clone(), span);
    }

    pub(super) fn load_bitfield(&mut self, addr: ValueId, bf: &crate::ast::Bitfield, field_ty: &Type, span: Span) -> (ValueId, Type) {
        // Byte-wise little-endian extraction relative to the container base
        // (addr points at container_offset). Safe for fields crossing bytes
        // and for units extending past the struct's last byte.
        let width = bf.width.max(1) as usize;
        let bit_in_byte = (bf.bit_offset % 8) as usize;
        let byte_start = (bf.bit_offset / 8) as usize;
        let nbytes = (bit_in_byte + width + 7) / 8;
        let u64ty = Type::int(64, false);
        let u8ty = Type::int(8, false);
        let mask128: u128 = if width >= 128 { u128::MAX } else { (1u128 << width) - 1 };
        let mask_c = self.const_int(mask128 as i128, u64ty.clone(), span);
        let masked = if bf.sso_reversed {
            // Load the whole unit, byte-reverse it (big-endian storage),
            // then extract at the logical LSB bit offset.
            let unit_bytes = bf.container_size.min(8);
            let mut acc = self.const_int(0, u64ty.clone(), span);
            for i in 0..unit_bytes {
                let baddr = self.ptr_add_offset(addr, (bf.container_offset + i) as i64, Type::ptr(Type::void()), span);
                let byte = self.emit(InstrKind::Load { ptr: baddr }, u8ty.clone(), span);
                let bv = self.convert(byte, &u8ty, &u64ty, span);
                let shifted = if i == 0 {
                    bv
                } else {
                    let c = self.const_int((8 * i) as i128, u64ty.clone(), span);
                    self.emit(InstrKind::BinOp(BinOp::Shl, bv, c), u64ty.clone(), span)
                };
                acc = self.emit(InstrKind::BinOp(BinOp::BitOr, acc, shifted), u64ty.clone(), span);
            }
            let mut rev = self.const_int(0, u64ty.clone(), span);
            if unit_bytes > 1 {
                for i in 0..unit_bytes {
                    let by = if i == 0 { acc } else {
                        let c = self.const_int((8 * i) as i128, u64ty.clone(), span);
                        self.emit(InstrKind::BinOp(BinOp::Shr, acc, c), u64ty.clone(), span)
                    };
                    let bym_c = self.const_int(0xFF, u64ty.clone(), span);
                    let bym = self.emit(InstrKind::BinOp(BinOp::BitAnd, by, bym_c), u64ty.clone(), span);
                    let shamt = 8 * (unit_bytes - 1 - i);
                    let placed = if shamt == 0 { bym } else {
                        let c = self.const_int(shamt as i128, u64ty.clone(), span);
                        self.emit(InstrKind::BinOp(BinOp::Shl, bym, c), u64ty.clone(), span)
                    };
                    rev = self.emit(InstrKind::BinOp(BinOp::BitOr, rev, placed), u64ty.clone(), span);
                }
            } else {
                rev = acc;
            }
            let shc = self.const_int(bf.bit_offset as i128, u64ty.clone(), span);
            let s1 = self.emit(InstrKind::BinOp(BinOp::Shr, rev, shc), u64ty.clone(), span);
            self.emit(InstrKind::BinOp(BinOp::BitAnd, s1, mask_c), u64ty.clone(), span)
        } else {
            let mut acc = self.const_int(0, u64ty.clone(), span);
            for i in 0..nbytes {
                let baddr = self.ptr_add_offset(addr, (byte_start + i) as i64, Type::ptr(Type::void()), span);
                let byte = self.emit(InstrKind::Load { ptr: baddr }, u8ty.clone(), span);
                let bv = self.convert(byte, &u8ty, &u64ty, span);
                let shifted = if i == 0 {
                    bv
                } else {
                    let c = self.const_int((8 * i) as i128, u64ty.clone(), span);
                    self.emit(InstrKind::BinOp(BinOp::Shl, bv, c), u64ty.clone(), span)
                };
                acc = self.emit(InstrKind::BinOp(BinOp::BitOr, acc, shifted), u64ty.clone(), span);
            }
            let mut m = acc;
            if bit_in_byte > 0 {
                let c = self.const_int(bit_in_byte as i128, u64ty.clone(), span);
                m = self.emit(InstrKind::BinOp(BinOp::Shr, m, c), u64ty.clone(), span);
            }
            self.emit(InstrKind::BinOp(BinOp::BitAnd, m, mask_c), u64ty.clone(), span)
        };
        let fty = self.norm(field_ty);
        // Enum bitfields zero-extend when every enumerator is >= 0
        // (GCC rule); otherwise they follow the underlying signedness.
        let signed_bf = if let TypeKind::Enum(id) = &field_ty.kind {
            self.structs().enums.get(*id as usize)
                .map(|e| e.constants.iter().any(|(_, v)| *v < 0))
                .unwrap_or_else(|| fty.is_signed_int())
        } else {
            fty.is_signed_int()
        };
        if signed_bf && width < 64 {
            let sty = Type::int(64, true);
            let sv = self.convert(masked, &u64ty, &sty, span);
            let sh = self.const_int((64 - width) as i128, sty.clone(), span);
            let shifted = self.emit(InstrKind::BinOp(BinOp::Shl, sv, sh), sty.clone(), span);
            let ext = self.emit(InstrKind::BinOp(BinOp::Shr, shifted, sh), sty.clone(), span);
            let r = self.convert(ext, &sty, &fty, span);
            (r, fty)
        } else {
            let r = self.convert(masked, &u64ty, &fty, span);
            (r, fty)
        }
    }

    pub(super) fn emit_bswap(&mut self, acc: ValueId, nbytes: usize, u64ty: &Type, span: Span) -> ValueId {
        let mut rev = self.const_int(0, u64ty.clone(), span);
        if nbytes <= 1 {
            return acc;
        }
        for i in 0..nbytes {
            let by = if i == 0 { acc } else {
                let c = self.const_int((8 * i) as i128, u64ty.clone(), span);
                self.emit(InstrKind::BinOp(BinOp::Shr, acc, c), u64ty.clone(), span)
            };
            let bym_c = self.const_int(0xFF, u64ty.clone(), span);
            let bym = self.emit(InstrKind::BinOp(BinOp::BitAnd, by, bym_c), u64ty.clone(), span);
            let shamt = 8 * (nbytes - 1 - i);
            let placed = if shamt == 0 { bym } else {
                let c = self.const_int(shamt as i128, u64ty.clone(), span);
                self.emit(InstrKind::BinOp(BinOp::Shl, bym, c), u64ty.clone(), span)
            };
            rev = self.emit(InstrKind::BinOp(BinOp::BitOr, rev, placed), u64ty.clone(), span);
        }
        rev
    }

    pub(super) fn store_bitfield(&mut self, addr: ValueId, val: ValueId, val_ty: &Type, bf: &crate::ast::Bitfield, span: Span) {
        // Byte-wise read-modify-write relative to the container base.
        let width = bf.width.max(1) as usize;
        let bit_in_byte = (bf.bit_offset % 8) as usize;
        let byte_start = (bf.bit_offset / 8) as usize;
        let nbytes = (bit_in_byte + width + 7) / 8;
        let u64ty = Type::int(64, false);
        let u8ty = Type::int(8, false);
        let v = self.convert(val, val_ty, &u64ty, span);
        if bf.sso_reversed {
            // Read unit, byte-reverse to logical order, replace field bits,
            // byte-reverse back, write unit bytes.
            let unit_bytes = bf.container_size.min(8);
            let mut acc = self.const_int(0, u64ty.clone(), span);
            for i in 0..unit_bytes {
                let baddr = self.ptr_add_offset(addr, (bf.container_offset + i) as i64, Type::ptr(Type::void()), span);
                let byte = self.emit(InstrKind::Load { ptr: baddr }, u8ty.clone(), span);
                let bv = self.convert(byte, &u8ty, &u64ty, span);
                let shifted_b = if i == 0 { bv } else {
                    let c = self.const_int((8 * i) as i128, u64ty.clone(), span);
                    self.emit(InstrKind::BinOp(BinOp::Shl, bv, c), u64ty.clone(), span)
                };
                acc = self.emit(InstrKind::BinOp(BinOp::BitOr, acc, shifted_b), u64ty.clone(), span);
            }
            let logical = self.emit_bswap(acc, unit_bytes, &u64ty, span);
            let mask128: u128 = if width >= 64 { u64::MAX as u128 } else { (1u128 << width) - 1 };
            let mc = self.const_int(mask128 as i128, u64ty.clone(), span);
            let v_masked = self.emit(InstrKind::BinOp(BinOp::BitAnd, v, mc), u64ty.clone(), span);
            let shc = self.const_int(bf.bit_offset as i128, u64ty.clone(), span);
            let ins = self.emit(InstrKind::BinOp(BinOp::Shl, v_masked, shc), u64ty.clone(), span);
            let fmask = self.emit(InstrKind::BinOp(BinOp::Shl, mc, shc), u64ty.clone(), span);
            let not_fmask = self.emit(InstrKind::UnOp(UnOp::BitNot, fmask), u64ty.clone(), span);
            let cleared = self.emit(InstrKind::BinOp(BinOp::BitAnd, logical, not_fmask), u64ty.clone(), span);
            let updated = self.emit(InstrKind::BinOp(BinOp::BitOr, cleared, ins), u64ty.clone(), span);
            let stored = self.emit_bswap(updated, unit_bytes, &u64ty, span);
            for i in 0..unit_bytes {
                let by = if i == 0 { stored } else {
                    let c = self.const_int((8 * i) as i128, u64ty.clone(), span);
                    self.emit(InstrKind::BinOp(BinOp::Shr, stored, c), u64ty.clone(), span)
                };
                let bym_c = self.const_int(0xFF, u64ty.clone(), span);
                let bym = self.emit(InstrKind::BinOp(BinOp::BitAnd, by, bym_c), u64ty.clone(), span);
                let byte_v = self.convert(bym, &u64ty, &u8ty, span);
                let baddr = self.ptr_add_offset(addr, (bf.container_offset + i) as i64, Type::ptr(Type::void()), span);
                self.store_val(baddr, byte_v, &u8ty, span);
            }
            return;
        }
        let shifted = if bf.bit_offset > 0 {
            let c = self.const_int(bf.bit_offset as i128, u64ty.clone(), span);
            // Shift within the field's byte window: use container-relative shift
            // modulo the accumulator window (byte_start bytes are handled per-byte).
            let _ = c;
            let c2 = self.const_int(bit_in_byte as i128, u64ty.clone(), span);
            self.emit(InstrKind::BinOp(BinOp::Shl, v, c2), u64ty.clone(), span)
        } else {
            v
        };
        for i in 0..nbytes {
            let acc_lo = 8 * i;
            let f_lo = bit_in_byte;
            let f_hi = bit_in_byte + width;
            let o_lo = acc_lo.max(f_lo);
            let o_hi = (acc_lo + 8).min(f_hi);
            if o_lo >= o_hi { continue; }
            let mask8v: u64 = (((1u128 << (o_hi - o_lo)) - 1) << (o_lo - acc_lo)) as u64;
            let byte_addr = self.ptr_add_offset(addr, (byte_start + i) as i64, Type::ptr(Type::void()), span);
            let old = self.emit(InstrKind::Load { ptr: byte_addr }, u8ty.clone(), span);
            let old64 = self.convert(old, &u8ty, &u64ty, span);
            let ins = if acc_lo == 0 {
                shifted
            } else {
                let c = self.const_int(acc_lo as i128, u64ty.clone(), span);
                self.emit(InstrKind::BinOp(BinOp::Shr, shifted, c), u64ty.clone(), span)
            };
            let mask_c = self.const_int(mask8v as i128, u64ty.clone(), span);
            let not_mask_c = self.const_int(!(mask8v as i128), u64ty.clone(), span);
            let cleared = self.emit(InstrKind::BinOp(BinOp::BitAnd, old64, not_mask_c), u64ty.clone(), span);
            let insm = self.emit(InstrKind::BinOp(BinOp::BitAnd, ins, mask_c), u64ty.clone(), span);
            let newb = self.emit(InstrKind::BinOp(BinOp::BitOr, cleared, insm), u64ty.clone(), span);
            // Convert to u8 so codegen stores exactly one byte (it sizes stores
            // from the value type, not the Store instr type).
            let nb8 = self.convert(newb, &u64ty, &u8ty, span);
            self.store_val(byte_addr, nb8, &u8ty, span);
        }
    }

    /// Reduce `v` (typed `ty`) to `width` bits, sign-extending if signed.
    pub(super) fn bf_truncate(&mut self, v: ValueId, ty: &Type, width: u32, signed: bool, span: Span) -> ValueId {
        if width == 0 || width >= 64 {
            return v;
        }
        let u64ty = Type::int(64, false);
        let uv = self.convert(v, ty, &u64ty, span);
        let shifted = if signed {
            let sty = Type::int(64, true);
            let sv = self.convert(uv, &u64ty, &sty, span);
            let sh = self.const_int((64 - width) as i128, sty.clone(), span);
            let l = self.emit(InstrKind::BinOp(BinOp::Shl, sv, sh), sty.clone(), span);
            let r = self.emit(InstrKind::BinOp(BinOp::Shr, l, sh), sty.clone(), span);
            self.convert(r, &sty, &u64ty, span)
        } else {
            let mask: i128 = ((1u128 << width) - 1) as i128;
            let mc = self.const_int(mask, u64ty.clone(), span);
            self.emit(InstrKind::BinOp(BinOp::BitAnd, uv, mc), u64ty.clone(), span)
        };
        self.convert(shifted, &u64ty, ty, span)
    }

    pub(super) fn load_lvalue(&mut self, lv: &LValue, span: Span) -> (ValueId, Type) {
        if let Some(bf) = &lv.bf {
            let (v, t) = self.load_bitfield(lv.addr, bf, &lv.ty, span);
            // Integer promotion for bitfields (C11 6.3.1.8): if int can
            // represent all values of the (width-restricted) bitfield, the
            // loaded value has type int regardless of declared signedness.
            let signed_decl = if let TypeKind::Enum(id) = &lv.ty.kind {
                self.structs().enums.get(*id as usize)
                    .map(|e| e.constants.iter().any(|(_, cv)| *cv < 0))
                    .unwrap_or(false)
            } else {
                t.is_signed_int()
            };
            let w = bf.width;
            let fits_int = w > 0 && if signed_decl { w <= 32 } else { w <= 31 };
            let (v, t) = if fits_int && (t.is_integer() || matches!(t.kind, TypeKind::Enum(_))) {
                let ity = Type::int(32, true);
                if t.kind != ity.kind {
                    let cv = self.convert(v, &t, &ity, span);
                    (cv, ity)
                } else {
                    (v, t)
                }
            } else {
                (v, t)
            };
            // Precision truncation applies only when the bitfield does not
            // fit in int (smaller bitfields promote to int precision).
            if w > 0 && !fits_int {
                self.bf_precision.insert(v, (w, signed_decl));
            }
            (v, t)
        } else {
            self.load_val(lv.addr, &lv.ty, span)
        }
    }

    pub(super) fn store_lvalue(&mut self, lv: &LValue, val: ValueId, val_ty: &Type, span: Span) {
        if let Some(bf) = &lv.bf {
            self.store_bitfield(lv.addr, val, val_ty, bf, span);
        } else {
            self.store_val(lv.addr, val, &lv.ty, span);
        }
    }

    pub(super) fn ptr_add_offset(&mut self, base: ValueId, off: i64, ptr_ty: Type, span: Span) -> ValueId {
        if off == 0 {
            return base;
        }
        let c = self.const_int(off as i128, self.long_ty(), span);
        self.emit(InstrKind::PtrAdd(base, c), ptr_ty, span)
    }

    // ---------- misc eval helpers ----------

    pub(super) fn scale_index(&mut self, v: ValueId, from_ty: &Type, elem_ty: &Type, span: Span) -> ValueId {
        let lt = self.long_ty();
        let vv = self.convert(v, from_ty, &lt, span);
        match size_of(elem_ty, &self.model, self.structs()) {
            Some(esz) => {
                if esz > 1 {
                    let c = self.const_int(esz as i128, lt.clone(), span);
                    self.emit(InstrKind::BinOp(BinOp::Mul, vv, c), lt, span)
                } else {
                    vv
                }
            }
            None => {
                // VLA row/parameter element: runtime stride from dimension expressions.
                match self.eval_runtime_size(elem_ty, span) {
                    Some(szval) => {
                        let s2 = self.convert(szval, &self.size_ty(), &lt, span);
                        self.emit(InstrKind::BinOp(BinOp::Mul, vv, s2), lt, span)
                    }
                    None => vv,
                }
            }
        }
    }

    pub(super) fn string_label(&mut self, bytes: &[u8], ty: &Type) -> String {
        if let Some(l) = self.string_pool.get(bytes) {
            return l.clone();
        }
        let name = format!(".L.str.{}", self.str_counter);
        self.str_counter += 1;
        self.string_pool.insert(bytes.to_vec(), name.clone());
        self.out.globals.push(IrGlobal {
            name: name.clone(),
            ty: ty.clone(),
            is_static: true,
            weak: false,
            common: false,
            is_thread_local: false,
            section: Some(".rodata.str1.1".to_string()),
            init: Some(IrConst::Bytes(bytes.to_vec())),
            alias: None,
            used: false,
            align_override: None,
        });
        name
    }

    pub(super) fn call_simple(&mut self, symbol: &str, args: Vec<ValueId>, ret_ty: Type, span: Span) -> ValueId {
        // Internal memcpy/memset helpers have fixed-arity libc prototypes;
        // keep them non-variadic so -mregparm=3 uses the register ABI.
        let callee_ty = Type::ptr(Type::func(ret_ty.clone(), vec![], false));
        let callee = self.const_global(symbol, 0, callee_ty, span);
        let sizes = vec![None; args.len()];
        self.emit(InstrKind::Call { callee, args, sizes, tail: false, chain: None }, ret_ty, span)
    }

    pub(super) fn emit_memcpy(&mut self, dst: ValueId, src: ValueId, size: i128, span: Span) {
        if size <= 0 {
            return;
        }
        // Inline small copies as load/store chunks (avoids lib calls in
        // freestanding/minimal links, matching GCC's small-size expansion).
        if size <= 64 {
            let mut off: i128 = 0;
            while off < size {
                let rem = size - off;
                let w: i128 = if rem >= 8 { 8 } else if rem >= 4 { 4 } else if rem >= 2 { 2 } else { 1 };
                let cty = Type::int((w * 8) as u32, false);
                let saddr = self.ptr_add_offset(src, off as i64, Type::ptr(Type::void()), span);
                let v = self.emit(InstrKind::Load { ptr: saddr }, cty.clone(), span);
                let daddr = self.ptr_add_offset(dst, off as i64, Type::ptr(Type::void()), span);
                self.store_val(daddr, v, &cty, span);
                off += w;
            }
            return;
        }
        let sz = self.const_int(size, self.size_ty(), span);
        let _ = self.call_simple("memcpy", vec![dst, src, sz], Type::ptr(Type::void()), span);
    }

    pub(super) fn emit_memset(&mut self, dst: ValueId, size: i128, span: Span) {
        if size <= 0 {
            return;
        }
        if size <= 64 {
            let mut off: i128 = 0;
            while off < size {
                let rem = size - off;
                let w: i128 = if rem >= 8 { 8 } else if rem >= 4 { 4 } else if rem >= 2 { 2 } else { 1 };
                let cty = Type::int((w * 8) as u32, false);
                let zero = self.const_int(0, cty.clone(), span);
                let daddr = self.ptr_add_offset(dst, off as i64, Type::ptr(Type::void()), span);
                self.store_val(daddr, zero, &cty, span);
                off += w;
            }
            return;
        }
        let zero = self.const_int(0, Type::int(32, true), span);
        let sz = self.const_int(size, self.size_ty(), span);
        let _ = self.call_simple("memset", vec![dst, zero, sz], Type::ptr(Type::void()), span);
    }

    pub(super) fn alloca_temp(&mut self, ty: &Type, span: Span) -> ValueId {
        self.emit(InstrKind::Alloca { count: None }, Type::ptr(ty.clone()), span)
    }

    pub(super) fn stmt_contains_vla(&self, s: &Stmt) -> bool {
        match &s.kind {
            StmtKind::Decl(d) => self.type_has_dynamic(&d.ty, 0),
            StmtKind::Compound(list) => list.iter().any(|x| self.stmt_contains_vla(x)),
            _ => {
                let mut found = false;
                each_sub_stmt(s, &mut |sub| {
                    if !found && self.stmt_contains_vla(sub) {
                        found = true;
                    }
                });
                found
            }
        }
    }

    pub(super) fn emit_save_rsp(&mut self, span: Span) -> ValueId {
        let slot = self.alloca_temp(&Type::int(64, false), span);
        self.emit(InstrKind::SaveRsp { slot }, Type::void(), span);
        self.vla_snaps.push(slot);
        slot
    }

    /// Restore rsp snapshots down to `depth` (pops them).
    pub(super) fn restore_snaps_to(&mut self, depth: usize, span: Span) {
        while self.vla_snaps.len() > depth {
            let slot = *self.vla_snaps.last().unwrap();
            self.emit(InstrKind::RestoreRsp { slot }, Type::void(), span);
            self.vla_snaps.pop();
        }
    }

    /// Restore all snapshots without popping (goto: target depth unknown).
    pub(super) fn emit_restore_all_snaps(&mut self, span: Span) {
        for i in (0..self.vla_snaps.len()).rev() {
            let slot = self.vla_snaps[i];
            self.emit(InstrKind::RestoreRsp { slot }, Type::void(), span);
        }
    }

    // ---------- binary ops on values ----------

    pub(super) fn binary_values(&mut self, op: BinOp, lv: ValueId, lt: &Type, rv: ValueId, rt: &Type, span: Span) -> (ValueId, Type) {
        let ltd = lt.decay();
        let rtd = rt.decay();
        let is_cmp = matches!(op, BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne);
        // pointer arithmetic
        if matches!(op, BinOp::Add | BinOp::Sub) {
            if ltd.is_pointer() && rtd.is_integer() {
                let elem = ltd.pointee().cloned().unwrap_or_else(Type::void);
                let scaled = self.scale_index(rv, &rtd, &elem, span);
                let scaled = if matches!(op, BinOp::Sub) {
                    let zero = self.const_int(0, self.long_ty(), span);
                    self.emit(InstrKind::BinOp(BinOp::Sub, zero, scaled), self.long_ty(), span)
                } else {
                    scaled
                };
                let r = self.emit(InstrKind::PtrAdd(lv, scaled), ltd.clone(), span);
                return (r, ltd);
            }
            if matches!(op, BinOp::Add) && rtd.is_pointer() && ltd.is_integer() {
                let elem = rtd.pointee().cloned().unwrap_or_else(Type::void);
                let scaled = self.scale_index(lv, &ltd, &elem, span);
                let r = self.emit(InstrKind::PtrAdd(rv, scaled), rtd.clone(), span);
                return (r, rtd);
            }
            if matches!(op, BinOp::Sub) && ltd.is_pointer() && rtd.is_pointer() {
                let lt64 = self.ptr_int_ty();
                let a = self.convert(lv, &ltd, &lt64, span);
                let b = self.convert(rv, &rtd, &lt64, span);
                let diff = self.emit(InstrKind::BinOp(BinOp::Sub, a, b), lt64.clone(), span);
                let elem = ltd.pointee().cloned().unwrap_or_else(Type::void);
                let esz = size_of(&elem, &self.model, self.structs()).unwrap_or(1);
                if esz > 1 {
                    let c = self.const_int(esz as i128, lt64.clone(), span);
                    let q = self.emit(InstrKind::BinOp(BinOp::Div, diff, c), lt64.clone(), span);
                    return (q, lt64);
                }
                return (diff, lt64);
            }
        }
        if matches!(op, BinOp::Shl | BinOp::Shr) {
            let prec = self.bf_precision.get(&lv).copied();
            let (lp, lpt) = self.promote(lv, &ltd, span);
            let (rp, _) = self.promote(rv, &rtd, span);
            let r = self.emit(InstrKind::BinOp(op, lp, rp), lpt.clone(), span);
            let r = match prec {
                Some((w, sgn)) => self.bf_truncate(r, &lpt, w, sgn, span),
                None => r,
            };
            return (r, lpt);
        }
        if is_cmp {
            let result_ty = Type::int(32, true);
            if ltd.is_float() || rtd.is_float() {
                let common = usual_arith_type(&ltd, &rtd, &self.model);
                let a = self.convert(lv, &ltd, &common, span);
                let b = self.convert(rv, &rtd, &common, span);
                let r = self.emit(InstrKind::BinOp(op, a, b), result_ty.clone(), span);
                return (r, result_ty);
            }
            if ltd.is_pointer() || rtd.is_pointer() {
                let ut = self.ptr_uint_ty();
                let a = self.convert(lv, &ltd, &ut, span);
                let b = self.convert(rv, &rtd, &ut, span);
                let r = self.emit(InstrKind::BinOp(op, a, b), result_ty.clone(), span);
                return (r, result_ty);
            }
            let common = usual_arith_type(&ltd, &rtd, &self.model);
            let a = self.convert(lv, &ltd, &common, span);
            let b = self.convert(rv, &rtd, &common, span);
            let r = self.emit(InstrKind::BinOp(op, a, b), result_ty.clone(), span);
            return (r, result_ty);
        }
        // arithmetic / bitwise
        if ltd.is_float() || rtd.is_float() {
            let common = usual_arith_type(&ltd, &rtd, &self.model);
            let a = self.convert(lv, &ltd, &common, span);
            let b = self.convert(rv, &rtd, &common, span);
            let r = self.emit(InstrKind::BinOp(op, a, b), common.clone(), span);
            return (r, common);
        }
        if ltd.is_pointer() || rtd.is_pointer() {
            // pointer + pointer etc: bitcast int ops on pointer values
            let a = self.convert(lv, &ltd, &ltd, span);
            let b = self.convert(rv, &rtd, &rtd, span);
            let _ = (a, b);
            let r = self.emit(InstrKind::BinOp(op, lv, rv), ltd.clone(), span);
            return (r, ltd);
        }
        let common = usual_arith_type(&ltd, &rtd, &self.model);
        let a = self.convert(lv, &ltd, &common, span);
        let b = self.convert(rv, &rtd, &common, span);
        let r = self.emit(InstrKind::BinOp(op, a, b), common.clone(), span);
        // GCC bitfield precision: reduce the result to the widest bitfield
        // operand width (loads are already masked to their own widths).
        let lp = self.bf_precision.get(&lv).copied();
        let rp = self.bf_precision.get(&rv).copied();
        let prec = match (lp, rp) {
            (Some((lw, ls)), Some((rw, rs))) => {
                if lw >= rw { Some((lw, ls)) } else { Some((rw, rs)) }
            }
            (a, None) => a,
            (None, b) => b,
        };
        let r = match prec {
            Some((w, sgn)) => self.bf_truncate(r, &common, w, sgn, span),
            None => r,
        };
        (r, common)
    }

}

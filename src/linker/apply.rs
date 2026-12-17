use super::*;

impl Linker {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_aarch64(&mut self, oid: usize, sec: usize, off: u64, ty: u32, symi: usize, a: i64, _id: &SymId, _cls: &SymClass, out_idx: usize, pos: u64, p: u64, r: &Resolved) -> Result<(), String> {
        let _ = (off, sec);
        let s = r.addr as i128;
        let aa = a as i128;
        let pp = p as i128;
        let target = s + aa;
        let trunc = |lk: &Self| lk.err_trunc(ty, oid, symi);
        match ty {
            0 => Ok(()),
            257 => self.w_at(out_idx, pos, target as u64, 8),
            258 => {
                if target < i32::MIN as i128 || target > u32::MAX as i128 {
                    return Err(trunc(self));
                }
                self.w_at(out_idx, pos, target as u64, 4)
            }
            259 => {
                if target < i16::MIN as i128 || target > u16::MAX as i128 {
                    return Err(trunc(self));
                }
                self.w_at(out_idx, pos, target as u64, 2)
            }
            260 => self.w_at(out_idx, pos, (target - pp) as u64, 8),
            261 => {
                let v = target - pp;
                if v < i32::MIN as i128 || v > u32::MAX as i128 {
                    return Err(trunc(self));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            262 => {
                let v = target - pp;
                if v < i16::MIN as i128 || v > u16::MAX as i128 {
                    return Err(trunc(self));
                }
                self.w_at(out_idx, pos, v as u64, 2)
            }
            263..=269 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let shift = match ty {
                    263 | 264 => 0,
                    265 | 266 => 16,
                    267 | 268 => 32,
                    _ => 48,
                };
                if !matches!(ty, 264 | 266 | 268 | 269) && target >= 0 && target >= (1i128 << (shift + 16)) {
                    return Err(trunc(self));
                }
                let imm = ((target >> shift) & 0xffff) as u32;
                let w = (insn & !(0xffffu32 << 5)) | (imm << 5);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            273 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                if v % 4 != 0 || v < -(1i128 << 20) || v >= (1i128 << 20) {
                    return Err(trunc(self));
                }
                let imm = (((v >> 2) as i64) as u32) & 0x7ffff;
                let w = (insn & !(0x7ffffu32 << 5)) | (imm << 5);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            274 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                if v < -(1i128 << 20) || v >= (1i128 << 20) {
                    return Err(trunc(self));
                }
                let imm = ((v as i64) as u32) & 0x1fffff;
                let w = (insn & !0x60ff_ffe0u32) | ((imm & 3) << 29) | (((imm >> 2) & 0x7ffff) << 5);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            275 | 276 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let pages = ((target & !0xfff_i128) - (pp & !0xfff_i128)) >> 12;
                if pages < -(1i128 << 20) || pages >= (1i128 << 20) {
                    return Err(trunc(self));
                }
                let imm = ((pages as i64) as u32) & 0x1fffff;
                let w = (insn & !0x60ff_ffe0u32) | ((imm & 3) << 29) | (((imm >> 2) & 0x7ffff) << 5);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            277 | 278 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let imm12 = (target as u64 & 0xfff) as u32;
                let w = (insn & !(0xfffu32 << 10)) | (imm12 << 10);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            284 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let imm12 = ((target as u64 >> 1) & 0xfff) as u32;
                let w = (insn & !(0xfffu32 << 10)) | (imm12 << 10);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            285 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let imm12 = ((target as u64 >> 2) & 0xfff) as u32;
                let w = (insn & !(0xfffu32 << 10)) | (imm12 << 10);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            286 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let imm12 = ((target as u64 >> 3) & 0xfff) as u32;
                let w = (insn & !(0xfffu32 << 10)) | (imm12 << 10);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            299 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let imm12 = ((target as u64 >> 4) & 0xfff) as u32;
                let w = (insn & !(0xfffu32 << 10)) | (imm12 << 10);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            279 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                if v % 4 != 0 || v < -(1i128 << 15) || v >= (1i128 << 15) {
                    return Err(trunc(self));
                }
                let imm = (((v >> 2) as i64) as u32) & 0x3fff;
                let w = (insn & !(0x3fffu32 << 5)) | (imm << 5);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            280 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                if v % 4 != 0 || v < -(1i128 << 20) || v >= (1i128 << 20) {
                    return Err(trunc(self));
                }
                let imm = (((v >> 2) as i64) as u32) & 0x7ffff;
                let w = (insn & !(0x7ffffu32 << 5)) | (imm << 5);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            282 | 283 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                if v % 4 != 0 || v < -(1i128 << 27) || v >= (1i128 << 27) {
                    return Err(trunc(self));
                }
                let imm26 = (((v >> 2) as i64) as u32) & 0x3ffffff;
                let w = (insn & 0xfc00_0000) | imm26;
                self.w_at(out_idx, pos, w as u64, 4)
            }
            _ => Err(format!(
                "unsupported AArch64 relocation type {} against symbol `{}`",
                ty,
                self.sym(oid, symi).map(|x| x.name.clone()).unwrap_or_default()
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_riscv64(&mut self, oid: usize, sec: usize, off: u64, ty: u32, symi: usize, a: i64, _id: &SymId, _cls: &SymClass, out_idx: usize, pos: u64, p: u64, r: &Resolved, pcrel_hi: &HashMap<u64, u64>) -> Result<(), String> {
        let _ = (off, sec);
        let s = r.addr as i128;
        let aa = a as i128;
        let pp = p as i128;
        let target = s + aa;
        let trunc = |lk: &Self| lk.err_trunc(ty, oid, symi);
        match ty {
            0 | 51 => Ok(()),
            1 => {
                if target < i32::MIN as i128 || target > u32::MAX as i128 {
                    return Err(trunc(self));
                }
                self.w_at(out_idx, pos, target as u64, 4)
            }
            2 => self.w_at(out_idx, pos, target as u64, 8),
            16 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                if v % 2 != 0 || v < -4096 || v > 4094 {
                    return Err(trunc(self));
                }
                let imm = v as i64;
                let w = (insn & !0xfe00_0f80u32)
                    | ((((imm >> 12) & 1) as u32) << 31)
                    | ((((imm >> 5) & 0x3f) as u32) << 25)
                    | ((((imm >> 1) & 0xf) as u32) << 8)
                    | ((((imm >> 11) & 1) as u32) << 7);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            17 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                if v % 2 != 0 || v < -(1i128 << 20) || v >= (1i128 << 20) {
                    return Err(trunc(self));
                }
                let imm = v as i64;
                let w = (insn & 0xfff)
                    | ((((imm >> 20) & 1) as u32) << 31)
                    | ((((imm >> 1) & 0x3ff) as u32) << 21)
                    | ((((imm >> 11) & 1) as u32) << 20)
                    | ((((imm >> 12) & 0xff) as u32) << 12);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            18 | 19 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let insn2 = self.read_u32_at(out_idx, pos + 4)?;
                let v = target - pp;
                let hi = (v + 0x800) >> 12;
                if hi < -(1i128 << 19) || hi >= (1i128 << 19) {
                    return Err(trunc(self));
                }
                let lo = v - (hi << 12);
                let w1 = (insn & 0xfff) | ((((hi as i64) as u32) & 0xfffff) << 12);
                let w2 = (insn2 & 0xfffff) | ((((lo as i64) as u32) & 0xfff) << 20);
                self.w_at(out_idx, pos, w1 as u64, 4)?;
                self.w_at(out_idx, pos + 4, w2 as u64, 4)
            }
            23 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let v = target - pp;
                let hi = (v + 0x800) >> 12;
                if hi < -(1i128 << 19) || hi >= (1i128 << 19) {
                    return Err(trunc(self));
                }
                let w = (insn & 0xfff) | ((((hi as i64) as u32) & 0xfffff) << 12);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            24 | 25 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let sym_addr = r.addr;
                let target_hi = match pcrel_hi.get(&sym_addr) {
                    Some(&t) => t,
                    None => {
                        return Err(format!(
                            "unpaired RISC-V R_RISCV_PCREL_LO12 relocation against `{}`",
                            self.sym(oid, symi).map(|x| x.name.clone()).unwrap_or_default()
                        ))
                    }
                };
                let delta = target_hi as i128 - sym_addr as i128;
                let hi = (delta + 0x800) >> 12;
                let lo = (delta - (hi << 12)) as i64;
                if lo < -2048 || lo > 2047 {
                    return Err(trunc(self));
                }
                let lo_u = (lo as u32) & 0xfff;
                let w = if ty == 24 {
                    (insn & 0xfffff) | (lo_u << 20)
                } else {
                    (insn & !0xfe00_0f80u32)
                        | ((((lo_u >> 5) & 0x7f) as u32) << 25)
                        | (((lo_u & 0x1f) as u32) << 7)
                };
                self.w_at(out_idx, pos, w as u64, 4)
            }
            26 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let hi = (target + 0x800) >> 12;
                if hi < -(1i128 << 19) || hi >= (1i128 << 19) {
                    return Err(trunc(self));
                }
                let w = (insn & 0xfff) | ((((hi as i64) as u32) & 0xfffff) << 12);
                self.w_at(out_idx, pos, w as u64, 4)
            }
            27 | 28 => {
                let insn = self.read_u32_at(out_idx, pos)?;
                let lo = (target as u64 & 0xfff) as u32;
                let w = if ty == 27 {
                    (insn & 0xfffff) | (lo << 20)
                } else {
                    (insn & !0xfe00_0f80u32)
                        | ((((lo >> 5) & 0x7f) as u32) << 25)
                        | (((lo & 0x1f) as u32) << 7)
                };
                self.w_at(out_idx, pos, w as u64, 4)
            }
            33..=40 => {
                let width = match ty {
                    33 | 37 => 1usize,
                    34 | 38 => 2,
                    35 | 39 => 4,
                    _ => 8,
                };
                let o = pos as usize;
                if o + width > self.out_secs[out_idx].data.len() {
                    return Err(format!("relocation out of range in section `{}`", self.out_secs[out_idx].name));
                }
                let mut cur: u64 = 0;
                for i in 0..width {
                    cur |= (self.out_secs[out_idx].data[o + i] as u64) << (8 * i);
                }
                let v = if ty <= 36 {
                    cur.wrapping_add(target as u64)
                } else {
                    cur.wrapping_sub(target as u64)
                };
                self.w_at(out_idx, pos, v, width)
            }
            57 => {
                let v = target - pp;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(trunc(self));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            _ => Err(format!(
                "unsupported RISC-V relocation type {} against symbol `{}`",
                ty,
                self.sym(oid, symi).map(|x| x.name.clone()).unwrap_or_default()
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_x64(&mut self, oid: usize, sec: usize, off: u64, ty: u32, symi: usize, a: i64, id: &SymId, cls: &SymClass, out_idx: usize, pos: u64, p: u64, r: &Resolved) -> Result<(), String> {
        let _ = (off, sec);
        let s = r.addr as i128;
        let aa = a as i128;
        let pp = p as i128;
        let tls_off = r.tls_off.unwrap_or(0) as i128;
        let tls_total = self.tls_total as i128;
        let got_base = self.got_base() as i128;
        let is_section = matches!(id, SymId::Section(..));
        let plt_of = |lk: &Self| -> Option<u64> {
            lk.plt_map.get(id).map(|&i| lk.plt_addr() + 16 * (i as u64 + 1))
        };
        match ty {
            0 | 35 => Ok(()),
            1 | 38 => {
                let v: i128 = if cls.external_dyn && !cls.copy && self.et_dyn {
                    aa
                } else {
                    s + aa
                };
                self.w_at(out_idx, pos, v as u64, 8)
            }
            2 => {
                let v: i128 = if cls.external_dyn && !cls.copy && cls.ty == STT_FUNC || (cls.external_dyn && !cls.copy && cls.ty == STT_GNU_IFUNC) {
                    match plt_of(self) {
                        Some(pl) => pl as i128 + aa - pp,
                        None => s + aa - pp,
                    }
                } else {
                    s + aa - pp
                };
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            3 => {
                let e = self.got_entry_addr(id, GotKind::Normal, a).unwrap_or(0) as i128;
                self.w_at(out_idx, pos, (e + aa) as u64, 4)
            }
            4 => {
                let v: i128 = match plt_of(self) {
                    Some(pl) => pl as i128 + aa - pp,
                    None => s + aa - pp,
                };
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            9 | 41 | 42 => {
                let e = self.got_entry_addr(id, GotKind::Normal, a).unwrap_or(0) as i128;
                let v = if is_section { e - pp } else { e + aa - pp };
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            10 => {
                let base = if cls.external_dyn && !cls.copy && !self.et_dyn && (cls.ty == STT_FUNC || cls.ty == STT_GNU_IFUNC) {
                    plt_of(self).map(|pl| pl as i128).unwrap_or(s)
                } else { s };
                let v = base + aa;
                if v < 0 || v > u32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            11 => {
                let base = if cls.external_dyn && !cls.copy && !self.et_dyn && (cls.ty == STT_FUNC || cls.ty == STT_GNU_IFUNC) {
                    plt_of(self).map(|pl| pl as i128).unwrap_or(s)
                } else { s };
                let v = base + aa;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            12 => self.w_at(out_idx, pos, (s + aa) as u64, 2),
            13 => self.w_at(out_idx, pos, (s + aa - pp) as u64, 2),
            14 => self.w_at(out_idx, pos, (s + aa) as u64, 1),
            15 => self.w_at(out_idx, pos, (s + aa - pp) as u64, 1),
            16 => {
                let v: i128 = if self.et_dyn { 0 } else { 1 };
                self.w_at(out_idx, pos, v as u64, 8)
            }
            17 => {
                let v: i128 = if self.et_dyn { 0 } else { tls_off + aa };
                self.w_at(out_idx, pos, v as u64, 8)
            }
            18 => {
                let v: i128 = if self.et_dyn { 0 } else { tls_off - tls_total + aa };
                self.w_at(out_idx, pos, v as u64, 8)
            }
            19 => {
                let first = self.gd_map.get(&(id.clone(), false)).cloned().unwrap_or(0);
                let e = self.loc_addr(&DynLoc::Got(first)) as i128;
                let v = e + aa - pp;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            20 => {
                let first = self.gd_map.get(&(id.clone(), true)).cloned().unwrap_or(0);
                let e = self.loc_addr(&DynLoc::Got(first)) as i128;
                let v = e + aa - pp;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            21 => self.w_at(out_idx, pos, (tls_off + aa) as u64, 4),
            22 => {
                let e = self.got_entry_addr(id, GotKind::TlsIe, a).unwrap_or(0) as i128;
                let v = if is_section { e - pp } else { e + aa - pp };
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            23 => {
                let v = tls_off - tls_total + aa;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            24 => self.w_at(out_idx, pos, (s + aa - pp) as u64, 8),
            25 => self.w_at(out_idx, pos, (s + aa - got_base) as u64, 8),
            26 => {
                let v = got_base + aa - pp;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            27 => {
                let e = self.got_entry_addr(id, GotKind::Normal, a).unwrap_or(0) as i128;
                let v = if is_section { e } else { e + aa };
                self.w_at(out_idx, pos, v as u64, 8)
            }
            28 => {
                let e = self.got_entry_addr(id, GotKind::Normal, a).unwrap_or(0) as i128;
                let v = if is_section { e - pp } else { e + aa - pp };
                self.w_at(out_idx, pos, v as u64, 8)
            }
            29 => self.w_at(out_idx, pos, (got_base + aa - pp) as u64, 8),
            30 => {
                let slot = match self.plt_map.get(id) {
                    Some(&i) => self.gotplt_addr() + (3 + i as u64) * 8,
                    None => 0,
                } as i128;
                self.w_at(out_idx, pos, (slot + aa) as u64, 8)
            }
            32 => self.w_at(out_idx, pos, (r.size as i128 + aa) as u64, 4),
            33 => self.w_at(out_idx, pos, (r.size as i128 + aa) as u64, 8),
            34 => {
                let first = self.desc_map.get(id).cloned().unwrap_or(0);
                let e = self.loc_addr(&DynLoc::Got(first)) as i128;
                let v = e + aa - pp;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            36 => {
                if self.et_dyn {
                    self.w_at(out_idx, pos, 0, 8)?;
                    self.w_at(out_idx, pos + 8, 0, 8)
                } else {
                    Err("TLS descriptor relocation in static executable is unsupported".to_string())
                }
            }
            37 => self.w_at(out_idx, pos, (s + aa) as u64, 8),
            _ => Err(format!("unsupported relocation type {} against symbol `{}`", ty, self.sym(oid, symi).map(|x| x.name.clone()).unwrap_or_default())),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_i386(&mut self, oid: usize, sec: usize, off: u64, ty: u32, symi: usize, a: i64, id: &SymId, cls: &SymClass, out_idx: usize, pos: u64, p: u64, r: &Resolved) -> Result<(), String> {
        let _ = (off, sec);
        let s = r.addr as i128;
        let aa = a as i128;
        let pp = p as i128;
        let tls_off = r.tls_off.unwrap_or(0) as i128;
        let tls_total = self.tls_total as i128;
        let got_base = self.got_base() as i128;
        let is_section = matches!(id, SymId::Section(..));
        let plt_of = |lk: &Self| -> Option<u64> { lk.plt_map.get(id).map(|&i| lk.plt_addr() + 16 * (i as u64 + 1)) };
        let chk32 = |v: i128, lk: &Self| -> Result<(), String> {
            if v < i32::MIN as i128 || v > u32::MAX as i128 {
                Err(lk.err_trunc(ty, oid, symi))
            } else {
                Ok(())
            }
        };
        match ty {
            0 | 25 | 26 | 27 | 29 | 30 | 31 | 40 => Ok(()),
            1 => {
                let v: i128 = if cls.external_dyn && !cls.copy && self.et_dyn {
                    aa
                } else {
                    s + aa
                };
                chk32(v, self)?;
                self.w_at(out_idx, pos, v as u64, 4)
            }
            2 => {
                let v: i128 = match plt_of(self) {
                    Some(pl) if cls.external_dyn && !cls.copy => pl as i128 + aa - pp,
                    _ => s + aa - pp,
                };
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            3 | 43 => {
                let e = self.got_entry_addr(id, GotKind::Normal, a).unwrap_or(0) as i128;
                let v = if is_section { e - got_base } else { e - got_base + aa };
                self.w_at(out_idx, pos, v as u64, 4)
            }
            4 => {
                let v: i128 = match plt_of(self) {
                    Some(pl) => pl as i128 + aa - pp,
                    None => s + aa - pp,
                };
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            9 => self.w_at(out_idx, pos, (s + aa - got_base) as u64, 4),
            10 => {
                let v = got_base + aa - pp;
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            11 => {
                let v: i128 = match plt_of(self) {
                    Some(pl) => pl as i128 + aa,
                    None => s + aa,
                };
                self.w_at(out_idx, pos, v as u64, 4)
            }
            14 => self.w_at(out_idx, pos, (tls_off - tls_total + aa) as u64, 4),
            15 | 33 => {
                let e = self.got_entry_addr(id, GotKind::TlsIe, a).unwrap_or(0) as i128;
                let v = if is_section { e - pp } else { e + aa - pp };
                if v < i32::MIN as i128 || v > i32::MAX as i128 {
                    return Err(self.err_trunc(ty, oid, symi));
                }
                self.w_at(out_idx, pos, v as u64, 4)
            }
            16 => {
                let e = self.got_entry_addr(id, GotKind::TlsIe, a).unwrap_or(0) as i128;
                let v = if is_section { e - got_base } else { e - got_base + aa };
                self.w_at(out_idx, pos, v as u64, 4)
            }
            17 => self.w_at(out_idx, pos, (tls_off - tls_total + aa) as u64, 4),
            18 | 24 => {
                let first = self.gd_map.get(&(id.clone(), false)).cloned().unwrap_or(0);
                let e = self.loc_addr(&DynLoc::Got(first)) as i128;
                self.w_at(out_idx, pos, (e - got_base + aa) as u64, 4)
            }
            19 | 28 => {
                let first = self.gd_map.get(&(id.clone(), true)).cloned().unwrap_or(0);
                let e = self.loc_addr(&DynLoc::Got(first)) as i128;
                self.w_at(out_idx, pos, (e - got_base + aa) as u64, 4)
            }
            20 => self.w_at(out_idx, pos, (s + aa) as u64, 2),
            21 => self.w_at(out_idx, pos, (s + aa - pp) as u64, 2),
            22 => self.w_at(out_idx, pos, (s + aa) as u64, 1),
            23 => self.w_at(out_idx, pos, (s + aa - pp) as u64, 1),
            32 => self.w_at(out_idx, pos, (tls_off + aa) as u64, 4),
            34 => self.w_at(out_idx, pos, (tls_total - tls_off - aa) as u64, 4),
            35 => {
                let v: i128 = if self.et_dyn { 0 } else { 1 };
                self.w_at(out_idx, pos, v as u64, 4)
            }
            36 => {
                let v: i128 = if self.et_dyn {
                    if cls.external_dyn || self.exported_dyn(id) {
                        aa
                    } else {
                        tls_off + aa
                    }
                } else {
                    tls_off + aa
                };
                self.w_at(out_idx, pos, v as u64, 4)
            }
            37 => {
                let v: i128 = if self.et_dyn {
                    if cls.external_dyn || self.exported_dyn(id) {
                        aa
                    } else {
                        tls_off + aa
                    }
                } else {
                    tls_total - tls_off - aa
                };
                self.w_at(out_idx, pos, v as u64, 4)
            }
            38 => self.w_at(out_idx, pos, (r.size as i128 + aa) as u64, 4),
            39 => {
                let first = self.desc_map.get(id).cloned().unwrap_or(0);
                let e = self.loc_addr(&DynLoc::Got(first)) as i128;
                self.w_at(out_idx, pos, (e - got_base + aa) as u64, 4)
            }
            41 => {
                if self.et_dyn {
                    self.w_at(out_idx, pos, 0, 4)?;
                    self.w_at(out_idx, pos + 4, 0, 4)
                } else {
                    Err("TLS descriptor relocation in static executable is unsupported".to_string())
                }
            }
            42 => self.w_at(out_idx, pos, (s + aa) as u64, 4),
            _ => Err(format!("unsupported relocation type {} against symbol `{}`", ty, self.sym(oid, symi).map(|x| x.name.clone()).unwrap_or_default())),
        }
    }

    pub(super) fn patch_got(&mut self) -> Result<(), String> {
        let got_idx = match self.kind_index(SecKind::Got) {
            Some(i) => i,
            None => return Ok(()),
        };
        let word = if self.is64 { 8 } else { 4 };
        let entries = self.got_entries.clone();
        for (i, e) in entries.iter().enumerate() {
            let cls = self.class_of(&e.id);
            let r = self.resolve_id(&e.id);
            let tls_off = r.tls_off.unwrap_or(0) as i128;
            let content: i128 = match e.kind {
                GotKind::Normal => {
                    if cls.external_dyn && !cls.copy {
                        0
                    } else if cls.ifunc_local {
                        if self.is64 && self.dynamic_out {
                            0
                        } else {
                            r.addr as i128 + e.addend as i128
                        }
                    } else {
                        r.addr as i128 + e.addend as i128
                    }
                }
                GotKind::TlsIe => {
                    if cls.external_dyn {
                        e.addend as i128
                    } else if self.shared_out {
                        if self.exported_dyn(&e.id) {
                            e.addend as i128
                        } else {
                            tls_off + e.addend as i128
                        }
                    } else {
                        tls_off - self.tls_total as i128 + e.addend as i128
                    }
                }
                GotKind::GdMod | GotKind::LdMod => {
                    if self.et_dyn {
                        0
                    } else {
                        1
                    }
                }
                GotKind::GdOff => {
                    if self.et_dyn {
                        if !self.is64 {
                            if cls.external_dyn || self.exported_dyn(&e.id) {
                                e.addend as i128
                            } else {
                                tls_off + e.addend as i128
                            }
                        } else {
                            0
                        }
                    } else {
                        tls_off + e.addend as i128
                    }
                }
                GotKind::LdOff | GotKind::DescFirst | GotKind::DescSecond => 0,
            };
            self.w_at(got_idx, (i as u64) * word, content as u64, word as usize)?;
        }
        Ok(())
    }

    pub(super) fn patch_plt(&mut self) -> Result<(), String> {
        // GOT.PL T slots for ifunc (static / i386 implicit addend).
        if let Some(gp) = self.kind_index(SecKind::GotPlt) {
            let word = if self.is64 { 8 } else { 4 };
            // GOT[0] holds the .dynamic address in the file (GNU ld does this).
            if self.dynamic_out {
                let daddr = self.sec_addr(SecKind::Dynamic);
                self.w_at(gp, 0, daddr, word as usize)?;
            }
            if !self.is64 && self.dynamic_out {
                // i386: GOT[1] initially points at PLT0's push instruction.
                let plt0_push = self.plt_addr() + 6;
                self.w_at(gp, word, plt0_push, word as usize)?;
            }
            let entries = self.plt_entries.clone();
            let plt_base = self.plt_addr();
            for (i, e) in entries.iter().enumerate() {
                let mut content: u64 = 0;
                if e.ifunc && (!self.dynamic_out || !self.is64) {
                    content = self.resolve_id(&e.id).addr;
                } else if self.dynamic_out {
                    // Lazy JUMP_SLOT: file content points at this stub's
                    // push-index instruction (stub+6); the loader adds the
                    // load base. First call lands there, pushes the index,
                    // and jumps to PLT0.
                    content = plt_base + 16 * (i as u64 + 1) + 6;
                }
                self.w_at(gp, (3 + i as u64) * word, content, word as usize)?;
            }
        }
        let plt_idx = match self.kind_index(SecKind::Plt) {
            Some(i) => i,
            None => return Ok(()),
        };
        let plt_addr = self.plt_addr();
        let gotplt = self.gotplt_addr();
        if self.is64 {
            // PLT0: push GOT[1]; jmp *GOT[2]; nop
            let mut b = vec![0u8; 16];
            b[0] = 0xff;
            b[1] = 0x35;
            let d1 = (gotplt + 8).wrapping_sub(plt_addr + 6) as u32;
            b[2..6].copy_from_slice(&d1.to_le_bytes());
            b[6] = 0xff;
            b[7] = 0x25;
            let d2 = (gotplt + 16).wrapping_sub(plt_addr + 12) as u32;
            b[8..12].copy_from_slice(&d2.to_le_bytes());
            b[12] = 0x66;
            b[13] = 0x90;
            b[14] = 0x66;
            b[15] = 0x90;
            self.write_field(plt_idx, 0, &b)?;
            let n = self.plt_entries.len();
            for i in 0..n {
                let stub = plt_addr + 16 * (i as u64 + 1);
                let slot = gotplt + (3 + i as u64) * 8;
                let mut s = vec![0u8; 16];
                s[0] = 0xff;
                s[1] = 0x25;
                let d = slot.wrapping_sub(stub + 6) as u32;
                s[2..6].copy_from_slice(&d.to_le_bytes());
                s[6] = 0x68;
                s[7..11].copy_from_slice(&(i as u32).to_le_bytes());
                s[11] = 0xe9;
                let rel = (plt_addr as i128 - (stub as i128 + 16)) as u32;
                s[12..16].copy_from_slice(&rel.to_le_bytes());
                self.write_field(plt_idx, 16 * (i as u64 + 1), &s)?;
            }
        } else {
            // PLT0: jmp *GOT[1]; push $0; jmp *GOT[2]
            let mut b = vec![0u8; 16];
            b[0] = 0xff;
            b[1] = 0x25;
            b[2..6].copy_from_slice(&((gotplt + 4) as u32).to_le_bytes());
            b[6] = 0x6a;
            b[7] = 0x00;
            b[8] = 0xff;
            b[9] = 0x25;
            b[10..14].copy_from_slice(&((gotplt + 8) as u32).to_le_bytes());
            b[14] = 0x90;
            b[15] = 0x90;
            self.write_field(plt_idx, 0, &b)?;
            let n = self.plt_entries.len();
            for i in 0..n {
                let stub = plt_addr + 16 * (i as u64 + 1);
                let slot = gotplt + (3 + i as u64) * 4;
                let mut s = vec![0u8; 16];
                s[0] = 0xff;
                s[1] = 0x25;
                s[2..6].copy_from_slice(&(slot as u32).to_le_bytes());
                s[6] = 0x68;
                s[7..11].copy_from_slice(&(i as u32).to_le_bytes());
                s[11] = 0xe9;
                let rel = (plt_addr as i128 - (stub as i128 + 16)) as u32;
                s[12..16].copy_from_slice(&rel.to_le_bytes());
                self.write_field(plt_idx, 16 * (i as u64 + 1), &s)?;
            }
        }
        Ok(())
    }

}

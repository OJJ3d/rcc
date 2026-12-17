use super::*;

impl Linker {
    pub(super) fn reloc_items(&self) -> Vec<(usize, usize, u64, u32, usize, i64)> {
        // (oid, target sec vec, offset, ty, symi, addend)
        // For REL relocations the parser reports addend 0; the real addend
        // lives in the target field. Extract it (sign-extended, width by type).
        fn field_addend(data: &[u8], off: u64, width: usize) -> i64 {
            let o = off as usize;
            if o + width > data.len() || width == 0 {
                return 0;
            }
            let mut v: u64 = 0;
            for i in 0..width {
                v |= (data[o + i] as u64) << (8 * i);
            }
            match width {
                1 => (v as u8 as i8) as i64,
                2 => (v as u16 as i16) as i64,
                4 => (v as u32 as i32) as i64,
                _ => v as i64,
            }
        }
        let mut v = Vec::new();
        for oid in 0..self.objs.len() {
            let o = &self.objs[oid];
            for r in &o.ef.relocs {
                if let Some(sec) = map_sec(o.bias, o.ef.sections.len(), r.section) {
                    if self.sec_map.contains_key(&(oid, sec)) {
                        let eff_a = if r.rela {
                            r.addend
                        } else {
                            let width = if o.ef.is64 {
                                match r.ty {
                                    1 | 24 => 8,
                                    12 | 13 => 2,
                                    14 | 15 => 1,
                                    _ => 4,
                                }
                            } else {
                                match r.ty {
                                    20 | 21 => 2,
                                    22 | 23 => 1,
                                    _ => 4,
                                }
                            };
                            field_addend(&o.ef.sections[sec].data, r.offset, width)
                        };
                        v.push((oid, sec, r.offset, r.ty, r.sym, eff_a));
                    }
                }
            }
        }
        v
    }

    pub(super) fn scan_relocs(&mut self) {
        let items = self.reloc_items();
        // Pre-pass: COPY allocations (non-PIE dynamic exec, data symbols).
        if self.dynamic_out && !self.et_dyn {
            for itm in &items {
                let (oid, sec, _off, ty, symi, _a) = *itm;
                let _ = sec;
                let id = self.derive_sym_id(oid, symi);
                if let SymId::Global(name) = &id {
                    let is_absdata = if self.is64 {
                        matches!(ty, 1 | 10 | 11 | 2)
                    } else {
                        matches!(ty, 1 | 2)
                    };
                    if !is_absdata {
                        continue;
                    }
                    if let Some(GKind::Shared { sym, .. }) = self.globals.get(name).cloned() {
                        if sym.ty() != STT_FUNC && sym.ty() != STT_GNU_IFUNC {
                            let n = name.clone();
                            self.alloc_copy(&n);
                        }
                    }
                }
            }
        }

        for itm in &items {
            let (oid, sec, off, ty, symi, addend) = *itm;
            let id = self.derive_sym_id(oid, symi);
            let cls = self.class_of(&id);
            if !self.is64 {
                if matches!(ty, 3 | 43 | 9 | 10 | 15 | 16 | 18 | 19 | 24 | 28 | 33 | 39) {
                    self.need_got_base = true;
                }
            } else if self.machine == EM_X86_64 && matches!(ty, 25 | 26 | 29) {
                self.need_got_base = true;
            }
            if let SymId::Global(n) = &id {
                if n == "_GLOBAL_OFFSET_TABLE_" {
                    self.got_table_ref = true;
                    self.need_got_base = true;
                }
            }
            if self.dynamic_out {
                if let SymId::Global(n) = &id {
                    let n = n.clone();
                    let ext = matches!(self.globals.get(&n), Some(GKind::Shared { .. }) | Some(GKind::Undef { .. }));
                    if ext {
                        self.register_dyn(&n);
                    }
                }
            }
            let field_writable = {
                let (_, _) = (oid, sec);
                match self.sec_map.get(&(oid, sec)) {
                    Some(&(oi, _)) => self.out_secs[oi].flags & SHF_WRITE != 0,
                    None => false,
                }
            };
            if self.machine == EM_AARCH64 {
                self.scan_aarch64(oid, sec, off, ty, symi, addend, &id, &cls, field_writable);
            } else if self.machine == EM_RISCV {
                self.scan_riscv64(oid, sec, off, ty, symi, addend, &id, &cls, field_writable);
            } else if self.is64 {
                self.scan_x64(oid, sec, off, ty, symi, addend, &id, &cls, field_writable);
            } else {
                self.scan_i386(oid, sec, off, ty, symi, addend, &id, &cls, field_writable);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn scan_aarch64(&mut self, oid: usize, sec: usize, _off: u64, ty: u32, symi: usize, _a: i64, _id: &SymId, _cls: &SymClass, _field_writable: bool) {
        if self.dynamic_out {
            self.scan_error("dynamic linking for AArch64 is not implemented yet".to_string());
            return;
        }
        match ty {
            0 | 257..=272 | 273..=280 | 282..=286 | 299 => {}
            _ => self.scan_error_ctx(ty, oid, sec, symi),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn scan_riscv64(&mut self, oid: usize, sec: usize, _off: u64, ty: u32, symi: usize, _a: i64, _id: &SymId, _cls: &SymClass, _field_writable: bool) {
        if self.dynamic_out {
            self.scan_error("dynamic linking for RISC-V is not implemented yet".to_string());
            return;
        }
        match ty {
            0 | 1 | 2 | 16..=19 | 23..=28 | 33..=40 | 51 | 57 => {}
            _ => self.scan_error_ctx(ty, oid, sec, symi),
        }
    }

    pub(super) fn abs_scan(&mut self, _oid: usize, _sec: usize, _off: u64, ty: u32, a: i64, id: &SymId, cls: &SymClass, field_writable: bool, loc: DynLoc) {
        if cls.copy {
            return;
        }
        if cls.external_dyn {
            if self.et_dyn {
                if ty == 1 {
                    if let SymId::Global(n) = id {
                        let n = n.clone();
                        self.register_dyn(&n);
                        self.push_dyn(loc.clone(), 1, SymExpr::Dyn(n), AddExpr::Const(a), false);
                    }
                } else {
                    self.scan_error(format!("unsupported absolute relocation type {} against dynamic symbol", ty));
                }
            } else if self.dynamic_out {
                // Non-PIE dynamic exec: COPY for data (pre-allocated), PLT addr
                // for funcs -- except R_X86_64_64 against a function (e.g.
                // function-pointer initializers), which GNU ld emits as a
                // dynamic R_X86_64_64 so ld.so fills in the libc address.
                if (cls.ty == STT_FUNC || cls.ty == STT_GNU_IFUNC) && ty == 1 {
                    if let SymId::Global(n) = id {
                        let n = n.clone();
                        self.register_dyn(&n);
                        self.push_dyn(loc.clone(), 1, SymExpr::Dyn(n), AddExpr::Const(a), false);
                    }
                } else if cls.ty == STT_FUNC || cls.ty == STT_GNU_IFUNC {
                    self.alloc_plt(id.clone());
                } else if let SymId::Global(n) = id {
                    let n = n.clone();
                    self.alloc_copy(&n);
                }
            }
            return;
        }
        if cls.ifunc_local {
            if self.dynamic_out {
                if field_writable {
                    let (_, _, _, _, irelative, _) = self.dyn_types();
                    self.push_dyn(loc.clone(), irelative, SymExpr::Zero, AddExpr::IdPlus(id.clone(), a), false);
                }
            } else if field_writable {
                self.iplt_plans.push(IpltPlan { loc: loc.clone(), target: id.clone(), addend: a });
            }
            return;
        }
        if self.shared_out && cls.defined && ty == 1 && self.is_preemptible(id) {
            if let SymId::Global(n) = id {
                let n = n.clone();
                self.register_dyn(&n);
                self.push_dyn(loc, 1, SymExpr::Dyn(n), AddExpr::Const(a), false);
            }
            return;
        }
        if self.et_dyn && cls.defined && ty == 1 {
            self.push_dyn(loc, 8, SymExpr::Zero, AddExpr::IdPlus(id.clone(), a), false);
        }
    }

    pub(super) fn plt_scan(&mut self, id: &SymId, cls: &SymClass) {
        if cls.ifunc_local {
            self.alloc_plt(id.clone());
        } else if cls.external_dyn && !cls.copy {
            self.alloc_plt(id.clone());
        } else if cls.weak_undef && self.dynamic_out {
            self.alloc_plt(id.clone());
        }
    }

    pub(super) fn irelative_scan(&mut self, oid: usize, sec: usize, off: u64, a: i64, id: &SymId, cls: &SymClass) {
        if cls.external_dyn && !cls.copy {
            self.scan_error("IRELATIVE relocation against external symbol is unsupported".to_string());
            return;
        }
        let loc = DynLoc::Field(oid, sec, off);
        if self.dynamic_out {
            let (_, _, _, _, irelative, _) = self.dyn_types();
            self.push_dyn(loc, irelative, SymExpr::Zero, AddExpr::IdPlus(id.clone(), a), false);
        } else {
            self.iplt_plans.push(IpltPlan { loc, target: id.clone(), addend: a });
        }
    }

    pub(super) fn scan_error_ctx(&mut self, ty: u32, oid: usize, sec: usize, symi: usize) {
        let sname = self.sym(oid, symi).map(|s| s.name.clone()).unwrap_or_default();
        let secname = self.sec_of(oid, sec).map(|s| s.name.clone()).unwrap_or_default();
        self.scan_error(format!("unsupported relocation type {} against symbol `{}` in section `{}`", ty, sname, secname));
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn scan_x64(&mut self, oid: usize, sec: usize, off: u64, ty: u32, symi: usize, a: i64, id: &SymId, cls: &SymClass, field_writable: bool) {
        match ty {
            0 | 35 => {}
            1 | 10 | 11 | 24 => {
                self.abs_scan(oid, sec, off, ty, a, id, cls, field_writable, DynLoc::Field(oid, sec, off));
            }
            2 => {
                if cls.external_dyn && !cls.copy {
                    if cls.ty == STT_FUNC || cls.ty == STT_GNU_IFUNC {
                        self.alloc_plt(id.clone());
                    } else if self.et_dyn {
                        self.scan_error_ctx(ty, oid, sec, symi);
                    }
                }
            }
            4 => self.plt_scan(id, cls),
            3 | 27 | 28 => {
                self.alloc_got(id.clone(), GotKind::Normal, a);
            }
            9 | 41 | 42 => {
                self.alloc_got(id.clone(), GotKind::Normal, a);
            }
            30 => self.plt_scan(id, cls),
            25 | 26 | 29 => {}
            22 => {
                self.alloc_got(id.clone(), GotKind::TlsIe, a);
            }
            19 => {
                self.alloc_gd_pair(false, id.clone(), a);
            }
            20 => {
                self.alloc_gd_pair(true, id.clone(), a);
            }
            21 | 23 => {}
            16 | 17 | 18 => {
                if self.et_dyn {
                    let sym = if cls.external_dyn {
                        if let SymId::Global(n) = id {
                            SymExpr::Dyn(n.clone())
                        } else {
                            SymExpr::Zero
                        }
                    } else if self.exported_dyn(id) {
                        SymExpr::Id(id.clone())
                    } else if ty == 16 {
                        SymExpr::Zero
                    } else {
                        SymExpr::Id(id.clone())
                    };
                    let add = if ty == 16 {
                        AddExpr::Const(0)
                    } else if cls.external_dyn || self.exported_dyn(id) {
                        AddExpr::Const(a)
                    } else {
                        AddExpr::TlsOff(id.clone(), a)
                    };
                    let _ = sym;
                    let sym2 = if cls.external_dyn {
                        if let SymId::Global(n) = id {
                            let n = n.clone();
                            self.register_dyn(&n);
                            SymExpr::Dyn(n)
                        } else {
                            SymExpr::Zero
                        }
                    } else if self.exported_dyn(id) {
                        SymExpr::Id(id.clone())
                    } else if ty == 16 {
                        SymExpr::Zero
                    } else {
                        SymExpr::Id(id.clone())
                    };
                    self.push_dyn(DynLoc::Field(oid, sec, off), ty, sym2, add, false);
                }
            }
            32 | 33 => {}
            34 => {
                self.alloc_desc_pair(id.clone(), a);
            }
            36 => {
                if self.et_dyn {
                    let sym = if cls.external_dyn {
                        SymExpr::Id(id.clone())
                    } else {
                        SymExpr::Id(id.clone())
                    };
                    let add = if cls.external_dyn || self.exported_dyn(id) {
                        AddExpr::Const(a)
                    } else {
                        AddExpr::TlsOff(id.clone(), a)
                    };
                    self.push_dyn(DynLoc::Field(oid, sec, off), 36, sym, add, false);
                } else {
                    self.scan_error("TLS descriptor relocation in static executable is unsupported".to_string());
                }
            }
            37 => self.irelative_scan(oid, sec, off, a, id, cls),
            38 => {
                self.abs_scan(oid, sec, off, 1, a, id, cls, field_writable, DynLoc::Field(oid, sec, off));
            }
            12 | 13 | 14 | 15 => {}
            _ => self.scan_error_ctx(ty, oid, sec, symi),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn scan_i386(&mut self, oid: usize, sec: usize, off: u64, ty: u32, symi: usize, a: i64, id: &SymId, cls: &SymClass, field_writable: bool) {
        match ty {
            0 | 25 | 26 | 27 | 29 | 30 | 31 | 40 => {}
            1 => {
                self.abs_scan(oid, sec, off, ty, a, id, cls, field_writable, DynLoc::Field(oid, sec, off));
            }
            2 => {
                if cls.external_dyn && !cls.copy {
                    if cls.ty == STT_FUNC || cls.ty == STT_GNU_IFUNC {
                        self.alloc_plt(id.clone());
                    } else if self.et_dyn {
                        self.scan_error_ctx(ty, oid, sec, symi);
                    }
                }
            }
            3 | 43 => {
                self.alloc_got(id.clone(), GotKind::Normal, a);
            }
            4 | 11 => self.plt_scan(id, cls),
            9 | 10 => {}
            14 | 17 | 32 | 34 => {}
            15 | 16 | 33 => {
                self.alloc_got(id.clone(), GotKind::TlsIe, a);
            }
            18 | 24 => {
                self.alloc_gd_pair(false, id.clone(), a);
            }
            19 | 28 => {
                self.alloc_gd_pair(true, id.clone(), a);
            }
            35 | 36 | 37 => {
                if self.et_dyn {
                    let sym = if cls.external_dyn {
                        if let SymId::Global(n) = id {
                            let n = n.clone();
                            self.register_dyn(&n);
                            SymExpr::Dyn(n)
                        } else {
                            SymExpr::Zero
                        }
                    } else if ty == 35 {
                        SymExpr::Zero
                    } else {
                        SymExpr::Id(id.clone())
                    };
                    let add = if ty == 35 {
                        AddExpr::Const(0)
                    } else if cls.external_dyn || self.exported_dyn(id) {
                        AddExpr::Const(a)
                    } else {
                        AddExpr::TlsOff(id.clone(), a)
                    };
                    self.push_dyn(DynLoc::Field(oid, sec, off), ty, sym, add, false);
                }
            }
            38 => {}
            39 => {
                self.alloc_desc_pair(id.clone(), a);
            }
            41 => {
                if self.et_dyn {
                    self.scan_error_ctx(ty, oid, sec, symi);
                } else {
                    self.scan_error("TLS descriptor relocation in static executable is unsupported".to_string());
                }
            }
            42 => self.irelative_scan(oid, sec, off, a, id, cls),
            20 | 21 | 22 | 23 => {}
            _ => self.scan_error_ctx(ty, oid, sec, symi),
        }
    }

}

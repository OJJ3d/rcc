use super::*;

impl Linker {
    // ----- GOT/PLT/copy allocation + plans -----

    pub(super) fn push_dyn(&mut self, loc: DynLoc, ty: u32, sym: SymExpr, addend: AddExpr, jmp: bool) {
        self.dyn_plans.push(DynPlan { loc, ty, sym, addend, jmp });
    }

    pub(super) fn dyn_types(&self) -> (u32, u32, u32, u32, u32, u32) {
        // (glob_dat, jump_slot, relative, copy, irelative, tpoff_dyn)
        if self.is64 {
            (6, 7, 8, 5, 37, 18)
        } else {
            (6, 7, 8, 5, 42, 37)
        }
    }
    pub(super) fn dtp_types(&self) -> (u32, u32) {
        if self.is64 { (16, 17) } else { (35, 36) }
    }

    pub(super) fn plan_got_entry(&mut self, idx: usize) {
        let (entry_id, kind, addend) = {
            let e = &self.got_entries[idx];
            (e.id.clone(), e.kind, e.addend)
        };
        let cls = self.class_of(&entry_id);
        let (glob_dat, _, relative, _, irelative, tpoff_dyn) = self.dyn_types();
        let (dtpmod, dtpoff) = self.dtp_types();
        let loc = DynLoc::Got(idx);
        if cls.copy && kind == GotKind::Normal {
            return;
        }
        match kind {
            GotKind::Normal => {
                if cls.ifunc_local {
                    if self.dynamic_out {
                        self.push_dyn(loc, irelative, SymExpr::Zero, AddExpr::IdPlus(entry_id.clone(), addend), false);
                    } else {
                        self.iplt_plans.push(IpltPlan { loc, target: entry_id.clone(), addend });
                    }
                } else if cls.external_dyn {
                    if let SymId::Global(n) = &entry_id {
                        let n = n.clone();
                        self.register_dyn(&n);
                        self.push_dyn(loc, glob_dat, SymExpr::Dyn(n), AddExpr::Const(0), false);
                    }
                } else if self.shared_out && cls.defined && self.is_preemptible(&entry_id) {
                    // Defined default-visibility global in a shared lib is
                    // preemptible: the loader must resolve through the
                    // global scope (e.g. an executable's COPY of the symbol).
                    if let SymId::Global(n) = &entry_id {
                        let n = n.clone();
                        self.register_dyn(&n);
                        self.push_dyn(loc, glob_dat, SymExpr::Dyn(n), AddExpr::Const(0), false);
                    }
                } else if self.et_dyn && cls.defined {
                    self.push_dyn(loc, relative, SymExpr::Zero, AddExpr::IdPlus(entry_id.clone(), addend), false);
                }
            }
            GotKind::TlsIe => {
                if cls.external_dyn {
                    if let SymId::Global(n) = &entry_id {
                        let n = n.clone();
                        self.register_dyn(&n);
                        self.push_dyn(loc, tpoff_dyn, SymExpr::Dyn(n), AddExpr::Const(addend), false);
                    }
                } else if self.shared_out && cls.defined {
                    let add = if self.exported_dyn(&entry_id) {
                        AddExpr::Const(addend)
                    } else {
                        AddExpr::TlsOff(entry_id.clone(), addend)
                    };
                    self.push_dyn(loc, tpoff_dyn, SymExpr::Id(entry_id.clone()), add, false);
                }
            }
            GotKind::GdMod => {
                if self.et_dyn {
                    let sym = if cls.external_dyn {
                        if let SymId::Global(n) = &entry_id {
                            SymExpr::Dyn(n.clone())
                        } else {
                            SymExpr::Zero
                        }
                    } else {
                        SymExpr::Zero
                    };
                    if cls.external_dyn {
                        if let SymId::Global(n) = &entry_id {
                            let n = n.clone();
                            self.register_dyn(&n);
                        }
                    }
                    self.push_dyn(loc, dtpmod, sym, AddExpr::Const(0), false);
                }
            }
            GotKind::GdOff => {
                if self.et_dyn {
                    let (sym, add) = if cls.external_dyn {
                        if let SymId::Global(n) = &entry_id {
                            let n = n.clone();
                            self.register_dyn(&n);
                            (SymExpr::Dyn(n), AddExpr::Const(addend))
                        } else {
                            (SymExpr::Zero, AddExpr::Const(addend))
                        }
                    } else if self.exported_dyn(&entry_id) {
                        (SymExpr::Id(entry_id.clone()), AddExpr::Const(addend))
                    } else {
                        (SymExpr::Id(entry_id.clone()), AddExpr::TlsOff(entry_id.clone(), addend))
                    };
                    self.push_dyn(loc, dtpoff, sym, add, false);
                }
            }
            GotKind::LdMod => {
                if self.et_dyn {
                    self.push_dyn(loc, dtpmod, SymExpr::Zero, AddExpr::Const(0), false);
                }
            }
            GotKind::LdOff => {
                if self.et_dyn {
                    self.push_dyn(loc, dtpoff, SymExpr::Zero, AddExpr::Const(0), false);
                }
            }
            GotKind::DescFirst => {
                if self.et_dyn {
                    let desc_ty = if self.is64 { 36 } else { 41 };
                    let (sym, add) = if cls.external_dyn {
                        if let SymId::Global(n) = &entry_id {
                            let n = n.clone();
                            self.register_dyn(&n);
                            (SymExpr::Dyn(n), AddExpr::Const(addend))
                        } else {
                            (SymExpr::Zero, AddExpr::Const(addend))
                        }
                    } else if self.exported_dyn(&entry_id) {
                        (SymExpr::Id(entry_id.clone()), AddExpr::Const(addend))
                    } else {
                        (SymExpr::Id(entry_id.clone()), AddExpr::TlsOff(entry_id.clone(), addend))
                    };
                    self.push_dyn(loc, desc_ty, sym, add, false);
                }
            }
            GotKind::DescSecond => {}
        }
    }

    pub(super) fn norm_got_addend(&self, id: &SymId, raw: i64) -> i64 {
        // GOT-reloc addends carry the -4 PC-relative instruction bias on
        // x86-64 (the addend belongs to the field displacement formula, not
        // to the symbol value). Named symbols therefore contribute 0 to the
        // GOT entry content / dynamic-reloc addend; section symbols store
        // symoff-4, so +4 recovers the section offset. i386 GOT relocs have
        // no PC bias (GOT32/GD-push forms), so section addends pass through.
        if matches!(id, SymId::Section(..)) {
            if self.is64 {
                raw + 4
            } else {
                raw
            }
        } else {
            0
        }
    }

    pub(super) fn alloc_got(&mut self, id: SymId, kind: GotKind, addend: i64) -> usize {
        let key_add = self.norm_got_addend(&id, addend);
        let stored_add = key_add;
        let key = (id.clone(), kind, key_add);
        if let Some(&i) = self.got_map.get(&key) {
            return i;
        }
        let idx = self.got_entries.len();
        self.got_entries.push(GotEntry { id, kind, addend: stored_add });
        self.got_map.insert(key, idx);
        self.plan_got_entry(idx);
        idx
    }

    pub(super) fn alloc_gd_pair(&mut self, ld: bool, id: SymId, addend: i64) -> usize {
        let key = (id.clone(), ld);
        if let Some(&i) = self.gd_map.get(&key) {
            return i;
        }
        let first = self.got_entries.len();
        self.gd_map.insert(key, first);
        let (m, o) = if ld {
            (GotKind::LdMod, GotKind::LdOff)
        } else {
            (GotKind::GdMod, GotKind::GdOff)
        };
        self.alloc_got(id.clone(), m, 0);
        self.alloc_got(id, o, addend);
        first
    }

    pub(super) fn alloc_desc_pair(&mut self, id: SymId, addend: i64) -> usize {
        if let Some(&i) = self.desc_map.get(&id) {
            return i;
        }
        let first = self.got_entries.len();
        self.desc_map.insert(id.clone(), first);
        self.alloc_got(id.clone(), GotKind::DescFirst, addend);
        self.alloc_got(id, GotKind::DescSecond, 0);
        first
    }

    pub(super) fn alloc_plt(&mut self, id: SymId) -> usize {
        if let Some(&i) = self.plt_map.get(&id) {
            return i;
        }
        let cls = self.class_of(&id);
        let idx = self.plt_entries.len();
        self.plt_entries.push(PltEntry { id: id.clone(), ifunc: cls.ifunc_local });
        self.plt_map.insert(id.clone(), idx);
        let (_, jump_slot, relative, _, irelative, _) = self.dyn_types();
        if cls.ifunc_local {
            if self.dynamic_out {
                self.push_dyn(DynLoc::PltSlot(idx), irelative, SymExpr::Zero, AddExpr::IdPlus(id.clone(), 0), false);
            } else {
                self.iplt_plans.push(IpltPlan { loc: DynLoc::PltSlot(idx), target: id.clone(), addend: 0 });
            }
        } else if let SymId::Global(n) = &id {
            let n = n.clone();
            self.register_dyn(&n);
            self.push_dyn(DynLoc::PltSlot(idx), jump_slot, SymExpr::Dyn(n), AddExpr::Const(0), true);
        }
        if self.et_dyn && !self.is64 {
            self.push_dyn(
                DynLoc::PltField(idx, 2),
                relative,
                SymExpr::Zero,
                AddExpr::SlotAddr(idx),
                false,
            );
        }
        idx
    }

    pub(super) fn alloc_copy(&mut self, name: &str) -> usize {
        if let Some(&i) = self.copy_map.get(name) {
            return i;
        }
        let (size, ty) = match self.globals.get(name) {
            Some(GKind::Shared { sym, .. }) => (sym.size, sym.ty()),
            _ => (0, STT_OBJECT),
        };
        let _ = ty;
        let size = if size == 0 { 8 } else { size };
        let align: u64 = if size >= 32 {
            32
        } else if size >= 16 {
            16
        } else if size >= 8 {
            8
        } else if size >= 4 {
            4
        } else if size >= 2 {
            2
        } else {
            1
        };
        let idx = self.copies.len();
        self.copies.push(CopyAlloc { size, align, off: 0 });
        self.copy_map.insert(name.to_string(), idx);
        self.register_dyn(name);
        // GNU ld emits alias dynsyms for COPY slots (e.g. environ and
        // __environ share one slot) and points the COPY reloc at the
        // GLOBAL alias; a reloc against the weak alias alone resolves
        // to the exe's own defined entry and copies zeros.
        let mut reloc_name = name.to_string();
        if let Some(GKind::Shared { lib, sym }) = self.globals.get(name).cloned() {
            let mut aliases: Vec<(String, u8)> = Vec::new();
            if let Some(shared_lib) = self.shared.get(lib) {
                for (aname, s2) in &shared_lib.defs {
                    if aname != name && s2.value == sym.value && sym.value != 0 && !aname.is_empty() {
                        if matches!(self.globals.get(aname), Some(GKind::Shared { .. })) {
                            aliases.push((aname.clone(), s2.info >> 4));
                        }
                    }
                }
            }
            for (an, _bind) in &aliases {
                if !self.copy_map.contains_key(an) {
                    self.copy_map.insert(an.clone(), idx);
                }
                self.register_dyn(an);
            }
            if let Some((gname, _)) = aliases.iter().find(|(_, bind)| *bind == STB_GLOBAL) {
                reloc_name = gname.clone();
            }
        }
        let (_, _, _, copy_ty, _, _) = self.dyn_types();
        self.push_dyn(DynLoc::Copy(idx), copy_ty, SymExpr::Dyn(reloc_name), AddExpr::Const(0), false);
        idx
    }

    pub(super) fn scan_error(&mut self, msg: String) {
        self.scan_errors.push(msg);
    }

}

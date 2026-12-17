use super::*;

impl Linker {
    pub(super) fn resolve_id(&self, id: &SymId) -> Resolved {
        let mut r = Resolved::default();
        match id {
            SymId::Abs(v) => {
                r.addr = *v;
                r.defined = true;
                r
            }
            SymId::Section(oid, sec) => {
                if let Some(&(oi, chunk)) = self.sec_map.get(&(*oid, *sec)) {
                    r.addr = self.out_secs[oi].addr + chunk;
                    if self.out_secs[oi].is_tls {
                        r.tls_off = Some(self.tls_off_of_outsec(oi, chunk));
                    }
                }
                r.defined = true;
                r.ty = STT_SECTION;
                r
            }
            SymId::Local(oid, symi) => {
                r.defined = true;
                if let Some(s) = self.sym(*oid, *symi) {
                    r.ty = s.ty();
                    r.size = s.size;
                    if s.shndx == SHN_ABS {
                        r.addr = s.value;
                    } else if let Some(sec) = self.def_sec_vec(*oid, *symi) {
                        if let Some(&(oi, chunk)) = self.sec_map.get(&(*oid, sec)) {
                            let base = self.out_secs[oi].addr + chunk;
                            if self.out_secs[oi].is_tls {
                                r.tls_off = Some(self.tls_off_of_outsec(oi, chunk) + s.value);
                                r.addr = base + s.value;
                            } else {
                                r.addr = base + s.value;
                            }
                        }
                    }
                }
                r
            }
            SymId::LocalCommon(oid, symi) => {
                r.defined = true;
                if let Some(s) = self.sym(*oid, *symi) {
                    r.ty = s.ty();
                    r.size = s.size;
                }
                if let Some(c) = self.local_common.get(&(*oid, *symi)) {
                    r.size = c.size;
                    if c.is_tls {
                        if let Some(ti) = self.kind_index(SecKind::Tbss) {
                            r.addr = self.out_secs[ti].addr + c.off;
                            r.tls_off = Some(self.tls_off_of_outsec(ti, c.off));
                        }
                    } else if let Some(bi) = self.kind_index(SecKind::Bss) {
                        r.addr = self.out_secs[bi].addr + c.off;
                    }
                }
                r
            }
            SymId::Global(name) => match self.globals.get(name) {
                Some(GKind::Def { oid, symi }) => {
                    let lid = SymId::Local(*oid, *symi);
                    let mut rr = self.resolve_id(&lid);
                    rr.defined = true;
                    rr
                }
                Some(GKind::Common { oid, symi, .. }) => {
                    r.defined = true;
                    if let Some(s) = self.sym(*oid, *symi) {
                        r.ty = s.ty();
                    }
                    if let Some(c) = self.global_common.get(name) {
                        r.size = c.size;
                        if c.is_tls {
                            if let Some(ti) = self.kind_index(SecKind::Tbss) {
                                r.addr = self.out_secs[ti].addr + c.off;
                                r.tls_off = Some(self.tls_off_of_outsec(ti, c.off));
                            }
                        } else if let Some(bi) = self.kind_index(SecKind::Bss) {
                            r.addr = self.out_secs[bi].addr + c.off;
                        }
                    } else if let Some(GKind::Common { size, .. }) = self.globals.get(name) {
                        r.size = *size;
                    }
                    r
                }
                Some(GKind::Shared { sym, .. }) => {
                    r.ty = sym.ty();
                    r.size = sym.size;
                    // COPY-relocated data symbol: address is our .bss copy.
                    if let Some(&i) = self.copy_map.get(name) {
                        r.defined = true;
                        if let Some(bi) = self.kind_index(SecKind::Bss) {
                            r.addr = self.out_secs[bi].addr + self.copies[i].off;
                        }
                    }
                    r
                }
                Some(GKind::Undef { ty, size, .. }) => {
                    r.ty = *ty;
                    r.size = *size;
                    r
                }
                Some(GKind::Synth) => {
                    r.defined = true;
                    r.addr = *self.synth_values.get(name).unwrap_or(&0);
                    r
                }
                None => r,
            },
        }
    }

    pub(super) fn got_addr(&self) -> u64 {
        self.kind_index(SecKind::Got).map(|i| self.out_secs[i].addr).unwrap_or(0)
    }
    pub(super) fn gotplt_addr(&self) -> u64 {
        self.kind_index(SecKind::GotPlt).map(|i| self.out_secs[i].addr).unwrap_or(0)
    }
    pub(super) fn got_base(&self) -> u64 {
        if self.kind_index(SecKind::GotPlt).is_some() {
            self.gotplt_addr()
        } else {
            self.got_addr()
        }
    }
    pub(super) fn plt_addr(&self) -> u64 {
        self.kind_index(SecKind::Plt).map(|i| self.out_secs[i].addr).unwrap_or(0)
    }

    pub(super) fn loc_addr(&self, loc: &DynLoc) -> u64 {
        let word = if self.is64 { 8 } else { 4 };
        match loc {
            DynLoc::Field(oid, sec, off) => match self.sec_map.get(&(*oid, *sec)) {
                Some(&(oi, chunk)) => self.out_secs[oi].addr + chunk + *off,
                None => 0,
            },
            DynLoc::Got(i) => self.got_addr() + (*i as u64) * word,
            DynLoc::PltSlot(i) => self.gotplt_addr() + (3 + *i as u64) * word,
            DynLoc::PltField(i, off) => self.plt_addr() + 16 * ((*i as u64) + 1) + *off,
            DynLoc::Plt0Field(off) => self.plt_addr() + *off,
            DynLoc::Copy(i) => {
                let bi = self.kind_index(SecKind::Bss).unwrap_or(usize::MAX);
                if bi == usize::MAX {
                    0
                } else {
                    self.out_secs[bi].addr + self.copies[*i].off
                }
            }
        }
    }

    pub(super) fn eval_sym(&self, s: &SymExpr) -> u32 {
        match s {
            SymExpr::Zero => 0,
            SymExpr::Dyn(n) => *self.dyn_map.get(n).unwrap_or(&0) as u32,
            SymExpr::Id(id) => {
                if let SymId::Global(n) = id {
                    *self.dyn_map.get(n).unwrap_or(&0) as u32
                } else {
                    0
                }
            }
        }
    }

    pub(super) fn eval_add(&self, a: &AddExpr) -> i64 {
        match a {
            AddExpr::Const(v) => *v,
            AddExpr::IdPlus(id, v) => (self.resolve_id(id).addr as i64).wrapping_add(*v),
            AddExpr::TlsOff(id, v) => {
                let t = self.resolve_id(id).tls_off.unwrap_or(0) as i64;
                t.wrapping_add(*v)
            }
            AddExpr::SlotAddr(i) => {
                let word = if self.is64 { 8 } else { 4 };
                (self.gotplt_addr() + (3 + *i as u64) * word) as i64
            }
            AddExpr::GotPltPlus(o) => (self.gotplt_addr() + *o) as i64,
        }
    }

    pub(super) fn got_entry_addr(&self, id: &SymId, kind: GotKind, addend: i64) -> Option<u64> {
        let key_add = self.norm_got_addend(id, addend);
        self.got_map.get(&(id.clone(), kind, key_add)).map(|&i| self.loc_addr(&DynLoc::Got(i)))
    }

    pub(super) fn write_field(&mut self, out_idx: usize, pos: u64, bytes: &[u8]) -> Result<(), String> {
        let start = pos as usize;
        let end = start + bytes.len();
        if end > self.out_secs[out_idx].data.len() {
            return Err(format!("relocation out of range in section `{}`", self.out_secs[out_idx].name));
        }
        self.out_secs[out_idx].data[start..end].copy_from_slice(bytes);
        Ok(())
    }
    pub(super) fn read_u32_at(&self, out_idx: usize, pos: u64) -> Result<u32, String> {
        let d = &self.out_secs[out_idx].data;
        let o = pos as usize;
        if o + 4 > d.len() {
            return Err(format!("relocation out of range in section `{}`", self.out_secs[out_idx].name));
        }
        Ok(u32::from_le_bytes([d[o], d[o + 1], d[o + 2], d[o + 3]]))
    }
    pub(super) fn w_at(&mut self, out_idx: usize, pos: u64, val: u64, size: usize) -> Result<(), String> {
        let mut b = vec![0u8; size];
        b.copy_from_slice(&val.to_le_bytes()[..size]);
        self.write_field(out_idx, pos, &b)
    }

    pub(super) fn err_trunc(&self, ty: u32, oid: usize, symi: usize) -> String {
        let n = self.sym(oid, symi).map(|s| s.name.clone()).unwrap_or_default();
        format!("relocation truncated to fit: type {} against symbol `{}`", ty, n)
    }

    pub(super) fn apply_relocs(&mut self) -> Result<(), String> {
        let items = self.reloc_items();
        // RISC-V PCREL_LO12 relocations reference a local label at the paired
        // AUIPC (PCREL_HI20), so pre-resolve each HI20 site's target address.
        let mut riscv_pcrel_hi: HashMap<u64, u64> = HashMap::new();
        if self.machine == EM_RISCV {
            for itm in &items {
                let (oid, sec, off, ty, symi, a) = *itm;
                if ty == 23 {
                    let id = self.derive_sym_id(oid, symi);
                    let (out_idx, chunk) = self.sec_map[&(oid, sec)];
                    let pos = chunk + off;
                    let p = self.out_secs[out_idx].addr + pos;
                    let r = self.resolve_id(&id);
                    let target = (r.addr as i128 + a as i128) as u64;
                    riscv_pcrel_hi.insert(p, target);
                }
            }
        }
        for itm in &items {
            let (oid, sec, off, ty, symi, a) = *itm;
            let id = self.derive_sym_id(oid, symi);
            let cls = self.class_of(&id);
            let (out_idx, chunk) = self.sec_map[&(oid, sec)];
            let pos = chunk + off;
            let p = self.out_secs[out_idx].addr + pos;
            let r = self.resolve_id(&id);
            if self.machine == EM_AARCH64 {
                self.apply_aarch64(oid, sec, off, ty, symi, a, &id, &cls, out_idx, pos, p, &r)?;
            } else if self.machine == EM_RISCV {
                self.apply_riscv64(oid, sec, off, ty, symi, a, &id, &cls, out_idx, pos, p, &r, &riscv_pcrel_hi)?;
            } else if self.is64 {
                self.apply_x64(oid, sec, off, ty, symi, a, &id, &cls, out_idx, pos, p, &r)?;
            } else {
                self.apply_i386(oid, sec, off, ty, symi, a, &id, &cls, out_idx, pos, p, &r)?;
            }
        }
        self.patch_got()?;
        self.patch_plt()?;
        // Convert plans.
        let plans = self.dyn_plans.clone();
        let mut dyn_relocs: Vec<DynRelocOut> = Vec::new();
        let mut text_rel = false;
        for plan in &plans {
            let offset = self.loc_addr(&plan.loc);
            let sym = self.eval_sym(&plan.sym);
            let addend = self.eval_add(&plan.addend);
            match &plan.loc {
                DynLoc::PltField(..) | DynLoc::Plt0Field(_) => text_rel = true,
                DynLoc::Field(foid, fsec, _) => {
                    if let Some(&(oi, _)) = self.sec_map.get(&(*foid, *fsec)) {
                        if self.out_secs[oi].group == Group::Rx {
                            text_rel = true;
                        }
                    }
                }
                _ => {}
            }
            dyn_relocs.push(DynRelocOut { offset, ty: plan.ty, sym, addend, jmp: plan.jmp });
        }
        self.dyn_relocs = dyn_relocs;
        self.text_rel = text_rel;
        let iplans = self.iplt_plans.clone();
        let mut iplt: Vec<(u64, i64)> = Vec::new();
        for pl in &iplans {
            let offv = self.loc_addr(&pl.loc);
            let target = self.resolve_id(&pl.target).addr;
            iplt.push((offv, (target as i64).wrapping_add(pl.addend)));
        }
        self.iplt_relocs = iplt;
        Ok(())
    }

}

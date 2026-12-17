use super::*;

impl Linker {
    // ----- commons / synthetics -----

    pub(super) fn plan_commons(&mut self) {
        // Global commons in gorder.
        let mut cursor_bss: u64 = 0;
        let mut cursor_tbss: u64 = 0;
        for c in self.copies.iter_mut() {
            cursor_bss = align_up(cursor_bss, c.align.max(1));
            c.off = cursor_bss;
            cursor_bss += c.size;
        }
        let names = self.gorder.clone();
        for name in &names {
            if let Some(GKind::Common { size, align, bind: _, .. }) = self.globals.get(name).cloned() {
                let (ty, _) = match self.globals.get(name) {
                    Some(GKind::Common { oid, symi, .. }) => {
                        let s = self.sym(*oid, *symi);
                        (s.map(|x| x.ty()).unwrap_or(STT_OBJECT), 0)
                    }
                    _ => (STT_OBJECT, 0),
                };
                let is_tls = ty == STT_TLS;
                let al = if align == 0 { 1 } else { align };
                let off = if is_tls {
                    cursor_tbss = align_up(cursor_tbss, al);
                    let o = cursor_tbss;
                    cursor_tbss += size;
                    o
                } else {
                    cursor_bss = align_up(cursor_bss, al);
                    let o = cursor_bss;
                    cursor_bss += size;
                    o
                };
                self.global_common.insert(
                    name.clone(),
                    CommonAlloc { size, off, is_tls },
                );
            }
        }
        // Local commons.
        for oid in 0..self.objs.len() {
            for symi in 0..self.objs[oid].ef.symbols.len() {
                let s = self.objs[oid].ef.symbols[symi].clone();
                if s.bind() == STB_LOCAL && s.shndx == SHN_COMMON {
                    let al = if s.value == 0 { 1 } else { s.value };
                    let is_tls = s.ty() == STT_TLS;
                    let off = if is_tls {
                        cursor_tbss = align_up(cursor_tbss, al);
                        let o = cursor_tbss;
                        cursor_tbss += s.size;
                        o
                    } else {
                        cursor_bss = align_up(cursor_bss, al);
                        let o = cursor_bss;
                        cursor_bss += s.size;
                        o
                    };
                    self.local_common.insert(
                        (oid, symi),
                        CommonAlloc { size: s.size, off, is_tls },
                    );
                }
            }
        }
        let _ = (cursor_bss, cursor_tbss);
    }

    pub(super) fn common_bss_size(&self) -> u64 {
        let mut end = 0u64;
        for c in &self.copies {
            end = end.max(c.off + c.size);
        }
        for c in self.global_common.values() {
            if !c.is_tls {
                end = end.max(c.off + c.size);
            }
        }
        for c in self.local_common.values() {
            if !c.is_tls {
                end = end.max(c.off + c.size);
            }
        }
        end
    }
    pub(super) fn common_tbss_size(&self) -> u64 {
        let mut end = 0u64;
        for c in self.global_common.values() {
            if c.is_tls {
                end = end.max(c.off + c.size);
            }
        }
        for c in self.local_common.values() {
            if c.is_tls {
                end = end.max(c.off + c.size);
            }
        }
        end
    }

    pub(super) fn tag_plan(&self) -> (bool, bool, bool) {
        // (has dyn rel, has plt rel, textrel)
        let has_dyn = self.dyn_plans.iter().any(|p| !p.jmp);
        let has_plt = self.dyn_plans.iter().any(|p| p.jmp);
        let textrel = self.plan_textrel();
        (has_dyn, has_plt, textrel)
    }
    pub(super) fn plan_textrel(&self) -> bool {
        for p in &self.dyn_plans {
            match &p.loc {
                DynLoc::PltField(..) | DynLoc::Plt0Field(_) => return true,
                DynLoc::Field(oid, sec, _) => {
                    if let Some(&(oi, _)) = self.sec_map.get(&(*oid, *sec)) {
                        if self.out_secs[oi].group == Group::Rx {
                            return true;
                        }
                    }
                }
                _ => {}
            }
        }
        false
    }

    pub(super) fn dynamic_tag_count(&self) -> usize {
        let (has_dyn, has_plt, textrel) = self.tag_plan();
        let mut n = 0usize;
        n += self.needed_names.len();
        if self.rpath_off.is_some() {
            n += 1; // DT_RPATH
        }
        n += 6; // HASH STRTAB SYMTAB STRSZ SYMENT + NULL
        // init/fini/array tags: presence by section name.
        for nm in [".init", ".fini"] {
            if self.out_secs.iter().any(|s| s.name == nm) {
                n += 1;
            }
        }
        for nm in [".init_array", ".fini_array", ".preinit_array"] {
            if self.out_secs.iter().any(|s| s.name == nm) {
                n += 1 + 1;
            }
        }
        if has_dyn {
            n += 3;
        }
        if has_plt {
            n += 3;
        }
        if !self.plt_entries.is_empty() || self.got_table_ref || self.need_got_base {
            n += 1; // DT_PLTGOT (section created in create_synthetics)
        }
        if textrel {
            n += 1;
        }
        if self.et_dyn && !self.shared_out {
            n += 1; // DT_DEBUG
        }
        if self.verneed_count > 0 {
            n += 3; // DT_VERSYM/VERNEED/VERNEEDNUM
        }
        n
    }

    pub(super) fn create_synthetics(&mut self) {
        let word = if self.is64 { 8u64 } else { 4u64 };
        self.plan_commons();
        // Needed names.
        let mut needed: Vec<String> = Vec::new();
        for n in &self.needed_opt {
            if !needed.contains(n) {
                needed.push(n.clone());
            }
        }
        if self.dynamic_out {
            for s in &self.shared {
                if let Some(sn) = &s.soname {
                    if !needed.contains(sn) {
                        needed.push(sn.clone());
                    }
                }
            }
        }
        self.needed_names = needed;
        let mut offs = Vec::new();
        for n in &self.needed_names.clone() {
            let o = self.dynstr.add(n);
            offs.push(o);
        }
        self.needed_offsets = offs;
        if !self.rpath.is_empty() {
            let joined = self.rpath.join(":");
            self.rpath_off = Some(self.dynstr.add(&joined));
        }

        let need_gotplt = !self.plt_entries.is_empty() || self.got_table_ref || self.need_got_base;
        // i386 absolute PLT0 fields need RELATIVE relocs.
        if need_gotplt && self.et_dyn && !self.is64 {
            let (_, _, relative, _, _, _) = self.dyn_types();
            self.push_dyn(DynLoc::Plt0Field(2), relative, SymExpr::Zero, AddExpr::GotPltPlus(4), false);
            self.push_dyn(DynLoc::Plt0Field(10), relative, SymExpr::Zero, AddExpr::GotPltPlus(8), false);
        }

        let push = |lk: &mut Linker, name: &str, ty: u32, flags: u64, align: u64, entsize: u64, size: u64, group: Group, rank: i32, kind: SecKind, is_tls: bool| {
            lk.out_secs.push(OutSec {
                name: name.to_string(),
                ty,
                flags,
                align: align.max(1),
                entsize,
                data: vec![0u8; size as usize],
                group,
                rank,
                kind,
                is_tls,
                link: 0,
                info: 0,
                addr: 0,
                offset: 0,
            });
            lk.out_secs.len() - 1
        };

        if self.dynamic_out && !self.shared_out {
            let interp = if self.is64 {
                "/lib64/ld-linux-x86-64.so.2\0"
            } else {
                "/lib/ld-linux.so.2\0"
            };
            let idx = push(
                self,
                ".interp",
                1,
                SHF_ALLOC,
                1,
                0,
                interp.len() as u64,
                Group::R,
                0,
                SecKind::Interp,
                false,
            );
            self.out_secs[idx].data = interp.as_bytes().to_vec();
        }

        if self.dynamic_out {
            let dyn_count = (self.dynsyms.len() + 1) as u64;
            let nbucket = dyn_count.max(1);
            let hash_size = (2 + nbucket + dyn_count) * 4;
            push(self, ".hash", 5, SHF_ALLOC, 8, 4, hash_size, Group::R, 1, SecKind::Hash, false);
            push(self, ".dynsym", SHT_DYNSYM, SHF_ALLOC, 8, if self.is64 { 24 } else { 16 }, dyn_count * if self.is64 { 24 } else { 16 }, Group::R, 2, SecKind::Dynsym, false);
            self.compute_versions();
            let ds = self.dynstr.data.len() as u64;
            push(self, ".dynstr", SHT_STRTAB, SHF_ALLOC, 1, 0, ds, Group::R, 3, SecKind::Dynstr, false);
            if self.verneed_count > 0 {
                push(self, ".gnu.version", 0x6fffffff, SHF_ALLOC, 2, 2, dyn_count * 2, Group::R, 3, SecKind::Versym, false);
                push(self, ".gnu.version_r", 0x6ffffffe, SHF_ALLOC, 8, 0, self.verneed_bytes.len() as u64, Group::R, 4, SecKind::Verneed, false);
            }
            let rela_entsize = if self.is64 { 24 } else { 8 };
            let ndyn = self.dyn_plans.iter().filter(|p| !p.jmp).count() as u64;
            let nplt = self.dyn_plans.iter().filter(|p| p.jmp).count() as u64;
            if self.is64 {
                push(self, ".rela.dyn", SHT_RELA, SHF_ALLOC, 8, 24, ndyn * 24, Group::R, 4, SecKind::RelaDyn, false);
                push(self, ".rela.plt", SHT_RELA, SHF_ALLOC, 8, 24, nplt * 24, Group::R, 5, SecKind::RelaPlt, false);
            } else {
                push(self, ".rel.dyn", SHT_REL, SHF_ALLOC, 4, 8, ndyn * 8, Group::R, 4, SecKind::RelaDyn, false);
                push(self, ".rel.plt", SHT_REL, SHF_ALLOC, 4, 8, nplt * 8, Group::R, 5, SecKind::RelaPlt, false);
            }
            let _ = rela_entsize;
            let tag_size = self.dynamic_tag_count() as u64 * (if self.is64 { 16 } else { 8 });
            push(self, ".dynamic", 6, SHF_ALLOC | SHF_WRITE, 8, if self.is64 { 16 } else { 8 }, tag_size, Group::Rw, 20, SecKind::Dynamic, false);
        }

        if !self.plt_entries.is_empty() || need_gotplt {
            push(self, ".plt", 1, SHF_ALLOC | SHF_EXECINSTR, 16, 0, 16 * (self.plt_entries.len() as u64 + 1), Group::Rx, 10, SecKind::Plt, false);
            push(self, ".got.plt", 1, SHF_ALLOC | SHF_WRITE, word, word, word * (3 + self.plt_entries.len() as u64), Group::Rw, 21, SecKind::GotPlt, false);
        }
        if !self.got_entries.is_empty() {
            push(self, ".got", 1, SHF_ALLOC | SHF_WRITE, word, word, word * self.got_entries.len() as u64, Group::Rw, 22, SecKind::Got, false);
        }
        if !self.dynamic_out && !self.iplt_plans.is_empty() {
            if self.is64 {
                push(self, ".rela.iplt", SHT_RELA, SHF_ALLOC, 8, 24, self.iplt_plans.len() as u64 * 24, Group::R, 11, SecKind::RelaIplt, false);
            } else {
                push(self, ".rel.iplt", SHT_REL, SHF_ALLOC, 4, 8, self.iplt_plans.len() as u64 * 8, Group::R, 11, SecKind::RelaIplt, false);
            }
        }
        let bss_size = self.common_bss_size();
        if bss_size > 0 {
            push(self, ".bss", SHT_NOBITS, SHF_ALLOC | SHF_WRITE, 32, 0, bss_size, Group::Rw, 30, SecKind::Bss, false);
        }
        let tbss_size = self.common_tbss_size();
        if tbss_size > 0 {
            push(self, ".tbss", SHT_NOBITS, SHF_ALLOC | SHF_WRITE | SHF_TLS, 32, 0, tbss_size, Group::Rw, 0, SecKind::Tbss, true);
        }
    }

    pub(super) fn kind_index(&self, kind: SecKind) -> Option<usize> {
        self.out_secs.iter().position(|s| s.kind == kind)
    }
    pub(super) fn name_index(&self, name: &str) -> Option<usize> {
        self.out_secs.iter().position(|s| s.name == name)
    }

}

impl Linker {
    // ----- layout -----

    pub(super) fn group_secs(&self, g: Group) -> Vec<usize> {
        let mut v: Vec<usize> = self
            .out_secs
            .iter()
            .enumerate()
            .filter(|(_, s)| s.group == g)
            .map(|(i, _)| i)
            .collect();
        if g == Group::Rw {
            // TLS sections (inputs + synthetic .tbss) contiguous at the
            // position of the first TLS input section.
            let tls: Vec<usize> = v
                .iter()
                .cloned()
                .filter(|&i| self.out_secs[i].is_tls)
                .collect();
            let non_tls: Vec<usize> = v
                .iter()
                .cloned()
                .filter(|&i| !self.out_secs[i].is_tls)
                .collect();
            // Input TLS position: count non-tls input secs created before first tls input.
            let mut first_tls_creation = usize::MAX;
            for &i in &tls {
                if self.out_secs[i].kind == SecKind::Input || self.out_secs[i].kind == SecKind::Tbss {
                    first_tls_creation = first_tls_creation.min(i);
                }
            }
            let mut pos = 0usize;
            for (k, &i) in non_tls.iter().enumerate() {
                if i < first_tls_creation {
                    pos = k + 1;
                }
            }
            let mut ordered: Vec<usize> = Vec::new();
            ordered.extend_from_slice(&non_tls[..pos]);
            ordered.extend_from_slice(&tls);
            ordered.extend_from_slice(&non_tls[pos..]);
            // Sort non-tls segments by rank while keeping tls block in place:
            // simpler: sort whole list by (rank, index) except tls block handling
            // above already separates; apply rank sort to non-tls parts only.
            let head: Vec<usize> = ordered[..pos].to_vec();
            let tail: Vec<usize> = ordered[pos + tls.len()..].to_vec();
            let mut hs = head.clone();
            hs.sort_by_key(|&i| (self.out_secs[i].rank, i));
            let mut ts = tail.clone();
            ts.sort_by_key(|&i| (self.out_secs[i].rank, i));
            let mut out = hs;
            out.extend_from_slice(&tls);
            out.extend_from_slice(&ts);
            return out;
        }
        v.sort_by_key(|&i| (self.out_secs[i].rank, i));
        v
    }

    pub(super) fn compute_phnum(&self) -> u64 {
        let mut n: u64 = 0;
        if self.dynamic_out {
            n += 1; // PT_PHDR (headers are mapped by the first R load)
        }
        if self.dynamic_out && !self.shared_out {
            n += 1; // PT_INTERP
        }
        let include_headers = self.dynamic_out;
        let groups = [Group::Rx, Group::R, Group::Rw];
        for g in groups {
            let any = self.out_secs.iter().any(|s| s.group == g);
            if any {
                n += 1;
            }
        }
        if include_headers && !self.out_secs.iter().any(|s| s.group == Group::R) {
            n += 1; // header-only R load
        }
        if self.dynamic_out {
            n += 1; // PT_DYNAMIC
        }
        if self.out_secs.iter().any(|s| s.is_tls) {
            n += 1; // PT_TLS
        }
        n += 1; // PT_GNU_STACK
        n
    }

    pub(super) fn layout(&mut self) {
        let ehsize: u64 = if self.is64 { 64 } else { 52 };
        let phentsize: u64 = if self.is64 { 56 } else { 32 };
        self.phnum = self.compute_phnum();
        self.header_size = ehsize + self.phnum * phentsize;
        let include_headers = self.dynamic_out;
        let seq: Vec<Group> = if include_headers {
            vec![Group::R, Group::Rx, Group::Rw]
        } else {
            vec![Group::Rx, Group::R, Group::Rw]
        };
        let mut file_off: u64 = self.header_size;
        self.loads.clear();
        for (gi, g) in seq.iter().enumerate() {
            let secs = self.group_secs(*g);
            if secs.is_empty() {
                if include_headers && gi == 0 {
                    self.loads.push(SegDesc {
                        ty: PT_LOAD,
                        flags: 4,
                        offset: 0,
                        vaddr: self.bias_out,
                        filesz: self.header_size,
                        memsz: self.header_size,
                        align: 0x1000,
                    });
                }
                continue;
            }
            let first_group = include_headers && gi == 0;
            if first_group {
                file_off = self.header_size;
            } else {
                file_off = align_up(file_off, 0x1000);
            }
            let seg_offset = if first_group { 0 } else { file_off };
            let seg_vaddr = self.bias_out + seg_offset;
            let mut max_file_end = seg_offset;
            let mut max_end = seg_offset;
            if first_group {
                max_file_end = max_file_end.max(self.header_size);
                max_end = max_end.max(self.header_size);
            }
            for &si in &secs {
                let al = self.out_secs[si].align.max(1);
                file_off = align_up(file_off, al);
                let sz = self.out_secs[si].data.len() as u64;
                self.out_secs[si].offset = file_off;
                self.out_secs[si].addr = self.bias_out + file_off;
                file_off += sz;
                if self.out_secs[si].ty != SHT_NOBITS {
                    max_file_end = max_file_end.max(file_off);
                }
                max_end = max_end.max(file_off);
            }
            let flags = match g {
                Group::Rx => 5,
                Group::R => 4,
                Group::Rw => 6,
                Group::None => 4,
            };
            self.loads.push(SegDesc {
                ty: PT_LOAD,
                flags,
                offset: seg_offset,
                vaddr: seg_vaddr,
                filesz: max_file_end - seg_offset,
                memsz: max_end - seg_offset,
                align: 0x1000,
            });
        }
        // TLS info.
        let tls_secs = self.group_secs(Group::Rw);
        let tls_list: Vec<usize> = tls_secs
            .into_iter()
            .filter(|&i| self.out_secs[i].is_tls)
            .collect();
        if let Some(&first) = tls_list.first() {
            self.tls_start = Some(self.out_secs[first].addr);
            let last = *tls_list.last().unwrap();
            let raw_total = self.out_secs[last].addr + self.out_secs[last].data.len() as u64
                - self.out_secs[first].addr;
            // Thread pointer offsets place the TLS block below TP with the
            // block end rounded up to the maximum TLS alignment (matching
            // glibc's _dl_determine_tlsoffset and GNU ld's TPOFF values).
            let max_align = tls_list
                .iter()
                .map(|&i| self.out_secs[i].align.max(1))
                .max()
                .unwrap_or(1);
            self.tls_total = align_up(raw_total, max_align);
        }
    }

    pub(super) fn tls_off_of_outsec(&self, out_idx: usize, chunk: u64) -> u64 {
        match self.tls_start {
            Some(start) => self.out_secs[out_idx].addr + chunk - start,
            None => 0,
        }
    }

    pub(super) fn post_layout_synths(&mut self) {
        let mut m: HashMap<String, u64> = HashMap::new();
        let gotplt_addr = self.kind_index(SecKind::GotPlt).map(|i| self.out_secs[i].addr);
        let got_addr = self.kind_index(SecKind::Got).map(|i| self.out_secs[i].addr);
        let got_base = gotplt_addr.or(got_addr).unwrap_or(0);
        m.insert("_GLOBAL_OFFSET_TABLE_".to_string(), got_base);
        m.insert("__ehdr_start".to_string(), self.bias_out);

        // RW load bounds.
        let rw_secs = self.group_secs(Group::Rw);
        let rw_start = rw_secs.first().map(|&i| self.out_secs[i].addr).unwrap_or(0);
        let rw_end = rw_secs
            .last()
            .map(|&i| self.out_secs[i].addr + self.out_secs[i].data.len() as u64)
            .unwrap_or(0);
        let mut first_bss: Option<u64> = None;
        let mut last_data_end: u64 = rw_start;
        for &i in &rw_secs {
            let s = &self.out_secs[i];
            if s.ty == SHT_NOBITS && first_bss.is_none() {
                first_bss = Some(s.addr);
            }
            if s.ty != SHT_NOBITS {
                last_data_end = s.addr + s.data.len() as u64;
            }
        }
        m.insert("__bss_start".to_string(), first_bss.unwrap_or(rw_end));
        m.insert("_edata".to_string(), last_data_end);
        m.insert("edata".to_string(), last_data_end);
        m.insert("_end".to_string(), rw_end);
        m.insert("__end__".to_string(), rw_end);
        m.insert("__data_start".to_string(), rw_start);

        let rx_secs = self.group_secs(Group::Rx);
        let rx_end = rx_secs
            .last()
            .map(|&i| self.out_secs[i].addr + self.out_secs[i].data.len() as u64)
            .unwrap_or(0);
        m.insert("_etext".to_string(), rx_end);
        m.insert("etext".to_string(), rx_end);
        m.insert("__etext".to_string(), rx_end);

        let iplt = self.kind_index(SecKind::RelaIplt);
        let (is, ie) = match iplt {
            Some(i) => (
                self.out_secs[i].addr,
                self.out_secs[i].addr + self.out_secs[i].data.len() as u64,
            ),
            None => (0, 0),
        };
        m.insert("__rela_iplt_start".to_string(), is);
        m.insert("__rela_iplt_end".to_string(), ie);
        m.insert("__rel_iplt_start".to_string(), is);
        m.insert("__rel_iplt_end".to_string(), ie);

        for (stem, base) in [
            (".init_array", "__init_array"),
            (".preinit_array", "__preinit_array"),
            (".fini_array", "__fini_array"),
        ] {
            let (s, e) = match self.name_index(stem) {
                Some(i) => (
                    self.out_secs[i].addr,
                    self.out_secs[i].addr + self.out_secs[i].data.len() as u64,
                ),
                None => (rw_start, rw_start),
            };
            m.insert(format!("{}_start", base), s);
            m.insert(format!("{}_end", base), e);
        }

        // __start_X / __stop_X for referenced names.
        let names: Vec<String> = self.gorder.clone();
        for name in &names {
            for (pfx, is_start) in [("__start_", true), ("__stop_", false)] {
                if let Some(secname) = name.strip_prefix(pfx) {
                    let mut start: Option<u64> = None;
                    let mut end: u64 = 0;
                    for s in &self.out_secs {
                        if s.name == secname {
                            if start.is_none() || s.addr < start.unwrap() {
                                start = Some(s.addr);
                            }
                            end = end.max(s.addr + s.data.len() as u64);
                        }
                    }
                    let v = if is_start {
                        start.unwrap_or(0)
                    } else {
                        end
                    };
                    m.insert(name.clone(), v);
                }
            }
        }
        self.synth_values = m;
    }

}

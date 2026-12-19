use super::*;

impl Linker {
    // ----- dynamic sections -----

    pub(super) fn sec_addr(&self, kind: SecKind) -> u64 {
        self.kind_index(kind).map(|i| self.out_secs[i].addr).unwrap_or(0)
    }
    pub(super) fn sec_size(&self, kind: SecKind) -> u64 {
        self.kind_index(kind).map(|i| self.out_secs[i].data.len() as u64).unwrap_or(0)
    }

    pub(super) fn set_sec_data(&mut self, kind: SecKind, data: Vec<u8>) -> Result<(), String> {
        if let Some(i) = self.kind_index(kind) {
            if data.len() != self.out_secs[i].data.len() {
                return Err(format!("internal size mismatch for section {}", self.out_secs[i].name));
            }
            self.out_secs[i].data = data;
        }
        Ok(())
    }

    /// Build .gnu.version/.gnu.version_r contents from per-symbol version
    /// info captured at registration. No-op when nothing is versioned.
    pub(super) fn compute_versions(&mut self) {
        let mut versym: Vec<u16> = vec![0];
        // (soname, vername) -> vna_other (global index starting at 2)
        let mut index_of: HashMap<(String, String), u16> = HashMap::new();
        let mut libs_order: Vec<String> = Vec::new();
        let mut per_lib: Vec<(String, Vec<(u16, String)>)> = Vec::new();
        let mut next_other: u16 = 2;
        for e in &self.dynsyms {
            match &e.version {
                Some((ver, soname)) => {
                    let key = (soname.clone(), ver.clone());
                    let other = *index_of.entry(key.clone()).or_insert_with(|| {
                        let o = next_other;
                        next_other += 1;
                        o
                    });
                    if !libs_order.contains(soname) {
                        libs_order.push(soname.clone());
                        per_lib.push((soname.clone(), Vec::new()));
                    }
                    let entry = per_lib.iter_mut().find(|(s, _)| s == soname).unwrap();
                    if !entry.1.iter().any(|(o, _)| *o == other) {
                        entry.1.push((other, ver.clone()));
                    }
                    versym.push(other);
                }
                None => versym.push(1),
            }
        }
        if per_lib.is_empty() {
            self.versym_vals = Vec::new();
            self.verneed_bytes = Vec::new();
            self.verneed_count = 0;
            return;
        }
        let mut bytes: Vec<u8> = Vec::new();
        let nlibs = per_lib.len();
        for (li, (soname, vers)) in per_lib.iter().enumerate() {
            let file_off = self.dynstr.add(soname);
            let vn_next: u32 = if li + 1 < nlibs { 16 + 16 * vers.len() as u32 } else { 0 };
            bytes.extend_from_slice(&1u16.to_le_bytes()); // vn_version
            bytes.extend_from_slice(&(vers.len() as u16).to_le_bytes()); // vn_cnt
            bytes.extend_from_slice(&file_off.to_le_bytes());
            bytes.extend_from_slice(&16u32.to_le_bytes()); // vn_aux
            bytes.extend_from_slice(&vn_next.to_le_bytes());
            for (ai, (other, ver)) in vers.iter().enumerate() {
                let name_off = self.dynstr.add(ver);
                bytes.extend_from_slice(&elf_hash(ver).to_le_bytes());
                bytes.extend_from_slice(&0u16.to_le_bytes()); // vna_flags
                bytes.extend_from_slice(&other.to_le_bytes());
                bytes.extend_from_slice(&name_off.to_le_bytes());
                let anext: u32 = if ai + 1 < vers.len() { 16 } else { 0 };
                bytes.extend_from_slice(&anext.to_le_bytes());
            }
        }
        self.versym_vals = versym;
        self.verneed_bytes = bytes;
        self.verneed_count = nlibs;
    }

    pub(super) fn build_dynsym_bytes(&self) -> Vec<u8> {
        let mut out: Vec<u8> = Vec::new();
        let put = |out: &mut Vec<u8>, name_off: u32, info: u8, other: u8, shndx: u16, value: u64, size: u64, is64: bool| {
            if is64 {
                out.extend_from_slice(&name_off.to_le_bytes());
                out.push(info);
                out.push(other);
                out.extend_from_slice(&shndx.to_le_bytes());
                out.extend_from_slice(&value.to_le_bytes());
                out.extend_from_slice(&size.to_le_bytes());
            } else {
                out.extend_from_slice(&name_off.to_le_bytes());
                out.extend_from_slice(&(value as u32).to_le_bytes());
                out.extend_from_slice(&(size as u32).to_le_bytes());
                out.push(info);
                out.push(other);
                out.extend_from_slice(&shndx.to_le_bytes());
            }
        };
        put(&mut out, 0, 0, 0, 0, 0, 0, self.is64);
        for e in &self.dynsyms {
            let noff = self.dynstr.get(&e.name);
            match &e.src {
                DynSrc::External(sym) => {
                    // COPY-relocated symbols are DEFINED dynsym entries at
                    // the copy slot (GNU ld does this; an UND entry makes
                    // ld.so skip/zero the copy for weak symbols).
                    if let Some(&ci) = self.copy_map.get(&e.name) {
                        if let Some(bi) = self.kind_index(SecKind::Bss) {
                            let value = self.out_secs[bi].addr + self.copies[ci].off;
                            put(&mut out, noff, sym.info, sym.other, (bi + 1) as u16, value, sym.size, self.is64);
                        } else {
                            put(&mut out, noff, sym.info, sym.other, 0, 0, sym.size, self.is64);
                        }
                    } else {
                        put(&mut out, noff, sym.info, sym.other, 0, 0, sym.size, self.is64);
                    }
                }
                DynSrc::Undef { bind, ty, other, size } => {
                    put(&mut out, noff, (*bind << 4) | (*ty & 0xf), *other, 0, 0, *size, self.is64);
                }
                DynSrc::Defined { oid, symi } => {
                    let s = self.sym(*oid, *symi).cloned().unwrap_or(ElfSymbol { name: String::new(), info: 0, other: 0, shndx: 0, value: 0, size: 0 });
                    if s.shndx == SHN_ABS {
                        put(&mut out, noff, s.info, s.other, SHN_ABS, s.value, s.size, self.is64);
                    } else if let Some(sec) = self.def_sec_vec(*oid, *symi) {
                        if let Some(&(oi, chunk)) = self.sec_map.get(&(*oid, sec)) {
                            let (value, shndx) = if self.out_secs[oi].is_tls {
                                (self.tls_off_of_outsec(oi, chunk) + s.value, (oi + 1) as u16)
                            } else {
                                (self.out_secs[oi].addr + chunk + s.value, (oi + 1) as u16)
                            };
                            put(&mut out, noff, s.info, s.other, shndx, value, s.size, self.is64);
                        } else {
                            put(&mut out, noff, s.info, s.other, 0, 0, s.size, self.is64);
                        }
                    } else {
                        put(&mut out, noff, s.info, s.other, SHN_ABS, s.value, s.size, self.is64);
                    }
                }
                DynSrc::Common { name } => {
                    let (bind, ty, other, size) = match self.globals.get(name) {
                        Some(GKind::Common { oid, symi, bind, .. }) => {
                            let s = self.sym(*oid, *symi);
                            let ty = s.map(|x| x.ty()).unwrap_or(STT_OBJECT);
                            let other = s.map(|x| x.other).unwrap_or(0);
                            let sz = self.global_common.get(name).map(|c| c.size).unwrap_or(0);
                            (*bind, ty, other, sz)
                        }
                        _ => (STB_GLOBAL, STT_OBJECT, 0, 0),
                    };
                    let (value, shndx) = match self.global_common.get(name) {
                        Some(c) if c.is_tls => {
                            if let Some(ti) = self.kind_index(SecKind::Tbss) {
                                (self.tls_off_of_outsec(ti, c.off), (ti + 1) as u16)
                            } else {
                                (c.off, SHN_ABS)
                            }
                        }
                        Some(c) => {
                            if let Some(bi) = self.kind_index(SecKind::Bss) {
                                (self.out_secs[bi].addr + c.off, (bi + 1) as u16)
                            } else {
                                (c.off, SHN_ABS)
                            }
                        }
                        None => (0, 0),
                    };
                    put(&mut out, noff, (bind << 4) | (ty & 0xf), other, shndx, value, size, self.is64);
                }
            }
        }
        out
    }

    pub(super) fn build_dynamic_sections(&mut self) -> Result<(), String> {
        if !self.dynamic_out {
            if !self.iplt_relocs.is_empty() {
                let mut data: Vec<u8> = Vec::new();
                if self.is64 {
                    let mut v: Vec<(u64, i64)> = self.iplt_relocs.clone();
                    v.sort_by_key(|x| x.0);
                    for (off, add) in v {
                        data.extend_from_slice(&off.to_le_bytes());
                        data.extend_from_slice(&((37u64).to_le_bytes()));
                        data.extend_from_slice(&add.to_le_bytes());
                    }
                } else {
                    let mut v: Vec<(u64, i64)> = self.iplt_relocs.clone();
                    v.sort_by_key(|x| x.0);
                    for (off, _) in v {
                        data.extend_from_slice(&(off as u32).to_le_bytes());
                        data.extend_from_slice(&((42u32).to_le_bytes()));
                    }
                }
                self.set_sec_data(SecKind::RelaIplt, data)?;
            }
            return Ok(());
        }
        // dynsym
        let ds = self.build_dynsym_bytes();
        self.set_sec_data(SecKind::Dynsym, ds)?;
        // dynstr (already sized; copy builder data)
        let dstr = self.dynstr.data.clone();
        self.set_sec_data(SecKind::Dynstr, dstr)?;
        if self.verneed_count > 0 {
            let mut vdata: Vec<u8> = Vec::new();
            for v in &self.versym_vals { vdata.extend_from_slice(&v.to_le_bytes()); }
            self.set_sec_data(SecKind::Versym, vdata)?;
            let vb = self.verneed_bytes.clone();
            self.set_sec_data(SecKind::Verneed, vb)?;
        }
        // hash
        {
            let count = self.dynsyms.len() + 1;
            let nbucket = count.max(1) as u32;
            let mut buckets = vec![0u32; nbucket as usize];
            let mut chains = vec![0u32; count];
            for (i, e) in self.dynsyms.iter().enumerate() {
                let idx = (i + 1) as u32;
                let b = (elf_hash(&e.name) % nbucket) as usize;
                chains[idx as usize] = buckets[b];
                buckets[b] = idx;
            }
            let mut data: Vec<u8> = Vec::new();
            data.extend_from_slice(&nbucket.to_le_bytes());
            data.extend_from_slice(&(count as u32).to_le_bytes());
            for b in &buckets {
                data.extend_from_slice(&b.to_le_bytes());
            }
            for c in &chains {
                data.extend_from_slice(&c.to_le_bytes());
            }
            self.set_sec_data(SecKind::Hash, data)?;
        }
        // relocations
        {
            let mut dyn_data: Vec<u8> = Vec::new();
            let mut plt_data: Vec<u8> = Vec::new();
            let put = |data: &mut Vec<u8>, r: &DynRelocOut, is64: bool| {
                if is64 {
                    data.extend_from_slice(&r.offset.to_le_bytes());
                    let info = ((r.sym as u64) << 32) | (r.ty as u64);
                    data.extend_from_slice(&info.to_le_bytes());
                    data.extend_from_slice(&r.addend.to_le_bytes());
                } else {
                    data.extend_from_slice(&(r.offset as u32).to_le_bytes());
                    let info = ((r.sym as u32) << 8) | (r.ty & 0xff);
                    data.extend_from_slice(&info.to_le_bytes());
                }
            };
            for r in &self.dyn_relocs {
                if r.jmp {
                    put(&mut plt_data, r, self.is64);
                } else {
                    put(&mut dyn_data, r, self.is64);
                }
            }
            self.set_sec_data(SecKind::RelaDyn, dyn_data)?;
            self.set_sec_data(SecKind::RelaPlt, plt_data)?;
        }
        // dynamic tags
        {
            let tags = self.build_dynamic_tags();
            let mut data: Vec<u8> = Vec::new();
            for (t, v) in &tags {
                if self.is64 {
                    data.extend_from_slice(&t.to_le_bytes());
                    data.extend_from_slice(&v.to_le_bytes());
                } else {
                    data.extend_from_slice(&(*t as i32).to_le_bytes());
                    data.extend_from_slice(&(*v as u32).to_le_bytes());
                }
            }
            if data.len() != self.sec_size(SecKind::Dynamic) as usize {
                return Err(format!("internal dynamic section size mismatch: built {} allocated {}", data.len(), self.sec_size(SecKind::Dynamic)));
            }
            self.set_sec_data(SecKind::Dynamic, data)?;
        }
        Ok(())
    }

    pub(super) fn build_dynamic_tags(&self) -> Vec<(i64, u64)> {
        let mut tags: Vec<(i64, u64)> = Vec::new();
        for &off in &self.needed_offsets {
            tags.push((1, off as u64));
        }
        if let Some(off) = self.rpath_off {
            tags.push((15, off as u64)); // DT_RPATH
        }
        tags.push((4, self.sec_addr(SecKind::Hash)));
        tags.push((5, self.sec_addr(SecKind::Dynstr)));
        tags.push((6, self.sec_addr(SecKind::Dynsym)));
        tags.push((10, self.sec_size(SecKind::Dynstr)));
        tags.push((11, if self.is64 { 24 } else { 16 }));
        if self.verneed_count > 0 {
            tags.push((0x6ffffff0, self.sec_addr(SecKind::Versym)));
            tags.push((0x6ffffffe, self.sec_addr(SecKind::Verneed)));
            tags.push((0x6fffffff, self.verneed_count as u64));
        }
        if self.et_dyn && !self.shared_out {
            // PIE main program: ld.so expects a DT_DEBUG slot (filled at runtime).
            tags.push((21, 0));
        }
        if let Some(i) = self.name_index(".init") {
            tags.push((12, self.out_secs[i].addr));
        }
        if let Some(i) = self.name_index(".fini") {
            tags.push((13, self.out_secs[i].addr));
        }
        if let Some(i) = self.name_index(".init_array") {
            tags.push((25, self.out_secs[i].addr));
            tags.push((27, self.out_secs[i].data.len() as u64));
        }
        if let Some(i) = self.name_index(".fini_array") {
            tags.push((26, self.out_secs[i].addr));
            tags.push((28, self.out_secs[i].data.len() as u64));
        }
        if let Some(i) = self.name_index(".preinit_array") {
            tags.push((32, self.out_secs[i].addr));
            tags.push((33, self.out_secs[i].data.len() as u64));
        }
        let has_dyn = self.dyn_relocs.iter().any(|r| !r.jmp);
        let has_plt = self.dyn_relocs.iter().any(|r| r.jmp);
        if has_dyn {
            if self.is64 {
                tags.push((7, self.sec_addr(SecKind::RelaDyn)));
                tags.push((8, self.sec_size(SecKind::RelaDyn)));
                tags.push((9, 24));
            } else {
                tags.push((17, self.sec_addr(SecKind::RelaDyn)));
                tags.push((18, self.sec_size(SecKind::RelaDyn)));
                tags.push((19, 8));
            }
        }
        if has_plt {
            tags.push((23, self.sec_addr(SecKind::RelaPlt)));
            tags.push((2, self.sec_size(SecKind::RelaPlt)));
            tags.push((20, 7));
        }
        if self.kind_index(SecKind::GotPlt).is_some() {
            tags.push((3, self.sec_addr(SecKind::GotPlt)));
        }
        if self.text_rel {
            tags.push((22, 0));
        }
        tags.push((0, 0));
        tags
    }

    pub(super) fn finish(&mut self) -> Result<Vec<u8>, String> {
        // Append symtab/strtab/shstrtab out sections.
        let symtab_idx;
        let strtab_idx;
        let shstrtab_idx;
        if !self.strip {
            symtab_idx = self.out_secs.len();
            self.out_secs.push(OutSec { name: ".symtab".to_string(), ty: SHT_SYMTAB, flags: 0, align: 8, entsize: if self.is64 { 24 } else { 16 }, data: Vec::new(), group: Group::None, rank: 0, kind: SecKind::Symtab, is_tls: false, link: 0, info: 0, addr: 0, offset: 0 });
            strtab_idx = self.out_secs.len();
            self.out_secs.push(OutSec { name: ".strtab".to_string(), ty: SHT_STRTAB, flags: 0, align: 1, entsize: 0, data: Vec::new(), group: Group::None, rank: 0, kind: SecKind::Strtab, is_tls: false, link: 0, info: 0, addr: 0, offset: 0 });
        } else {
            symtab_idx = usize::MAX;
            strtab_idx = usize::MAX;
        }
        shstrtab_idx = self.out_secs.len();
        self.out_secs.push(OutSec { name: ".shstrtab".to_string(), ty: SHT_STRTAB, flags: 0, align: 1, entsize: 0, data: Vec::new(), group: Group::None, rank: 0, kind: SecKind::Shstrtab, is_tls: false, link: 0, info: 0, addr: 0, offset: 0 });

        // Link/info fixups (indices are out_secs position + 1 for NULL).
        let idx1 = |pos: Option<usize>| -> usize { pos.map(|p| p + 1).unwrap_or(0) };
        let dynsym_i = self.kind_index(SecKind::Dynsym);
        let dynstr_i = self.kind_index(SecKind::Dynstr);
        let hash_i = self.kind_index(SecKind::Hash);
        let rela_dyn_i = self.kind_index(SecKind::RelaDyn);
        let rela_plt_i = self.kind_index(SecKind::RelaPlt);
        let rela_iplt_i = self.kind_index(SecKind::RelaIplt);
        let dyn_i = self.kind_index(SecKind::Dynamic);
        if let Some(i) = dynsym_i {
            self.out_secs[i].link = idx1(dynstr_i);
            self.out_secs[i].info = 1;
        }
        if let Some(i) = hash_i {
            self.out_secs[i].link = idx1(dynsym_i);
        }
        if let Some(i) = rela_dyn_i {
            self.out_secs[i].link = idx1(dynsym_i);
        }
        if let Some(i) = rela_plt_i {
            self.out_secs[i].link = idx1(dynsym_i);
        }
        if let Some(i) = rela_iplt_i {
            self.out_secs[i].link = if symtab_idx != usize::MAX { symtab_idx + 1 } else { 0 };
        }
        if let Some(i) = dyn_i {
            self.out_secs[i].link = idx1(dynstr_i);
        }
        if let Some(i) = self.kind_index(SecKind::Versym) {
            self.out_secs[i].link = idx1(dynsym_i);
        }
        if let Some(i) = self.kind_index(SecKind::Verneed) {
            self.out_secs[i].link = idx1(dynstr_i);
            self.out_secs[i].info = self.verneed_count as u32;
        }
        if symtab_idx != usize::MAX {
            self.out_secs[symtab_idx].link = strtab_idx + 1;
        }

        if !self.strip {
            let (data, strdata, locals) = self.build_symtab(symtab_idx);
            self.out_secs[symtab_idx].data = data;
            self.out_secs[symtab_idx].info = locals as u32;
            self.out_secs[strtab_idx].data = strdata;
        }

        // shstrtab
        let mut shstr = StrTab::new();
        let mut name_offs: Vec<u32> = Vec::new();
        for s in &self.out_secs {
            name_offs.push(shstr.add(&s.name));
        }
        self.out_secs[shstrtab_idx].data = shstr.data.clone();

        // Entry.
        let entry_val: u64 = if self.shared_out {
            0
        } else {
            let id = SymId::Global(self.entry.clone());
            self.resolve_id(&id).addr
        };
        let etype: u16 = if self.et_dyn { ET_DYN } else { ET_EXEC };

        // Non-alloc file offsets.
        let mut cursor: u64 = self.header_size;
        for s in &self.out_secs {
            if s.group != Group::None && s.ty != SHT_NOBITS {
                cursor = cursor.max(s.offset + s.data.len() as u64);
            }
        }
        cursor = align_up(cursor, 8);
        let mut sym_str_offsets: Vec<u64> = vec![0; self.out_secs.len()];
        for i in 0..self.out_secs.len() {
            if self.out_secs[i].group == Group::None {
                let al = align_up(cursor, self.out_secs[i].align.max(1));
                sym_str_offsets[i] = al;
                cursor = al + self.out_secs[i].data.len() as u64;
            }
        }
        let shentsize: u64 = if self.is64 { 64 } else { 40 };
        let shoff = align_up(cursor, 8);
        let shnum = self.out_secs.len() as u64 + 1;
        let total = shoff + shnum * shentsize;
        let mut file = vec![0u8; total as usize];

        // Phdrs.
        let mut phdrs: Vec<SegDesc> = Vec::new();
        if self.dynamic_out {
            let ehsize = if self.is64 { 64u64 } else { 52 };
            let phentsize = if self.is64 { 56u64 } else { 32 };
            let phsz = self.phnum * phentsize;
            phdrs.push(SegDesc {
                ty: PT_PHDR,
                flags: 4,
                offset: ehsize,
                vaddr: self.bias_out + ehsize,
                filesz: phsz,
                memsz: phsz,
                align: if self.is64 { 8 } else { 4 },
            });
        }
        if self.dynamic_out && !self.shared_out {
            if let Some(i) = self.kind_index(SecKind::Interp) {
                let s = &self.out_secs[i];
                phdrs.push(SegDesc { ty: PT_INTERP, flags: 4, offset: s.offset, vaddr: s.addr, filesz: s.data.len() as u64, memsz: s.data.len() as u64, align: 1 });
            }
        }
        for l in &self.loads.clone() {
            phdrs.push(l.clone());
        }
        if self.dynamic_out {
            if let Some(i) = self.kind_index(SecKind::Dynamic) {
                let s = &self.out_secs[i];
                phdrs.push(SegDesc { ty: PT_DYNAMIC, flags: 6, offset: s.offset, vaddr: s.addr, filesz: s.data.len() as u64, memsz: s.data.len() as u64, align: if self.is64 { 8 } else { 4 } });
            }
        }
        // PT_TLS
        {
            let rw = self.group_secs(Group::Rw);
            let tls_list: Vec<usize> = rw.into_iter().filter(|&i| self.out_secs[i].is_tls).collect();
            if let Some(&first) = tls_list.first() {
                let start_off = self.out_secs[first].offset;
                let start_addr = self.out_secs[first].addr;
                let mut file_end = start_off;
                let mut mem_end = start_off;
                let mut max_align: u64 = 1;
                for &i in &tls_list {
                    let s = &self.out_secs[i];
                    max_align = max_align.max(s.align);
                    if s.ty != SHT_NOBITS {
                        file_end = file_end.max(s.offset + s.data.len() as u64);
                    }
                    mem_end = mem_end.max(s.offset + s.data.len() as u64);
                }
                phdrs.push(SegDesc { ty: PT_TLS_, flags: 4, offset: start_off, vaddr: start_addr, filesz: file_end - start_off, memsz: mem_end - start_off, align: max_align });
            }
        }
        phdrs.push(SegDesc { ty: PT_GNU_STACK, flags: if self.exec_stack { 7 } else { 6 }, offset: 0, vaddr: 0, filesz: 0, memsz: 0, align: 0x10 });
        if phdrs.len() as u64 != self.phnum {
            return Err(format!("internal phdr count mismatch: built {} computed {}", phdrs.len(), self.phnum));
        }

        let ehsize: u64 = if self.is64 { 64 } else { 52 };
        let phentsize: u64 = if self.is64 { 56 } else { 32 };
        let phoff = ehsize;
        // ELF header.
        {
            let mut e: Vec<u8> = Vec::new();
            e.extend_from_slice(&[0x7f, b'E', b'L', b'F']);
            e.push(if self.is64 { 2 } else { 1 });
            e.push(1);
            e.push(1);
            e.push(0);
            e.extend_from_slice(&[0u8; 8]);
            e.extend_from_slice(&etype.to_le_bytes());
            e.extend_from_slice(&self.machine.to_le_bytes());
            e.extend_from_slice(&1u32.to_le_bytes());
            if self.is64 {
                e.extend_from_slice(&entry_val.to_le_bytes());
                e.extend_from_slice(&phoff.to_le_bytes());
                e.extend_from_slice(&shoff.to_le_bytes());
                e.extend_from_slice(&0u32.to_le_bytes());
                e.extend_from_slice(&(ehsize as u16).to_le_bytes());
                e.extend_from_slice(&(phentsize as u16).to_le_bytes());
                e.extend_from_slice(&((phdrs.len() as u16) & 0xffff).to_le_bytes());
                e.extend_from_slice(&(shentsize as u16).to_le_bytes());
                e.extend_from_slice(&(shnum as u16).to_le_bytes());
                e.extend_from_slice(&((shstrtab_idx as u64 + 1) as u16).to_le_bytes());
            } else {
                e.extend_from_slice(&(entry_val as u32).to_le_bytes());
                e.extend_from_slice(&(phoff as u32).to_le_bytes());
                e.extend_from_slice(&(shoff as u32).to_le_bytes());
                e.extend_from_slice(&0u32.to_le_bytes());
                e.extend_from_slice(&(ehsize as u16).to_le_bytes());
                e.extend_from_slice(&(phentsize as u16).to_le_bytes());
                e.extend_from_slice(&((phdrs.len() as u16) & 0xffff).to_le_bytes());
                e.extend_from_slice(&(shentsize as u16).to_le_bytes());
                e.extend_from_slice(&(shnum as u16).to_le_bytes());
                e.extend_from_slice(&((shstrtab_idx as u64 + 1) as u16).to_le_bytes());
            }
            file[..e.len()].copy_from_slice(&e);
        }
        // Phdrs.
        for (i, p) in phdrs.iter().enumerate() {
            let base = (phoff as usize) + i * (phentsize as usize);
            let mut b: Vec<u8> = Vec::new();
            if self.is64 {
                b.extend_from_slice(&p.ty.to_le_bytes());
                b.extend_from_slice(&p.flags.to_le_bytes());
                b.extend_from_slice(&p.offset.to_le_bytes());
                b.extend_from_slice(&p.vaddr.to_le_bytes());
                b.extend_from_slice(&p.vaddr.to_le_bytes());
                b.extend_from_slice(&p.filesz.to_le_bytes());
                b.extend_from_slice(&p.memsz.to_le_bytes());
                b.extend_from_slice(&p.align.to_le_bytes());
            } else {
                b.extend_from_slice(&p.ty.to_le_bytes());
                b.extend_from_slice(&(p.offset as u32).to_le_bytes());
                b.extend_from_slice(&(p.vaddr as u32).to_le_bytes());
                b.extend_from_slice(&(p.vaddr as u32).to_le_bytes());
                b.extend_from_slice(&(p.filesz as u32).to_le_bytes());
                b.extend_from_slice(&(p.memsz as u32).to_le_bytes());
                b.extend_from_slice(&p.flags.to_le_bytes());
                b.extend_from_slice(&(p.align as u32).to_le_bytes());
            }
            file[base..base + b.len()].copy_from_slice(&b);
        }
        // Section data.
        for (i, s) in self.out_secs.iter().enumerate() {
            if s.ty == SHT_NOBITS {
                continue;
            }
            let off = if s.group == Group::None {
                sym_str_offsets[i] as usize
            } else {
                s.offset as usize
            };
            if off + s.data.len() <= file.len() {
                file[off..off + s.data.len()].copy_from_slice(&s.data);
            }
        }
        // Section headers.
        for i in 0..self.out_secs.len() {
            let s = self.out_secs[i].clone();
            let base = (shoff as usize) + (i + 1) * (shentsize as usize);
            let (off, addr) = if s.group == Group::None {
                (sym_str_offsets[i], 0u64)
            } else {
                (s.offset, s.addr)
            };
            let mut b: Vec<u8> = Vec::new();
            if self.is64 {
                b.extend_from_slice(&name_offs[i].to_le_bytes());
                b.extend_from_slice(&s.ty.to_le_bytes());
                b.extend_from_slice(&s.flags.to_le_bytes());
                b.extend_from_slice(&addr.to_le_bytes());
                b.extend_from_slice(&off.to_le_bytes());
                b.extend_from_slice(&(s.data.len() as u64).to_le_bytes());
                b.extend_from_slice(&(s.link as u32).to_le_bytes());
                b.extend_from_slice(&s.info.to_le_bytes());
                b.extend_from_slice(&s.align.to_le_bytes());
                b.extend_from_slice(&s.entsize.to_le_bytes());
            } else {
                b.extend_from_slice(&name_offs[i].to_le_bytes());
                b.extend_from_slice(&s.ty.to_le_bytes());
                b.extend_from_slice(&(s.flags as u32).to_le_bytes());
                b.extend_from_slice(&(addr as u32).to_le_bytes());
                b.extend_from_slice(&(off as u32).to_le_bytes());
                b.extend_from_slice(&(s.data.len() as u32).to_le_bytes());
                b.extend_from_slice(&(s.link as u32).to_le_bytes());
                b.extend_from_slice(&s.info.to_le_bytes());
                b.extend_from_slice(&(s.align as u32).to_le_bytes());
                b.extend_from_slice(&(s.entsize as u32).to_le_bytes());
            }
            file[base..base + b.len()].copy_from_slice(&b);
        }
        Ok(file)
    }

    pub(super) fn build_symtab(&self, _symtab_idx: usize) -> (Vec<u8>, Vec<u8>, usize) {
        let mut strtab = StrTab::new();
        #[derive(Clone)]
        struct OSym {
            name: String,
            info: u8,
            other: u8,
            shndx: u16,
            value: u64,
            size: u64,
        }
        let mut locals: Vec<OSym> = Vec::new();
        locals.push(OSym { name: String::new(), info: 0, other: 0, shndx: 0, value: 0, size: 0 });
        // Section symbols.
        for (i, s) in self.out_secs.iter().enumerate() {
            if matches!(s.kind, SecKind::Symtab | SecKind::Strtab | SecKind::Shstrtab) {
                continue;
            }
            let v = if s.group == Group::None { 0 } else { s.addr };
            locals.push(OSym { name: String::new(), info: STT_SECTION, other: 0, shndx: (i + 1) as u16, value: v, size: 0 });
        }
        let n_section_syms = locals.len();
        let _ = n_section_syms;
        // Named locals.
        for oid in 0..self.objs.len() {
            for symi in 0..self.objs[oid].ef.symbols.len() {
                let s = &self.objs[oid].ef.symbols[symi];
                if s.bind() != STB_LOCAL || s.name.is_empty() {
                    continue;
                }
                if s.ty() == STT_SECTION || s.ty() == 4 {
                    continue;
                }
                if s.shndx == SHN_ABS {
                    locals.push(OSym { name: s.name.clone(), info: s.info, other: s.other, shndx: SHN_ABS, value: s.value, size: s.size });
                } else if s.shndx == SHN_COMMON {
                    if let Some(c) = self.local_common.get(&(oid, symi)) {
                        let (value, shndx) = if c.is_tls {
                            match self.kind_index(SecKind::Tbss) {
                                Some(ti) => (self.tls_off_of_outsec(ti, c.off), (ti + 1) as u16),
                                None => (c.off, SHN_ABS),
                            }
                        } else {
                            match self.kind_index(SecKind::Bss) {
                                Some(bi) => (self.out_secs[bi].addr + c.off, (bi + 1) as u16),
                                None => (c.off, SHN_ABS),
                            }
                        };
                        locals.push(OSym { name: s.name.clone(), info: s.info, other: s.other, shndx, value, size: c.size });
                    }
                } else if s.shndx != 0 {
                    if let Some(sec) = self.def_sec_vec(oid, symi) {
                        if let Some(&(oi, chunk)) = self.sec_map.get(&(oid, sec)) {
                            let value = if self.out_secs[oi].is_tls {
                                self.tls_off_of_outsec(oi, chunk) + s.value
                            } else {
                                self.out_secs[oi].addr + chunk + s.value
                            };
                            locals.push(OSym { name: s.name.clone(), info: s.info, other: s.other, shndx: (oi + 1) as u16, value, size: s.size });
                        }
                    }
                }
            }
        }
        let nlocals = locals.len();
        let mut syms: Vec<OSym> = locals;
        // Globals.
        for name in &self.gorder {
            match self.globals.get(name) {
                Some(GKind::Def { oid, symi }) => {
                    let s = match self.sym(*oid, *symi) {
                        Some(s) => s.clone(),
                        None => continue,
                    };
                    if s.shndx == SHN_ABS {
                        syms.push(OSym { name: name.clone(), info: s.info, other: s.other, shndx: SHN_ABS, value: s.value, size: s.size });
                    } else if let Some(sec) = self.def_sec_vec(*oid, *symi) {
                        if let Some(&(oi, chunk)) = self.sec_map.get(&(*oid, sec)) {
                            let value = if self.out_secs[oi].is_tls {
                                self.tls_off_of_outsec(oi, chunk) + s.value
                            } else {
                                self.out_secs[oi].addr + chunk + s.value
                            };
                            syms.push(OSym { name: name.clone(), info: s.info, other: s.other, shndx: (oi + 1) as u16, value, size: s.size });
                        }
                    }
                }
                Some(GKind::Common { oid, symi, .. }) => {
                    let s = self.sym(*oid, *symi).cloned();
                    let (info, other) = s.as_ref().map(|x| (x.info, x.other)).unwrap_or(((STB_GLOBAL << 4) | STT_OBJECT, 0));
                    if let Some(c) = self.global_common.get(name) {
                        let (value, shndx) = if c.is_tls {
                            match self.kind_index(SecKind::Tbss) {
                                Some(ti) => (self.tls_off_of_outsec(ti, c.off), (ti + 1) as u16),
                                None => (c.off, SHN_ABS),
                            }
                        } else {
                            match self.kind_index(SecKind::Bss) {
                                Some(bi) => (self.out_secs[bi].addr + c.off, (bi + 1) as u16),
                                None => (c.off, SHN_ABS),
                            }
                        };
                        syms.push(OSym { name: name.clone(), info, other, shndx, value, size: c.size });
                    }
                    let _ = info;
                }
                Some(GKind::Shared { sym, .. }) => {
                    if self.dynamic_out {
                        syms.push(OSym { name: name.clone(), info: sym.info, other: sym.other, shndx: 0, value: 0, size: sym.size });
                    }
                }
                Some(GKind::Undef { bind, ty, other, size }) => {
                    if *bind == STB_WEAK || self.shared_out {
                        syms.push(OSym { name: name.clone(), info: (*bind << 4) | (*ty & 0xf), other: *other, shndx: 0, value: 0, size: *size });
                    }
                }
                Some(GKind::Synth) => {
                    let v = *self.synth_values.get(name).unwrap_or(&0);
                    syms.push(OSym { name: name.clone(), info: (STB_GLOBAL << 4) | STT_NOTYPE, other: 0, shndx: SHN_ABS, value: v, size: 0 });
                }
                None => {}
            }
        }
        let mut data: Vec<u8> = Vec::new();
        for s in &syms {
            let noff = strtab.add(&s.name);
            if self.is64 {
                data.extend_from_slice(&noff.to_le_bytes());
                data.push(s.info);
                data.push(s.other);
                data.extend_from_slice(&s.shndx.to_le_bytes());
                data.extend_from_slice(&s.value.to_le_bytes());
                data.extend_from_slice(&s.size.to_le_bytes());
            } else {
                data.extend_from_slice(&noff.to_le_bytes());
                data.extend_from_slice(&(s.value as u32).to_le_bytes());
                data.extend_from_slice(&(s.size as u32).to_le_bytes());
                data.push(s.info);
                data.push(s.other);
                data.extend_from_slice(&s.shndx.to_le_bytes());
            }
        }
        (data, strtab.data, nlocals)
    }
}

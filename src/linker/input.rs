use super::*;

impl Linker {
    pub(super) fn new(objects: &[Vec<u8>], archives: &[Vec<u8>], shared_libs: &[Vec<u8>], opts: &LinkOpts) -> Result<Self, String> {
        // Parse shared libraries first (arch may come from them).
        let mut shared: Vec<SharedLib> = Vec::new();
        for (i, b) in shared_libs.iter().enumerate() {
            let mut ef = crate::elf::parse_elf(b).map_err(|e| format!("shared library {}: {}", i, e))?;
            let bias = file_bias(&ef);
            // Augment with manually parsed .dynsym if the parser gave no
            // defined globals (e.g. stripped system libraries).
            augment_dynsym(&mut ef, bias);
            let soname = extract_soname(&ef, bias);
            let all_versions = shared_symbol_versions(&ef);
            let versions: HashMap<String, String> = all_versions.iter()
                .filter_map(|(n, v)| v.as_ref().map(|vv| (n.clone(), vv.clone())))
                .collect();
            let mut defs: HashMap<String, ElfSymbol> = HashMap::new();
            for s in &ef.symbols {
                if !s.name.is_empty() && s.bind() != STB_LOCAL && s.shndx != 0 {
                    // Compat-only (@) versions must not satisfy unversioned refs.
                    if matches!(all_versions.get(&s.name), Some(None)) { continue; }
                    defs.entry(s.name.clone()).or_insert_with(|| s.clone());
                }
            }
            shared.push(SharedLib { ef, soname, defs, versions });
        }

        let mut objs: Vec<InObj> = Vec::new();
        let mut pending_shared: Vec<Vec<u8>> = Vec::new();
        for (i, b) in objects.iter().enumerate() {
            let ef = crate::elf::parse_elf(b).map_err(|e| format!("object {}: {}", i, e))?;
            if ef.ty == ET_DYN {
                pending_shared.push(b.clone());
                continue;
            }
            if ef.ty != 1 {
                return Err(format!("object {}: unsupported ELF type {} (expected ET_REL)", i, ef.ty));
            }
            let bias = file_bias(&ef);
            objs.push(InObj { ef, bias });
        }
        for b in &pending_shared {
            let mut ef = crate::elf::parse_elf(b).map_err(|e| format!("shared library: {}", e))?;
            let bias = file_bias(&ef);
            augment_dynsym(&mut ef, bias);
            let soname = extract_soname(&ef, bias);
            let all_versions = shared_symbol_versions(&ef);
            let versions: HashMap<String, String> = all_versions.iter()
                .filter_map(|(n, v)| v.as_ref().map(|vv| (n.clone(), vv.clone())))
                .collect();
            let mut defs: HashMap<String, ElfSymbol> = HashMap::new();
            for s in &ef.symbols {
                if !s.name.is_empty() && s.bind() != STB_LOCAL && s.shndx != 0 {
                    // Compat-only (@) versions must not satisfy unversioned refs.
                    if matches!(all_versions.get(&s.name), Some(None)) { continue; }
                    defs.entry(s.name.clone()).or_insert_with(|| s.clone());
                }
            }
            shared.push(SharedLib { ef, soname, defs, versions });
        }

        if objs.is_empty() && shared_libs.is_empty() && pending_shared.is_empty() && archives.is_empty() {
            return Err("no input objects".to_string());
        }

        // Architecture from first regular object, else first pulled/shared input.
        let (is64, machine) = if let Some(o) = objs.first() {
            (o.ef.is64, o.ef.machine)
        } else if let Some(s) = shared.first() {
            (s.ef.is64, s.ef.machine)
        } else {
            (true, EM_X86_64)
        };
        if machine != EM_X86_64 && machine != EM_386 && machine != EM_AARCH64 && machine != EM_RISCV {
            return Err(format!("unsupported machine {} (expected x86-64, i386, aarch64, or riscv64)", machine));
        }
        if matches!(machine, EM_AARCH64 | EM_RISCV) && !is64 {
            return Err(format!("machine {} requires 64-bit ELF", machine));
        }
        for o in &objs {
            if o.ef.is64 != is64 || o.ef.machine != machine {
                return Err(format!("input architecture mismatch: object is {}-bit/machine {}, expected {}-bit/machine {}", if o.ef.is64 { 64 } else { 32 }, o.ef.machine, if is64 { 64 } else { 32 }, machine));
            }
        }
        for s in &shared {
            if s.ef.is64 != is64 || s.ef.machine != machine {
                return Err(format!("shared library architecture mismatch: {}-bit/machine {}, expected {}-bit/machine {}", if s.ef.is64 { 64 } else { 32 }, s.ef.machine, if is64 { 64 } else { 32 }, machine));
            }
        }

        let et_dyn = opts.shared || opts.pie;
        let dynamic_out = opts.shared || opts.pie || !shared.is_empty() || !opts.needed.is_empty();
        let bias_out = if et_dyn {
            opts.image_base.unwrap_or(0)
        } else {
            opts.image_base.unwrap_or(0x400000)
        };

        // Parse archives.
        let mut arch_members: Vec<Vec<(usize, ElfFile)>> = Vec::new();
        for (ai, ab) in archives.iter().enumerate() {
            let members = crate::elf::parse_ar(ab).map_err(|e| format!("archive {}: {}", ai, e))?;
            let mut v: Vec<(usize, ElfFile)> = Vec::new();
            for (mi, m) in members.iter().enumerate() {
                let name = m.name.trim_end_matches('/');
                if name == "/" || name == "//" || name.is_empty() {
                    continue;
                }
                if let Ok(ef) = crate::elf::parse_elf(&m.data) {
                    if ef.ty == 1 && ef.is64 == is64 && ef.machine == machine {
                        v.push((mi, ef));
                    }
                }
            }
            arch_members.push(v);
        }

        let mut lk = Linker {
            entry: opts.entry.clone(),
            shared_out: opts.shared,
            strip: opts.strip,
            gc_sections: opts.gc_sections,
            needed_opt: opts.needed.clone(),
            is64,
            machine,
            objs,
            shared,
            globals: HashMap::new(),
            gorder: Vec::new(),
            multi_errors: Vec::new(),
            kept: HashSet::new(),
            out_secs: Vec::new(),
            sec_map: HashMap::new(),
            got_entries: Vec::new(),
            got_map: HashMap::new(),
            gd_map: HashMap::new(),
            desc_map: HashMap::new(),
            plt_entries: Vec::new(),
            plt_map: HashMap::new(),
            copies: Vec::new(),
            copy_map: HashMap::new(),
            dyn_plans: Vec::new(),
            iplt_plans: Vec::new(),
            dynsyms: Vec::new(),
            verneed_bytes: Vec::new(),
            versym_vals: Vec::new(),
            verneed_count: 0,
            dyn_map: HashMap::new(),
            dynstr: StrTab::new(),
            global_common: HashMap::new(),
            local_common: HashMap::new(),
            synth_values: HashMap::new(),
            need_got_base: false,
            got_table_ref: false,
            exec_stack: false,
            scan_errors: Vec::new(),
            dynamic_out,
            et_dyn,
            bias_out,
            header_size: 0,
            phnum: 0,
            loads: Vec::new(),
            tls_total: 0,
            tls_start: None,
            dyn_relocs: Vec::new(),
            iplt_relocs: Vec::new(),
            text_rel: false,
            needed_names: Vec::new(),
            needed_offsets: Vec::new(),
            rpath: opts.rpath.clone(),
            rpath_off: None,
        };
        lk.pull_archives(&arch_members);
        if lk.objs.is_empty() {
            return Err("no input objects".to_string());
        }
        lk.exec_stack = lk.objs.iter().any(|o| o.ef.symbols.iter().any(|s| s.name == "__rcc_needs_execstack" && s.shndx != 0));
        Ok(lk)
    }

    pub(super) fn run(&mut self) -> Result<Vec<u8>, String> {
        self.build_globals();
        if !self.multi_errors.is_empty() {
            let mut v: Vec<String> = self.multi_errors.iter().take(20).cloned().collect();
            if self.multi_errors.len() > 20 {
                v.push(format!("... and {} more", self.multi_errors.len() - 20));
            }
            return Err(v.join("\n"));
        }
        self.apply_synths();
        self.check_undefined()?;
        self.compute_kept();
        self.build_out_secs();
        self.preregister_exports();
        self.scan_relocs();
        if !self.scan_errors.is_empty() {
            let mut v: Vec<String> = self.scan_errors.iter().take(20).cloned().collect();
            if self.scan_errors.len() > 20 {
                v.push(format!("... and {} more errors", self.scan_errors.len() - 20));
            }
            return Err(v.join("\n"));
        }
        self.create_synthetics();
        self.layout();
        self.post_layout_synths();
        self.apply_relocs()?;
        self.build_dynamic_sections()?;
        self.finish()
    }

    // ----- archives -----

    pub(super) fn pull_archives(&mut self, arch_members: &[Vec<(usize, ElfFile)>]) {
        if arch_members.iter().all(|a| a.is_empty()) {
            return;
        }
        let mut pulled: HashSet<(usize, usize)> = HashSet::new();
        loop {
            let mut progress = false;
            for (ai, members) in arch_members.iter().enumerate() {
                for (mi, mem) in members.iter() {
                    if pulled.contains(&(ai, *mi)) {
                        continue;
                    }
                    // Current undefined / common sets over included objects.
                    let (want_strong, want_any) = self.current_wants();
                    let mut take = false;
                    for s in &mem.symbols {
                        if s.name.is_empty() || s.bind() == STB_LOCAL || s.shndx == 0 {
                            continue;
                        }
                        if want_strong.contains(&s.name) {
                            take = true;
                            break;
                        }
                        if want_any.contains(&s.name) && s.bind() == STB_GLOBAL && s.shndx != SHN_COMMON {
                            take = true;
                            break;
                        }
                    }
                    if take {
                        pulled.insert((ai, *mi));
                        let bias = file_bias(mem);
                        self.objs.push(InObj { ef: mem.clone(), bias });
                        progress = true;
                    }
                }
            }
            if !progress {
                break;
            }
        }
    }

    pub(super) fn current_wants(&self) -> (HashSet<String>, HashSet<String>) {
        let mut defined: HashSet<String> = HashSet::new();
        for s in &self.shared {
            for n in s.defs.keys() {
                defined.insert(n.clone());
            }
        }
        let mut strong: HashSet<String> = HashSet::new();
        let mut any: HashSet<String> = HashSet::new();
        let mut commons: HashSet<String> = HashSet::new();
        for o in &self.objs {
            for s in &o.ef.symbols {
                if s.name.is_empty() || s.bind() == STB_LOCAL {
                    continue;
                }
                if s.shndx == SHN_COMMON {
                    commons.insert(s.name.clone());
                } else if s.shndx != 0 {
                    defined.insert(s.name.clone());
                }
            }
        }
        for o in &self.objs {
            for s in &o.ef.symbols {
                if s.name.is_empty() || s.shndx != 0 || defined.contains(&s.name) {
                    continue;
                }
                if s.bind() == STB_GLOBAL {
                    strong.insert(s.name.clone());
                }
            }
        }
        for c in &commons {
            if !defined.contains(c) {
                any.insert(c.clone());
            }
        }
        for s in strong.iter() {
            any.insert(s.clone());
        }
        if !self.shared_out && !defined.contains(&self.entry) {
            strong.insert(self.entry.clone());
            any.insert(self.entry.clone());
        }
        (strong, any)
    }

    // ----- global resolution -----

    pub(super) fn build_globals(&mut self) {
        let (g, order, errs) = build_globals_map(&self.objs, &self.shared);
        self.globals = g;
        self.gorder = order;
        self.multi_errors = errs;
    }

    pub(super) fn apply_synths(&mut self) {
        let names: Vec<String> = self.gorder.clone();
        for name in names {
            let is_undef = matches!(self.globals.get(&name), Some(GKind::Undef { .. }));
            if is_undef && is_synth_candidate(&name, &self.objs) {
                self.globals.insert(name.clone(), GKind::Synth);
            }
        }
        if self.globals.contains_key("_GLOBAL_OFFSET_TABLE_") {
            self.got_table_ref = true;
        }
    }

    pub(super) fn check_undefined(&self) -> Result<(), String> {
        let mut undef: Vec<String> = Vec::new();
        for name in &self.gorder {
            if let Some(GKind::Undef { bind, .. }) = self.globals.get(name) {
                if *bind == STB_GLOBAL {
                    undef.push(name.clone());
                }
            }
        }
        if !self.shared_out {
            // Entry must resolve.
            let entry_ok = match self.globals.get(&self.entry) {
                Some(GKind::Def { .. }) | Some(GKind::Common { .. }) | Some(GKind::Synth) => true,
                _ => false,
            };
            if !entry_ok {
                if undef.is_empty() {
                    return Err(format!("cannot find entry symbol `{}`", self.entry));
                }
                let mut msg = format!("cannot find entry symbol `{}`; undefined symbol(s): {}", self.entry, undef.iter().take(20).cloned().collect::<Vec<_>>().join(", "));
                if undef.len() > 20 {
                    msg.push_str(&format!(" (and {} more)", undef.len() - 20));
                }
                return Err(msg);
            }
        }
        if !self.shared_out && !undef.is_empty() {
            let mut v: Vec<String> = undef.iter().take(20).cloned().collect();
            let mut msg = format!("undefined symbol(s): {}", v.join(", "));
            if undef.len() > 20 {
                msg.push_str(&format!(" (and {} more)", undef.len() - 20));
            }
            let _ = &mut v;
            return Err(msg);
        }
        Ok(())
    }

    // ----- symbol helpers -----

    pub(super) fn sym(&self, oid: usize, symi: usize) -> Option<&ElfSymbol> {
        self.objs.get(oid).and_then(|o| o.ef.symbols.get(symi))
    }

    pub(super) fn def_sec_vec(&self, oid: usize, symi: usize) -> Option<usize> {
        let o = self.objs.get(oid)?;
        let s = o.ef.symbols.get(symi)?;
        if s.shndx == SHN_ABS || s.shndx == 0 || s.shndx == SHN_COMMON {
            return None;
        }
        map_sec(o.bias, o.ef.sections.len(), s.shndx as usize)
    }

    pub(super) fn sec_of(&self, oid: usize, vec_idx: usize) -> Option<&crate::elf::ElfSection> {
        self.objs.get(oid).and_then(|o| o.ef.sections.get(vec_idx))
    }

    pub(super) fn derive_sym_id(&self, oid: usize, symi: usize) -> SymId {
        let s = match self.sym(oid, symi) {
            Some(s) => s,
            None => return SymId::Abs(0),
        };
        if s.bind() == STB_LOCAL {
            if s.ty() == STT_SECTION {
                let o = &self.objs[oid];
                let sec = map_sec(o.bias, o.ef.sections.len(), s.shndx as usize).unwrap_or(0);
                return SymId::Section(oid, sec);
            }
            if s.shndx == SHN_COMMON {
                return SymId::LocalCommon(oid, symi);
            }
            if s.shndx == SHN_ABS {
                return SymId::Abs(s.value);
            }
            if s.shndx == 0 {
                return SymId::Abs(0);
            }
            return SymId::Local(oid, symi);
        }
        if s.name.is_empty() {
            SymId::Abs(s.value)
        } else {
            SymId::Global(s.name.clone())
        }
    }

    pub(super) fn class_of(&self, id: &SymId) -> SymClass {
        let mut c = SymClass::default();
        match id {
            SymId::Abs(_) => {
                c.defined = true;
                c.ty = STT_NOTYPE;
            }
            SymId::Section(oid, sec) => {
                c.defined = true;
                c.ty = STT_SECTION;
                if let Some(s) = self.sec_of(*oid, *sec) {
                    c.tls = s.flags & SHF_TLS != 0;
                }
            }
            SymId::Local(oid, symi) => {
                c.defined = true;
                if let Some(s) = self.sym(*oid, *symi) {
                    c.ty = s.ty();
                    c.size = s.size;
                    c.tls = s.ty() == STT_TLS;
                    if s.ty() == STT_GNU_IFUNC {
                        c.ifunc_local = true;
                    }
                }
            }
            SymId::LocalCommon(oid, symi) => {
                c.defined = true;
                if let Some(s) = self.sym(*oid, *symi) {
                    c.ty = s.ty();
                    c.size = s.size;
                    c.tls = s.ty() == STT_TLS;
                }
            }
            SymId::Global(name) => {
                if self.copy_map.contains_key(name) {
                    c.copy = true;
                }
                match self.globals.get(name) {
                    Some(GKind::Def { oid, symi }) => {
                        c.defined = true;
                        if let Some(s) = self.sym(*oid, *symi) {
                            c.ty = s.ty();
                            c.size = s.size;
                            c.tls = s.ty() == STT_TLS;
                            if s.ty() == STT_GNU_IFUNC {
                                c.ifunc_local = true;
                            }
                        }
                    }
                    Some(GKind::Common { oid, symi, size, .. }) => {
                        c.defined = true;
                        c.size = *size;
                        c.ty = self.sym(*oid, *symi).map(|s| s.ty()).unwrap_or(STT_OBJECT);
                        c.tls = c.ty == STT_TLS;
                    }
                    Some(GKind::Shared { sym, .. }) => {
                        c.external_dyn = true;
                        c.ty = sym.ty();
                        c.size = sym.size;
                        c.tls = sym.ty() == STT_TLS;
                    }
                    Some(GKind::Undef { bind, ty, size, .. }) => {
                        c.ty = *ty;
                        c.size = *size;
                        c.tls = *ty == STT_TLS;
                        if *bind == STB_WEAK {
                            c.weak_undef = true;
                            if self.dynamic_out {
                                c.external_dyn = true;
                            }
                        } else {
                            c.weak_undef = false;
                            if self.dynamic_out {
                                c.external_dyn = true;
                            }
                        }
                    }
                    Some(GKind::Synth) => {
                        c.defined = true;
                    }
                    None => {
                        c.weak_undef = true;
                    }
                }
            }
        }
        c
    }

    pub(super) fn is_preemptible(&self, id: &SymId) -> bool {
        if let SymId::Global(name) = id {
            match self.globals.get(name) {
                Some(GKind::Def { oid, symi }) => match self.sym(*oid, *symi) {
                    Some(s) => (s.bind() == STB_GLOBAL || s.bind() == STB_WEAK) && (s.other & 3) == 0,
                    None => false,
                },
                Some(GKind::Common { oid, symi, .. }) => match self.sym(*oid, *symi) {
                    Some(s) => (s.bind() == STB_GLOBAL || s.bind() == STB_WEAK) && (s.other & 3) == 0,
                    None => false,
                },
                _ => false,
            }
        } else {
            false
        }
    }

    pub(super) fn exported_dyn(&self, id: &SymId) -> bool {
        if let SymId::Global(name) = id {
            if !self.dyn_map.contains_key(name) {
                return false;
            }
            matches!(
                self.globals.get(name),
                Some(GKind::Def { .. }) | Some(GKind::Common { .. })
            )
        } else {
            false
        }
    }

    // ----- GC -----

    pub(super) fn candidate_secs(&self, oid: usize) -> Vec<usize> {
        let o = &self.objs[oid];
        let mut v = Vec::new();
        for (i, s) in o.ef.sections.iter().enumerate() {
            if s.flags & SHF_ALLOC != 0 && s.ty != 0 {
                v.push(i);
            }
        }
        v
    }

    pub(super) fn compute_kept(&mut self) {
        let mut all: HashSet<(usize, usize)> = HashSet::new();
        for oid in 0..self.objs.len() {
            for sec in self.candidate_secs(oid) {
                all.insert((oid, sec));
            }
        }
        if !self.gc_sections {
            self.kept = all;
            return;
        }
        let mut roots: HashSet<(usize, usize)> = HashSet::new();
        // Name roots.
        for oid in 0..self.objs.len() {
            for sec in self.candidate_secs(oid) {
                if let Some(s) = self.sec_of(oid, sec) {
                    if is_keep_name(&s.name) {
                        roots.insert((oid, sec));
                    }
                }
            }
        }
        if self.dynamic_out {
            // Exported globals are roots.
            for name in &self.gorder {
                if let Some(GKind::Def { oid, symi }) = self.globals.get(name) {
                    if let Some(sec) = self.def_sec_vec(*oid, *symi) {
                        roots.insert((*oid, sec));
                    }
                }
            }
        } else if let Some(GKind::Def { oid, symi }) = self.globals.get(&self.entry).cloned() {
            if let Some(sec) = self.def_sec_vec(oid, symi) {
                roots.insert((oid, sec));
            }
        }
        if roots.is_empty() {
            self.kept = all;
            return;
        }
        let mut marked: HashSet<(usize, usize)> = roots.clone();
        let mut work: Vec<(usize, usize)> = roots.into_iter().collect();
        while let Some((oid, sec)) = work.pop() {
            let relocs: Vec<usize> = {
                let o = &self.objs[oid];
                o.ef
                    .relocs
                    .iter()
                    .enumerate()
                    .filter(|(_, r)| map_sec(o.bias, o.ef.sections.len(), r.section) == Some(sec))
                    .map(|(i, _)| i)
                    .collect()
            };
            for ri in relocs {
                let (target_oid, target_sec) = {
                    let o = &self.objs[oid];
                    let r = &o.ef.relocs[ri];
                    let s = match o.ef.symbols.get(r.sym) {
                        Some(s) => s,
                        None => continue,
                    };
                    if s.bind() == STB_LOCAL {
                        if s.ty() == STT_SECTION {
                            match map_sec(o.bias, o.ef.sections.len(), s.shndx as usize) {
                                Some(ts) => (oid, ts),
                                None => continue,
                            }
                        } else if s.shndx != 0 && s.shndx != SHN_ABS && s.shndx != SHN_COMMON {
                            match map_sec(o.bias, o.ef.sections.len(), s.shndx as usize) {
                                Some(ts) => (oid, ts),
                                None => continue,
                            }
                        } else {
                            continue;
                        }
                    } else if s.name.is_empty() {
                        continue;
                    } else {
                        match self.globals.get(&s.name) {
                            Some(GKind::Def { oid: doid, symi: dsymi }) => {
                                match self.def_sec_vec(*doid, *dsymi) {
                                    Some(ts) => (*doid, ts),
                                    None => continue,
                                }
                            }
                            _ => continue,
                        }
                    }
                };
                let key = (target_oid, target_sec);
                if all.contains(&key) && marked.insert(key) {
                    work.push(key);
                }
            }
        }
        self.kept = marked;
    }

    // ----- output sections from inputs -----

    pub(super) fn build_out_secs(&mut self) {
        let word = if self.is64 { 8 } else { 4 } as u64;
        let mut merged_idx: HashMap<&'static str, usize> = HashMap::new();
        for oid in 0..self.objs.len() {
            for sec in self.candidate_secs(oid) {
                if !self.kept.contains(&(oid, sec)) {
                    continue;
                }
                let (name, ty, flags, align, entsize, data, is_tls) = {
                    let s = self.sec_of(oid, sec).unwrap();
                    (
                        s.name.clone(),
                        s.ty,
                        s.flags & !SHF_GROUP,
                        if s.align == 0 { 1 } else { s.align },
                        s.entsize,
                        s.data.clone(),
                        s.flags & SHF_TLS != 0,
                    )
                };
                if let Some(stem) = is_array_stem(&name) {
                    let out_idx = *merged_idx.entry(stem).or_insert_with(|| {
                        let ty = match stem {
                            ".init_array" => SHT_INIT_ARRAY,
                            ".preinit_array" => SHT_PREINIT_ARRAY,
                            ".fini_array" => SHT_FINI_ARRAY,
                            _ => ty,
                        };
                        let (mflags, mgroup) = if stem == ".init" || stem == ".fini" {
                            (SHF_ALLOC | SHF_EXECINSTR, Group::Rx)
                        } else {
                            (SHF_ALLOC | SHF_WRITE, Group::Rw)
                        };
                        self.out_secs.push(OutSec {
                            name: stem.to_string(),
                            ty,
                            flags: mflags,
                            align: 1,
                            entsize: if matches!(ty, SHT_INIT_ARRAY | SHT_FINI_ARRAY | SHT_PREINIT_ARRAY) { word } else { entsize },
                            data: Vec::new(),
                            group: mgroup,
                            rank: 0,
                            kind: SecKind::Merged,
                            is_tls: false,
                            link: 0,
                            info: 0,
                            addr: 0,
                            offset: 0,
                        });
                        self.out_secs.len() - 1
                    });
                    let out = &mut self.out_secs[out_idx];
                    if align > out.align {
                        out.align = align;
                    }
                    let cur = out.data.len() as u64;
                    let chunk_align = if stem == ".init" || stem == ".fini" { 1 } else { align };
                    let chunk = align_up(cur, chunk_align);
                    out.data.resize(chunk as usize, 0);
                    out.data.extend_from_slice(&data);
                    self.sec_map.insert((oid, sec), (out_idx, chunk));
                    continue;
                }
                let mut flags = flags;
                // Read-only data whose initializer holds absolute pointers
                // needs dynamic relocations applied at load time. Promote it
                // to a writable segment (equivalent to ld's .data.rel.ro
                // placement for const objects that GCC emits there) so the
                // dynamic loader can patch it in PIE/shared outputs.
                let needs_runtime_patch = flags & SHF_EXECINSTR == 0
                    && flags & SHF_WRITE == 0
                    && self.objs[oid].ef.relocs.iter().any(|r| {
                        map_sec(self.objs[oid].bias, self.objs[oid].ef.sections.len(), r.section) == Some(sec)
                            && matches!(r.ty, 1 | 10 | 11 | 16 | 17 | 18 | 24 | 36 | 37 | 38)
                    });
                if needs_runtime_patch {
                    flags |= SHF_WRITE;
                }
                let group = if is_tls {
                    Group::Rw
                } else if flags & SHF_EXECINSTR != 0 {
                    Group::Rx
                } else if flags & SHF_WRITE != 0 {
                    Group::Rw
                } else {
                    Group::R
                };
                let out_idx = self.out_secs.len();
                self.out_secs.push(OutSec {
                    name,
                    ty,
                    flags,
                    align,
                    entsize,
                    data,
                    group,
                    rank: 0,
                    kind: SecKind::Input,
                    is_tls,
                    link: 0,
                    info: 0,
                    addr: 0,
                    offset: 0,
                });
                self.sec_map.insert((oid, sec), (out_idx, 0));
            }
        }
    }

    // ----- dynsym registration -----

    pub(super) fn register_dyn(&mut self, name: &str) -> usize {
        if let Some(&i) = self.dyn_map.get(name) {
            return i;
        }
        let src = match self.globals.get(name) {
            Some(GKind::Def { oid, symi }) => DynSrc::Defined { oid: *oid, symi: *symi },
            Some(GKind::Common { .. }) => DynSrc::Common { name: name.to_string() },
            Some(GKind::Shared { sym, .. }) => DynSrc::External(sym.clone()),
            Some(GKind::Undef { bind, ty, other, size }) => DynSrc::Undef {
                bind: *bind,
                ty: *ty,
                other: *other,
                size: *size,
            },
            _ => DynSrc::Undef { bind: STB_GLOBAL, ty: STT_NOTYPE, other: 0, size: 0 },
        };
        self.dynstr.add(name);
        let version = match self.globals.get(name) {
            Some(GKind::Shared { lib, .. }) => {
                let li = *lib;
                self.shared.get(li).and_then(|sl| {
                    sl.versions.get(name).and_then(|ver| {
                        sl.soname.as_ref().map(|so| (ver.clone(), so.clone()))
                    })
                })
            }
            _ => None,
        };
        let idx = self.dynsyms.len() + 1; // +1 for null entry
        self.dynsyms.push(DynSymEntry { name: name.to_string(), src, version });
        self.dyn_map.insert(name.to_string(), idx);
        idx
    }

    pub(super) fn preregister_exports(&mut self) {
        if !self.dynamic_out {
            return;
        }
        let names = self.gorder.clone();
        for name in names {
            let export = match self.globals.get(&name) {
                Some(GKind::Def { oid, symi }) => {
                    let s = self.sym(*oid, *symi).cloned();
                    match s {
                        Some(s) => {
                            let vis = s.other & 3;
                            vis == 0 || vis == 3
                        }
                        None => false,
                    }
                }
                Some(GKind::Common { oid, symi, .. }) => {
                    let s = self.sym(*oid, *symi).cloned();
                    match s {
                        Some(s) => {
                            let vis = s.other & 3;
                            vis == 0 || vis == 3
                        }
                        None => false,
                    }
                }
                _ => false,
            };
            if export {
                self.register_dyn(&name);
            }
        }
    }

}

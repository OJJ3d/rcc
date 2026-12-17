use super::*;

pub(super) fn push_asm(out: &mut Vec<AsmItem>, op: &str, size: u8, args: Vec<Operand>, line: u32, file: u32) {
    out.push(AsmItem::Instr(Insn {
        op: op.to_string(),
        prefixes: Vec::new(),
        size,
        args,
        line,
        file,
    }));
}

pub(super) fn negate_cc(cc: &str) -> &'static str {
    match cc {
        "e" => "ne", "ne" => "e",
        "l" => "ge", "ge" => "l",
        "g" => "le", "le" => "g",
        "b" => "ae", "ae" => "b",
        "a" => "be", "be" => "a",
        "s" => "ns", "ns" => "s",
        "o" => "no", "no" => "o",
        _ => "ne",
    }
}

pub(super) fn template_max_index(t: &str) -> Option<usize> {
    let b = t.as_bytes();
    let mut max: Option<usize> = None;
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'%' && i + 1 < b.len() {
            if b[i + 1] == b'%' { i += 2; continue; }
            let mut j = i + 1;
            let mut is_label_mod = false;
            if j < b.len() && (b[j] as char).is_ascii_alphabetic() {
                is_label_mod = b[j] == b'l';
                j += 1;
            }
            if j < b.len() && (b[j] as char).is_ascii_digit() && !is_label_mod {
                let mut n: usize = 0;
                while j < b.len() && (b[j] as char).is_ascii_digit() { n = n * 10 + (b[j] - b'0') as usize; j += 1; }
                max = Some(max.map_or(n, |m: usize| m.max(n)));
                i = j;
                continue;
            }
        }
        i += 1;
    }
    max
}

pub(super) fn substitute_template(
    template: &str,
    texts: &[String],
    names: &[Option<String>],
    consts: &[Option<String>],
    labels: &[(String, String)],
    sized: &[Option<[String; 5]>],
) -> String {
    let chars: Vec<char> = template.chars().collect();
    let mut out = String::new();
    let mut i = 0usize;
    // Resolve an operand reference with an optional modifier letter.
    let resolve = |modifier: Option<char>, idx: Option<usize>, name: Option<&str>, out: &mut String| {
        // %l[...] / %lN: asm-goto label operands.
        if modifier == Some('l') {
            // GCC numbers outputs and inputs first; goto labels follow them,
            // so %lN indexes labels[N - (outputs+inputs)] (texts.len() here).
            let txt: Option<&str> = match (idx, name) {
                (Some(n), _) => n.checked_sub(texts.len()).and_then(|li| labels.get(li)).map(|(_, t)| t.as_str()),
                (None, Some(nm)) => labels.iter().find(|(n, _)| n == nm).map(|(_, t)| t.as_str()),
                _ => None,
            };
            if let Some(t) = txt { out.push_str(t); }
            return;
        }
        let oi: Option<usize> = match (idx, name) {
            (Some(n), _) => Some(n),
            (None, Some(nm)) => names.iter().position(|n| n.as_deref() == Some(nm)),
            _ => None,
        };
        let Some(oi) = oi else { return };
        match modifier {
            Some('c') => {
                if let Some(Some(cv)) = consts.get(oi) {
                    out.push_str(cv);
                } else if let Some(t) = texts.get(oi) {
                    out.push_str(t.strip_prefix('$').unwrap_or(t));
                }
            }
            Some('b') | Some('w') | Some('k') | Some('q') | Some('h') => {
                let slot = match modifier { Some('b') => 0, Some('w') => 1, Some('k') => 2, Some('q') => 3, _ => 4 };
                if let Some(Some(sz)) = sized.get(oi) {
                    out.push_str(&sz[slot]);
                } else if let Some(t) = texts.get(oi) {
                    out.push_str(t);
                }
            }
            Some('a') | Some('P') => {
                if let Some(t) = texts.get(oi) {
                    out.push_str(t.strip_prefix('$').unwrap_or(t));
                }
            }
            _ => {
                if let Some(t) = texts.get(oi) {
                    out.push_str(t);
                }
            }
        }
    };
    while i < chars.len() {
        if chars[i] == '%' && i + 1 < chars.len() {
            if chars[i + 1] == '%' {
                out.push('%');
                i += 2;
                continue;
            }
            let mut j = i + 1;
            let mut modifier: Option<char> = None;
            if j < chars.len() && chars[j].is_ascii_alphabetic() {
                modifier = Some(chars[j]);
                j += 1;
            }
            if j < chars.len() && chars[j] == '[' {
                let mut k = j + 1;
                let mut name = String::new();
                while k < chars.len() && chars[k] != ']' { name.push(chars[k]); k += 1; }
                if k < chars.len() {
                    // __stringify layers may leave spaces inside the brackets.
                    let name = name.trim().to_string();
                    resolve(modifier, None, Some(&name), &mut out);
                    i = k + 1;
                    continue;
                }
            }
            if j < chars.len() && chars[j].is_ascii_digit() {
                let mut n: usize = 0;
                while j < chars.len() && chars[j].is_ascii_digit() {
                    n = n * 10 + (chars[j] as usize - '0' as usize);
                    j += 1;
                }
                resolve(modifier, Some(n), None, &mut out);
                i = j;
                continue;
            }
            out.push('%');
            i += 1;
            continue;
        }
        out.push(chars[i]);
        i += 1;
    }
    out
}

// ---------------- globals ----------------

pub(super) fn section_flags_for(name: &str, writable: bool) -> u64 {
    let mut f = SHF_ALLOC;
    if name.contains("text") {
        f |= SHF_EXECINSTR;
    } else if writable {
        f |= SHF_WRITE;
    }
    f
}

pub(super) fn emit_global(prog: &mut AsmProgram, ctx: &ModCtx, g: &IrGlobal) {
    let model = ctx.model;
    let structs = ctx.structs;
    let align = g.align_override.unwrap_or_else(|| align_of(&g.ty, model, structs)).max(1);
    let size = size_opt(&g.ty, model, structs).unwrap_or(0);
    let bind = bind_of(g.weak, g.is_static);
    let sym_ty = if g.is_thread_local { STT_TLS } else { STT_OBJECT };
    if let Some(alias) = &g.alias {
        prog.symbols.push(AsmSymbol {
            name: g.name.clone(), section: g.section.clone(), bind, ty: sym_ty, weak: g.weak,
            size: size as u64, common_align: None, alias: Some(alias.clone()), hidden: false, abs: None,
        });
        return;
    }
    if g.common && g.init.is_none() {
        prog.symbols.push(AsmSymbol {
            name: g.name.clone(), section: None, bind, ty: sym_ty, weak: g.weak,
            size: size as u64, common_align: Some(align.max(1) as u64), alias: None, hidden: false, abs: None,
        });
        return;
    }
    let is_const = g.ty.quals.is_const;
    let base_sect: &str = if g.is_thread_local {
        if g.init.is_none() { ".tbss" } else { ".tdata" }
    } else if g.init.is_none() {
        ".bss"
    } else if is_const {
        ".rodata"
    } else {
        ".data"
    };
    let sect: String = if let Some(s) = &g.section {
        s.clone()
    } else if ctx.opts.data_sections {
        format!("{}.{}", base_sect, g.name)
    } else {
        base_sect.to_string()
    };
    let mut flags = section_flags_for(&sect, !is_const && g.section.is_none());
    if let Some(s) = &g.section {
        if s.contains("text") { flags = SHF_ALLOC | SHF_EXECINSTR; }
        else if s.contains("rodata") { flags = SHF_ALLOC; }
        else if s.starts_with(".bss") || s.contains("bss") { flags = SHF_ALLOC | SHF_WRITE; }
        else { flags = SHF_ALLOC | SHF_WRITE; }
    }
    if g.is_thread_local { flags |= SHF_TLS; }
    let is_bss = sect == ".bss" || sect == ".tbss" || sect.starts_with(".bss.");
    prog.items.push(AsmItem::Section { name: sect.clone(), flags, entsize: 0 });
    if align > 1 { prog.items.push(AsmItem::Align(align)); }
    prog.items.push(AsmItem::Label(g.name.clone()));
    match &g.init {
        None => {
            if size > 0 { prog.items.push(AsmItem::Space(size)); }
        }
        Some(c) => {
            if is_bss {
                if size > 0 { prog.items.push(AsmItem::Space(size)); }
            } else {
                emit_const(prog, ctx, c, &g.ty);
            }
        }
    }
    prog.items.push(AsmItem::SymbolSize { name: g.name.clone(), size: -1 });
    prog.symbols.push(AsmSymbol {
        name: g.name.clone(), section: Some(sect), bind, ty: sym_ty, weak: g.weak,
        size: size as u64, common_align: None, alias: None, hidden: false, abs: None,
    });
}

pub(super) fn reloc_kind_for_size(sz: usize) -> RelocKind {
    match sz { 1 => RelocKind::Abs8, 2 => RelocKind::Abs16, 3..=4 => RelocKind::Abs32, _ => RelocKind::Abs64 }
}

pub fn f64_to_x80(f: f64) -> [u8; 10] {
    let mut out = [0u8; 10];
    if f == 0.0 {
        if f.is_sign_negative() { out[9] = 0x80; }
        return out;
    }
    let bits = f.to_bits();
    let sign = ((bits >> 63) & 1) as u8;
    let exp = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    if f.is_infinite() || f.is_nan() {
        // x87 infinity/NaN: exponent all-ones (0x7FFF)
        let mantissa: u64 = (1u64 << 63) | (frac << 11) | if f.is_nan() { 1u64 << 62 } else { 0 };
        out[..8].copy_from_slice(&mantissa.to_le_bytes());
        out[8] = 0xFF;
        out[9] = 0x7F | (sign << 7);
        return out;
    }
    if exp == 0 {
        // subnormal double: approximate as zero (extremely rare in initializers)
        out[9] = sign << 7;
        return out;
    }
    let e80: u32 = (exp - 1023 + 16383) as u32;
    let mantissa: u64 = (1u64 << 63) | (frac << 11);
    out[..8].copy_from_slice(&mantissa.to_le_bytes());
    out[8] = (e80 & 0xff) as u8;
    out[9] = (((e80 >> 8) & 0x7f) as u8) | (sign << 7);
    out
}

pub(super) fn bitfield_bytes(bf: &crate::ast::Bitfield, c: &IrConst) -> Vec<u8> {
    let iv = match c { IrConst::Int(v) => *v as u128, _ => 0 };
    let width = bf.width;
    let masked = if width >= 128 { iv } else { iv & ((1u128 << width) - 1) };
    let shifted = masked << bf.bit_offset;
    (0..bf.container_size).map(|k| ((shifted >> (8 * k)) & 0xff) as u8).collect()
}

pub(super) fn emit_const(prog: &mut AsmProgram, ctx: &ModCtx, c: &IrConst, ty: &Type) -> usize {
    let model = ctx.model;
    let structs = ctx.structs;
    let sz = size_opt(ty, model, structs).unwrap_or(0);
    match c {
        IrConst::Int(v) => {
            let n = if sz == 0 { model.ptr_size } else if float_bits(ty).is_some() { sz } else { sz };
            if float_bits(ty) == Some(80) {
                // integer const for long double: emit x80 of its f64 value
                let bytes = f64_to_x80(*v as f64);
                let mut buf = bytes.to_vec();
                buf.resize(n.max(10), 0);
                prog.items.push(AsmItem::Bytes(buf));
                return n.max(10);
            }
            if float_bits(ty) == Some(32) {
                let b = (*v as f32).to_bits().to_le_bytes();
                prog.items.push(AsmItem::Bytes(b.to_vec()));
                return 4;
            }
            if float_bits(ty) == Some(64) {
                let b = (*v as f64).to_bits().to_le_bytes();
                prog.items.push(AsmItem::Bytes(b.to_vec()));
                return 8;
            }
            let u = *v as u128;
            let bytes: Vec<u8> = (0..n).map(|i| ((u >> (i * 8)) & 0xff) as u8).collect();
            prog.items.push(AsmItem::Bytes(bytes));
            n
        }
        IrConst::Float(f) => {
            match float_bits(ty) {
                Some(32) => { prog.items.push(AsmItem::Bytes((*f as f32).to_bits().to_le_bytes().to_vec())); 4 }
                Some(80) => {
                    let n = if sz == 0 { model.long_double_size } else { sz };
                    let mut buf = f64_to_x80(*f).to_vec();
                    buf.resize(n, 0);
                    prog.items.push(AsmItem::Bytes(buf));
                    n
                }
                _ => { prog.items.push(AsmItem::Bytes(f.to_bits().to_le_bytes().to_vec())); 8 }
            }
        }
        IrConst::Global(symb, add) => {
            let n = if sz == 0 { model.ptr_size } else { sz };
            prog.items.push(AsmItem::DataReloc { kind: reloc_kind_for_size(n), sym: symb.clone(), addend: *add });
            n
        }
        IrConst::BlockAddr(fname, label) => {
            let n = if sz == 0 { model.ptr_size } else { sz };
            let sym = super::resolve_block_addr(ctx.funcs, fname, label);
            prog.items.push(AsmItem::DataReloc { kind: reloc_kind_for_size(n), sym, addend: 0 });
            n
        }
        IrConst::Zero => {
            if sz > 0 { prog.items.push(AsmItem::Space(sz)); }
            sz
        }
        IrConst::Bytes(b) => {
            prog.items.push(AsmItem::Bytes(b.clone()));
            if b.len() < sz { prog.items.push(AsmItem::Space(sz - b.len())); }
            sz.max(b.len())
        }
        IrConst::Array(elems) => {
            let (elem_ty, expected) = match &ty.kind {
                TypeKind::Array { elem, len } => {
                    let exp = match len { crate::ast::ArrayLen::Const(n) => Some(n * ty_size(elem, model, structs)), _ => None };
                    ((**elem).clone(), exp)
                }
                _ => (Type::int(8, false), None),
            };
            let mut total = 0usize;
            for e in elems { total += emit_const(prog, ctx, e, &elem_ty); }
            if let Some(exp) = expected {
                if total < exp { prog.items.push(AsmItem::Space(exp - total)); total = exp; }
            } else if total < sz {
                prog.items.push(AsmItem::Space(sz - total));
                total = sz;
            }
            total
        }
        IrConst::Struct(fields) => {
            let info = match &ty.kind {
                TypeKind::Struct(id) | TypeKind::Union(id) => structs.structs.get(*id as usize).cloned(),
                _ => None,
            };
            match info {
                Some(info) => {
                    if info.is_union {
                        // Emit the chosen member: first field whose const is
                        // nonzero (all-zero unions emit field 0's zeros).
                        fn cis_zero(c: &IrConst) -> bool {
                            match c {
                                IrConst::Zero => true,
                                IrConst::Int(v) => *v == 0,
                                IrConst::Float(f) => *f == 0.0,
                                IrConst::Bytes(b) => b.iter().all(|x| *x == 0),
                                IrConst::Array(a) => a.iter().all(cis_zero),
                                IrConst::Struct(a) => a.iter().all(cis_zero),
                                _ => false,
                            }
                        }
                        let chosen = fields.iter().zip(info.fields.iter())
                            .position(|(fc, _)| !cis_zero(fc))
                            .unwrap_or(0);
                        let mut emitted = 0usize;
                        if let (Some(fc), Some(fi)) = (fields.get(chosen), info.fields.get(chosen)) {
                            if let Some(bf) = &fi.bitfield {
                                let buf = bitfield_bytes(bf, fc);
                                prog.items.push(AsmItem::Bytes(buf));
                                emitted = bf.container_size.max(bf.container_offset + bf.container_size);
                            } else {
                                emitted = emit_const(prog, ctx, fc, &fi.ty);
                            }
                        }
                        if sz > emitted { prog.items.push(AsmItem::Space(sz - emitted)); }
                        sz
                    } else {
                        let mut off = 0usize;
                        let mut idx = 0usize;
                        while idx < fields.len() && idx < info.fields.len() {
                            let fc = &fields[idx];
                            let fi = &info.fields[idx];
                            if let Some(bf) = &fi.bitfield {
                                // Consecutive bitfields share bytes; pack all fields
                                // in the group into one byte span honoring each
                                // field's absolute bit offset.
                                let start = bf.container_offset;
                                let mut end = start + bf.container_size;
                                let mut j = idx + 1;
                                while j < fields.len() && j < info.fields.len() {
                                    if let Some(b2) = &info.fields[j].bitfield {
                                        if b2.container_offset <= end {
                                            end = end.max(b2.container_offset + b2.container_size);
                                            j += 1;
                                            continue;
                                        }
                                    }
                                    break;
                                }
                                let mut buf = vec![0u8; end.saturating_sub(start)];
                                for k in idx..j {
                                    if let Some(bfk) = &info.fields[k].bitfield {
                                        let iv = match &fields[k] {
                                            IrConst::Int(v) => *v as u128,
                                            _ => 0,
                                        };
                                        let width = bfk.width;
                                        let masked = if width >= 128 { iv } else { iv & ((1u128 << width) - 1) };
                                        let abs_bit = bfk.container_offset * 8 + bfk.bit_offset as usize;
                                        let rel = abs_bit.saturating_sub(start * 8);
                                        if rel < 128 {
                                            let shifted = masked << rel;
                                            for bi in 0..buf.len() {
                                                let byte = ((shifted >> (8 * bi)) & 0xff) as u8;
                                                buf[bi] |= byte;
                                            }
                                        }
                                    }
                                }
                                if start > off { prog.items.push(AsmItem::Space(start - off)); off = start; }
                                prog.items.push(AsmItem::Bytes(buf));
                                off = end.max(off);
                                idx = j;
                                continue;
                            }
                            if fi.offset > off { prog.items.push(AsmItem::Space(fi.offset - off)); off = fi.offset; }
                            off += emit_const(prog, ctx, fc, &fi.ty);
                            idx += 1;
                        }
                        if off < sz { prog.items.push(AsmItem::Space(sz - off)); }
                        sz.max(off)
                    }
                }
                None => {
                    let mut total = 0usize;
                    for fc in fields { total += emit_const(prog, ctx, fc, &Type::int(64, true)); }
                    if total < sz { prog.items.push(AsmItem::Space(sz - total)); }
                    sz.max(total)
                }
            }
        }
    }
}

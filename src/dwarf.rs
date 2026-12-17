//! DWARF5 debug sections for -g. Owner: dwarf agent.
//! Appends .debug_abbrev, .debug_info, .debug_line, .debug_str_offsets not required
//! (use DW_FORM_string inline), .debug_rnglists not required (use low_pc/high_pc).
//! .debug_info: version 5 header, unit_length, DW_UT_compile(1), address_size, offset_size,
//! abbrev offset; CU DIE (DW_TAG_compile_unit): DW_AT_producer "rcc (GCC) 14.2.0",
//! DW_AT_language DW_LANG_C11(29) (or C99=12 for -std=gnu99 - use 29 always), DW_AT_name (CU
//! source file), DW_AT_comp_dir, DW_AT_low_pc (reloc to first .text section symbol +0),
//! DW_AT_high_pc (range formsec_offset? use DW_FORM_udata with total text size - acceptable),
//! DW_AT_stmt_list (.debug_line offset 0 const, no reloc needed if section placed first).
//! Subprogram DIEs: one per global function symbol in AssemblyInfo: DW_TAG_subprogram with
//! DW_AT_name, DW_AT_low_pc (reloc section-sym + func offset), DW_AT_high_pc (udata size),
//! DW_AT_decl_file/line from first line row of function (udata indexes into line header file
//! table). Variable DIEs optional (skip; readelf-clean minimal is the gate).
//! .debug_line v5: header (unit_length, version 5, address_size, segment_selector_size=0,
//! header_length, min_inst_length=1, max_ops_per_inst=1, default_is_stmt=1, line_base=-5,
//! line_range=14, opcode_base=13, standard opcodes), directories table (DW_FORM_string:
//! ".", comp_dir if distinct), file_name_entry table (name=path as given, dir_index udata,
//! md5 omitted by using DW_LNCT_MD5 absent: entries are LNCT_path + LNCT_directory_index),
//! program: rows from AssemblyInfo.line_rows sorted by (section index order as in sections,
//! offset): DW_LNS_copy / advance_line / advance_pc / set_file (use extended opcodes
//! DW_LNS_extended_op + DW_LNE_end_sequence at function ends when next row jumps back).
//! Relocations: DW_AT_low_pc uses R_X86_64_64 / R_386_32 against the section symbol of the
//! function's section (find ObjSymbol with shndx Index of that section and ty SECTION);
//! .debug_line addresses use same reloc kind at address fields. Address size by target is64.
//! build_debug_sections appends ObjSections + ObjRelocs to the ObjectFile (sections appended
//! at end - indexes of existing sections unchanged; reloc sym indexes refer to existing
//! section symbols; line program address relocs similarly).

use crate::asm::{AssemblyInfo, AsmProgram, SymbolInfo};
use crate::elf::{ObjReloc, ObjSection, ObjectFile, Shndx, STT_SECTION};
use std::collections::HashMap;

#[derive(Clone, Debug)]
pub struct DwarfOpts {
    pub comp_dir: String,
    pub cu_name: String,
    pub is64: bool,
}

struct SortedRow {
    section: String,
    sec_idx: Option<usize>,
    sort_sec: usize,
    offset: u64,
    file: u32,
    line: u32,
}

fn uleb(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn sleb(out: &mut Vec<u8>, mut v: i64) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && b & 0x40 == 0) || (v == -1 && b & 0x40 != 0);
        if !done {
            b |= 0x80;
        }
        out.push(b);
        if done {
            break;
        }
    }
}

fn put_str(out: &mut Vec<u8>, s: &str) {
    for b in s.bytes() {
        if b != 0 {
            out.push(b);
        }
    }
    out.push(0);
}

fn put_addr(out: &mut Vec<u8>, val: u64, size: usize) {
    for i in 0..size {
        out.push(((val >> (i * 8)) & 0xff) as u8);
    }
}

fn reloc_field_value(v: u64, is64: bool) -> u64 {
    if is64 { 0 } else { v }
}

fn section_index_by_name(obj: &ObjectFile, info: &AssemblyInfo, name: &str) -> Option<usize> {
    if let Some(i) = obj.sections.iter().position(|s| s.name == name) {
        return Some(i);
    }
    if let Some(si) = info.sections.iter().find(|s| s.name == name) {
        if si.index < obj.sections.len() {
            return Some(si.index);
        }
    }
    None
}

fn section_symbol_index(obj: &ObjectFile, sec_idx: usize) -> Option<usize> {
    obj.symbols.iter().position(|s| {
        s.ty() == STT_SECTION && matches!(s.shndx, Shndx::Index(i) if i == sec_idx)
    })
}

fn section_size_by_name(obj: &ObjectFile, info: &AssemblyInfo, name: &str) -> u64 {
    if let Some(i) = obj.sections.iter().position(|s| s.name == name) {
        return obj.sections[i].data.len() as u64;
    }
    if let Some(si) = info.sections.iter().find(|s| s.name == name) {
        return si.size;
    }
    0
}

fn is_text_name(name: &str) -> bool {
    name == ".text" || name.starts_with(".text.")
}

fn total_text_size(obj: &ObjectFile, info: &AssemblyInfo) -> u64 {
    let mut total: u64 = 0;
    let mut seen = false;
    for s in &obj.sections {
        if is_text_name(&s.name) {
            total += s.data.len() as u64;
            seen = true;
        }
    }
    if !seen {
        for si in &info.sections {
            if is_text_name(&si.name) {
                total += si.size;
            }
        }
    }
    total
}

fn first_text_section(obj: &ObjectFile, info: &AssemblyInfo, funcs: &[&SymbolInfo]) -> Option<usize> {
    if let Some(i) = obj.sections.iter().position(|s| s.name == ".text") {
        return Some(i);
    }
    if let Some(i) = obj.sections.iter().position(|s| is_text_name(&s.name)) {
        return Some(i);
    }
    for si in &info.sections {
        if is_text_name(&si.name) {
            if let Some(i) = obj.sections.iter().position(|s| s.name == si.name) {
                return Some(i);
            }
        }
    }
    for f in funcs {
        if let Some(i) = obj.sections.iter().position(|s| s.name == f.section) {
            return Some(i);
        }
    }
    None
}

fn decl_for(
    f: &SymbolInfo,
    rows: &[SortedRow],
    segments: &HashMap<String, (usize, usize)>,
    file_count: usize,
) -> (u32, u32) {
    if let Some(&(s, e)) = segments.get(&f.section) {
        let seg = &rows[s..e];
        if !seg.is_empty() {
            let idx = seg.partition_point(|r| r.offset < f.offset);
            let chosen = seg.get(idx).or_else(|| seg.last());
            if let Some(r) = chosen {
                let max_file = (file_count - 1) as u32;
                return (r.file.min(max_file), r.line);
            }
        }
    }
    (0, 1)
}

pub fn build_debug_sections(
    obj: &mut ObjectFile,
    info: &AssemblyInfo,
    prog: &AsmProgram,
    file_names: &[String],
    opts: &DwarfOpts,
) -> Result<(), String> {
    let _ = prog;
    let is64 = opts.is64;
    let addr_size: usize = if is64 { 8 } else { 4 };
    let reloc_ty: u32 = 1;

    let abbrev_idx = obj.sections.len();
    let info_idx = abbrev_idx + 1;
    let line_idx = abbrev_idx + 2;

    let comp_dir = if opts.comp_dir.is_empty() {
        ".".to_string()
    } else {
        opts.comp_dir.clone()
    };
    let mut directories: Vec<String> = vec![".".to_string()];
    if comp_dir != "." {
        directories.push(comp_dir.clone());
    }

    let cu_name = if !opts.cu_name.is_empty() {
        opts.cu_name.clone()
    } else if file_names.first().map(|s| !s.is_empty()).unwrap_or(false) {
        file_names[0].clone()
    } else {
        "<unknown>".to_string()
    };

    let mut file_count = file_names.len().max(1);
    for row in &info.line_rows {
        file_count = file_count.max((row.2 as usize).saturating_add(1));
    }
    let mut file_entries: Vec<(String, u64)> = Vec::with_capacity(file_count);
    for i in 0..file_count {
        let name = match file_names.get(i) {
            Some(s) if !s.is_empty() => s.clone(),
            _ if i == 0 => cu_name.clone(),
            _ => format!("<file{}>", i),
        };
        let dir_index = if directories.len() > 1 && !name.starts_with('/') { 1 } else { 0 };
        file_entries.push((name, dir_index));
    }
    let max_file = (file_entries.len() - 1) as u32;

    let mut rows: Vec<SortedRow> = Vec::with_capacity(info.line_rows.len());
    for (sec, off, file, line) in &info.line_rows {
        let sec_idx = section_index_by_name(obj, info, sec);
        let sort_sec = sec_idx.unwrap_or_else(|| {
            info.sections
                .iter()
                .find(|s| s.name == *sec)
                .map(|s| s.index)
                .unwrap_or(usize::MAX)
        });
        rows.push(SortedRow {
            section: sec.clone(),
            sec_idx,
            sort_sec,
            offset: *off,
            file: *file,
            line: *line,
        });
    }
    rows.sort_by(|a, b| {
        a.sort_sec
            .cmp(&b.sort_sec)
            .then_with(|| a.section.cmp(&b.section))
            .then_with(|| a.offset.cmp(&b.offset))
    });

    let mut segments: HashMap<String, (usize, usize)> = HashMap::new();
    {
        let mut start: Option<usize> = None;
        for i in 0..rows.len() {
            let boundary = match start {
                None => true,
                Some(s) => rows[i].section != rows[s].section,
            };
            if boundary {
                if let Some(s) = start {
                    segments.insert(rows[s].section.clone(), (s, i));
                }
                start = Some(i);
            }
        }
        if let Some(s) = start {
            segments.insert(rows[s].section.clone(), (s, rows.len()));
        }
    }

    let funcs: Vec<&SymbolInfo> = info.symbols.iter().filter(|s| s.is_func).collect();
    let mut func_offsets: HashMap<String, Vec<u64>> = HashMap::new();
    for f in &funcs {
        func_offsets.entry(f.section.clone()).or_default().push(f.offset);
    }
    for v in func_offsets.values_mut() {
        v.sort_unstable();
        v.dedup();
    }

    let mut abbrev: Vec<u8> = Vec::new();
    uleb(&mut abbrev, 1);
    uleb(&mut abbrev, 0x11);
    abbrev.push(1);
    for (attr, form) in [
        (0x25u64, 0x08u64),
        (0x13, 0x0f),
        (0x03, 0x08),
        (0x1b, 0x08),
        (0x11, 0x01),
        (0x12, 0x0f),
        (0x10, 0x17),
    ] {
        uleb(&mut abbrev, attr);
        uleb(&mut abbrev, form);
    }
    uleb(&mut abbrev, 0);
    uleb(&mut abbrev, 0);
    uleb(&mut abbrev, 2);
    uleb(&mut abbrev, 0x2e);
    abbrev.push(0);
    for (attr, form) in [
        (0x03u64, 0x08u64),
        (0x11, 0x01),
        (0x12, 0x0f),
        (0x3a, 0x0f),
        (0x3b, 0x0f),
    ] {
        uleb(&mut abbrev, attr);
        uleb(&mut abbrev, form);
    }
    uleb(&mut abbrev, 0);
    uleb(&mut abbrev, 0);
    uleb(&mut abbrev, 0);

    let mut relocs: Vec<ObjReloc> = Vec::new();
    let mut info_data: Vec<u8> = vec![0, 0, 0, 0];
    info_data.extend_from_slice(&5u16.to_le_bytes());
    info_data.push(1);
    info_data.push(addr_size as u8);
    info_data.extend_from_slice(&0u32.to_le_bytes());

    uleb(&mut info_data, 1);
    put_str(&mut info_data, "rcc (GCC) 14.2.0");
    uleb(&mut info_data, 29);
    put_str(&mut info_data, &cu_name);
    put_str(&mut info_data, &comp_dir);
    {
        let field_off = info_data.len() as u64;
        let mut field_val: u64 = 0;
        if let Some(sec_idx) = first_text_section(obj, info, &funcs) {
            if let Some(sym) = section_symbol_index(obj, sec_idx) {
                relocs.push(ObjReloc {
                    section: info_idx,
                    offset: field_off,
                    ty: reloc_ty,
                    sym,
                    addend: 0,
                });
                field_val = reloc_field_value(0, is64);
            }
        }
        put_addr(&mut info_data, field_val, addr_size);
    }
    uleb(&mut info_data, total_text_size(obj, info));
    info_data.extend_from_slice(&0u32.to_le_bytes());

    for f in &funcs {
        uleb(&mut info_data, 2);
        put_str(&mut info_data, &f.name);
        let field_off = info_data.len() as u64;
        let sec_idx = section_index_by_name(obj, info, &f.section);
        let sym_idx = sec_idx.and_then(|i| section_symbol_index(obj, i));
        let field_val = match sym_idx {
            Some(sym) => {
                relocs.push(ObjReloc {
                    section: info_idx,
                    offset: field_off,
                    ty: reloc_ty,
                    sym,
                    addend: f.offset as i64,
                });
                reloc_field_value(f.offset, is64)
            }
            None => f.offset,
        };
        put_addr(&mut info_data, field_val, addr_size);

        let size = if f.size != 0 {
            f.size
        } else if let Some(v) = func_offsets.get(&f.section) {
            let idx = v.partition_point(|&o| o <= f.offset);
            match v.get(idx) {
                Some(&next) => next.saturating_sub(f.offset),
                None => section_size_by_name(obj, info, &f.section).saturating_sub(f.offset),
            }
        } else {
            section_size_by_name(obj, info, &f.section).saturating_sub(f.offset)
        };
        uleb(&mut info_data, size);

        let (decl_file, decl_line) = decl_for(f, &rows, &segments, file_entries.len());
        uleb(&mut info_data, decl_file as u64);
        uleb(&mut info_data, decl_line as u64);
    }
    uleb(&mut info_data, 0);
    let unit_len = (info_data.len() - 4) as u32;
    info_data[0..4].copy_from_slice(&unit_len.to_le_bytes());

    let mut hdr: Vec<u8> = Vec::new();
    hdr.push(1);
    hdr.push(1);
    hdr.push(1);
    hdr.push((-5i8) as u8);
    hdr.push(14);
    hdr.push(13);
    hdr.extend_from_slice(&[0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]);
    hdr.push(1);
    uleb(&mut hdr, 1);
    uleb(&mut hdr, 0x08);
    uleb(&mut hdr, directories.len() as u64);
    for d in &directories {
        put_str(&mut hdr, d);
    }
    hdr.push(2);
    uleb(&mut hdr, 1);
    uleb(&mut hdr, 0x08);
    uleb(&mut hdr, 2);
    uleb(&mut hdr, 0x0f);
    uleb(&mut hdr, file_entries.len() as u64);
    for (name, dir_index) in &file_entries {
        put_str(&mut hdr, name);
        uleb(&mut hdr, *dir_index);
    }

    let mut program: Vec<u8> = Vec::new();
    let mut line_local: Vec<(u64, usize, i64)> = Vec::new();
    {
        let mut idx = 0usize;
        while idx < rows.len() {
            let group_start = idx;
            while idx < rows.len() && rows[idx].section == rows[group_start].section {
                idx += 1;
            }
            let group = &rows[group_start..idx];
            let first_offset = group[0].offset;
            program.push(0);
            uleb(&mut program, (1 + addr_size) as u64);
            program.push(2);
            let addr_off = program.len() as u64;
            let sec_idx = group[0].sec_idx;
            let sym_idx = sec_idx.and_then(|i| section_symbol_index(obj, i));
            let field_val = match sym_idx {
                Some(sym) => {
                    line_local.push((addr_off, sym, first_offset as i64));
                    reloc_field_value(first_offset, is64)
                }
                None => first_offset,
            };
            put_addr(&mut program, field_val, addr_size);

            let mut cur_addr = first_offset;
            let mut cur_line: i64 = 1;
            let mut cur_file: u32 = u32::MAX;
            for row in group {
                if row.offset > cur_addr {
                    program.push(2);
                    uleb(&mut program, row.offset - cur_addr);
                    cur_addr = row.offset;
                }
                let clamped = row.file.min(max_file);
                let line_delta = row.line as i64 - cur_line;
                if line_delta != 0 {
                    program.push(3);
                    sleb(&mut program, line_delta);
                    cur_line = row.line as i64;
                }
                if clamped != cur_file {
                    program.push(4);
                    uleb(&mut program, clamped as u64);
                    cur_file = clamped;
                }
                program.push(1);
            }
            program.push(0);
            uleb(&mut program, 1);
            program.push(1);
        }
    }

    let header_total = 12 + hdr.len();
    let mut line_data: Vec<u8> = Vec::with_capacity(header_total + program.len());
    line_data.extend_from_slice(&0u32.to_le_bytes());
    line_data.extend_from_slice(&5u16.to_le_bytes());
    line_data.push(addr_size as u8);
    line_data.push(0);
    line_data.extend_from_slice(&(hdr.len() as u32).to_le_bytes());
    line_data.extend_from_slice(&hdr);
    line_data.extend_from_slice(&program);
    let line_unit_len = (line_data.len() - 4) as u32;
    line_data[0..4].copy_from_slice(&line_unit_len.to_le_bytes());

    let mut line_relocs: Vec<ObjReloc> = Vec::with_capacity(line_local.len());
    for (off, sym, addend) in line_local {
        line_relocs.push(ObjReloc {
            section: line_idx,
            offset: header_total as u64 + off,
            ty: reloc_ty,
            sym,
            addend,
        });
    }

    obj.sections.push(ObjSection::progbits(".debug_abbrev", 0, 1, abbrev));
    obj.sections.push(ObjSection::progbits(".debug_info", 0, 1, info_data));
    obj.sections.push(ObjSection::progbits(".debug_line", 0, 1, line_data));
    obj.relocs.extend(relocs);
    obj.relocs.extend(line_relocs);
    Ok(())
}

#[cfg(test)]
mod tests;

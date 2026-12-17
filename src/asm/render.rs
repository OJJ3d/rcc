use super::*;
use super::assemble::{infer_nobits, SYMDIFF_SEP};
use super::encode::{hi_code, suffix_size};

pub(super) fn hint_suffix(h: RelocHint) -> &'static str {
    match h { RelocHint::None => "", RelocHint::PcRel => "", RelocHint::GotPcRel => "@GOTPCREL",
              RelocHint::Plt => "@PLT", RelocHint::Gotoff => "@GOTOFF",
              RelocHint::Tpoff => "@TPOFF", RelocHint::Dtpoff => "@DTPOFF",
              RelocHint::GotTpOff => "@GOTTPOFF", RelocHint::TlsGd => "@TLSGD",
              RelocHint::TlsLd => "@TLSLD" }
}

pub(super) fn sym_expr_text(name: &str, add: i64) -> String {
    let base = name.replace(SYMDIFF_SEP, "-");
    if add == 0 { base } else if add > 0 { format!("{}+{}", base, add) } else { format!("{}{}", base, add) }
}

pub(super) fn render_reg(is64: bool, insn_size: u8, insn: &Insn, argidx: usize, r: Reg, forced_size: Option<u8>) -> String {
    if let Some(code) = hi_code(insn, argidx) {
        let sz = forced_size.unwrap_or(if insn_size != 0 { insn_size } else { 1 });
        if sz == 1 {
            return match code { 4 => "%ah", 5 => "%ch", 6 => "%dh", 7 => "%bh", _ => "%al" }.to_string();
        }
    }
    let sz = forced_size.unwrap_or(if insn_size != 0 { insn_size } else if is64 { 8 } else { 4 });
    r.name(sz)
}

pub(super) fn render_operand(prog64: bool, insn: &Insn, idx: usize, op: &Operand) -> String {
    match op {
        Operand::Reg(r) => {
            if r.is_st() || r.is_vec() { return r.name(0); }
            if *r == Reg::RIP { return "%rip".to_string(); }
            let forced = if insn.op.to_lowercase().starts_with("set") { Some(1) } else { None };
            render_reg(prog64, insn.size, insn, idx, *r, forced)
        }
        Operand::Imm(v) => format!("${}", v),
        Operand::ImmSym(name, add, hint) => {
            let mut s = format!("${}{}", sym_expr_text(name, 0), hint_suffix(*hint));
            if *add > 0 { s.push_str(&format!("+{}", add)); } else if *add < 0 { s.push_str(&format!("{}", add)); }
            s
        }
        Operand::Sym(name, add, hint) => {
            let mut s = format!("{}{}", sym_expr_text(name, 0), hint_suffix(*hint));
            if *add > 0 { s.push_str(&format!("+{}", add)); } else if *add < 0 { s.push_str(&format!("{}", add)); }
            s
        }
        Operand::Label(name) => name.clone(),
        Operand::Mem(m) => {
            let mut s = String::new();
            match m.seg {
                0x64 => s.push_str("%fs:"),
                0x65 => s.push_str("%gs:"),
                0x2E => s.push_str("%cs:"),
                0x36 => s.push_str("%ss:"),
                0x3E => s.push_str("%ds:"),
                0x26 => s.push_str("%es:"),
                other if other != 0 => s.push_str(&format!("seg{}:", other)),
                _ => {}
            }
            if let Some((name, add)) = &m.sym {
                s.push_str(&sym_expr_text(name, 0));
                s.push_str(hint_suffix(m.hint));
                if *add > 0 { s.push_str(&format!("+{}", add)); } else if *add < 0 { s.push_str(&format!("{}", add)); }
            } else if m.disp != 0 || (m.base.is_none() && m.index.is_none()) {
                s.push_str(&format!("{}", m.disp));
            }
            if m.base.is_some() || m.index.is_some() {
                let asz: u8 = if prog64 { 8 } else { 4 };
                s.push('(');
                if let Some(b) = m.base { s.push_str(&b.name(asz)); }
                if m.index.is_some() {
                    s.push(',');
                    let ix = m.index.unwrap();
                    if ix == Reg::RIP { s.push_str("%rip"); } else { s.push_str(&ix.name(asz)); }
                    let sc = if m.scale == 0 { 1 } else { m.scale };
                    if sc != 1 { s.push_str(&format!(",{}", sc)); }
                }
                s.push(')');
            }
            if s.is_empty() { s.push_str("0"); }
            s
        }
    }
}

pub(super) fn render_insn(prog64: bool, insn: &Insn) -> String {
    let mut parts: Vec<String> = Vec::new();
    let op_lower = insn.op.trim().to_lowercase();
    for p in &insn.prefixes {
        if p.starts_with("hi") && p.contains(':') { continue; }
        if p.starts_with("__code") { continue; }
        parts.push(p.clone());
    }
    let mut mn = op_lower.clone();
    // append size suffix where it carries information the parser cannot recover from regs
    let no_suffix = ["nop", "push", "pop", "call", "jmp", "ret", "leave", "enter", "int", "in", "out", "pushf", "popf"].contains(&op_lower.as_str())
        || op_lower.starts_with('j') || op_lower.starts_with("set") || op_lower.starts_with("cmov")
        // cvtsi2ss/sd take a GP operand whose size (REX.W) the suffix carries
        || (!matches!(op_lower.as_str(), "cvtsi2ss" | "cvtsi2sd")
            && (op_lower.ends_with("ss") || op_lower.ends_with("sd") || op_lower.ends_with("ps") || op_lower.ends_with("pd")));
    let already = {
        let last = op_lower.chars().last();
        matches!(last, Some('b') | Some('w') | Some('l') | Some('q'))
            && insn.size != 0
            && suffix_size(last.unwrap()) == Some(insn.size)
            && ["movabs", "cmpxchg", "xchg", "xadd", "sbb", "imul", "mul", "div", "idiv", "bswap", "movsxd"].contains(&op_lower.as_str()) == false
    };
    if insn.size != 0 && !no_suffix && !already {
        let sfx = match insn.size { 1 => "b", 2 => "w", 4 => "l", 8 => "q", _ => "" };
        if !sfx.is_empty() && !["sbb", "movbe", "cmpxchg", "xadd", "imul", "mul", "div", "idiv", "bswap", "movabs", "movsxd", "sbb"].contains(&op_lower.as_str()) {
            // avoid doubling when op already ends with the right suffix letter for these families
            let last = op_lower.chars().last().unwrap_or(' ');
            if suffix_size(last) != Some(insn.size) || ["movz", "movs"].iter().any(|p| op_lower.starts_with(p)) {
                mn.push_str(sfx);
            }
        }
    }
    parts.push(mn);
    let mut line = parts.join(" ");
    if !insn.args.is_empty() {
        let rendered: Vec<String> = insn.args.iter().enumerate().map(|(i, a)| render_operand(prog64, insn, i, a)).collect();
        line.push(' ');
        line.push_str(&rendered.join(", "));
    }
    // indirect branch marker: AT&T call/jmp through reg/mem takes '*' for GNU as
    if (op_lower == "call" || op_lower == "jmp")
        && matches!(insn.args.first(), Some(Operand::Reg(_)) | Some(Operand::Mem(_))) {
        if let Some(sp) = line.rfind(' ') { line.insert(sp + 1, '*'); }
    }
    line
}

pub fn emit_asm_text(prog: &AsmProgram) -> String {
    let mut out = String::new();
    let is64 = prog.is64;
    // symbols (directives only; definitions come from Label items)
    for s in &prog.symbols {
        if s.name.is_empty() { continue; }
        if s.weak || s.bind == STB_WEAK {
            out.push_str(&format!(".weak {}\n", s.name));
        } else if s.bind == STB_GLOBAL {
            out.push_str(&format!(".globl {}\n", s.name));
        } else if s.bind == STB_LOCAL && s.section.is_none() && !s.name.starts_with('.') {
            // local symbols are defined by their label; nothing needed
        }
        if s.hidden { out.push_str(&format!(".hidden {}\n", s.name)); }
        match s.ty {
            STT_FUNC => out.push_str(&format!(".type {},@function\n", s.name)),
            STT_OBJECT => out.push_str(&format!(".type {},@object\n", s.name)),
            t if t != 0 => out.push_str(&format!(".type {},%{}\n", s.name, t)),
            _ => {}
        }
        if let Some(target) = &s.alias {
            out.push_str(&format!(".set {},{}\n", s.name, target));
        }
        if let Some(al) = s.common_align {
            out.push_str(&format!(".comm {},{}, {}\n", s.name, s.size, if al == 0 { 8 } else { al }));
        } else if s.size > 0 {
            out.push_str(&format!(".size {},{}\n", s.name, s.size));
        }
    }
    for item in &prog.items {
        match item {
            AsmItem::Section { name, flags, entsize } => {
                if *flags != 0 {
                    let mut fl = String::new();
                    if flags & 0x1 != 0 { fl.push('w'); }
                    if flags & 0x2 != 0 { fl.push('a'); }
                    if flags & 0x4 != 0 { fl.push('x'); }
                    if flags & 0x10 != 0 { fl.push('M'); }
                    if flags & 0x20 != 0 { fl.push('S'); }
                    let tyname = if infer_nobits(name) { "@nobits" } else { "@progbits" };
                    if *entsize != 0 {
                        out.push_str(&format!(".section {},\"{}\",{}, {}\n", name, fl, tyname, entsize));
                    } else {
                        out.push_str(&format!(".section {},\"{}\",{}\n", name, fl, tyname));
                    }
                } else if *entsize != 0 {
                    out.push_str(&format!(".section {},\"\",@progbits, {}\n", name, entsize));
                } else {
                    out.push_str(&format!(".section {}\n", name));
                }
            }
            AsmItem::Label(name) => out.push_str(&format!("{}:\n", name)),
            AsmItem::Instr(insn) => out.push_str(&format!("{}\n", render_insn(is64, insn))),
            AsmItem::Bytes(b) => {
                if !b.is_empty() {
                    // Render text-like data as .ascii (Kbuild's offset extraction
                    // sed pattern matches .ascii lines, e.g. DEFINE() in asm offsets).
                    let text_like = b.iter().all(|&x| (0x20..0x7f).contains(&x) || x == b'\t' || x == b'\n' || x == b'\r');
                    if text_like {
                        let mut s = String::new();
                        for &x in b.iter() {
                            match x {
                                b'"' => s.push_str("\\\""),
                                b'\\' => s.push_str("\\\\"),
                                b'\n' => s.push_str("\\n"),
                                b'\t' => s.push_str("\\t"),
                                b'\r' => s.push_str("\\r"),
                                _ => s.push(x as char),
                            }
                        }
                        out.push_str(&format!(".ascii \"{}\"\n", s));
                    } else {
                        let parts: Vec<String> = b.iter().map(|x| format!("0x{:02x}", x)).collect();
                        out.push_str(&format!(".byte {}\n", parts.join(", ")));
                    }
                }
            }
            AsmItem::Space(n) => out.push_str(&format!(".space {}\n", n)),
            AsmItem::DataExpr { size, expr } => {
                let d = match size { 1 => ".byte", 2 => ".word", 8 => ".quad", _ => ".long" };
                out.push_str(&format!("{} {}\n", d, expr));
            }
            AsmItem::DataSkip { expr, fill } => {
                out.push_str(&format!(".skip {},0x{:x}\n", expr, fill));
            }
            AsmItem::DataReloc { kind, sym, addend } => {
                let sname = sym.replace(SYMDIFF_SEP, "-");
                let addpart = if *addend > 0 { format!("+{}", addend) } else if *addend < 0 { format!("{}", addend) } else { String::new() };
                match kind {
                    RelocKind::Abs8 => out.push_str(&format!(".byte {}{}\n", sname, addpart)),
                    RelocKind::Abs16 => out.push_str(&format!(".word {}{}\n", sname, addpart)),
                    RelocKind::Abs32 => out.push_str(&format!(".long {}{}\n", sname, addpart)),
                    RelocKind::Abs64 => out.push_str(&format!(".quad {}{}\n", sname, addpart)),
                    RelocKind::Pc32 => out.push_str(&format!(".long {}{} - .\n", sname, addpart)),
                    RelocKind::Pc64 => out.push_str(&format!(".quad {}{} - .\n", sname, addpart)),
                    RelocKind::Pc16 => out.push_str(&format!(".word {}{} - .\n", sname, addpart)),
                }
            }
            AsmItem::RawText(s) => { out.push_str(s); if !s.ends_with('\n') { out.push('\n'); } }
            AsmItem::SwitchLine { file, line } => out.push_str(&format!(".loc {}, {}\n", file, line)),
            AsmItem::Align(n) => out.push_str(&format!(".balign {}\n", n)),
            AsmItem::SymbolSize { name, size } => {
                if *size < 0 { out.push_str(&format!(".size {}, .-{}\n", name, name)); }
                else { out.push_str(&format!(".size {},{}\n", name, size)); }
            }
        }
    }
    out
}

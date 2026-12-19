//! GCC-compatible driver. Owner: driver agent (replace body, KEEP the mod declarations).
//! Personality: reports GCC 14.2.0.
//!   --version  => first line contains "14.2.0"; also prints target line.
//!   -dumpversion / -dumpfullversion => "14.2.0"
//!   -dumpmachine => current target triple (x86_64-linux-gnu default; i686-linux-gnu with -m32
//!                   or --target=i686-... or argv0 containing i686/i386).
//!   argv0 dispatch: if exe name contains "aarch64"/"riscv" later; now x86 only: name with
//!                   "i686"/"i386" => default target i686; "x86_64" => x86_64.
//! Accepted options (gcc-like; unknown -f/-m/-std errors exit 1; unknown -W warns, continues;
//! unknown other options error "unrecognized command-line option"):
//!   inputs, -o, -c, -S, -E, -fsyntax-only, -save-temps, -pipe/-time (ignore),
//!   -I/-iquote/-isystem/-idirafter/-internal (dir forms joined and separate), -nostdinc,
//!   -D/-U (joined and separate), -include file, -imacros file, -std= (c89/c90 ignore trigraphs,
//!   gnu89, c99/gnu99, c11/gnu11 (default gnu17 behavior: use gnu11 macros), c17/gnu17, c18/gnu18,
//!   c23/gnu23(c2x aliases), iso9899:xxxx map), -ansi (= gnu89? gcc: -ansi = -std=c89 + strict),
//!   -trigraphs (ignore), -x (c, c-header, assembler, assembler-with-cpp, none; applies to following inputs),
//!   -O0/-O1/-O2/-O3/-Os/-Oz/-Ofast(->O3), -g/-g0..3/-ggdb (debug flag), -gdwarf-* ignore,
//!   -Wall/-Wextra/-Werror/-Wno-error=/-W(no-)* ignore except record werror,
//!   -fPIC/-fpic/-fPIE/-fpie/-fno-pic/-fno-pie/-fcommon/-fno-common/-ffreestanding/-fno-builtin/
//!   -fbuiltin/-fno-stack-protector/-fstack-protector/-strong/all, -fshort-wchar, -fsigned-char,
//!   -funsigned-char, -fgnu89-inline, -fhosted, -pthread (define _REENTRANT; linking adds -lpthread
//!   search when libs requested), -shared, -static, -pie/-no-pie, -s, -rdynamic (accept; adds
//!   --export-dynamic semantics flag to linker opts: export dynsym in exec - implement as shared=false
//!   + export flag if linker supports, else ignore-note), -nostdlib, -nodefaultlibs, -nostartfiles,
//!   -Wl,arg (split commas -> linker-relevant subset: -z noexecstack etc accept-ignore; --gc-sections,
//!   -e SYM entry, --undefined=SYM force-undefined, -soname=/-soname, --out-implib ignore),
//!   -Xlinker arg, -Ldir, -lfoo/-l:file, -m32/-m64 (select target), -mx32 (error unsupported ABI),
//!   -march=/-mtune=/=generic/x86-64/i686 accept (validate loosely: unknown value error only for
//!   clearly invalid like -march=), -mcmodel= (small/large/kernel/medium/32 accept ignore),
//!   -mno-red-zone/-mred-zone, -mpreferred-stack-boundary=N, -mstackrealign/-mno-stackrealign,
//!   -mfpmath= (accept 387/sse/both; we always sse - accept silently), -mno-* generic accept,
//!   -isysroot/--sysroot= (accept; used as extra system dir prefix when non-empty),
//!   -Bprefix (search dir for crt/libs; store), -### (print driver steps to stderr, still run),
//!   -v (verbose: print "rcc version 14.2.0" banner lines + invocation lines to stderr),
//!   -print-prog-name=NAME / -print-file-name=NAME (include => internal include dir absolute path;
//!   ld/as/cc1 => searched names), -dumpmachine/-dumpversion/-dumpfullversion,
//!   -MM/-M (dependency output to stdout), -MD/-MMD/-MP/-MF/-MT/-MQ (depfiles),
//!   -dM with -E (dump macros), -P with -E (suppress linemarkers), -C/-CC with -E (comment retention:
//!   accept, ignore - lexer strips comments; acceptable deviation, document),
//!   -nostdinc++, -static-libgcc ignore. -coverage/--coverage accept-ignore sets gcov? ignore.
//! Predefined macros (in addition to driver -D):
//!   __GNUC__ 14, __GNUC_MINOR__ 2, __GNUC_PATCHLEVEL__ 0, __VERSION__ "14.2.0",
//!   __STDC__ 1, __STDC_VERSION__ per std (201710L for gnu17 default), __STDC_HOSTED__ (0 if
//!   -ffreestanding else 1), __linux__ 1, __linux 1, linux 1, __unix__ 1, __unix 1, unix 1,
//!   __ELF__ 1, __CHAR_BIT__ 8, __SIZEOF_INT__ 4, __SIZEOF_LONG__ (8/4), __SIZEOF_POINTER__,
//!   __SIZEOF_SHORT__ 2, __SIZEOF_FLOAT__ 4, __SIZEOF_DOUBLE__ 8, __SIZEOF_LONG_DOUBLE__ (16/12),
//!   __SIZEOF_SIZE_T__/__PTRDIFF_TYPE__/__SIZE_TYPE__/__WCHAR_TYPE__ int/__WINT_TYPE__ unsigned int/
//!   __INTMAX_TYPE__ long int/__UINTMAX_TYPE__ long unsigned int, __BYTE_ORDER__/__ORDER_LITTLE_ENDIAN__ 1234,
//!   __ORDER_BIG_ENDIAN__ 4321, __ORDER_PDP_ENDIAN__ 3412, __FLOAT_WORD_ORDER__ same,
//!   __ORDER_NATIVE_... skip, __LP64__ 1 + _LP64 1 (64-bit only), __x86_64__ 1/__x86_64 1/__amd64__ 1/
//!   __amd64 1 (64) or __i386__ 1/__i386 1 (32), plus __USER_LABEL_PREFIX__ (empty),
//!   __REGISTER_PREFIX__ (empty), __GNUC_STDC_INLINE__ 1 for gnu17? (gcc defines for gnu89 inline
//!   default std; define when std starts with gnu), _GNU_SOURCE only if user defines (do not force;
//!   glibc headers key off it - kernel rarely includes glibc headers; tests using glibc headers
//!   typically define _GNU_SOURCE themselves or compile gnu11).
//!   Feature macros gcc predefines for gnu std affected glibc header selection (__USE_*) are
//!   defined by glibc's stdc-predef.h after _FEATURES_H; our system include path includes it on
//!   Linux hosts so behavior follows host glibc. When no system headers exist (Windows host),
//!   only internal include/ headers available -> freestanding mode must still work for stddef etc.
//! Internal include dir: <exe_dir>/../include if exists else <exe_dir>/include; overridable by
//! env RCC_INCLUDE. -print-file-name=include prints it (absolute, created if missing? just path).
//! Pipeline per .c input: read file -> inject -include/-imacros handling in preproc order
//! (-imacros processed before main file macros? GCC: -imacros files are processed before -D? Order:
//! command-line order of -D/-U/-imacros is honored for defines; -include files processed at start
//! of main file. Implement: apply -D/-U in argv order; -imacros: preprocess file standalone and
//! harvest its macros into preproc state before main (preproc agent: support via opts.extra_files
//! applied first - driver simpler: concatenate? Approach: driver passes opts.predefined containing
//! harvested defines... that loses function-like macros from -imacros (rare in kernel: kernel uses
//! -include linux/kconfig.h heavily, -imacros rarely). PreprocOpts extension allowed: driver agent
//! may add fields to PreprocOpts in preproc.rs ONLY by appending new fields with defaults (coordinate
//! via summary note; preferably handled inside preproc.rs by preproc agent anticipating: preproc
//! agent should include `pub imacros: Vec<PathBuf>` and `pub includes_first: Vec<PathBuf>` fields.
//! If absent, driver falls back: for -include, read file text and process as macro source by
//! prefix-parse trick: prepend its tokens... simplest robust fallback: driver creates a temp
//! combined source = imacros-extracted defines via running preproc dump? Keep simple: handle
//! -include by textual inclusion preprocessing: preproc the include file alone with dump of its
//! resulting macro table is overkill. DECISION: driver agent adds fields to PreprocOpts if needed
//! and notes it; preproc agent instructed in its prompt to provide them.
//! -E: preprocess -> tokens_to_source to stdout or -o file. -x c -E - : stdin named "<stdin>".
//! -S: full pipeline to AsmProgram -> emit_asm_text -> <out>.s (default basename.s).
//! -c: pipeline -> ELF object file (with DWARF if -g). .S: preprocess file (as C) then
//! assemble_text. .s: assemble_text directly. .o/.a in compile-only mode: error like gcc.
//! Link: gather objects (compiled outputs in temp or named), archives, shared libs (locate via
//! -L/system dirs: lib<name>.so preferred over .a unless -static or -static-libgcc semantics;
//! :filename exact), crti/crtn handled only when dynamic libc linking requested and not
//! -nostdlib/-ffreestanding: locate crt1.o (or rcrt1 for -pie? use Scrt1.o when pie), crti.o,
//! crtn.o in lib dirs (/usr/lib/<triple>, /lib/<triple>, /usr/lib, /lib, gcc internal dirs under
//! /usr/lib/gcc/<triple>/*/ if found via simple directory scan). If -shared: no crt, entry n/a.
//! If static exec and no _start and crt found: link crt1.o+libc.a etc (glibc static needs many
//! deps - pass libc.a, libm.a if referenced?? Undefined symbol pulling from archives handles
//! libpthread/libdl/librt automatically only if those archives passed; driver appends common
//! set: -lc -lm -lpthread -ldl -lrt -lutil when static and found (archive rescan fixpoint in
//! linker handles order). If crt not found and _start undefined -> linker error surfaces).
//! Default output: a.out (exec) / basename.o (-c) / basename.s (-S) / stdout (-E, -M).
//! Depfiles: -MD/-MMD write <target>.d (from -MF or derived) listing main file + includes
//! (from PreprocResult.includes, excluding system dirs for -MMD: includes under system_dirs or
//! internal dir; -MP adds phony rules per header). Single input only for depfile naming.
//! Exit codes: compile errors => 1 (print first error only per TU? print all TU first-errors).
//! Warnings: print to stderr; if -Werror and warnings>0 => exit 1 after processing.

mod ast;
mod asm;
mod aarch64;
mod backend;
mod codegen;
mod dwarf;
mod elf;
mod fpconst;
mod ir;
mod lexer;
mod linker;
mod lower;
mod opt;
mod parser;
mod preproc;
mod riscv64;
mod target;
mod token;

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::{self, Write};
use std::path::{Component, Path, PathBuf};

use crate::target::{Arch, TargetInfo};

const VERSION: &str = "14.2.0";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Link,
    Compile,
    AsmOut,
    Preprocess,
    SyntaxOnly,
    Dep,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Lang {
    C,
    CHeader,
    Assembler,
    AssemblerCpp,
    None,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InputKind {
    C,
    AsmCpp,
    Asm,
    Object,
    Archive,
    Shared,
    Unknown,
}

#[derive(Clone, Debug)]
struct Input {
    display: String,
    kind: InputKind,
    lang: Lang,
    stdin: bool,
    /// `--whole-archive` was active when this input was seen: all archive
    /// members are linked as if they were object files.
    whole_archive: bool,
}

#[derive(Clone, Debug)]
struct LibRef {
    name: String,
    exact: bool,
    static_pref: bool,
}

#[derive(Clone, Debug)]
enum DefineOp {
    Def(String),
    Undef(String),
}

#[derive(Clone, Debug)]
struct StdInfo {
    version: Option<&'static str>,
    gnu: bool,
    strict: bool,
}

impl StdInfo {
    fn gnu17() -> Self {
        Self { version: Some("201710L"), gnu: true, strict: false }
    }
    fn c89(strict: bool) -> Self {
        Self { version: None, gnu: !strict, strict }
    }
}

#[derive(Clone, Debug)]
struct Driver {
    mode: Mode,
    mode_seq: usize,
    dep_seq: usize,
    seq: usize,
    arch: Arch,
    output: Option<String>,
    inputs: Vec<Input>,
    libs: Vec<LibRef>,
    lib_dirs: Vec<PathBuf>,
    b_prefixes: Vec<PathBuf>,
    include_dirs: Vec<PathBuf>,
    quote_dirs: Vec<PathBuf>,
    system_dirs_user: Vec<PathBuf>,
    idirafter_dirs: Vec<PathBuf>,
    nostdinc: bool,
    define_ops: Vec<DefineOp>,
    include_files: Vec<String>,
    imacro_files: Vec<String>,
    std: StdInfo,
    opt_level: crate::opt::OptLevel,
    debug: bool,
    pic: bool,
    pie: bool,
    shared: bool,
    static_exec: bool,
    common: bool,
    freestanding: bool,
    stack_protector: bool,
    no_red_zone: bool,
    no_sse: bool,
    riscv_float_abi: u8,
    regparm: u8,
    stack_boundary: usize,
    char_signed: Option<bool>,
    short_wchar: bool,
    gnu89_inline: bool,
    pthread: bool,
    strip: bool,
    gc_sections: bool,
    rdynamic: bool,
    nostdlib: bool,
    nodefaultlibs: bool,
    nostartfiles: bool,
    relocatable: bool,
    entry: String,
    undefined_syms: Vec<String>,
    soname: Option<String>,
    linker_scripts: Vec<String>,
    werror: bool,
    driver_warnings: usize,
    wl_raw: Vec<String>,
    verbose: bool,
    print_steps: bool,
    save_temps: bool,
    dep_gen: bool,
    dep_exclude_system: bool,
    dep_file: Option<String>,
    dep_target: Option<String>,
    dep_mp: bool,
    dep_only: bool,
    dep_only_exclude_system: bool,
    dump_macros: bool,
    suppress_markers: bool,
    print_headers: bool,
    sysroot: Option<String>,
    undef_system: bool,
    parse_static_pref: bool,
    whole_archive: bool,
    rpaths: Vec<String>,
    function_sections: bool,
    data_sections: bool,
}

impl Driver {
    fn new(arch: Arch) -> Self {
        Self {
            mode: Mode::Link,
            mode_seq: 0,
            dep_seq: 0,
            seq: 0,
            arch,
            output: None,
            inputs: Vec::new(),
            libs: Vec::new(),
            lib_dirs: Vec::new(),
            b_prefixes: Vec::new(),
            include_dirs: Vec::new(),
            quote_dirs: Vec::new(),
            system_dirs_user: Vec::new(),
            idirafter_dirs: Vec::new(),
            nostdinc: false,
            define_ops: Vec::new(),
            include_files: Vec::new(),
            imacro_files: Vec::new(),
            std: StdInfo::gnu17(),
            opt_level: crate::opt::OptLevel::O0,
            debug: false,
            pic: false,
            pie: false,
            shared: false,
            static_exec: false,
            common: false,
            freestanding: false,
            stack_protector: false,
            no_red_zone: false,
            no_sse: false,
            riscv_float_abi: 4,
            regparm: 0,
            stack_boundary: 16,
            char_signed: None,
            short_wchar: false,
            gnu89_inline: false,
            pthread: false,
            strip: false,
            gc_sections: false,
            rdynamic: false,
            nostdlib: false,
            nodefaultlibs: false,
            nostartfiles: false,
            relocatable: false,
            entry: "_start".to_string(),
            undefined_syms: Vec::new(),
            soname: None,
            linker_scripts: Vec::new(),
            werror: false,
            driver_warnings: 0,
            wl_raw: Vec::new(),
            verbose: false,
            print_steps: false,
            save_temps: false,
            dep_gen: false,
            dep_exclude_system: false,
            dep_file: None,
            dep_target: None,
            dep_mp: false,
            dep_only: false,
            dep_only_exclude_system: false,
            dump_macros: false,
            suppress_markers: false,
            print_headers: false,
            sysroot: None,
            undef_system: false,
            parse_static_pref: false,
            whole_archive: false,
            rpaths: Vec::new(),
            function_sections: false,
            data_sections: false,
        }
    }

    fn set_mode(&mut self, m: Mode) {
        self.seq += 1;
        self.mode = m;
        self.mode_seq = self.seq;
    }

    fn effective_mode(&self) -> Mode {
        if self.dep_only && self.dep_seq >= self.mode_seq {
            Mode::Dep
        } else {
            self.mode
        }
    }

    fn pic_effective(&self) -> bool {
        self.pic || self.pie || self.shared
    }
}

#[derive(Clone, Debug)]
enum InfoReq {
    Version,
    Help,
    DumpMachine,
    DumpVersion,
    PrintFileName(String),
    PrintProgName(String),
}

fn err_unrecognized(arg: &str) -> String {
    format!("rcc: error: unrecognized command-line option '{}'", arg)
}

fn target_from_arch(arch: Arch) -> TargetInfo {
    match arch {
        Arch::X86_64 => TargetInfo::x86_64_linux(),
        Arch::I686 => TargetInfo::i686_linux(),
        Arch::X86_16 => TargetInfo::x86_16_linux(),
        Arch::Aarch64 => TargetInfo::aarch64_linux(),
        Arch::Riscv64 => TargetInfo::riscv64_linux(),
    }
}

fn argv0_arch(argv0: &str) -> Result<Option<Arch>, String> {
    let name = Path::new(argv0)
        .file_name()
        .map(|s| s.to_string_lossy().to_lowercase())
        .unwrap_or_default();
    if name.contains("aarch64") || name.contains("arm64") || name.contains("rcc-arm") {
        return Ok(Some(Arch::Aarch64));
    }
    if name.contains("riscv") {
        return Ok(Some(Arch::Riscv64));
    }
    if name.contains("i686") || name.contains("i386") || name.contains("i486") || name.contains("i586") {
        return Ok(Some(Arch::I686));
    }
    if name.contains("x86_64") || name.contains("amd64") {
        return Ok(Some(Arch::X86_64));
    }
    Ok(None)
}

fn prescan(args: &[String]) -> (Arch, Vec<InfoReq>, Option<String>) {
    let argv0 = args.first().cloned().unwrap_or_else(|| "rcc".to_string());
    let mut arch = Arch::X86_64;
    match argv0_arch(&argv0) {
        Ok(Some(a)) => arch = a,
        Ok(None) => {}
        Err(e) => return (arch, Vec::new(), Some(e)),
    }
    let mut infos: Vec<InfoReq> = Vec::new();
    let mut err: Option<String> = None;
    let mut i = 1usize;
    let mut end_opts = false;
    while i < args.len() {
        let arg = args[i].clone();
        if end_opts {
            i += 1;
            continue;
        }
        if arg == "--" {
            end_opts = true;
            i += 1;
            continue;
        }
        if arg == "-m32" {
            arch = Arch::I686;
        } else if arg == "-m64" {
            arch = Arch::X86_64;
        } else if let Some(v) = arg.strip_prefix("--target=") {
            match TargetInfo::from_triple(v) {
                Some(t) => arch = t.arch,
                None => {
                    if err.is_none() {
                        err = Some(format!("rcc: error: unrecognized command-line option '--target={}'", v));
                    }
                }
            }
        } else if let Some(v) = arg.strip_prefix("-target=") {
            match TargetInfo::from_triple(v) {
                Some(t) => arch = t.arch,
                None => {
                    if err.is_none() {
                        err = Some(format!("rcc: error: unrecognized command-line option '-target={}'", v));
                    }
                }
            }
        } else if arg == "--target" || arg == "-target" {
            if let Some(v) = args.get(i + 1) {
                match TargetInfo::from_triple(v) {
                    Some(t) => arch = t.arch,
                    None => {
                        if err.is_none() {
                            err = Some(format!("rcc: error: unrecognized command-line option '--target {}'", v));
                        }
                    }
                }
                i += 1;
            }
        } else if arg == "--version" || arg == "-version" {
            infos.push(InfoReq::Version);
        } else if arg == "--help" || arg == "-help" || arg == "-?" {
            infos.push(InfoReq::Help);
        } else if arg == "-dumpmachine" || arg == "--dumpmachine" {
            infos.push(InfoReq::DumpMachine);
        } else if arg == "-dumpversion" || arg == "-dumpfullversion" || arg == "--dumpversion" || arg == "--dumpfullversion" {
            infos.push(InfoReq::DumpVersion);
        } else if let Some(v) = arg.strip_prefix("-print-file-name=") {
            infos.push(InfoReq::PrintFileName(v.to_string()));
        } else if let Some(v) = arg.strip_prefix("--print-file-name=") {
            infos.push(InfoReq::PrintFileName(v.to_string()));
        } else if arg == "-print-file-name" || arg == "--print-file-name" {
            if let Some(v) = args.get(i + 1) {
                infos.push(InfoReq::PrintFileName(v.clone()));
                i += 1;
            }
        } else if let Some(v) = arg.strip_prefix("-print-prog-name=") {
            infos.push(InfoReq::PrintProgName(v.to_string()));
        } else if let Some(v) = arg.strip_prefix("--print-prog-name=") {
            infos.push(InfoReq::PrintProgName(v.to_string()));
        } else if arg == "-print-prog-name" || arg == "--print-prog-name" {
            if let Some(v) = args.get(i + 1) {
                infos.push(InfoReq::PrintProgName(v.clone()));
                i += 1;
            }
        }
        i += 1;
    }
    (arch, infos, err)
}

fn absolutize(p: PathBuf) -> PathBuf {
    let abs = if p.is_absolute() {
        p
    } else {
        env::current_dir().unwrap_or_else(|_| PathBuf::from(".")).join(p)
    };
    let mut out = PathBuf::new();
    for comp in abs.components() {
        match comp {
            Component::RootDir => out.push("/"),
            Component::Prefix(pr) => out.push(pr.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            Component::Normal(s) => out.push(s),
        }
    }
    out
}

fn display_path(p: &Path) -> String {
    p.to_string_lossy().replace('\\', "/")
}

fn internal_include_dir() -> PathBuf {
    if let Ok(v) = env::var("RCC_INCLUDE") {
        if !v.is_empty() {
            return absolutize(PathBuf::from(v));
        }
    }
    let exe = env::current_exe().unwrap_or_else(|_| PathBuf::from("rcc"));
    let dir = exe.parent().map(|p| p.to_path_buf()).unwrap_or_else(|| PathBuf::from("."));
    let cand1 = dir.join("..").join("include");
    if cand1.exists() {
        return absolutize(cand1);
    }
    let cand2 = dir.join("include");
    if cand2.exists() {
        return absolutize(cand2);
    }
    let cand3 = dir.join("..").join("..").join("include");
    if cand3.exists() {
        return absolutize(cand3);
    }
    absolutize(cand1)
}

fn searched_prog_name(name: &str) -> String {
    if name == "include" {
        return display_path(&internal_include_dir());
    }
    if name.contains('/') || name.contains('\\') {
        return name.to_string();
    }
    let exe = env::current_exe().unwrap_or_else(|_| PathBuf::from("rcc"));
    if let Some(dir) = exe.parent() {
        for cand_name in [name.to_string(), format!("{}.exe", name)] {
            let cand = dir.join(&cand_name);
            if cand.exists() && cand.is_file() {
                return display_path(&absolutize(cand));
            }
        }
    }
    if let Ok(path_var) = env::var("PATH") {
        for dir in path_var.split(';') {
            if dir.is_empty() {
                continue;
            }
            for cand_name in [name.to_string(), format!("{}.exe", name)] {
                let cand = Path::new(dir).join(&cand_name);
                if cand.exists() && cand.is_file() {
                    return display_path(&cand);
                }
            }
        }
    }
    name.to_string()
}

fn print_infos(infos: &[InfoReq], tgt: &TargetInfo) {
    let mut out = String::new();
    for info in infos {
        match info {
            InfoReq::Version => {
                out.push_str(&format!("rcc (GCC-compatible C compiler) {}\n", VERSION));
                out.push_str("Copyright (C) 2024 Free Software Foundation, Inc.\n");
                out.push_str("This is free software; see the source for copying conditions.  There is NO\n");
                out.push_str("warranty; not even for MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.\n");
                out.push_str(&format!("\nTarget: {}\n", tgt.triple));
            }
            InfoReq::Help => {
                out.push_str("Usage: rcc [options] input-files\n");
                out.push_str("  -c              compile to object file\n");
                out.push_str("  -S              compile to assembly\n");
                out.push_str("  -E              preprocess only\n");
                out.push_str("  -o <file>       place output in <file>\n");
                out.push_str("  --version       print compiler version\n");
                out.push_str("  -dumpmachine    print target triple\n");
                out.push_str("  -dumpversion    print compiler version\n");
            }
            InfoReq::DumpMachine => {
                out.push_str(&format!("{}\n", tgt.triple));
            }
            InfoReq::DumpVersion => {
                out.push_str(&format!("{}\n", VERSION));
            }
            InfoReq::PrintFileName(n) | InfoReq::PrintProgName(n) => {
                out.push_str(&searched_prog_name(n));
                out.push('\n');
            }
        }
    }
    let _ = io::stdout().write_all(out.as_bytes());
}

fn stem_of(display: &str) -> String {
    if display == "<stdin>" || display == "-" {
        return "out".to_string();
    }
    Path::new(display)
        .file_stem()
        .map(|s| s.to_string_lossy().into_owned())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "out".to_string())
}

fn escape_dep(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        if ch == ' ' || ch == '#' || ch == '$' {
            out.push('\\');
        }
        out.push(ch);
    }
    out
}

fn io_err_msg(display: &str, e: &io::Error) -> String {
    if e.kind() == io::ErrorKind::NotFound {
        format!("rcc: error: {}: No such file or directory", display)
    } else {
        format!("rcc: error: {}: {}", display, e)
    }
}

fn call_catching<T, F: FnOnce() -> Result<T, String>>(what: &str, f: F) -> Result<T, String> {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
        Ok(r) => r,
        Err(p) => {
            let msg = if let Some(s) = p.downcast_ref::<&str>() {
                (*s).to_string()
            } else if let Some(s) = p.downcast_ref::<String>() {
                s.clone()
            } else {
                "panic".to_string()
            };
            Err(format!("rcc: error: internal error during {}: {}", what, msg))
        }
    }
}

fn parse_std(arg: &str, value: &str) -> Result<StdInfo, String> {
    let low = value.to_ascii_lowercase();
    let err = || err_unrecognized(arg);
    if let Some(rest) = low.strip_prefix("iso9899:") {
        let year: i32 = rest.parse().map_err(|_| err())?;
        return Ok(match year {
            y if y <= 1994 => StdInfo { version: None, gnu: false, strict: true },
            1995..=1999 => StdInfo { version: Some("199901L"), gnu: false, strict: true },
            2000..=2011 => StdInfo { version: Some("201112L"), gnu: false, strict: true },
            2012..=2018 => StdInfo { version: Some("201710L"), gnu: false, strict: true },
            _ => StdInfo { version: Some("202311L"), gnu: false, strict: true },
        });
    }
    Ok(match low.as_str() {
        "c89" | "c90" => StdInfo { version: None, gnu: false, strict: true },
        "gnu89" | "gnu90" => StdInfo { version: None, gnu: true, strict: false },
        "c99" => StdInfo { version: Some("199901L"), gnu: false, strict: true },
        "gnu99" => StdInfo { version: Some("199901L"), gnu: true, strict: false },
        "c11" => StdInfo { version: Some("201112L"), gnu: false, strict: true },
        "gnu11" => StdInfo { version: Some("201112L"), gnu: true, strict: false },
        "c17" | "c18" => StdInfo { version: Some("201710L"), gnu: false, strict: true },
        "gnu17" | "gnu18" => StdInfo { version: Some("201710L"), gnu: true, strict: false },
        "c23" | "c2x" => StdInfo { version: Some("202311L"), gnu: false, strict: true },
        "gnu23" | "gnu2x" => StdInfo { version: Some("202311L"), gnu: true, strict: false },
        "c2y" => StdInfo { version: Some("202311L"), gnu: false, strict: true },
        "gnu2y" => StdInfo { version: Some("202311L"), gnu: true, strict: false },
        _ => return Err(err()),
    })
}

fn lang_of(s: &str) -> Result<Lang, String> {
    Ok(match s {
        "c" => Lang::C,
        "c-header" => Lang::CHeader,
        "assembler" => Lang::Assembler,
        "assembler-with-cpp" => Lang::AssemblerCpp,
        "none" => Lang::None,
        _ => return Err(format!("rcc: error: unrecognized command-line option '-x {}'", s)),
    })
}

fn ext_kind(display: &str) -> InputKind {
    let norm = display.replace('\\', "/");
    let lower = norm.to_lowercase();
    if lower.contains(".so.") || lower.ends_with(".so") {
        return InputKind::Shared;
    }
    let ext = Path::new(&norm)
        .extension()
        .map(|e| e.to_string_lossy().into_owned())
        .unwrap_or_default();
    match ext.as_str() {
        "c" | "h" | "i" => InputKind::C,
        "s" => InputKind::Asm,
        "S" | "sx" => InputKind::AsmCpp,
        "o" | "obj" => InputKind::Object,
        "a" => InputKind::Archive,
        _ => InputKind::Unknown,
    }
}

fn classify_input(display: &str, stdin: bool, cur_lang: Lang) -> Input {
    let kind = match cur_lang {
        Lang::C | Lang::CHeader => InputKind::C,
        Lang::Assembler => InputKind::Asm,
        Lang::AssemblerCpp => InputKind::AsmCpp,
        Lang::None => {
            if stdin {
                InputKind::C
            } else {
                ext_kind(display)
            }
        }
    };
    // Derive lang from kind when no -x was given, so assembler inputs get
    // the __ASSEMBLY__/__ASSEMBLER__ predefined macros (GCC does this by
    // extension).
    let lang = if matches!(cur_lang, Lang::None) {
        match kind {
            InputKind::Asm => Lang::Assembler,
            InputKind::AsmCpp => Lang::AssemblerCpp,
            InputKind::C => Lang::C,
            _ => cur_lang,
        }
    } else { cur_lang };
    Input {
        display: display.to_string(),
        kind,
        lang,
        stdin,
        whole_archive: false,
    }
}

fn missing_arg(opt: &str) -> String {
    format!("rcc: error: missing argument to '{}'", opt)
}

fn joined_or_next(
    args: &[String],
    idx: &mut usize,
    arg: &str,
    prefix: &str,
) -> Result<String, String> {
    if arg.len() > prefix.len() && arg.starts_with(prefix) {
        Ok(arg[prefix.len()..].to_string())
    } else if arg == prefix {
        *idx += 1;
        args.get(*idx).cloned().ok_or_else(|| missing_arg(prefix))
    } else {
        Err(missing_arg(prefix))
    }
}

fn define_name_part(raw: &str) -> String {
    let lhs = raw.split('=').next().unwrap_or(raw);
    lhs.split('(').next().unwrap_or(lhs).to_string()
}

fn valid_define_raw(raw: &str) -> bool {
    let name = define_name_part(raw);
    !name.is_empty()
        && name
            .chars()
            .next()
            .map(|c| c.is_ascii_alphabetic() || c == '_')
            .unwrap_or(false)
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn valid_undef_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .chars()
            .next()
            .map(|c| c.is_ascii_alphabetic() || c == '_')
            .unwrap_or(false)
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

const F_IGNORE: &[&str] = &[
    "asynchronous-unwind-tables",
    "unwind-tables",
    "exceptions",
    "rtti",
    "omit-frame-pointer",
    "optimize-sibling-calls",
    "inline-functions",
    "keep-inline-functions",
    "extern-inline",
    "fast-math",
    "unsafe-math-optimizations",
    "finite-math-only",
    "rounding-math",
    "signaling-nans",
    "trapping-math",
    "associative-math",
    "reciprocal-math",
    "math-errno",
    "gcov",
    "profile-arcs",
    "test-coverage",
    "coverage",
    "dwarf2-cfi-asm",
    "plt",
    "asm",
    "working-directory",
    "show-column",
    "permissive",
    "preprocessed",
    "input-charset",
    "sched-interblock",
    "sched-spec",
    "align-functions",
    "align-jumps",
    "align-labels",
    "align-loops",
    "reorder-functions",
    "reorder-blocks",
    "guess-branch-probability",
    "gcse",
    "thread-jumps",
    "crossjumping",
    "cse-follow-jumps",
    "gcse-after-reload",
    "ipa-cp",
    "ipa-sra",
    "tree-pre",
    "tree-vrp",
    "unroll-loops",
    "web",
    "whole-program",
    "zero-initialized-in-bss",
    "data-sections",
    "function-sections",
    "section-anchors",
    "toplevel-reorder",
    "merge-constants",
    "split-wide-types",
    "ipa-pure-const",
    "ipa-reference",
    "ipa-pta",
    "ipa-pta",
    "ipa-constant-propagation",
    "ipa-cp-clone",
    "ipa-sra",
    "predictive-commoning",
    "gcse-local-scalars",
    "gcse-lm",
    "hoist-adjacent-loads",
    "restrict",
    "single-precision-constant",
    "merged-constants",
    "memset-whole-frame",
    "identify-arg",
    "strict-aliasing",
    "strict-overflow",
    "delete-null-pointer-checks",
    "isolate-erroneous-paths-dereference",
    "expand-mem",
    "early-inlining",
    "fat-lto-objects",
    "lto",
    "graphite-identity",
    "loop-interchange",
    "loop-stripmine",
    "loop-unroll-and-jam",
    "loop-nest-optimize",
    "loop-parallelize-all",
    "gcse-las",
    "gcse-sm",
    "ipa-profile",
    "variable-tracking",
    "variable-tracking-assignments",
    "emit-class-debug-always",
    "emit-weak-debug-types",
    "record-gcc-switches",
    "callgraph-cdata",
    "default-inline",
    "no-default-inline",
    "nonnull",
    "pcc-struct-return",
    "reg-struct-return",
    "signaling-nans",
    "stack-clash-protection",
    "stack-reuse",
    "strong",
    "support-volatile",
    "threadsafe-statics",
    "traverse-optimization",
    "unsafe-loop-optimizations",
    "use-secure-plts",
    "vectorize",
    "visibilty",
    "visibility",
    "warn-common",
    "weak",
    "writable-strings",
    "zero-initialized-in-bss",
    "stack-check",
    "jump-tables",
    "conserve-stack",
    "verbose-asm",
    "allow-store-data-races",
    "sem-back-edge", "no-semantic-interposition", "semantic-interposition",
    "stack-protector-guard", "stack-guard", "constructor-calls",
];

const F_WITH_VALUE: &[&str] = &[
    "plugin",
    "debug-prefix-map",
    "macro-prefix-map",
    "file-prefix-map",
    "sanitize",
    "lto",
    "lto-partition",
    "profile-generate",
    "profile-use",
    "profile-partial-trimmed",
    "coverage",
    "gcov",
    "mem-report",
    "callgraph-cdata",
    "align-functions",
    "align-jumps",
    "align-labels",
    "align-loops",
    "param",
    "stack-check",
    "stack-protector",
    "dwarf-version",
    "max-errors",
    "diagnostics-color",
    "diagnostics-show-option",
    "diagnostics-show-caret",
    "entry",
    "section",
    "specs",
    "cf-protection",
    "min-function-alignment",
    "trivial-auto-var-init",
    "strict-flex-arrays",
    "align-threshold",
    "branch-probabilities",
    "visibility",
    "excess-precision",
];

fn handle_f(d: &mut Driver, arg: &str) -> Result<(), String> {
    if arg == "-fast-math" {
        return Ok(());
    }
    let name = &arg[2..];
    if let Some(eq) = name.find('=') {
        let base_full = &name[..eq];
        let base = base_full.strip_prefix("no-").unwrap_or(base_full);
        if F_WITH_VALUE.contains(&base) || F_WITH_VALUE.contains(&base_full) {
            return Ok(());
        }
        if matches!(d.arch, Arch::Aarch64 | Arch::Riscv64) {
            return Ok(());
        }
        return Err(err_unrecognized(arg));
    }
    let (neg, base) = match name.strip_prefix("no-") {
        Some(rest) => (true, rest),
        None => (false, name),
    };
    match base {
        "pic" | "PIC" => d.pic = !neg,
        "pie" | "PIE" => {
            d.pie = !neg;
            d.pic = !neg;
        }
        "common" => d.common = !neg,
        "freestanding" => d.freestanding = !neg,
        "hosted" => d.freestanding = neg,
        "builtin" => {}
        "stack-protector" | "stack-protector-all" | "stack-protector-strong" | "stack-protector-explicit" => {
            d.stack_protector = !neg
        }
        "short-wchar" => d.short_wchar = !neg,
        "signed-char" => d.char_signed = Some(!neg),
        "unsigned-char" => d.char_signed = Some(neg),
        "gnu89-inline" => d.gnu89_inline = !neg,
        // Our IR arithmetic already wraps (release-mode two's complement),
        // which is the -fwrapv semantic; accept and ignore.
        "wrapv" => {}
        "pthread" => d.pthread = !neg,
        "function-sections" => d.function_sections = !neg,
        "data-sections" => d.data_sections = !neg,
        _ => {
            if F_IGNORE.contains(&base) {
                return Ok(());
            }
            // ARM64/RISC-V builds pass target-specific -f flags
            // (-ffixed-x18, -fbranch-protection=..., -friscv-attribute,...).
            if matches!(d.arch, Arch::Aarch64 | Arch::Riscv64) {
                return Ok(());
            }
            return Err(err_unrecognized(arg));
        }
    }
    Ok(())
}

const KNOWN_W: &[&str] = &[
    "address", "aliasing", "all", "array-bounds", "attributes", "bool-compare",
    "builtin-macro-redefined", "c++-compat", "cast-align", "cast-qual",
    "char-subscripts", "clobbered", "comment", "conversion", "coverage-mismatch",
    "cpp", "date-time", "declaration-after-statement", "deprecated",
    "deprecated-declarations", "disabled-optimization", "dividend-zero",
    "empty-body", "enum-compare", "error-implicit-function-declaration",
    "extra", "float-equal", "format", "format-extra-args", "format-nonliteral",
    "format-security", "format-y2k", "frame-larger-than", "free-nonheap-object",
    "implicit", "implicit-fallthrough", "implicit-function-declaration",
    "implicit-int", "incompatible-pointer-types", "init-self",
    "int-to-pointer-cast", "invalid-offsetof", "jmp-misses-init", "logical-op",
    "maybe-uninitialized", "missing-attributes", "missing-braces",
    "missing-declarations", "missing-field-initializers",
    "missing-format-attribute", "missing-include-dirs", "missing-noreturn",
    "missing-prototypes", "misleading-indentation", "multiline", "nested-externs",
    "old-style-declaration", "old-style-definition", "overflow", "packed",
    "parentheses", "padded", "pedantic", "pointer-arith", "pointer-to-int-cast",
    "redundant-decls", "reorder", "restrict", "return-local-addr", "return-type",
    "sequence-point", "shadow", "sign-compare", "sign-conversion",
    "sizeof-array-arg", "sizeof-pointer-memaccess", "stack-protector",
    "strict-aliasing", "strict-overflow", "strict-prototypes", "switch",
    "switch-enum", "system-headers", "traditional", "trigraphs", "type-limits",
    "undef", "uninitialized", "unknown-pragmas", "unreachable-code", "unused",
    "unused-function", "unused-label", "unused-macros", "unused-parameter",
    "unused-result", "unused-value", "unused-variable", "vla",
    "write-strings", "error", "pedantic-ms-format", "unsafe-loop-optimizations",
    "array-bounds", "absolute-linker-path", "alloca", "bad-function-cast",
    "cocoa", "compare-reals", "diagnostic", "excess-precision", "extern-inline",
    "float-conversion", "forbidden-function", "implicit", "long-double",
    "main", "missing-parameter-type", "missing-variable-declarations",
    "nonnull-compare", "null-dereference", "objc-root-class", "odr",
    "openmp-simd", "optimize", "parenthesis", "reachability", "shadow-local",
    "sign-promo", "surprising", "sync-nand", "tautological-compare",
    "template-body", "toggle", "uninitialized", "unknown-warning-option",
    "unsequenced", "varargs", "vectoroperation", "volatile-register-var",
    "zero-as-null-pointer-constant",
    "designated-init", "enum-conversion", "cast-function-type",
    "stringop-overflow", "stringop-truncation", "format-overflow",
    "format-truncation", "alloc-size-larger-than", "override-init",
    "shift-negative-value", "dangling-pointer", "address-of-packed-member",
    "packed-not-aligned", "frame-address", "unused-but-set-variable",
    "unused-const-variable", "use-after-free", "maybe-uninitialized",
    "tautological-unddefined-compare", "builtin-declaration-mismatch",
    "int-in-bool-context", "parentheses", "sequence-point",
    "misleading-indentation", "implicit-fallthrough", "cast-align",
    "sign-compare", "undef", "unused-parameter", "missing-prototypes",
    "nested-externs", "old-style-definition", "declaration-after-statement",
    "strict-prototypes", "error", "pedantic", "extra", "all",
];

fn handle_w(d: &mut Driver, arg: &str) -> Result<(), String> {
    if arg == "-W" {
        // Bare -W is accepted silently by GCC.
        return Ok(());
    }
    if arg == "-Werror" {
        d.werror = true;
        return Ok(());
    }
    if arg == "-Wno-error" {
        d.werror = false;
        return Ok(());
    }
    if arg.starts_with("-Werror=") {
        // GCC hard-errors on unknown -Werror=<name> (Kbuild cc-option probes
        // rely on this negative behavior). Validate against known warnings.
        let name = &arg["-Werror=".len()..];
        let base = name.strip_prefix("no-").unwrap_or(name);
        let base = base.split('=').next().unwrap_or(base);
        if KNOWN_W.contains(&base) {
            d.werror = true;
            return Ok(());
        }
        return Err(err_unrecognized(arg));
    }
    if arg.starts_with("-Wno-error=") {
        return Ok(());
    }
    // GCC silently accepts unknown -Wno-* options (diagnosis only if other
    // warnings fire); Kbuild passes many, and warning text captured by make
    // $(shell) probes would corrupt later flag values, so stay silent.
    if arg.starts_with("-Wno-") {
        return Ok(());
    }
    let mut s = &arg[2..];
    if let Some(rest) = s.strip_prefix("no-") {
        s = rest;
    }
    if let Some(eq) = s.find('=') {
        s = &s[..eq];
    }
    if KNOWN_W.contains(&s) {
        return Ok(());
    }
    d.driver_warnings += 1;
    eprintln!("rcc: warning: unrecognized command-line option '{}'", arg);
    Ok(())
}

const M_WITH_VALUE: &[&str] = &[
    "march", "mtune", "mcmodel", "cmodel", "fpmath", "preferred-stack-boundary",
    "regparm", "abi", "tune", "arch",
];

const M_KNOWN: &[&str] = &[
    "32", "64", "sse", "sse2", "sse3", "ssse3", "sse4", "sse4.1", "sse4.2",
    "sse4a", "avx", "avx2", "avx512f", "mmx", "3dnow", "fma", "fxsr", "xsave",
    "popcnt", "bmi", "bmi2", "lzcnt", "hard-float", "soft-float",
    "long-double-64", "long-double-80", "long-double-128", "128bit-long-double",
    "skip-rax-setup", "stackrealign", "red-zone", "align-double", "80387",
    "fp-ret-in-387", "accumulate-outgoing-args", "128bit-long-double", "ibt", "shstk",
    "align-loops", "align-jumps", "align-functions", "code16gcc",
    "compat-cstring", "direct-extern-access", "fused-madd", "gold", "gotpcrel",
    "8bit-idiv", "cld", "clflush", "cmov", "cx16", "i386", "i486", "i586",
    "i686", "pentium", "pentiumpro", "pentium4", "k8", "athlon", "core2",
    "nehalem", "westmere", "sandybridge", "ivybridge", "haswell", "broadwell",
    "skylake", "znver1", "znver2", "znver3", "x86-64", "x86-64-v2", "x86-64-v3",
];

fn handle_m(
    d: &mut Driver,
    args: &[String],
    idx: &mut usize,
    arg: &str,
) -> Result<(), String> {
    let name = &arg[2..];
    if name == "16" {
        d.arch = Arch::X86_16;
        return Ok(());
    }
    if name == "32" {
        if !matches!(d.arch, Arch::Aarch64 | Arch::Riscv64) {
            d.arch = Arch::I686;
        }
        return Ok(());
    }
    if name == "64" {
        if !matches!(d.arch, Arch::Aarch64 | Arch::Riscv64) {
            d.arch = Arch::X86_64;
        }
        return Ok(());
    }
    if name == "x32" {
        return Err("rcc: error: '-mx32' is not supported: x32 ABI is unsupported".to_string());
    }
    for pfx in M_WITH_VALUE {
        if let Some(v) = name.strip_prefix(&format!("{}=", pfx)) {
            if v.is_empty() || v.chars().any(|c| c.is_whitespace()) {
                return Err(err_unrecognized(arg));
            }
            if *pfx == "regparm" {
                match v.parse::<u8>() {
                    Ok(n) if n <= 3 => d.regparm = n,
                    _ => return Err(err_unrecognized(arg)),
                }
            } else if *pfx == "abi" && matches!(d.arch, Arch::Riscv64) {
                d.riscv_float_abi = match v {
                    "lp64" | "ilp32" => 0,
                    "lp64f" | "ilp32f" => 2,
                    "lp64d" | "ilp32d" => 4,
                    _ => return Err(err_unrecognized(arg)),
                };
            } else if *pfx == "preferred-stack-boundary" {
                match v.parse::<u32>() {
                    Ok(n) if (2..=12).contains(&n) => d.stack_boundary = 1usize << n,
                    Ok(0) => d.stack_boundary = 1,
                    _ => return Err(err_unrecognized(arg)),
                }
            }
            return Ok(());
        }
    }
    if M_WITH_VALUE.contains(&name) {
        *idx += 1;
        let v = args.get(*idx).cloned().ok_or_else(|| missing_arg(arg))?;
        if v.is_empty() {
            return Err(err_unrecognized(arg));
        }
        if name == "regparm" {
            match v.parse::<u8>() {
                Ok(n) if n <= 3 => d.regparm = n,
                _ => return Err(err_unrecognized(arg)),
            }
        } else if name == "preferred-stack-boundary" {
            match v.parse::<u32>() {
                Ok(n) if (2..=12).contains(&n) => d.stack_boundary = 1usize << n,
                Ok(0) => d.stack_boundary = 1,
                _ => return Err(err_unrecognized(arg)),
            }
        }
        return Ok(());
    }
    if name == "red-zone" {
        d.no_red_zone = false;
        return Ok(());
    }
    if name == "no-red-zone" {
        d.no_red_zone = true;
        return Ok(());
    }
    if name == "soft-float" {
        d.riscv_float_abi = 0;
        d.no_sse = true;
        return Ok(());
    }
    if name == "hard-float" {
        if matches!(d.arch, Arch::Riscv64) {
            d.riscv_float_abi = 4;
        }
        d.no_sse = false;
        return Ok(());
    }
    if name == "sse" || name == "sse2" {
        d.no_sse = false;
        return Ok(());
    }
    if name == "no-sse" || name == "no-sse2" {
        d.no_sse = true;
        return Ok(());
    }
    if name == "general-regs-only" {
        // Kernel AArch64 builds pass -mgeneral-regs-only (and GCC x86
        // accepts the same switch): no SIMD/floating-point register use.
        d.no_sse = true;
        return Ok(());
    }
    if let Some(rest) = name.strip_prefix("no-") {
        let _ = rest;
        return Ok(());
    }
    if M_KNOWN.contains(&name) {
        return Ok(());
    }
    // Cross ARM64/RISC-V kernel and userspace builds pass many -m flags
    // (e.g. -mgeneral-regs-only, -mstrict-align, -mno-relax, -mllvm). Keep
    // the driver usable as a drop-in for those targets; x86 remains strict.
    if matches!(d.arch, Arch::Aarch64 | Arch::Riscv64) {
        return Ok(());
    }
    Err(err_unrecognized(arg))
}

fn apply_linker_pair(d: &mut Driver, kind: &str, val: &str) {
    match kind {
        "-e" | "--entry" => d.entry = val.to_string(),
        "-soname" | "--soname" => d.soname = Some(val.to_string()),
        "-u" | "--undefined" => d.undefined_syms.push(val.to_string()),
        "-rpath" | "--rpath" => d.rpaths.push(val.to_string()),
        _ => {}
    }
}

fn is_linker_pair_kind(tok: &str) -> bool {
    matches!(
        tok,
        "-e" | "--entry" | "-soname" | "--soname" | "-z" | "-u" | "--undefined"
            | "--out-implib" | "-rpath" | "--rpath" | "--plugin"
    )
}

fn apply_linker_token(d: &mut Driver, tok: &str) {
    if tok == "--gc-sections" {
        d.gc_sections = true;
    } else if tok == "--no-gc-sections" {
        d.gc_sections = false;
    } else if tok == "-s" || tok == "--strip" {
        d.strip = true;
    } else if let Some(v) = tok.strip_prefix("--entry=") {
        d.entry = v.to_string();
    } else if let Some(v) = tok.strip_prefix("-entry=") {
        d.entry = v.to_string();
    } else if let Some(v) = tok.strip_prefix("--undefined=") {
        d.undefined_syms.push(v.to_string());
    } else if let Some(v) = tok.strip_prefix("--soname=") {
        d.soname = Some(v.to_string());
    } else if let Some(v) = tok.strip_prefix("-soname=") {
        d.soname = Some(v.to_string());
    } else if tok == "--export-dynamic" {
        d.rdynamic = true;
    } else if tok == "-Bstatic" {
        d.parse_static_pref = true;
    } else if tok == "-Bdynamic" {
        d.parse_static_pref = false;
    } else if tok == "--whole-archive" || tok == "-whole-archive" {
        d.whole_archive = true;
    } else if tok == "--no-whole-archive" || tok == "-no-whole-archive" {
        d.whole_archive = false;
    } else if tok == "--no-undefined" || tok == "--no-allow-shlib-undefined" {
    } else if let Some(v) = tok.strip_prefix("-u") {
        if !v.is_empty() && !tok.starts_with("--") {
            d.undefined_syms.push(v.to_string());
        }
    } else if tok.starts_with("-e") && !tok.starts_with("--") && tok.len() > 2 {
        d.entry = tok[2..].to_string();
    } else if tok.starts_with("-z") {
    } else if tok.starts_with("--out-implib") {
    } else if let Some(v) = tok.strip_prefix("--rpath=").or_else(|| tok.strip_prefix("-rpath=")) {
        d.rpaths.push(v.to_string());
    } else if tok.starts_with("--rpath") || tok.starts_with("-rpath") {
    } else if tok.starts_with("--") {
    } else {
        if tok.starts_with("-Bstatic") {
            d.parse_static_pref = true;
        } else if tok.starts_with("-Bdynamic") {
            d.parse_static_pref = false;
        }
    }
}

fn apply_wl_list(d: &mut Driver, toks: Vec<String>) {
    let mut i = 0usize;
    while i < toks.len() {
        let tok = toks[i].clone();
        if is_linker_pair_kind(&tok) && i + 1 < toks.len() {
            apply_linker_pair(d, &tok, &toks[i + 1]);
            i += 2;
            continue;
        }
        apply_linker_token(d, &tok);
        i += 1;
    }
}

fn add_input(d: &mut Driver, arg: &str, cur_lang: Lang) {
    let stdin = arg == "-";
    let display = if stdin { "<stdin>".to_string() } else { arg.to_string() };
    let mut input = classify_input(&display, stdin, cur_lang);
    input.whole_archive = d.whole_archive;
    d.inputs.push(input);
}

fn parse_args(args: &[String], arch0: Arch) -> Result<Driver, String> {
    let mut d = Driver::new(arch0);
    let mut cur_lang = Lang::None;
    let mut end_opts = false;
    let mut pending_link: Option<String> = None;
    let mut i = 1usize;
    while i < args.len() {
        let arg = args[i].clone();
        if let Some(kind) = pending_link.take() {
            apply_linker_pair(&mut d, &kind, &arg);
            i += 1;
            continue;
        }
        if end_opts {
            add_input(&mut d, &arg, cur_lang);
            i += 1;
            continue;
        }
        if arg == "--" {
            end_opts = true;
            i += 1;
            continue;
        }
        if arg == "-" {
            add_input(&mut d, &arg, cur_lang);
            i += 1;
            continue;
        }
        if arg.is_empty() || !arg.starts_with('-') {
            add_input(&mut d, &arg, cur_lang);
            i += 1;
            continue;
        }
        // Exact modes and flags.
        if arg == "-c" {
            d.set_mode(Mode::Compile);
            i += 1;
            continue;
        }
        if arg == "-S" {
            d.set_mode(Mode::AsmOut);
            i += 1;
            continue;
        }
        if arg == "-E" {
            d.set_mode(Mode::Preprocess);
            i += 1;
            continue;
        }
        if arg == "-fsyntax-only" {
            d.set_mode(Mode::SyntaxOnly);
            i += 1;
            continue;
        }
        if arg == "-M" || arg == "-MM" {
            d.dep_only = true;
            d.dep_only_exclude_system = arg == "-MM";
            d.seq += 1;
            d.dep_seq = d.seq;
            i += 1;
            continue;
        }
        if arg == "-MD" {
            d.dep_gen = true;
            d.dep_exclude_system = false;
            i += 1;
            continue;
        }
        if arg == "-MMD" {
            d.dep_gen = true;
            d.dep_exclude_system = true;
            i += 1;
            continue;
        }
        if arg == "-MP" {
            d.dep_gen = true;
            d.dep_mp = true;
            i += 1;
            continue;
        }
        if arg == "-ansi" {
            d.std = StdInfo::c89(true);
            i += 1;
            continue;
        }
        if arg == "-trigraphs" || arg == "-pipe" || arg == "-time" || arg == "-pg" || arg == "-coverage" || arg == "-pedantic" || arg == "-pedantic-errors" {
            i += 1;
            continue;
        }
        if arg == "-nostdinc" {
            d.nostdinc = true;
            i += 1;
            continue;
        }
        if arg == "-nostdinc++" {
            i += 1;
            continue;
        }
        if arg == "-v" {
            d.verbose = true;
            i += 1;
            continue;
        }
        if arg == "-###" {
            d.print_steps = true;
            i += 1;
            continue;
        }
        if arg == "-save-temps" {
            d.save_temps = true;
            i += 1;
            continue;
        }
        if arg.starts_with("-save-temps=") {
            d.save_temps = true;
            i += 1;
            continue;
        }
        if arg == "-s" {
            d.strip = true;
            i += 1;
            continue;
        }
        if arg == "-shared" {
            d.shared = true;
            i += 1;
            continue;
        }
        if arg == "-static" {
            d.static_exec = true;
            i += 1;
            continue;
        }
        if arg == "-pie" {
            d.pie = true;
            i += 1;
            continue;
        }
        if arg == "-no-pie" {
            d.pie = false;
            i += 1;
            continue;
        }
        if arg == "-rdynamic" {
            d.rdynamic = true;
            i += 1;
            continue;
        }
        if arg == "-nostdlib" {
            d.nostdlib = true;
            i += 1;
            continue;
        }
        if arg == "-nodefaultlibs" {
            d.nodefaultlibs = true;
            i += 1;
            continue;
        }
        if arg == "-nostartfiles" {
            d.nostartfiles = true;
            i += 1;
            continue;
        }
        if arg == "-static-libgcc" || arg == "-static-libstdc++" {
            i += 1;
            continue;
        }
        if arg == "-pthread" {
            d.pthread = true;
            i += 1;
            continue;
        }
        if arg == "-C" || arg == "-CC" {
            i += 1;
            continue;
        }
        if arg == "-P" {
            d.suppress_markers = true;
            i += 1;
            continue;
        }
        if arg == "-H" {
            d.print_headers = true;
            i += 1;
            continue;
        }
        if arg == "-dM" {
            d.dump_macros = true;
            i += 1;
            continue;
        }
        if arg == "-dD" || arg == "-dI" {
            i += 1;
            continue;
        }
        if arg == "-r" {
            d.relocatable = true;
            i += 1;
            continue;
        }
        if arg == "-undef" {
            d.undef_system = true;
            i += 1;
            continue;
        }
        if arg == "-remap" || arg == "-traditional" || arg == "-traditional-cpp" {
            i += 1;
            continue;
        }
        if arg == "-Bstatic" {
            d.parse_static_pref = true;
            i += 1;
            continue;
        }
        if arg == "-Bdynamic" {
            d.parse_static_pref = false;
            i += 1;
            continue;
        }
        if arg.starts_with("--") {
            if let Some(v) = arg.strip_prefix("--target=") {
                match TargetInfo::from_triple(v) {
                    Some(t) => d.arch = t.arch,
                    None => return Err(err_unrecognized(&arg)),
                }
            } else if arg == "--target" {
                i += 1;
                let v = args.get(i).cloned().ok_or_else(|| missing_arg("--target"))?;
                match TargetInfo::from_triple(&v) {
                    Some(t) => d.arch = t.arch,
                    None => return Err(err_unrecognized(&arg)),
                }
            } else if let Some(v) = arg.strip_prefix("--sysroot=") {
                d.sysroot = Some(v.to_string());
            } else if arg == "--sysroot" {
                i += 1;
                d.sysroot = Some(args.get(i).cloned().ok_or_else(|| missing_arg("--sysroot"))?);
            } else if arg == "--param" {
                i += 1;
                let _ = args.get(i).cloned().ok_or_else(|| missing_arg("--param"))?;
            } else if arg.starts_with("--param=") {
            } else if arg == "--coverage" {
            } else if arg == "--gc-sections" {
                d.gc_sections = true;
            } else if arg == "--no-gc-sections" {
                d.gc_sections = false;
            } else if arg == "--export-dynamic" {
                d.rdynamic = true;
            } else if arg == "--static" {
                d.static_exec = true;
            } else if arg == "--shared" {
                d.shared = true;
            } else if arg == "--pie" {
                d.pie = true;
            } else if arg == "--no-pie" {
                d.pie = false;
            } else if arg == "--static-libgcc" || arg == "--no-undefined" {
            } else if arg.starts_with("--print-") {
            } else if arg == "--out-implib" {
                i += 1;
                let _ = args.get(i).cloned().ok_or_else(|| missing_arg("--out-implib"))?;
            } else if arg.starts_with("--out-implib=") {
            } else if arg == "--version" || arg == "-version" || arg == "--help" || arg == "-help" {
            } else {
                return Err(err_unrecognized(&arg));
            }
            i += 1;
            continue;
        }
        // -std, -o, optimization, debug.
        if arg == "-std" {
            i += 1;
            let v = args.get(i).cloned().ok_or_else(|| missing_arg("-std"))?;
            d.std = parse_std("-std", &v)?;
            i += 1;
            continue;
        }
        if let Some(v) = arg.strip_prefix("-std=") {
            d.std = parse_std(&arg, v)?;
            i += 1;
            continue;
        }
        if arg == "-O" {
            d.opt_level = crate::opt::OptLevel::O1;
            i += 1;
            continue;
        }
        if arg.starts_with("-O") && arg.len() > 2 {
            let rest = &arg[2..];
            d.opt_level = match rest {
                "0" => crate::opt::OptLevel::O0,
                "1" | "g" => crate::opt::OptLevel::O1,
                "2" => crate::opt::OptLevel::O2,
                "3" | "fast" => crate::opt::OptLevel::O3,
                "s" => crate::opt::OptLevel::Os,
                "z" => crate::opt::OptLevel::Oz,
                _ => return Err(err_unrecognized(&arg)),
            };
            i += 1;
            continue;
        }
        if arg == "-g" {
            d.debug = true;
            i += 1;
            continue;
        }
        if arg.starts_with("-g") && arg.len() > 2 {
            let rest = &arg[2..];
            if rest == "0" {
                d.debug = false;
            } else if rest == "1" || rest == "2" || rest == "3" || rest.starts_with("gdb") || rest.starts_with("dwarf") || rest == "record-gcc-switches" {
                d.debug = true;
            } else {
                return Err(err_unrecognized(&arg));
            }
            i += 1;
            continue;
        }
        if arg == "-o" || (arg.starts_with("-o") && arg.len() > 2) {
            let mut v = joined_or_next(args, &mut i, &arg, "-o")?;
            if let Some(stripped) = v.strip_prefix('=') {
                v = stripped.to_string();
            }
            d.output = Some(v);
            i += 1;
            continue;
        }
        // Depfile options.
        if arg == "-MF" || (arg.starts_with("-MF") && arg.len() > 3) {
            let v = joined_or_next(args, &mut i, &arg, "-MF")?;
            d.dep_file = Some(v);
            d.dep_gen = true;
            i += 1;
            continue;
        }
        if arg == "-MT" || (arg.starts_with("-MT") && arg.len() > 3) {
            let v = joined_or_next(args, &mut i, &arg, "-MT")?;
            d.dep_target = Some(v);
            i += 1;
            continue;
        }
        if arg == "-MQ" || (arg.starts_with("-MQ") && arg.len() > 3) {
            let v = joined_or_next(args, &mut i, &arg, "-MQ")?;
            d.dep_target = Some(v);
            i += 1;
            continue;
        }
        if arg.starts_with("-dump") {
            i += 1;
            continue;
        }
        if arg.starts_with("-print-file-name") || arg.starts_with("-print-prog-name") {
            i += 1;
            continue;
        }
        if arg == "-specs" {
            i += 1;
            let _ = args.get(i).cloned().ok_or_else(|| missing_arg("-specs"))?;
            i += 1;
            continue;
        }
        if arg.starts_with("-specs") {
            i += 1;
            continue;
        }
        // -Xlinker and friends.
        if arg == "-Xlinker" {
            i += 1;
            let v = args.get(i).cloned().ok_or_else(|| missing_arg("-Xlinker"))?;
            if is_linker_pair_kind(&v) {
                i += 1;
                let val = args.get(i).cloned().ok_or_else(|| missing_arg(&v))?;
                apply_linker_pair(&mut d, &v, &val);
            } else {
                apply_linker_token(&mut d, &v);
            }
            i += 1;
            continue;
        }
        if arg.starts_with("-Xlinker") && arg.len() > "-Xlinker".len() {
            apply_linker_token(&mut d, &arg["-Xlinker".len()..]);
            i += 1;
            continue;
        }
        if arg == "-Xassembler" || arg == "-Xpreprocessor" || arg == "-Xcompiler" {
            i += 1;
            let _ = args.get(i).cloned().ok_or_else(|| missing_arg(&arg))?;
            i += 1;
            continue;
        }
        if arg.starts_with("-Xassembler") || arg.starts_with("-Xpreprocessor") || arg.starts_with("-Xcompiler") {
            i += 1;
            continue;
        }
        if let Some(rest) = arg.strip_prefix("-Wl,") {
            let toks: Vec<String> = rest.split(',').filter(|s| !s.is_empty()).map(|s| s.to_string()).collect();
            d.wl_raw.extend(toks.iter().cloned());
            apply_wl_list(&mut d, toks);
            i += 1;
            continue;
        }
        if arg.starts_with("-Wa,") || arg.starts_with("-Wp,") {
            i += 1;
            continue;
        }
        if arg.starts_with("-W") {
            handle_w(&mut d, &arg)?;
            i += 1;
            continue;
        }
        if arg == "-x" {
            i += 1;
            let v = args.get(i).cloned().ok_or_else(|| missing_arg("-x"))?;
            cur_lang = lang_of(&v)?;
            i += 1;
            continue;
        }
        if arg.starts_with("-x") && arg.len() > 2 {
            cur_lang = lang_of(&arg[2..])?;
            i += 1;
            continue;
        }
        if arg == "-include" || arg.starts_with("-include") && arg.len() > "-include".len() {
            let v = joined_or_next(args, &mut i, &arg, "-include")?;
            d.include_files.push(v);
            i += 1;
            continue;
        }
        if arg == "-imacros" || arg.starts_with("-imacros") && arg.len() > "-imacros".len() {
            let v = joined_or_next(args, &mut i, &arg, "-imacros")?;
            d.imacro_files.push(v);
            i += 1;
            continue;
        }
        if arg == "-isysroot" || arg.starts_with("-isysroot") && arg.len() > "-isysroot".len() {
            let v = joined_or_next(args, &mut i, &arg, "-isysroot")?;
            d.sysroot = Some(v);
            i += 1;
            continue;
        }
        // Include directory options.
        let mut handled_i = false;
        for (pfx, kind) in [
            ("-iwithprefixbefore", 3usize),
            ("-iwithprefix", 3usize),
            ("-idirafter", 2usize),
            ("-internal", 2usize),
            ("-isystem", 2usize),
            ("-iquote", 1usize),
            ("-iprefix", 0usize),
        ] {
            if arg == pfx || arg.starts_with(pfx) {
                let v = joined_or_next(args, &mut i, &arg, pfx)?;
                match kind {
                    1 => d.quote_dirs.push(PathBuf::from(v)),
                    2 => {
                        if pfx == "-idirafter" {
                            d.idirafter_dirs.push(PathBuf::from(v));
                        } else {
                            d.system_dirs_user.push(PathBuf::from(v));
                        }
                    }
                    3 => d.system_dirs_user.push(PathBuf::from(v)),
                    _ => {}
                }
                handled_i = true;
                break;
            }
        }
        if handled_i {
            i += 1;
            continue;
        }
        if arg == "-I" || (arg.starts_with("-I") && arg.len() > 2) {
            let v = joined_or_next(args, &mut i, &arg, "-I")?;
            d.include_dirs.push(PathBuf::from(v));
            i += 1;
            continue;
        }
        if arg.starts_with("-D") {
            let v = joined_or_next(args, &mut i, &arg, "-D")?;
            if !valid_define_raw(&v) {
                return Err(format!("rcc: error: invalid macro definition \"{}\"", v));
            }
            d.define_ops.push(DefineOp::Def(v));
            i += 1;
            continue;
        }
        if arg.starts_with("-U") {
            let v = joined_or_next(args, &mut i, &arg, "-U")?;
            if !valid_undef_name(&v) {
                return Err(format!("rcc: error: invalid macro name \"{}\"", v));
            }
            d.define_ops.push(DefineOp::Undef(v));
            i += 1;
            continue;
        }
        if arg == "-Bstatic" || arg == "-Bdynamic" {
            i += 1;
            continue;
        }
        if arg.starts_with("-B") {
            let v = joined_or_next(args, &mut i, &arg, "-B")?;
            d.b_prefixes.push(PathBuf::from(v));
            i += 1;
            continue;
        }
        if arg.starts_with("-L") {
            let v = joined_or_next(args, &mut i, &arg, "-L")?;
            d.lib_dirs.push(PathBuf::from(v));
            i += 1;
            continue;
        }
        if arg.starts_with("-l") {
            let v = joined_or_next(args, &mut i, &arg, "-l")?;
            let (name, exact) = if let Some(rest) = v.strip_prefix(':') {
                (rest.to_string(), true)
            } else {
                (v, false)
            };
            let static_pref = d.parse_static_pref;
            d.libs.push(LibRef { name, exact, static_pref });
            i += 1;
            continue;
        }
        if arg.starts_with("-u") {
            let v = joined_or_next(args, &mut i, &arg, "-u")?;
            d.undefined_syms.push(v);
            i += 1;
            continue;
        }
        if arg.starts_with("-e") && arg.len() > 2 {
            d.entry = arg[2..].to_string();
            i += 1;
            continue;
        }
        if arg == "-e" {
            i += 1;
            let v = args.get(i).cloned().ok_or_else(|| missing_arg("-e"))?;
            d.entry = v;
            i += 1;
            continue;
        }
        if arg == "-T" || (arg.starts_with("-T") && arg.len() > 2) {
            let v = joined_or_next(args, &mut i, &arg, "-T")?;
            d.linker_scripts.push(v);
            i += 1;
            continue;
        }
        if arg == "-Map" || arg.starts_with("-Map") {
            let _ = joined_or_next(args, &mut i, &arg, "-Map")?;
            i += 1;
            continue;
        }
        if arg == "-z" {
            i += 1;
            let _ = args.get(i).cloned().ok_or_else(|| missing_arg("-z"))?;
            i += 1;
            continue;
        }
        if arg.starts_with("-z") && arg.len() > 2 {
            i += 1;
            continue;
        }
        if arg == "-A" {
            i += 1;
            let _ = args.get(i).cloned().ok_or_else(|| missing_arg("-A"))?;
            i += 1;
            continue;
        }
        if arg.starts_with("-A") && arg.len() > 2 {
            i += 1;
            continue;
        }
        if arg == "-b" {
            i += 1;
            let v = args.get(i).cloned().ok_or_else(|| missing_arg("-b"))?;
            match TargetInfo::from_triple(&v) {
                Some(t) => d.arch = t.arch,
                None => return Err(err_unrecognized(&arg)),
            }
            i += 1;
            continue;
        }
        if arg == "-V" {
            i += 1;
            let _ = args.get(i).cloned().ok_or_else(|| missing_arg("-V"))?;
            i += 1;
            continue;
        }
        if arg.starts_with("-f") {
            handle_f(&mut d, &arg)?;
            i += 1;
            continue;
        }
        if arg.starts_with("-m") {
            handle_m(&mut d, args, &mut i, &arg)?;
            i += 1;
            continue;
        }
        return Err(err_unrecognized(&arg));
    }
    Ok(d)
}

fn apply_define(v: &mut Vec<(String, String)>, raw: &str) {
    let (lhs, val) = match raw.find('=') {
        Some(i) => (&raw[..i], &raw[i + 1..]),
        None => (raw, "1"),
    };
    let name_only = lhs.split('(').next().unwrap_or(lhs);
    v.retain(|(k, _)| k != lhs && k.split('(').next().unwrap_or(k) != name_only);
    v.push((lhs.to_string(), val.to_string()));
}

fn build_predefined(d: &Driver, tgt: &TargetInfo) -> (Vec<(String, String)>, Vec<String>) {
    let model = &tgt.model;
    let is64 = tgt.is64();
    let mut v: Vec<(String, String)> = Vec::new();
    let mm = |v: &mut Vec<(String, String)>, k: &str, val: &str| {
        v.push((k.to_string(), val.to_string()));
    };
    mm(&mut v, "__GNUC__", "14");
    mm(&mut v, "__GNUC_MINOR__", "2");
    mm(&mut v, "__GNUC_PATCHLEVEL__", "0");
    mm(&mut v, "__VERSION__", "\"14.2.0\"");
    mm(&mut v, "__STDC__", "1");
    if let Some(ver) = d.std.version {
        mm(&mut v, "__STDC_VERSION__", ver);
    }
    mm(&mut v, "__STDC_HOSTED__", if d.freestanding { "0" } else { "1" });
    if !d.undef_system {
        mm(&mut v, "__linux__", "1");
        mm(&mut v, "__linux", "1");
        if !d.std.strict {
            mm(&mut v, "linux", "1");
        }
        mm(&mut v, "__unix__", "1");
        mm(&mut v, "__unix", "1");
        if !d.std.strict {
            mm(&mut v, "unix", "1");
        }
    }
    mm(&mut v, "__ELF__", "1");
    mm(&mut v, "__LITTLE_ENDIAN__", "1");
    mm(&mut v, "__CHAR_BIT__", "8");
    if !model.char_signed {
        mm(&mut v, "__CHAR_UNSIGNED__", "1");
    }
    mm(&mut v, "__SIZEOF_SHORT__", "2");
    mm(&mut v, "__SIZEOF_INT__", "4");
    mm(&mut v, "__SIZEOF_LONG__", if is64 { "8" } else { "4" });
    mm(&mut v, "__SIZEOF_LONG_LONG__", "8");
    mm(&mut v, "__SIZEOF_POINTER__", if is64 { "8" } else { "4" });
    mm(&mut v, "__SIZEOF_FLOAT__", "4");
    mm(&mut v, "__SIZEOF_DOUBLE__", "8");
    mm(&mut v, "__SIZEOF_LONG_DOUBLE__", if is64 { "16" } else { "12" });
    mm(&mut v, "__SIZEOF_SIZE_T__", if is64 { "8" } else { "4" });
    mm(&mut v, "__SIZEOF_WCHAR_T__", &model.wchar_size.to_string());
    mm(&mut v, "__SIZEOF_INT128__", "16");
    mm(&mut v, "__PTRDIFF_TYPE__", if is64 { "long int" } else { "int" });
    mm(&mut v, "__SIZE_TYPE__", if is64 { "long unsigned int" } else { "unsigned int" });
    mm(&mut v, "__WCHAR_TYPE__", "int");
    mm(&mut v, "__WINT_TYPE__", "unsigned int");
    mm(&mut v, "__SIG_ATOMIC_TYPE__", "int");
    mm(&mut v, "__INTMAX_TYPE__", if is64 { "long int" } else { "long long int" });
    mm(&mut v, "__UINTMAX_TYPE__", if is64 { "long unsigned int" } else { "long long unsigned int" });
    mm(&mut v, "__INT8_TYPE__", "signed char");
    mm(&mut v, "__INT16_TYPE__", "short int");
    mm(&mut v, "__INT32_TYPE__", "int");
    mm(&mut v, "__INT64_TYPE__", if is64 { "long int" } else { "long long int" });
    mm(&mut v, "__UINT8_TYPE__", "unsigned char");
    mm(&mut v, "__UINT16_TYPE__", "short unsigned int");
    mm(&mut v, "__UINT32_TYPE__", "unsigned int");
    mm(&mut v, "__UINT64_TYPE__", if is64 { "long unsigned int" } else { "long long unsigned int" });
    mm(&mut v, "__INT_LEAST8_TYPE__", "signed char");
    mm(&mut v, "__INT_LEAST16_TYPE__", "short int");
    mm(&mut v, "__INT_LEAST32_TYPE__", "int");
    mm(&mut v, "__INT_LEAST64_TYPE__", if is64 { "long int" } else { "long long int" });
    mm(&mut v, "__UINT_LEAST8_TYPE__", "unsigned char");
    mm(&mut v, "__UINT_LEAST16_TYPE__", "short unsigned int");
    mm(&mut v, "__UINT_LEAST32_TYPE__", "unsigned int");
    mm(&mut v, "__UINT_LEAST64_TYPE__", if is64 { "long unsigned int" } else { "long long unsigned int" });
    mm(&mut v, "__INT_FAST8_TYPE__", "signed char");
    mm(&mut v, "__INT_FAST16_TYPE__", if is64 { "long int" } else { "int" });
    mm(&mut v, "__INT_FAST32_TYPE__", if is64 { "long int" } else { "int" });
    mm(&mut v, "__INT_FAST64_TYPE__", if is64 { "long int" } else { "long long int" });
    mm(&mut v, "__UINT_FAST8_TYPE__", "unsigned char");
    mm(&mut v, "__UINT_FAST16_TYPE__", if is64 { "long unsigned int" } else { "unsigned int" });
    mm(&mut v, "__UINT_FAST32_TYPE__", if is64 { "long unsigned int" } else { "unsigned int" });
    mm(&mut v, "__UINT_FAST64_TYPE__", if is64 { "long unsigned int" } else { "long long unsigned int" });
    mm(&mut v, "__CHAR16_TYPE__", "short unsigned int");
    mm(&mut v, "__CHAR32_TYPE__", "unsigned int");
    let binary128_ld = matches!(tgt.arch, Arch::Aarch64 | Arch::Riscv64);
    mm(&mut v, "__FLT_MANT_DIG__", "24");
    mm(&mut v, "__DBL_MANT_DIG__", "53");
    mm(&mut v, "__LDBL_MANT_DIG__", if binary128_ld { "113" } else { "64" });
    mm(&mut v, "__FLT_DIG__", "6");
    mm(&mut v, "__DBL_DIG__", "15");
    mm(&mut v, "__LDBL_DIG__", if binary128_ld { "33" } else { "18" });
    mm(&mut v, "__FLT_MIN_EXP__", "(-125)");
    mm(&mut v, "__DBL_MIN_EXP__", "(-1021)");
    mm(&mut v, "__LDBL_MIN_EXP__", "(-16381)");
    mm(&mut v, "__FLT_MAX_EXP__", "128");
    mm(&mut v, "__DBL_MAX_EXP__", "1024");
    mm(&mut v, "__LDBL_MAX_EXP__", "16384");
    mm(&mut v, "__FLT_MIN_10_EXP__", "(-37)");
    mm(&mut v, "__DBL_MIN_10_EXP__", "(-307)");
    mm(&mut v, "__LDBL_MIN_10_EXP__", "(-4931)");
    mm(&mut v, "__FLT_MAX_10_EXP__", "38");
    mm(&mut v, "__DBL_MAX_10_EXP__", "308");
    mm(&mut v, "__LDBL_MAX_10_EXP__", "4932");
    mm(&mut v, "__FLT_MIN__", "1.17549435e-38F");
    mm(&mut v, "__FLT_MAX__", "3.40282347e+38F");
    mm(&mut v, "__DBL_MIN__", "2.2250738585072014e-308");
    mm(&mut v, "__DBL_MAX__", "1.7976931348623157e+308");
    mm(&mut v, "__LDBL_MIN__", if binary128_ld { "3.36210314311209350626267781732175260e-4932L" } else { "3.36210314311209350626e-4932L" });
    mm(&mut v, "__LDBL_MAX__", if binary128_ld { "1.18973149535723176508575932662800702e+4932L" } else { "1.18973149535723176502e4932L" });
    mm(&mut v, "__FLT_EPSILON__", "1.1920929e-7F");
    mm(&mut v, "__DBL_EPSILON__", "2.2204460492503131e-16");
    mm(&mut v, "__LDBL_EPSILON__", if binary128_ld { "1.92592994438723585305597794258492732e-34L" } else { "1.08420217248550443401e-19L" });
    mm(&mut v, "__DECIMAL_DIG__", if binary128_ld { "36" } else { "21" });
    mm(&mut v, "__FLT_RADIX__", "2");
    mm(&mut v, "__FLT_EVAL_METHOD__", if is64 { "0" } else { "2" });
    mm(&mut v, "__ATOMIC_RELAXED", "0");
    mm(&mut v, "__ATOMIC_CONSECUTIVE", "1");
    mm(&mut v, "__ATOMIC_ACQUIRE", "2");
    mm(&mut v, "__ATOMIC_RELEASE", "3");
    mm(&mut v, "__ATOMIC_ACQ_REL", "4");
    mm(&mut v, "__ATOMIC_SEQ_CST", "5");
    mm(&mut v, "__INTPTR_TYPE__", if is64 { "long int" } else { "int" });
    mm(&mut v, "__UINTPTR_TYPE__", if is64 { "long unsigned int" } else { "unsigned int" });
    mm(&mut v, "__SCHAR_MAX__", "127");
    mm(&mut v, "__UCHAR_MAX__", "255U");
    mm(&mut v, "__SHRT_MAX__", "32767");
    mm(&mut v, "__USHRT_MAX__", "65535U");
    mm(&mut v, "__INT_MAX__", "2147483647");
    mm(&mut v, "__UINT_MAX__", "4294967295U");
    mm(&mut v, "__CHAR_MAX__", if model.char_signed { "127" } else { "255" });
    if is64 {
        mm(&mut v, "__LONG_MAX__", "9223372036854775807L");
        mm(&mut v, "__ULONG_MAX__", "18446744073709551615UL");
        mm(&mut v, "__SIZE_MAX__", "18446744073709551615UL");
    } else {
        mm(&mut v, "__LONG_MAX__", "2147483647L");
        mm(&mut v, "__ULONG_MAX__", "4294967295UL");
        mm(&mut v, "__SIZE_MAX__", "4294967295U");
    }
    mm(&mut v, "__LONG_LONG_MAX__", "9223372036854775807LL");
    mm(&mut v, "__ULONG_LONG_MAX__", "18446744073709551615ULL");
    mm(&mut v, "__INTMAX_MAX__", if is64 { "9223372036854775807L" } else { "9223372036854775807LL" });
    mm(&mut v, "__UINTMAX_MAX__", if is64 { "18446744073709551615UL" } else { "18446744073709551615ULL" });
    mm(&mut v, "__PTRDIFF_MAX__", if is64 { "9223372036854775807L" } else { "2147483647" });
    mm(&mut v, "__WCHAR_MAX__", "2147483647");
    mm(&mut v, "__WINT_MAX__", "4294967295U");
    mm(&mut v, "__SIG_ATOMIC_MAX__", "2147483647");
    mm(&mut v, "__BYTE_ORDER__", "1234");
    mm(&mut v, "__ORDER_LITTLE_ENDIAN__", "1234");
    mm(&mut v, "__ORDER_BIG_ENDIAN__", "4321");
    mm(&mut v, "__ORDER_PDP_ENDIAN__", "3412");
    mm(&mut v, "__FLOAT_WORD_ORDER__", "1234");
    if is64 {
        mm(&mut v, "__LP64__", "1");
        mm(&mut v, "_LP64", "1");
    }
    match tgt.arch {
        Arch::X86_64 => {
            mm(&mut v, "__x86_64__", "1");
            mm(&mut v, "__x86_64", "1");
            mm(&mut v, "__amd64__", "1");
            mm(&mut v, "__amd64", "1");
        }
        Arch::I686 | Arch::X86_16 => {
            mm(&mut v, "__i386__", "1");
            mm(&mut v, "__i386", "1");
        }
        Arch::Aarch64 => {
            mm(&mut v, "__aarch64__", "1");
            mm(&mut v, "__AARCH64EL__", "1");
            mm(&mut v, "__ARM_64BIT_STATE", "1");
            mm(&mut v, "__ARM_ARCH", "8");
            mm(&mut v, "__ARM_ARCH_8A", "1");
            mm(&mut v, "__ARM_ARCH_ISA_A64", "1");
            mm(&mut v, "__ARM_ARCH_PROFILE", "65");
            mm(&mut v, "__AARCH64_CMODEL_SMALL__", "1");
        }
        Arch::Riscv64 => {
            mm(&mut v, "__riscv", "1");
            mm(&mut v, "__riscv_xlen", "64");
            match tgt.riscv_float_abi {
                0 => {
                    mm(&mut v, "__riscv_float_abi_soft", "1");
                }
                2 => {
                    mm(&mut v, "__riscv_float_abi_single", "1");
                    mm(&mut v, "__riscv_flen", "32");
                }
                _ => {
                    mm(&mut v, "__riscv_float_abi_double", "1");
                    mm(&mut v, "__riscv_flen", "64");
                }
            }
            mm(&mut v, "__riscv_atomic", "1");
            mm(&mut v, "__riscv_mul", "1");
            mm(&mut v, "__riscv_div", "1");
            mm(&mut v, "__riscv_muldiv", "1");
            mm(&mut v, "__riscv_cmodel_medany", "1");
        }
    }
    mm(&mut v, "__USER_LABEL_PREFIX__", "");
    mm(&mut v, "__REGISTER_PREFIX__", "");
    if d.std.gnu || d.gnu89_inline {
        mm(&mut v, "__GNUC_STDC_INLINE__", "1");
    }
    if d.pthread {
        mm(&mut v, "_REENTRANT", "1");
    }

    let mut last_undef: BTreeMap<String, bool> = BTreeMap::new();
    for op in &d.define_ops {
        match op {
            DefineOp::Def(raw) => {
                apply_define(&mut v, raw);
                last_undef.insert(define_name_part(raw), false);
            }
            DefineOp::Undef(name) => {
                v.retain(|(k, _)| k != name && k.split('(').next().unwrap_or(k) != name.as_str());
                last_undef.insert(name.clone(), true);
            }
        }
    }
    let undefs: Vec<String> = last_undef
        .into_iter()
        .filter(|(_, is_undef)| *is_undef)
        .map(|(k, _)| k)
        .collect();
    (v, undefs)
}

fn prefixed_system(sysroot: &Option<String>, abs: &str) -> PathBuf {
    if let Some(sr) = sysroot {
        if !sr.is_empty() {
            return Path::new(sr).join(abs.trim_start_matches('/'));
        }
    }
    PathBuf::from(abs)
}

fn default_system_includes(d: &Driver, tgt: &TargetInfo) -> Vec<PathBuf> {
    let mut out = vec![
        prefixed_system(&d.sysroot, "/usr/local/include"),
    ];
    // GCC's own internal headers (immintrin.h, etc.) live under
    // /usr/lib/gcc/<triple>/<version>/include; add the newest found.
    let gcc_base = prefixed_system(&d.sysroot, &format!("/usr/lib/gcc/{}", tgt.triple));
    if let Ok(rd) = std::fs::read_dir(&gcc_base) {
        let mut vers: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.join("include").is_dir())
            .collect();
        vers.sort();
        if let Some(last) = vers.pop() {
            out.push(last.join("include"));
        }
    }
    out.push(prefixed_system(&d.sysroot, &format!("/usr/include/{}", tgt.triple)));
    out.push(prefixed_system(&d.sysroot, "/usr/include"));
    out
}

fn default_system_libs(d: &Driver, tgt: &TargetInfo) -> Vec<PathBuf> {
    vec![
        prefixed_system(&d.sysroot, &format!("/usr/lib/{}", tgt.triple)),
        prefixed_system(&d.sysroot, &format!("/lib/{}", tgt.triple)),
        prefixed_system(&d.sysroot, "/usr/lib"),
        prefixed_system(&d.sysroot, "/lib"),
        prefixed_system(&d.sysroot, "/usr/local/lib"),
    ]
}

fn system_check_dirs(d: &Driver, tgt: &TargetInfo, internal: &Path) -> Vec<PathBuf> {
    let mut dirs = d.system_dirs_user.clone();
    if !d.nostdinc {
        dirs.extend(default_system_includes(d, tgt));
    }
    dirs.extend(d.idirafter_dirs.iter().cloned());
    dirs.push(internal.to_path_buf());
    dirs
}

fn resolve_header(
    name: &str,
    main_display: &str,
    d: &Driver,
    tgt: &TargetInfo,
    internal: &Path,
) -> Option<PathBuf> {
    let p = Path::new(name);
    if p.is_absolute() {
        return if p.is_file() { Some(p.to_path_buf()) } else { None };
    }
    let mut dirs: Vec<PathBuf> = Vec::new();
    if let Some(parent) = Path::new(main_display).parent() {
        if !parent.as_os_str().is_empty() {
            dirs.push(parent.to_path_buf());
        }
    }
    dirs.push(PathBuf::from("."));
    dirs.extend(d.quote_dirs.iter().cloned());
    dirs.extend(d.include_dirs.iter().cloned());
    dirs.push(internal.to_path_buf());
    dirs.extend(d.system_dirs_user.iter().cloned());
    if !d.nostdinc {
        dirs.extend(default_system_includes(d, tgt));
    }
    dirs.extend(d.idirafter_dirs.iter().cloned());
    for dir in dirs {
        let cand = dir.join(name);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

fn build_preproc_opts_for(
    d: &Driver,
    tgt: &TargetInfo,
    internal: &Path,
    main_display: &str,
    lang: Lang,
) -> Result<crate::preproc::PreprocOpts, String> {
    let (mut predefined, undefs) = build_predefined(d, tgt);
    if matches!(lang, Lang::Assembler | Lang::AssemblerCpp) {
        // GCC predefines both __ASSEMBLY__ and __ASSEMBLER__ for assembly
        // inputs (kernel headers guard C-only includes with the latter).
        predefined.push(("__ASSEMBLY__".to_string(), "1".to_string()));
        predefined.push(("__ASSEMBLER__".to_string(), "1".to_string()));
    }
    let mut includes_first = Vec::new();
    for f in &d.include_files {
        match resolve_header(f, main_display, d, tgt, internal) {
            Some(p) => includes_first.push(p),
            None => {
                return Err(format!(
                    "rcc: error: {}: No such file or directory",
                    f
                ))
            }
        }
    }
    let mut imacros = Vec::new();
    for f in &d.imacro_files {
        match resolve_header(f, main_display, d, tgt, internal) {
            Some(p) => imacros.push(p),
            None => {
                return Err(format!(
                    "rcc: error: {}: No such file or directory",
                    f
                ))
            }
        }
    }
    let mut system_dirs = d.system_dirs_user.clone();
    if !d.nostdinc {
        system_dirs.extend(default_system_includes(d, tgt));
    }
    system_dirs.extend(d.idirafter_dirs.iter().cloned());
    Ok(crate::preproc::PreprocOpts {
        include_dirs: d.include_dirs.clone(),
        quote_dirs: d.quote_dirs.clone(),
        system_dirs,
        internal_include: if d.nostdinc {
            None
        } else {
            Some(internal.to_path_buf())
        },
        predefined,
        undefs,
        nostdinc: d.nostdinc,
        assembly: matches!(lang, Lang::Assembler | Lang::AssemblerCpp),
        hash_comment: tgt.arch != Arch::Aarch64,
        dollar_ident: matches!(tgt.arch, Arch::Aarch64 | Arch::Riscv64),
        warnings_as_errors: d.werror,
        imacros,
        includes_first,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Need {
    PreprocessOnly,
    DepOnly,
    SyntaxOnly,
    AsmText,
    Object,
}

#[derive(Clone, Debug, Default)]
struct TuOutcome {
    object: Option<Vec<u8>>,
    text: Option<String>,
    preprocessed: Option<String>,
    asm_text: Option<String>,
    includes: Vec<String>,
    warnings: Vec<String>,
}

fn assemble_program(
    prog: &crate::backend::Program,
    tgt: &TargetInfo,
    file_names: &[String],
    display: &str,
    d: &Driver,
) -> Result<Vec<u8>, String> {
    let comp_dir = env::current_dir()
        .map(|p| display_path(&p))
        .unwrap_or_default();
    prog.assemble_object(tgt, d.debug, &comp_dir, display, file_names)
}

/// Report __attribute__((error/warning)) calls that survive optimization
/// in reachable blocks (GCC semantics; kernel bad-mask guards rely on
/// dead-call elimination suppressing the diagnostic).
fn check_attr_diags(ir: &crate::ir::IrModule, tu: &crate::ast::TranslationUnit, map: &crate::token::SourceMap) -> Result<(), String> {
    use std::collections::HashMap;
    let mut errors: HashMap<String, String> = HashMap::new();
    let mut warnings: HashMap<String, String> = HashMap::new();
    for d in &tu.decls {
        if let crate::ast::ExtDecl::Func(fd) = d {
            for a in &fd.attrs {
                let msg = a.args.first().and_then(|x| match x {
                    crate::ast::AttrArg::Str(s) => Some(s.clone()),
                    _ => None,
                });
                let Some(msg) = msg else { continue };
                let target = match a.name.as_str() {
                    "error" => &mut errors,
                    "warning" => &mut warnings,
                    _ => continue,
                };
                target.insert(fd.name.clone(), msg.clone());
                if let Some(an) = &fd.asm_name {
                    target.insert(an.clone(), msg);
                }
            }
        }
    }
    if errors.is_empty() && warnings.is_empty() {
        return Ok(());
    }
    for f in &ir.functions {
        // candidate calls by callee name first (reachability is pricier)
        let mut callee_names: HashMap<crate::ir::ValueId, String> = HashMap::new();
        for b in &f.blocks {
            for ins in &b.instrs {
                if let crate::ir::InstrKind::ConstGlobal(name, _) = &ins.kind {
                    callee_names.insert(ins.id, name.clone());
                }
            }
        }
        for b in &f.blocks {
            for ins in &b.instrs {
                if let crate::ir::InstrKind::Call { callee, .. } = &ins.kind {
                    let Some(name) = callee_names.get(callee) else { continue };
                    let (msg, is_error) = if let Some(m) = errors.get(name) {
                        (m, true)
                    } else if let Some(m) = warnings.get(name) {
                        (m, false)
                    } else {
                        continue;
                    };
                    if !crate::lower::block_reachable(&f.blocks, ins.id) {
                        continue;
                    }
                    if is_error {
                        return Err(map.error(ins.span, msg));
                    } else {
                        eprintln!("{}", map.warn(ins.span, msg));
                    }
                }
            }
        }
    }
    Ok(())
}

fn process_c(
    display: &str,
    text: &str,
    is_stdin: bool,
    d: &Driver,
    tgt: &TargetInfo,
    opts: &crate::preproc::PreprocOpts,
    need: Need,
) -> Result<TuOutcome, String> {
    let mut map = crate::token::SourceMap::new();
    let pres = if is_stdin {
        crate::preproc::preprocess_stdin(text, &mut map, opts)?
    } else {
        crate::preproc::preprocess_file(display, text, &mut map, opts)?
    };
    let mut out = TuOutcome {
        includes: pres.includes.clone(),
        warnings: pres.warnings.clone(),
        ..Default::default()
    };
    let want_pre_text = matches!(need, Need::PreprocessOnly) || d.save_temps;
    let pre_text = if want_pre_text {
        Some(crate::preproc::tokens_to_source(&pres.tokens, &map, d.suppress_markers, false))
    } else {
        None
    };
    if matches!(need, Need::DepOnly) {
        return Ok(out);
    }
    if matches!(need, Need::PreprocessOnly) {
        out.text = pre_text;
        return Ok(out);
    }
    let tu = crate::parser::parse(
        pres.tokens,
        &map,
        &tgt.model,
        crate::parser::ParseOpts {
            freestanding: d.freestanding,
            arch: tgt.arch,
        },
    )?;
    out.preprocessed = pre_text;
    if matches!(need, Need::SyntaxOnly) {
        return Ok(out);
    }
    let mut ir = crate::lower::lower(
        &tu,
        &map,
        &tgt.model,
        crate::lower::LowerOpts {
            pic: d.pic_effective(),
            freestanding: d.freestanding,
            common: d.common,
            arch: tgt.arch,
        },
    )?;
    if std::env::var_os("RCC_DUMP_IR").is_some() {
        eprint!("--- IR before opt ---\n{}", crate::ir::dump_module(&ir));
    }
    crate::opt::optimize(&mut ir, d.opt_level, &tgt.model);
    ir.emit_used_visibility();
    check_attr_diags(&ir, &tu, &map)?;
    if std::env::var_os("RCC_DUMP_IR").is_some() {
        eprint!("--- IR after opt ---\n{}", crate::ir::dump_module(&ir));
    }
    let mut prog = crate::backend::compile_module(
        &ir,
        tgt,
        &tu.structs,
        &tgt.model,
        &crate::codegen::CodeGenOpts {
            pic: d.pic_effective(),
            pie: d.pie,
            debug: d.debug,
            opt_level: d.opt_level,
            stack_protector: d.stack_protector,
            no_red_zone: d.no_red_zone,
            no_sse: d.no_sse,
            function_sections: d.function_sections,
            data_sections: d.data_sections,
            regparm: d.regparm,
            stack_boundary: d.stack_boundary,
        },
    )?;
    if d.opt_level != crate::opt::OptLevel::O0 && std::env::var_os("RCC_NO_PEEP").is_none() {
        prog.peephole(tgt.arch);
    }
    match need {
        Need::AsmText => {
            out.text = Some(prog.emit_text());
        }
        Need::Object => {
            if d.save_temps {
                out.asm_text = Some(prog.emit_text());
            }
            out.object = Some(assemble_program(&prog, tgt, &map.names, display, d)?);
        }
        _ => {}
    }
    Ok(out)
}

fn process_asm_cpp(
    display: &str,
    text: &str,
    is_stdin: bool,
    d: &Driver,
    tgt: &TargetInfo,
    opts: &crate::preproc::PreprocOpts,
    need: Need,
) -> Result<TuOutcome, String> {
    let mut map = crate::token::SourceMap::new();
    let pres = if is_stdin {
        crate::preproc::preprocess_stdin(text, &mut map, opts)?
    } else {
        crate::preproc::preprocess_file(display, text, &mut map, opts)?
    };
    let mut out = TuOutcome {
        includes: pres.includes.clone(),
        warnings: pres.warnings.clone(),
        ..Default::default()
    };
    match need {
        Need::DepOnly | Need::SyntaxOnly => Ok(out),
        Need::PreprocessOnly | Need::AsmText => {
            out.text = Some(crate::preproc::tokens_to_source(
                &pres.tokens,
                &map,
                d.suppress_markers,
                true,
            ));
            Ok(out)
        }
        Need::Object => {
            let as_text = crate::preproc::tokens_to_source(&pres.tokens, &map, true, true);
            out.object = Some(crate::backend::assemble_text(&as_text, tgt, display)?);
            Ok(out)
        }
    }
}

fn read_source_text(input: &Input, stdin_cache: &mut Option<String>) -> Result<String, String> {
    if input.stdin {
        if stdin_cache.is_none() {
            use std::io::Read as _;
            let mut buf: Vec<u8> = Vec::new();
            io::stdin()
                .read_to_end(&mut buf)
                .map_err(|e| format!("rcc: error: <stdin>: {}", e))?;
            *stdin_cache = Some(crate::lexer::decode_source_bytes(&buf));
        }
        return Ok(stdin_cache.clone().unwrap_or_default());
    }
    let bytes = fs::read(&input.display).map_err(|e| io_err_msg(&input.display, &e))?;
    Ok(crate::lexer::decode_source_bytes(&bytes))
}

fn read_bytes(display: &str) -> Result<Vec<u8>, String> {
    fs::read(display).map_err(|e| io_err_msg(display, &e))
}

fn write_output(path: &str, bytes: &[u8]) -> Result<(), String> {
    fs::write(path, bytes).map_err(|e| io_err_msg(path, &e))
}

fn is_system_include(inc: &str, check_dirs: &[PathBuf]) -> bool {
    let p = Path::new(inc);
    for dir in check_dirs {
        if p.starts_with(dir) {
            return true;
        }
    }
    let norm = inc.replace('\\', "/");
    for pref in ["/usr/include/", "/usr/local/include/", "/usr/lib/gcc/", "/lib/gcc/"] {
        if norm.starts_with(pref) || norm.contains(pref) {
            return true;
        }
    }
    false
}

fn make_depfile(
    target: &str,
    main_display: &str,
    includes: &[String],
    exclude_system: bool,
    check_dirs: &[PathBuf],
    mp: bool,
) -> String {
    let mut deps: Vec<String> = vec![main_display.to_string()];
    for inc in includes {
        if inc == main_display {
            continue;
        }
        if deps.contains(inc) {
            continue;
        }
        if exclude_system && is_system_include(inc, check_dirs) {
            continue;
        }
        deps.push(inc.clone());
    }
    let mut s = format!(
        "{}: {}\n",
        escape_dep(target),
        deps.iter().map(|x| escape_dep(x)).collect::<Vec<_>>().join(" ")
    );
    if mp {
        for dep in deps.iter().skip(1) {
            s.push_str(&format!("{}:\n", escape_dep(dep)));
        }
    }
    s
}

fn derived_dep_path(target: &str) -> String {
    if target == "a.out" {
        return "a.out.d".to_string();
    }
    let p = Path::new(target).with_extension("d");
    display_path(&p)
}

fn emit_outcome_warnings(out: &TuOutcome, d: &Driver, total: &mut usize) {
    for w in &out.warnings {
        *total += 1;
        eprintln!("{}", w);
    }
    if d.print_headers {
        for inc in &out.includes {
            eprintln!(". {}", inc);
        }
    }
}

fn log_step(d: &Driver, msg: &str) {
    if d.verbose || d.print_steps {
        eprintln!("{}", msg);
    }
}

fn object_output_for(d: &Driver, input: &Input) -> String {
    if let Some(o) = &d.output {
        return o.clone();
    }
    if input.lang == Lang::CHeader {
        let fname = Path::new(&input.display)
            .file_name()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_else(|| stem_of(&input.display));
        return format!("{}.gch", fname);
    }
    format!("{}.o", stem_of(&input.display))
}

fn asm_output_for(d: &Driver, input: &Input) -> String {
    if let Some(o) = &d.output {
        return o.clone();
    }
    format!("{}.s", stem_of(&input.display))
}

fn file_format_err(input: &Input) -> String {
    format!("rcc: error: {}: file format not recognized", input.display)
}

fn mode_label(m: Mode) -> &'static str {
    match m {
        Mode::Link => "link",
        Mode::Compile => "compile",
        Mode::AsmOut => "assemble-to-text",
        Mode::Preprocess => "preprocess",
        Mode::SyntaxOnly => "syntax-only",
        Mode::Dep => "dependencies",
    }
}

fn save_temp_files(input: &Input, out: &TuOutcome) {
    let stem = stem_of(&input.display);
    if let Some(pre) = &out.preprocessed {
        let _ = write_output(&format!("{}.i", stem), pre.as_bytes());
    }
    if let Some(asm) = &out.asm_text {
        let _ = write_output(&format!("{}.s", stem), asm.as_bytes());
    }
}

#[allow(clippy::too_many_arguments)]
fn process_one_input(
    idx: usize,
    input: &Input,
    d: &Driver,
    tgt: &TargetInfo,
    internal: &Path,
    eff_mode: Mode,
    stdin_cache: &mut Option<String>,
    compiled: &mut [Option<Vec<u8>>],
    combined: &mut String,
    warning_total: &mut usize,
    pending_deps: &mut Vec<(String, String)>,
) -> Result<(), String> {
    let mut tu_includes: Vec<String> = Vec::new();
    let mut dep_target_opt: Option<String> = None;
    let needs_source = eff_mode != Mode::Link || matches!(input.kind, InputKind::C | InputKind::Asm | InputKind::AsmCpp);
    let text = if needs_source {
        read_source_text(input, stdin_cache)?
    } else {
        String::new()
    };
    log_step(d, &format!("rcc: {} {}", mode_label(eff_mode), input.display));
    match eff_mode {
        Mode::Preprocess | Mode::Dep => match input.kind {
            InputKind::C => {
                let opts = build_preproc_opts_for(d, tgt, internal, &input.display, input.lang)?;
                let need = if eff_mode == Mode::Preprocess {
                    Need::PreprocessOnly
                } else {
                    Need::DepOnly
                };
                let out = call_catching("compilation", || {
                    process_c(&input.display, &text, input.stdin, d, tgt, &opts, need)
                })?;
                emit_outcome_warnings(&out, d, warning_total);
                tu_includes = out.includes.clone();
                if eff_mode == Mode::Preprocess {
                    if d.dump_macros {
                        combined.push_str(&crate::preproc::dump_macros(&opts));
                    } else if let Some(t) = &out.text {
                        combined.push_str(t);
                    }
                } else {
                    let target = d
                        .dep_target
                        .clone()
                        .unwrap_or_else(|| format!("{}.o", stem_of(&input.display)));
                    combined.push_str(&make_depfile(
                        &target,
                        &input.display,
                        &out.includes,
                        d.dep_only_exclude_system,
                        &system_check_dirs(d, tgt, internal),
                        d.dep_mp,
                    ));
                }
            }
            InputKind::AsmCpp => {
                let opts = build_preproc_opts_for(d, tgt, internal, &input.display, input.lang)?;
                let need = if eff_mode == Mode::Preprocess {
                    Need::PreprocessOnly
                } else {
                    Need::DepOnly
                };
                let out = call_catching("preprocessing", || {
                    process_asm_cpp(&input.display, &text, input.stdin, d, tgt, &opts, need)
                })?;
                emit_outcome_warnings(&out, d, warning_total);
                tu_includes = out.includes.clone();
                if eff_mode == Mode::Preprocess {
                    if let Some(t) = &out.text {
                        combined.push_str(t);
                    }
                } else {
                    let target = d
                        .dep_target
                        .clone()
                        .unwrap_or_else(|| format!("{}.o", stem_of(&input.display)));
                    combined.push_str(&make_depfile(
                        &target,
                        &input.display,
                        &out.includes,
                        d.dep_only_exclude_system,
                        &system_check_dirs(d, tgt, internal),
                        d.dep_mp,
                    ));
                }
            }
            InputKind::Asm => {
                tu_includes = vec![input.display.clone()];
                if eff_mode == Mode::Preprocess {
                    combined.push_str(&text);
                } else {
                    let target = d
                        .dep_target
                        .clone()
                        .unwrap_or_else(|| format!("{}.o", stem_of(&input.display)));
                    combined.push_str(&make_depfile(
                        &target,
                        &input.display,
                        &tu_includes,
                        false,
                        &[],
                        d.dep_mp,
                    ));
                }
            }
            _ => return Err(file_format_err(input)),
        },
        Mode::SyntaxOnly => match input.kind {
            InputKind::C => {
                let opts = build_preproc_opts_for(d, tgt, internal, &input.display, input.lang)?;
                let out = call_catching("compilation", || {
                    process_c(&input.display, &text, input.stdin, d, tgt, &opts, Need::SyntaxOnly)
                })?;
                emit_outcome_warnings(&out, d, warning_total);
                tu_includes = out.includes;
            }
            InputKind::AsmCpp => {
                let opts = build_preproc_opts_for(d, tgt, internal, &input.display, input.lang)?;
                let out = call_catching("preprocessing", || {
                    process_asm_cpp(&input.display, &text, input.stdin, d, tgt, &opts, Need::SyntaxOnly)
                })?;
                emit_outcome_warnings(&out, d, warning_total);
                tu_includes = out.includes;
            }
            InputKind::Asm => {
                tu_includes = vec![input.display.clone()];
            }
            _ => return Err(file_format_err(input)),
        },
        Mode::AsmOut => {
            let out_path = asm_output_for(d, input);
            dep_target_opt = Some(out_path.clone());
            match input.kind {
                InputKind::C => {
                    let opts = build_preproc_opts_for(d, tgt, internal, &input.display, input.lang)?;
                    let out = call_catching("compilation", || {
                        process_c(&input.display, &text, input.stdin, d, tgt, &opts, Need::AsmText)
                    })?;
                    emit_outcome_warnings(&out, d, warning_total);
                    tu_includes = out.includes.clone();
                    if d.save_temps {
                        save_temp_files(input, &out);
                    }
                    let t = out.text.clone().unwrap_or_default();
                    write_output(&out_path, t.as_bytes())?;
                }
                InputKind::AsmCpp => {
                    let opts = build_preproc_opts_for(d, tgt, internal, &input.display, input.lang)?;
                    let out = call_catching("preprocessing", || {
                        process_asm_cpp(&input.display, &text, input.stdin, d, tgt, &opts, Need::AsmText)
                    })?;
                    emit_outcome_warnings(&out, d, warning_total);
                    tu_includes = out.includes.clone();
                    let t = out.text.clone().unwrap_or_default();
                    write_output(&out_path, t.as_bytes())?;
                }
                InputKind::Asm => {
                    tu_includes = vec![input.display.clone()];
                    write_output(&out_path, text.as_bytes())?;
                }
                _ => return Err(file_format_err(input)),
            }
        }
        Mode::Compile => {
            let out_path = object_output_for(d, input);
            dep_target_opt = Some(out_path.clone());
            match input.kind {
                InputKind::C => {
                    let opts = build_preproc_opts_for(d, tgt, internal, &input.display, input.lang)?;
                    let out = call_catching("compilation", || {
                        process_c(&input.display, &text, input.stdin, d, tgt, &opts, Need::Object)
                    })?;
                    emit_outcome_warnings(&out, d, warning_total);
                    tu_includes = out.includes.clone();
                    if d.save_temps {
                        save_temp_files(input, &out);
                    }
                    let obj = out.object.clone().ok_or_else(|| "rcc: error: internal: no object produced".to_string())?;
                    write_output(&out_path, &obj)?;
                }
                InputKind::AsmCpp => {
                    let opts = build_preproc_opts_for(d, tgt, internal, &input.display, input.lang)?;
                    let out = call_catching("preprocessing", || {
                        process_asm_cpp(&input.display, &text, input.stdin, d, tgt, &opts, Need::Object)
                    })?;
                    emit_outcome_warnings(&out, d, warning_total);
                    tu_includes = out.includes.clone();
                    let obj = out.object.clone().ok_or_else(|| "rcc: error: internal: no object produced".to_string())?;
                    write_output(&out_path, &obj)?;
                }
                InputKind::Asm => {
                    tu_includes = vec![input.display.clone()];
                    let obj = call_catching("assembly", || {
                        crate::backend::assemble_text(&text, tgt, &input.display)
                    })?;
                    write_output(&out_path, &obj)?;
                }
                _ => return Err(file_format_err(input)),
            }
        }
        Mode::Link => match input.kind {
            InputKind::C => {
                let opts = build_preproc_opts_for(d, tgt, internal, &input.display, input.lang)?;
                let out = call_catching("compilation", || {
                    process_c(&input.display, &text, input.stdin, d, tgt, &opts, Need::Object)
                })?;
                emit_outcome_warnings(&out, d, warning_total);
                tu_includes = out.includes.clone();
                if d.save_temps {
                    save_temp_files(input, &out);
                }
                dep_target_opt = Some(d.output.clone().unwrap_or_else(|| "a.out".to_string()));
                compiled[idx] = out.object.clone();
                if compiled[idx].is_none() {
                    return Err("rcc: error: internal: no object produced".to_string());
                }
            }
            InputKind::AsmCpp => {
                let opts = build_preproc_opts_for(d, tgt, internal, &input.display, input.lang)?;
                let out = call_catching("preprocessing", || {
                    process_asm_cpp(&input.display, &text, input.stdin, d, tgt, &opts, Need::Object)
                })?;
                emit_outcome_warnings(&out, d, warning_total);
                tu_includes = out.includes.clone();
                dep_target_opt = Some(d.output.clone().unwrap_or_else(|| "a.out".to_string()));
                compiled[idx] = out.object.clone();
            }
            InputKind::Asm => {
                tu_includes = vec![input.display.clone()];
                dep_target_opt = Some(d.output.clone().unwrap_or_else(|| "a.out".to_string()));
                let obj = call_catching("assembly", || {
                    crate::backend::assemble_text(&text, tgt, &input.display)
                })?;
                compiled[idx] = Some(obj);
            }
            _ => {}
        },
    }
    if d.dep_gen && eff_mode != Mode::Dep && !tu_includes.is_empty() {
        let fallback_target = match eff_mode {
            Mode::Compile => object_output_for(d, input),
            Mode::AsmOut => asm_output_for(d, input),
            Mode::SyntaxOnly => format!("{}.o", stem_of(&input.display)),
            Mode::Preprocess => format!("{}.o", stem_of(&input.display)),
            _ => d.output.clone().unwrap_or_else(|| "a.out".to_string()),
        };
        let target = dep_target_opt.unwrap_or(fallback_target);
        let content = make_depfile(
            d.dep_target.as_deref().unwrap_or(&target),
            &input.display,
            &tu_includes,
            d.dep_exclude_system,
            &system_check_dirs(d, tgt, internal),
            d.dep_mp,
        );
        let path = d
            .dep_file
            .clone()
            .unwrap_or_else(|| derived_dep_path(&target));
        pending_deps.push((path, content));
    }
    Ok(())
}

#[derive(Default)]
struct ResolvedLib {
    objects: Vec<Vec<u8>>,
    archives: Vec<Vec<u8>>,
    shared: Vec<Vec<u8>>,
    needed: Vec<String>,
}

fn append_resolved(
    res: ResolvedLib,
    objects: &mut Vec<Vec<u8>>,
    archives: &mut Vec<Vec<u8>>,
    shared: &mut Vec<Vec<u8>>,
    needed: &mut Vec<String>,
) {
    objects.extend(res.objects);
    archives.extend(res.archives);
    shared.extend(res.shared);
    needed.extend(res.needed);
}

fn push_unique_dir(dirs: &mut Vec<PathBuf>, dir: PathBuf) {
    if !dirs.contains(&dir) {
        dirs.push(dir);
    }
}

fn gcc_lib_dirs(d: &Driver, tgt: &TargetInfo) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for root_abs in ["/usr/lib/gcc", "/usr/local/lib/gcc"] {
        let root = prefixed_system(&d.sysroot, root_abs);
        let triple_dir = root.join(&tgt.triple);
        if triple_dir.is_dir() {
            push_unique_dir(&mut out, triple_dir.clone());
            if let Ok(rd) = fs::read_dir(&triple_dir) {
                let mut subs: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|x| x.path())).filter(|p| p.is_dir()).collect();
                subs.sort();
                for s in subs {
                    push_unique_dir(&mut out, s);
                }
            }
        }
    }
    out
}

fn lib_search_dirs(d: &Driver, tgt: &TargetInfo) -> Vec<PathBuf> {
    let mut dirs: Vec<PathBuf> = Vec::new();
    for l in &d.lib_dirs {
        push_unique_dir(&mut dirs, l.clone());
    }
    for b in &d.b_prefixes {
        push_unique_dir(&mut dirs, b.clone());
        push_unique_dir(&mut dirs, b.join(&tgt.triple));
        push_unique_dir(&mut dirs, b.join("lib"));
        push_unique_dir(&mut dirs, b.join(&tgt.triple).join("lib"));
    }
    for g in gcc_lib_dirs(d, tgt) {
        push_unique_dir(&mut dirs, g);
    }
    for s in default_system_libs(d, tgt) {
        push_unique_dir(&mut dirs, s);
    }
    dirs
}

fn find_in_dirs(dirs: &[PathBuf], names: &[&str]) -> Option<PathBuf> {
    for dir in dirs {
        for name in names {
            let cand = dir.join(name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    None
}

fn parse_group_script(text: &str) -> Vec<String> {
    let start = match text.find("GROUP") {
        Some(p) => p,
        None => match text.find("INPUT") {
            Some(p) => p,
            None => return Vec::new(),
        },
    };
    let rest = &text[start..];
    let inner: &str = if let Some(o) = rest.find('(') {
        let bytes = rest.as_bytes();
        let mut depth = 0i32;
        let mut end = rest.len();
        let mut idx = o;
        while idx < rest.len() {
            match bytes[idx] {
                b'(' => depth += 1,
                b')' => {
                    depth -= 1;
                    if depth == 0 {
                        end = idx;
                        break;
                    }
                }
                _ => {}
            }
            idx += 1;
        }
        &rest[o + 1..end]
    } else if let Some(p) = rest.find("INPUT") {
        &rest[p + 5..]
    } else {
        rest
    };
    let mut out = Vec::new();
    for tok in inner.split(|c: char| c.is_whitespace() || c == '(' || c == ')' || c == ',') {
        let t = tok.trim().trim_matches('"').trim_matches('\'');
        if t.is_empty() || t == "AS_NEEDED" || t == "GROUP" || t == "INPUT" {
            continue;
        }
        if t.contains('/') || t.contains(".so") || t.contains(".a") {
            out.push(t.to_string());
        }
    }
    out
}

fn resolve_candidate_file(path: &Path, needed_hint: &str, depth: usize) -> Result<ResolvedLib, String> {
    let bytes = fs::read(path).map_err(|e| io_err_msg(&display_path(path), &e))?;
    let mut res = ResolvedLib::default();
    if bytes.starts_with(b"\x7fELF") {
        let fname = path
            .file_name()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default();
        if fname.contains(".so") {
            // DT_NEEDED must use the library's DT_SONAME when present
            // (`-lz`/`-latomic` resolve to dev symlinks libz.so/libatomic.so
            // whose runtime SONAMEs are libz.so.1/libatomic.so.1).
            let soname = crate::elf::parse_elf(&bytes)
                .ok()
                .and_then(|ef| crate::linker::extract_soname(&ef, 0));
            let needed = if let Some(so) = soname {
                so
            } else if needed_hint.is_empty() {
                fname.clone()
            } else {
                needed_hint.to_string()
            };
            res.shared.push(bytes);
            res.needed.push(needed);
        } else {
            res.objects.push(bytes);
        }
        return Ok(res);
    }
    if bytes.starts_with(b"!<arch>\n") || bytes.starts_with(b"!<thin>\n") {
        res.archives.push(bytes);
        return Ok(res);
    }
    let text = String::from_utf8_lossy(&bytes).into_owned();
    let members = parse_group_script(&text);
    if !members.is_empty() && depth < 3 {
        for m in &members {
            let mp = Path::new(m);
            if mp.is_file() {
                let base = mp
                    .file_name()
                    .map(|s| s.to_string_lossy().into_owned())
                    .unwrap_or_else(|| m.clone());
                let sub = resolve_candidate_file(mp, &base, depth + 1)?;
                append_resolved(sub, &mut res.objects, &mut res.archives, &mut res.shared, &mut res.needed);
            }
        }
        return Ok(res);
    }
    res.shared.push(bytes);
    res.needed.push(needed_hint.to_string());
    Ok(res)
}

fn resolve_lib_opt(
    d: &Driver,
    _tgt: &TargetInfo,
    lib: &LibRef,
    dirs: &[PathBuf],
) -> Option<ResolvedLib> {
    let candidates: Vec<String> = if lib.exact {
        vec![lib.name.clone()]
    } else if lib.static_pref || d.static_exec {
        vec![format!("lib{}.a", lib.name)]
    } else {
        vec![format!("lib{}.so", lib.name), format!("lib{}.a", lib.name)]
    };
    for dir in dirs {
        for cand in &candidates {
            let path = dir.join(cand);
            if path.is_file() {
                let needed = if lib.exact {
                    lib.name.clone()
                } else {
                    cand.clone()
                };
                return resolve_candidate_file(&path, &needed, 0).ok();
            }
        }
    }
    None
}

fn resolve_lib(
    d: &Driver,
    tgt: &TargetInfo,
    lib: &LibRef,
    dirs: &[PathBuf],
) -> Result<ResolvedLib, String> {
    match resolve_lib_opt(d, tgt, lib, dirs) {
        Some(r) => Ok(r),
        None => {
            if lib.exact {
                Err(format!("rcc: error: cannot find -l:{}", lib.name))
            } else {
                Err(format!("rcc: error: cannot find -l{}", lib.name))
            }
        }
    }
}

fn thin_archive_to_regular(display: &str, bytes: Vec<u8>) -> Result<Vec<u8>, String> {
    if !bytes.starts_with(b"!<thin>\n") {
        return Ok(bytes);
    }
    let base = Path::new(display)
        .parent()
        .map(|p| p.to_path_buf())
        .unwrap_or_default();
    let mut long_table: Vec<u8> = Vec::new();
    let mut members: Vec<(String, Vec<u8>)> = Vec::new();
    let mut off = 8usize;
    while off < bytes.len() {
        if off + 60 > bytes.len() {
            return Err(format!("archive {}: thin ar: truncated member header", display));
        }
        let hdr = &bytes[off..off + 60];
        if hdr[58] != b'`' || hdr[59] != b'\n' {
            return Err(format!("archive {}: thin ar: bad member header terminator", display));
        }
        let raw_name = String::from_utf8_lossy(&hdr[0..16]).into_owned();
        let trimmed = raw_name.trim_end();
        let size_str = String::from_utf8_lossy(&hdr[48..58]);
        let size: usize = size_str
            .trim()
            .parse()
            .map_err(|_| format!("archive {}: thin ar: bad member size", display))?;
        if trimmed == "//" {
            let end = off + 60 + size;
            if end > bytes.len() {
                return Err(format!("archive {}: thin ar: truncated name table", display));
            }
            long_table = bytes[off + 60..end].to_vec();
            off = end + (size & 1);
            continue;
        }
        if trimmed == "/" || trimmed.starts_with("/SYM64") || trimmed == "__.SYMDEF" {
            let end = off + 60 + size;
            if end > bytes.len() {
                return Err(format!("archive {}: thin ar: truncated symbol table", display));
            }
            off = end + (size & 1);
            continue;
        }
        if trimmed.starts_with("#1/") {
            return Err(format!("archive {}: thin ar: BSD long names unsupported", display));
        }
        // GNU ar appends '/' to long-name fields with trailing padding
        // ("/0             /"); normalize after preserving the "//" table.
        let name_field = trimmed.strip_suffix('/').unwrap_or(trimmed).trim_end();
        let name: String = if name_field.len() > 1
            && name_field.starts_with('/')
            && name_field[1..].chars().all(|c| c.is_ascii_digit())
        {
            let noff: usize = name_field[1..]
                .parse()
                .map_err(|_| format!("archive {}: thin ar: bad long-name offset", display))?;
            if noff >= long_table.len() {
                return Err(format!("archive {}: thin ar: long-name offset out of range", display));
            }
            let slice = &long_table[noff..];
            let nl = slice
                .iter()
                .position(|&c| c == b'\n')
                .unwrap_or(slice.len());
            let mut nm = String::from_utf8_lossy(&slice[..nl]).into_owned();
            if nm.ends_with('\r') {
                nm.pop();
            }
            if nm.ends_with('/') {
                nm.pop();
            }
            nm
        } else {
            let mut nm = name_field.to_string();
            if nm.ends_with('/') {
                nm.pop();
            }
            nm
        };
        let member_path = if Path::new(&name).is_absolute() {
            PathBuf::from(&name)
        } else {
            base.join(&name)
        };
        let data = fs::read(&member_path).map_err(|e| {
            format!(
                "archive {}: cannot read thin member '{}': {}",
                display,
                name,
                e
            )
        })?;
        members.push((format!("m{}", members.len()), data));
        off += 60;
    }
    Ok(crate::elf::write_ar(&members))
}

fn classify_unknown_bytes(bytes: &[u8]) -> Option<&'static str> {
    if bytes.starts_with(b"!<arch>\n") || bytes.starts_with(b"!<thin>\n") {
        return Some("archive");
    }
    if bytes.starts_with(b"\x7fELF") && bytes.len() >= 18 {
        let et = u16::from_le_bytes([bytes[16], bytes[17]]);
        return Some(match et {
            3 => "shared",
            _ => "object",
        });
    }
    None
}

fn do_link(d: &Driver, tgt: &TargetInfo, compiled: &[Option<Vec<u8>>]) -> Result<(), String> {
    if d.relocatable {
        return Err("rcc: error: '-r' (relocatable link) is not supported by the linker".to_string());
    }
    if !d.linker_scripts.is_empty() && d.verbose {
        eprintln!(
            "rcc: note: linker script {} ignored (not supported)",
            d.linker_scripts[0]
        );
    }
    if !d.linker_scripts.is_empty() {
        eprintln!(
            "rcc: warning: linker script {} ignored (not supported)",
            d.linker_scripts[0]
        );
    }
    if (d.rdynamic || d.soname.is_some() || !d.undefined_syms.is_empty()) && d.verbose {
        eprintln!("rcc: note: -rdynamic/--undefined/-soname recorded but not passed to linker (no LinkOpts field)");
    }
    let dirs = lib_search_dirs(d, tgt);
    let mut user_object_names: Vec<String> = Vec::new();
    for input in &d.inputs {
        if input.kind == InputKind::Object {
            if let Some(fname) = Path::new(&input.display).file_name() {
                user_object_names.push(fname.to_string_lossy().to_lowercase());
            }
        }
    }
    let has_user = |names: &[&str]| -> bool {
        names.iter().any(|n| user_object_names.iter().any(|u| u == &n.to_lowercase()))
    };
    let mut crt_pre: Vec<Vec<u8>> = Vec::new();
    let mut crt_post: Vec<Vec<u8>> = Vec::new();
    let need_crt = !d.shared && !d.nostdlib && !d.freestanding && !d.nostartfiles;
    if need_crt {
        let crt1_names: Vec<&str> = if d.pie {
            vec!["Scrt1.o", "crt1.o"]
        } else {
            vec!["crt1.o"]
        };
        let mut missing: Vec<String> = Vec::new();
        if !has_user(&crt1_names) {
            match find_in_dirs(&dirs, &crt1_names) {
                Some(p) => crt_pre.push(read_bytes(&display_path(&p))?),
                None => missing.push(crt1_names[0].to_string()),
            }
        }
        if !has_user(&["crti.o"]) {
            match find_in_dirs(&dirs, &["crti.o"]) {
                Some(p) => crt_pre.push(read_bytes(&display_path(&p))?),
                None => missing.push("crti.o".to_string()),
            }
        }
        // crtbegin/crtend: provides __dso_handle and the init/fini array
        // registration frames (GCC always links them for hosted targets).
        let crtbegin_names: Vec<&str> = if d.pie { vec!["crtbeginS.o", "crtbegin.o"] } else { vec!["crtbegin.o"] };
        if !has_user(&crtbegin_names) {
            match find_in_dirs(&dirs, &crtbegin_names) {
                Some(p) => crt_pre.push(read_bytes(&display_path(&p))?),
                None => missing.push(crtbegin_names[0].to_string()),
            }
        }
        let crtend_names: Vec<&str> = if d.pie { vec!["crtendS.o", "crtend.o"] } else { vec!["crtend.o"] };
        if !has_user(&crtend_names) {
            match find_in_dirs(&dirs, &crtend_names) {
                Some(p) => crt_post.push(read_bytes(&display_path(&p))?),
                None => missing.push(crtend_names[0].to_string()),
            }
        }
        if !has_user(&["crtn.o"]) {
            match find_in_dirs(&dirs, &["crtn.o"]) {
                Some(p) => crt_post.push(read_bytes(&display_path(&p))?),
                None => missing.push("crtn.o".to_string()),
            }
        }
        if !missing.is_empty() {
            #[cfg(target_os = "linux")]
            {
                return Err(format!(
                    "rcc: error: cannot find {} (install the C library development files, or use -nostdlib)",
                    missing[0]
                ));
            }
            #[cfg(not(target_os = "linux"))]
            {
                if d.verbose {
                    eprintln!("rcc: note: {} not found; attempting link without it (non-Linux host)", missing[0]);
                }
            }
        }
    }
    let mut objects: Vec<Vec<u8>> = crt_pre;
    let mut archives: Vec<Vec<u8>> = Vec::new();
    let mut shared: Vec<Vec<u8>> = Vec::new();
    let mut needed: Vec<String> = Vec::new();
    for (idx, input) in d.inputs.iter().enumerate() {
        match input.kind {
            InputKind::C | InputKind::Asm | InputKind::AsmCpp => {
                match compiled.get(idx) {
                    Some(Some(bytes)) => objects.push(bytes.clone()),
                    _ => return Err("rcc: error: internal: missing compiled object".to_string()),
                }
            }
            InputKind::Object => {
                objects.push(read_bytes(&input.display)?);
            }
            InputKind::Archive => {
                let ab = read_bytes(&input.display)?;
                let reg = thin_archive_to_regular(&input.display, ab)?;
                if input.whole_archive {
                    for member in crate::elf::parse_ar(&reg)? {
                        let mn = member.name.trim_end_matches('/');
                        if mn.is_empty() || mn == "/" || mn == "//" { continue; }
                        if let Ok(ef) = crate::elf::parse_elf(&member.data) {
                            if ef.ty == 1 { objects.push(member.data); }
                        }
                    }
                } else {
                    archives.push(reg);
                }
            }
            InputKind::Shared => {
                let res = resolve_candidate_file(Path::new(&input.display), &input.display, 0)?;
                append_resolved(res, &mut objects, &mut archives, &mut shared, &mut needed);
            }
            InputKind::Unknown => {
                let bytes = read_bytes(&input.display)?;
                match classify_unknown_bytes(&bytes) {
                    Some("object") => objects.push(bytes),
                    Some("archive") => {
                        let reg = thin_archive_to_regular(&input.display, bytes)?;
                        if input.whole_archive {
                            for member in crate::elf::parse_ar(&reg)? {
                                let mn = member.name.trim_end_matches('/');
                                if mn.is_empty() || mn == "/" || mn == "//" { continue; }
                                if let Ok(ef) = crate::elf::parse_elf(&member.data) {
                                    if ef.ty == 1 { objects.push(member.data); }
                                }
                            }
                        } else {
                            archives.push(reg);
                        }
                    }
                    Some("shared") => {
                        shared.push(bytes);
                        needed.push(input.display.clone());
                    }
                    _ => return Err(file_format_err(input)),
                }
            }
        }
    }
    for lib in &d.libs {
        let res = resolve_lib(d, tgt, lib, &dirs)?;
        append_resolved(res, &mut objects, &mut archives, &mut shared, &mut needed);
    }
    if d.pthread
        && !d.nostdlib
        && !d.nodefaultlibs
        && !d.libs.iter().any(|l| l.name == "pthread")
    {
        let lr = LibRef {
            name: "pthread".to_string(),
            exact: false,
            static_pref: d.static_exec,
        };
        if let Some(res) = resolve_lib_opt(d, tgt, &lr, &dirs) {
            append_resolved(res, &mut objects, &mut archives, &mut shared, &mut needed);
        }
    }
    if !d.shared && !d.nostdlib && !d.nodefaultlibs && !d.freestanding {
        if d.static_exec {
            for nm in ["c", "m", "pthread", "dl", "rt", "util"] {
                if d.libs.iter().any(|l| l.name == nm) {
                    continue;
                }
                let lr = LibRef {
                    name: nm.to_string(),
                    exact: false,
                    static_pref: true,
                };
                if let Some(res) = resolve_lib_opt(d, tgt, &lr, &dirs) {
                    append_resolved(res, &mut objects, &mut archives, &mut shared, &mut needed);
                }
            }
        } else {
            if !d.libs.iter().any(|l| l.name == "c") {
                let lr = LibRef {
                    name: "c".to_string(),
                    exact: false,
                    static_pref: false,
                };
                match resolve_lib_opt(d, tgt, &lr, &dirs) {
                    Some(res) => {
                        append_resolved(res, &mut objects, &mut archives, &mut shared, &mut needed);
                    }
                    None => {
                        #[cfg(target_os = "linux")]
                        {
                            return Err(
                                "rcc: error: cannot find -lc (install the C library development files, or use -nostdlib)"
                                    .to_string(),
                            );
                        }
                        #[cfg(not(target_os = "linux"))]
                        {
                        }
                    }
                }
            }
            // Math library: legacy tests call floor/pow without -lm
            // (the static path already auto-links libm).
            if !d.libs.iter().any(|l| l.name == "m") {
                let lr = LibRef { name: "m".to_string(), exact: false, static_pref: false };
                if let Some(res) = resolve_lib_opt(d, tgt, &lr, &dirs) {
                    append_resolved(res, &mut objects, &mut archives, &mut shared, &mut needed);
                }
            }
        }
    }
    objects.extend(crt_post);
    let lopts = crate::linker::LinkOpts {
        entry: d.entry.clone(),
        shared: d.shared,
        pie: d.pie && !d.shared,
        strip: d.strip,
        gc_sections: d.gc_sections,
        image_base: None,
        needed: needed.clone(),
        rpath: d.rpaths.clone(),
    };
    log_step(d, "rcc: collect2 (invoking linker)");
    let bytes = call_catching("linking", || {
        crate::linker::link(&objects, &archives, &shared, &lopts)
    })?;
    let out = d.output.clone().unwrap_or_else(|| "a.out".to_string());
    write_output(&out, &bytes)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(&out, fs::Permissions::from_mode(0o755));
    }
    Ok(())
}

fn split_response_file(content: &str) -> Result<Vec<String>, String> {
    let mut out: Vec<String> = Vec::new();
    let mut cur = String::new();
    let mut in_token = false;
    let mut chars = content.chars().peekable();
    while let Some(c) = chars.next() {
        if c.is_whitespace() {
            if in_token {
                out.push(std::mem::take(&mut cur));
                in_token = false;
            }
            continue;
        }
        in_token = true;
        if c == '\'' || c == '"' {
            let quote = c;
            let mut closed = false;
            while let Some(q) = chars.next() {
                if q == quote { closed = true; break; }
                if q == '\\' {
                    if let Some(n) = chars.next() { cur.push(n); }
                } else {
                    cur.push(q);
                }
            }
            if !closed { return Err("rcc: error: unterminated quote in response file".to_string()); }
        } else if c == '\\' {
            if let Some(n) = chars.next() { cur.push(n); }
        } else {
            cur.push(c);
        }
    }
    if in_token { out.push(cur); }
    Ok(out)
}

fn expand_response_files(args: &[String], depth: usize) -> Result<Vec<String>, String> {
    if depth > 32 {
        return Err("rcc: error: response file nesting too deep".to_string());
    }
    let mut out: Vec<String> = Vec::new();
    for a in args {
        if let Some(path) = a.strip_prefix('@') {
            if !path.is_empty() {
                let content = fs::read_to_string(path).map_err(|e| {
                    let full = e.to_string();
                    let msg = full.split(" (os error").next().unwrap_or(&full);
                    format!("rcc: error: {}: {}", a, msg)
                })?;
                let toks = split_response_file(&content)?;
                out.extend(expand_response_files(&toks, depth + 1)?);
                continue;
            }
        }
        out.push(a.clone());
    }
    Ok(out)
}

fn run() -> i32 {
    let raw_args: Vec<String> = env::args_os()
        .map(|a| a.to_string_lossy().into_owned())
        .collect();
    let mut args: Vec<String> = match expand_response_files(&raw_args, 0) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("{}", e);
            return 1;
        }
    };
    // Integrated-assembler personality for build-system probes (Kbuild as-version):
    // `gcc -Wa,--version` forwards to the assembler; ours is integrated, so answer
    // as GNU assembler 2.42. Other -Wa,/-Wp, options are accepted and ignored.
    if args.iter().any(|a| a.starts_with("-Wa,") && a.contains("--version")) {
        println!("GNU assembler (GNU Binutils for Ubuntu) 2.42");
        return 0;
    }
    args.retain(|a| !a.starts_with("-Wa,"));
    // Expand -Wp,-MD/MMD/MF/MT depfile options (Kbuild passes depfile control
    // this way) into the driver's own -MD/-MF/-MT flags for parse_args.
    {
        let mut expanded: Vec<String> = Vec::new();
        let mut i = 0;
        while i < args.len() {
            let a = &args[i];
            if let Some(rest) = a.strip_prefix("-Wp,") {
                let parts: Vec<&str> = rest.split(',').collect();
                let mut j = 0;
                while j < parts.len() {
                    let p = parts[j];
                    if p == "-MMD" || p == "-MD" {
                        if j + 1 < parts.len() {
                            expanded.push(p.to_string());
                            expanded.push("-MF".to_string());
                            expanded.push(parts[j + 1].to_string());
                            j += 2;
                            continue;
                        }
                    } else if let Some(f) = p.strip_prefix("-MF") {
                        if !f.is_empty() {
                            expanded.push("-MF".to_string());
                            expanded.push(f.to_string());
                        }
                    } else if p == "-MF" && j + 1 < parts.len() {
                        expanded.push("-MF".to_string());
                        expanded.push(parts[j + 1].to_string());
                        j += 1;
                    } else if let Some(t) = p.strip_prefix("-MT") {
                        if !t.is_empty() {
                            expanded.push("-MT".to_string());
                            expanded.push(t.to_string());
                        }
                    } else if p == "-MT" && j + 1 < parts.len() {
                        expanded.push("-MT".to_string());
                        expanded.push(parts[j + 1].to_string());
                        j += 1;
                    }
                    j += 1;
                }
            } else {
                expanded.push(a.clone());
            }
            i += 1;
        }
        args = expanded;
    }
    let (arch0, infos, perr) = prescan(&args);
    if let Some(e) = perr {
        eprintln!("{}", e);
        return 1;
    }
    if !infos.is_empty() {
        let tgt = target_from_arch(arch0);
        print_infos(&infos, &tgt);
        return 0;
    }
    let d = match parse_args(&args, arch0) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("{}", e);
            return 1;
        }
    };
    let mut tgt = target_from_arch(d.arch);
    if tgt.arch == Arch::Riscv64 {
        tgt.riscv_float_abi = d.riscv_float_abi;
    }
    if let Some(cs) = d.char_signed {
        tgt.model.char_signed = cs;
    }
    if d.short_wchar {
        tgt.model.wchar_size = 2;
    }
    if d.verbose {
        eprintln!("rcc version {}", VERSION);
        eprintln!("Target: {}", tgt.triple);
    }
    if d.print_steps {
        eprintln!("Using built-in specs.");
        eprintln!("Target: {}", tgt.triple);
        eprintln!("rcc version {}", VERSION);
    }
    if d.inputs.is_empty() {
        // Driver query with only -Wl, options (meson probes the linker this
        // way: `cc -Wl,--version`): delegate to ld like collect2 would.
        if !d.wl_raw.is_empty() {
            match std::process::Command::new("ld").args(&d.wl_raw).status() {
                Ok(st) => return st.code().unwrap_or(1),
                Err(_) => {}
            }
        }
        eprintln!("rcc: error: no input files");
        eprintln!("rcc: fatal error: no input files");
        return 1;
    }
    let eff = d.effective_mode();
    if (eff == Mode::Compile || eff == Mode::AsmOut)
        && d.output.is_some()
        && d.inputs.len() > 1
    {
        eprintln!("rcc: error: cannot specify '-o' with '-c' or '-S' and multiple input files");
        return 1;
    }
    let internal = internal_include_dir();
    if let Some(first) = d.inputs.first() {
        if let Err(e) = build_preproc_opts_for(&d, &tgt, &internal, &first.display, first.lang) {
            eprintln!("{}", e);
            return 1;
        }
    }
    let mut warning_total = d.driver_warnings;
    let mut failed = false;
    let mut stdin_cache: Option<String> = None;
    let mut compiled: Vec<Option<Vec<u8>>> = vec![None; d.inputs.len()];
    let mut combined = String::new();
    let mut pending_deps: Vec<(String, String)> = Vec::new();
    for idx in 0..d.inputs.len() {
        let input = d.inputs[idx].clone();
        match process_one_input(
            idx,
            &input,
            &d,
            &tgt,
            &internal,
            eff,
            &mut stdin_cache,
            &mut compiled,
            &mut combined,
            &mut warning_total,
            &mut pending_deps,
        ) {
            Ok(()) => {}
            Err(e) => {
                eprintln!("{}", e);
                failed = true;
            }
        }
    }
    if eff == Mode::Preprocess || eff == Mode::Dep {
        if let Some(outp) = &d.output {
            if let Err(e) = write_output(outp, combined.as_bytes()) {
                eprintln!("{}", e);
                failed = true;
            }
        } else {
            let _ = io::stdout().write_all(combined.as_bytes());
        }
    }
    {
        let mut order: Vec<String> = Vec::new();
        let mut by_path: BTreeMap<String, String> = BTreeMap::new();
        for (path, content) in &pending_deps {
            if !by_path.contains_key(path) {
                order.push(path.clone());
            }
            by_path.entry(path.clone()).or_default().push_str(content);
        }
        for path in order {
            if let Err(e) = write_output(&path, by_path[&path].as_bytes()) {
                eprintln!("{}", e);
                failed = true;
            }
        }
    }
    if eff == Mode::Link && !failed {
        if let Err(e) = call_catching("linking", || do_link(&d, &tgt, &compiled)) {
            eprintln!("{}", e);
            failed = true;
        }
    }
    if warning_total > 0 && d.werror {
        return 1;
    }
    if failed {
        1
    } else {
        0
    }
}

fn main() {
    let code = run();
    let _ = io::stdout().flush();
    std::process::exit(code);
}

#[cfg(test)]
mod driver_tests;

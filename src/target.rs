//! Target descriptions and ABI classification. Contract file.

use crate::ast::{size_of, DataModel, StructTable, Type, TypeKind};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Arch {
    X86_64,
    I686,
    X86_16,
    Aarch64,
    Riscv64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VaFlavor {
    X8664SysV,
    I386,
    Aapcs64,
    Riscv,
}

#[derive(Clone, Debug)]
pub struct TargetInfo {
    pub arch: Arch,
    pub triple: String,
    pub model: DataModel,
    pub elf_machine: u16,
    pub va_flavor: VaFlavor,
    /// RISC-V ELF e_flags float ABI: 0 = soft (lp64/lp64f), 2 = single, 4 = double.
    pub riscv_float_abi: u8,
}

impl TargetInfo {
    pub fn x86_64_linux() -> Self {
        Self {
            arch: Arch::X86_64,
            triple: "x86_64-linux-gnu".to_string(),
            model: DataModel::x86_64(),
            elf_machine: 62, // EM_X86_64
            va_flavor: VaFlavor::X8664SysV,
            riscv_float_abi: 0,
        }
    }
    pub fn x86_16_linux() -> Self {
        Self {
            arch: Arch::X86_16,
            triple: "i686-linux-gnu".to_string(),
            model: DataModel::i686(),
            elf_machine: 3, // EM_386
            va_flavor: VaFlavor::I386,
            riscv_float_abi: 0,
        }
    }
    pub fn i686_linux() -> Self {
        Self {
            arch: Arch::I686,
            triple: "i686-linux-gnu".to_string(),
            model: DataModel::i686(),
            elf_machine: 3, // EM_386
            va_flavor: VaFlavor::I386,
            riscv_float_abi: 0,
        }
    }
    pub fn aarch64_linux() -> Self {
        Self {
            arch: Arch::Aarch64,
            triple: "aarch64-linux-gnu".to_string(),
            model: DataModel::aarch64(),
            elf_machine: 183, // EM_AARCH64
            va_flavor: VaFlavor::Aapcs64,
            riscv_float_abi: 0,
        }
    }
    pub fn riscv64_linux() -> Self {
        Self {
            arch: Arch::Riscv64,
            triple: "riscv64-linux-gnu".to_string(),
            model: DataModel::riscv64(),
            elf_machine: 243, // EM_RISCV
            va_flavor: VaFlavor::Riscv,
            riscv_float_abi: 4,
        }
    }
    pub fn from_triple(t: &str) -> Option<Self> {
        let t = t.to_lowercase();
        if t.starts_with("x86_64") || t.starts_with("amd64") {
            Some(Self::x86_64_linux())
        } else if t.starts_with("i386") || t.starts_with("i486") || t.starts_with("i586") || t.starts_with("i686") {
            Some(Self::i686_linux())
        } else if t.starts_with("aarch64") || t.starts_with("arm64") {
            Some(Self::aarch64_linux())
        } else if t.starts_with("riscv64") {
            Some(Self::riscv64_linux())
        } else {
            None
        }
    }
    pub fn is64(&self) -> bool { self.model.is64() }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegClass {
    Int,
    Float,
}

/// Aggregate argument/return classification (SysV subset).
/// `Regs` lists one class per eightbyte (x86-64) - i686 always uses Memory for args.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AggClass {
    Memory,
    Regs(Vec<RegClass>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Eb {
    Int,
    Float,
    Memory,
}

fn eb_merge(a: Eb, b: Eb) -> Eb {
    match (a, b) {
        (Eb::Memory, _) | (_, Eb::Memory) => Eb::Memory,
        (Eb::Int, Eb::Int) => Eb::Int,
        (Eb::Float, Eb::Float) => Eb::Float,
        // INTEGER + SSE in one eightbyte merges to MEMORY (SysV rule 3).
        _ => Eb::Memory,
    }
}

fn eightbyte_class(ty: &Type, offset: usize, model: &DataModel, structs: &StructTable) -> Option<RegClass> {
    // Walk fields overlapping [offset, offset+8) merging per SysV rules.
    // None => MEMORY class for this eightbyte.
    fn walk(ty: &Type, base: usize, start: usize, end: usize, model: &DataModel, structs: &StructTable, cls: &mut Option<Eb>) {
        match &ty.kind {
            TypeKind::Float { bits } => {
                let sz = size_of(ty, model, structs).unwrap_or(8);
                if base < end && base + sz > start {
                    let c = if *bits == 80 { Eb::Memory } else { Eb::Float };
                    *cls = Some(match *cls { Some(x) => eb_merge(x, c), None => c });
                }
            }
            TypeKind::Int { .. } | TypeKind::Bool | TypeKind::Pointer(_) | TypeKind::Enum(_) => {
                let sz = size_of(ty, model, structs).unwrap_or(0);
                if sz > 0 && base < end && base + sz > start {
                    *cls = Some(match *cls { Some(x) => eb_merge(x, Eb::Int), None => Eb::Int });
                }
            }
            TypeKind::Struct(id) | TypeKind::Union(id) => {
                if let Some(info) = structs.structs.get(*id as usize) {
                    for f in &info.fields {
                        walk(&f.ty, base + f.offset, start, end, model, structs, cls);
                    }
                }
            }
            TypeKind::Array { elem, len } => {
                let n = match len { crate::ast::ArrayLen::Const(n) => *n, _ => 0 };
                let esz = size_of(elem, model, structs).unwrap_or(0);
                for i in 0..n {
                    walk(elem, base + i * esz, start, end, model, structs, cls);
                }
            }
            _ => {}
        }
    }
    let mut cls: Option<Eb> = None;
    walk(ty, 0, offset, offset + 8, model, structs, &mut cls);
    match cls {
        Some(Eb::Int) | None => Some(RegClass::Int),
        Some(Eb::Float) => Some(RegClass::Float),
        Some(Eb::Memory) => None,
    }
}

/// Classify an aggregate type for SysV x86-64 passing (args and returns).
/// i686: args always Memory on stack; returns handled separately by caller via return_in_regs_i386.
pub fn classify_agg(ty: &Type, target: &TargetInfo, structs: &StructTable) -> AggClass {
    // The x86 SysV eightbyte classifier is only meaningful for x86-64.
    // AAPCS64 and RV64 backends implement their own ABI classification.
    if matches!(target.arch, Arch::I686 | Arch::Aarch64 | Arch::Riscv64) {
        return AggClass::Memory;
    }
    let sz = match size_of(ty, &target.model, structs) {
        Some(s) => s,
        None => return AggClass::Memory,
    };
    if sz == 0 {
        return AggClass::Regs(vec![]);
    }
    if sz > 16 {
        return AggClass::Memory;
    }
    // Per-eightbyte merge (SysV AMD64 ABI 3.2.3): any MEMORY eightbyte makes
    // the whole aggregate MEMORY; INTEGER/SSE eightbytes pass in registers
    // (mixed across eightbytes is fine, e.g. {double,long} -> xmm0+rdi).
    let n = (sz + 7) / 8;
    let mut classes = Vec::new();
    for i in 0..n {
        match eightbyte_class(ty, i * 8, &target.model, structs) {
            Some(c) => classes.push(c),
            None => return AggClass::Memory,
        }
    }
    AggClass::Regs(classes)
}

/// i386 SysV: small structs (1,2,4,8 bytes) return in eax/edx; larger via hidden pointer.
pub fn i386_return_in_regs(ty: &Type, target: &TargetInfo, structs: &StructTable) -> bool {
    if target.arch != Arch::I686 {
        return false;
    }
    matches!(size_of(ty, &target.model, structs), Some(1) | Some(2) | Some(4) | Some(8))
}

/// Whether a type passes in registers at all under this target's ABI (non-aggregate scalar).
pub fn is_reg_scalar(ty: &Type) -> bool {
    ty.is_integer() || ty.is_float() || ty.is_pointer()
}

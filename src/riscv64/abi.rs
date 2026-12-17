//! RISC-V RV64 LP64D calling convention classification.
//!
//! Implements the integer calling convention plus the hardware floating-point
//! calling convention (struct flattening rules from the RISC-V ELF psABI).

use crate::ast::{align_of, size_of, ArrayLen, DataModel, StructTable, Type, TypeKind};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Loc {
    Gp(usize),
    Fp(usize),
    Stack(usize),
}

#[derive(Clone, Debug)]
pub enum Piece {
    /// Whole scalar (or flattened integer leaf) passed in a GP register or
    /// stack slot. `src_off` is the byte offset inside the value; on stack
    /// the slot is a full XLEN slot holding the canonical scalar value.
    GpScalar {
        loc: Loc,
        src_off: usize,
        size: usize,
        signed: bool,
    },
    /// Floating-point scalar or flattened float leaf. Loc is Fp(i) for the
    /// register case; stack floats use GpScalar with signed=false.
    FpScalar {
        loc: Loc,
        src_off: usize,
        size: usize,
    },
    /// Raw bytes chunk (aggregate integer convention). Loc is Gp(i) or Stack.
    Chunk {
        loc: Loc,
        src_off: usize,
        len: usize,
    },
    /// Aggregate larger than 2*XLEN passed by reference: caller passes the
    /// address of the value's bytes (or, when `dynamic`, the pointer value
    /// held by the argument).
    ByRef {
        loc: Loc,
        size: usize,
        dynamic: bool,
    },
}

#[derive(Clone, Debug)]
pub struct ArgClass {
    pub pieces: Vec<Piece>,
}

#[derive(Clone, Debug)]
pub struct ArgsClass {
    pub args: Vec<ArgClass>,
    pub gp_used: usize,
    pub fp_used: usize,
    pub stack_bytes: usize,
}

#[derive(Clone, Debug)]
pub struct RetClass {
    pub hidden: bool,
    pub pieces: Vec<Piece>,
    pub size: usize,
}

#[derive(Clone, Debug)]
struct Leaf {
    off: usize,
    size: usize,
    is_float: bool,
    signed: bool,
}

fn scalar_signed(ty: &Type, structs: &StructTable) -> bool {
    match &ty.kind {
        TypeKind::Int { signed, .. } => *signed,
        TypeKind::Bool => false,
        TypeKind::Enum(id) => structs
            .enums
            .get(*id as usize)
            .map(|e| scalar_signed(&e.underlying, structs))
            .unwrap_or(true),
        _ => false,
    }
}

fn norm_ty(ty: &Type, structs: &StructTable) -> Type {
    match &ty.kind {
        TypeKind::Enum(id) => structs
            .enums
            .get(*id as usize)
            .map(|e| e.underlying.clone())
            .unwrap_or_else(|| Type::int(32, true)),
        _ => ty.clone(),
    }
}

fn float_bits(ty: &Type) -> Option<u32> {
    match &ty.kind {
        TypeKind::Float { bits } => Some(*bits),
        _ => None,
    }
}

fn is_agg(ty: &Type) -> bool {
    matches!(ty.kind, TypeKind::Struct(_) | TypeKind::Union(_))
}

/// Flatten a struct for the hardware floating-point convention.
/// Returns None when the aggregate cannot use the flattening rules (union,
/// more than two scalar fields, fields wider than XLEN/FLEN, dynamic size...).
fn flatten_leaves(
    ty: &Type,
    base: usize,
    model: &DataModel,
    structs: &StructTable,
    out: &mut Vec<Leaf>,
) -> Option<()> {
    if out.len() > 2 {
        return None;
    }
    let ty = norm_ty(ty, structs);
    match &ty.kind {
        TypeKind::Float { bits } => {
            if *bits != 32 && *bits != 64 {
                return None;
            }
            if out.len() >= 2 {
                return None;
            }
            out.push(Leaf {
                off: base,
                size: size_of(&ty, model, structs)?,
                is_float: true,
                signed: true,
            });
            Some(())
        }
        TypeKind::Int { .. } | TypeKind::Bool | TypeKind::Pointer(_) => {
            let sz = size_of(&ty, model, structs)?;
            if sz > 8 {
                return None;
            }
            if out.len() >= 2 {
                return None;
            }
            out.push(Leaf {
                off: base,
                size: sz,
                is_float: false,
                signed: scalar_signed(&ty, structs),
            });
            Some(())
        }
        TypeKind::Struct(id) => {
            let info = structs.structs.get(*id as usize)?;
            if info.is_union || info.incomplete {
                return None;
            }
            for f in &info.fields {
                if let Some(bf) = &f.bitfield {
                    if out.len() >= 2 {
                        return None;
                    }
                    out.push(Leaf {
                        off: base + bf.container_offset,
                        size: bf.container_size.min(8),
                        is_float: false,
                        signed: false,
                    });
                } else {
                    flatten_leaves(&f.ty, base + f.offset, model, structs, out)?;
                }
            }
            Some(())
        }
        TypeKind::Array { elem, len } => {
            let n = match len {
                ArrayLen::Const(n) => *n,
                _ => return None,
            };
            let esz = size_of(elem, model, structs)?;
            for i in 0..n {
                flatten_leaves(elem, base + i * esz, model, structs, out)?;
            }
            Some(())
        }
        _ => None,
    }
}

fn stack_align_for(ty: &Type, model: &DataModel, structs: &StructTable) -> usize {
    let a = align_of(ty, model, structs);
    a.max(8).min(16)
}

/// Classify call/function argument types.
///
/// `variadic` selects the calling function/callee variadic status;
/// `named_count` is the number of leading arguments passed according to the
/// named-argument rules (for non-variadic this equals `tys.len()`).
/// `init_gp` is 1 when a hidden struct-return pointer occupies a0.
/// `dynamic` has one entry per argument: true when a runtime-size aggregate
/// travels as its lvalue address.
pub fn classify_args(
    tys: &[Type],
    model: &DataModel,
    structs: &StructTable,
    variadic: bool,
    named_count: usize,
    init_gp: usize,
    dynamic: &[bool],
    float_abi: u8,
) -> ArgsClass {
    let mut gp = init_gp;
    let mut fp = 0usize;
    let mut stack = 0usize;
    let mut args = Vec::new();
    for (ai, raw_ty) in tys.iter().enumerate() {
        let ty = norm_ty(raw_ty, structs);
        let is_named = !variadic || ai < named_count;
        let is_dyn = dynamic.get(ai).copied().unwrap_or(false);
        let mut pieces = Vec::new();
        let mut place_stack = |stack: &mut usize, align_req: usize, len: usize| -> Loc {
            if *stack % align_req != 0 {
                *stack += align_req - (*stack % align_req);
            }
            let off = *stack;
            *stack += len;
            Loc::Stack(off)
        };
        if ty.is_void() {
            args.push(ArgClass { pieces });
            continue;
        }
        if is_dyn {
            // Runtime-size aggregate argument: value is a pointer to the bytes.
            if gp < 8 {
                pieces.push(Piece::ByRef {
                    loc: Loc::Gp(gp),
                    size: 0,
                    dynamic: true,
                });
                gp += 1;
            } else {
                let off = place_stack(&mut stack, 8, 8);
                pieces.push(Piece::ByRef {
                    loc: off,
                    size: 0,
                    dynamic: true,
                });
            }
            args.push(ArgClass { pieces });
            continue;
        }
        let sz_opt = size_of(&ty, model, structs);
        if is_agg(&ty) || ty.is_vector {
            let Some(sz) = sz_opt else {
                // Unknown/dynamic size but marker absent: pass by reference.
                if gp < 8 {
                    pieces.push(Piece::ByRef {
                        loc: Loc::Gp(gp),
                        size: 0,
                        dynamic: true,
                    });
                    gp += 1;
                } else {
                    let off = place_stack(&mut stack, 8, 8);
                    pieces.push(Piece::ByRef {
                        loc: off,
                        size: 0,
                        dynamic: true,
                    });
                }
                args.push(ArgClass { pieces });
                continue;
            };
            if sz == 0 {
                args.push(ArgClass { pieces });
                continue;
            }
            // Try FP flattening for named args under the hardware-float ABI.
            let mut flushed = false;
            if is_named && !ty.is_vector && float_abi >= 4 {
                let mut leaves = Vec::new();
                if flatten_leaves(&ty, 0, model, structs, &mut leaves).is_some() {
                    match leaves.as_slice() {
                        [l] if l.is_float => {
                            if fp < 8 {
                                pieces.push(Piece::FpScalar {
                                    loc: Loc::Fp(fp),
                                    src_off: l.off,
                                    size: l.size,
                                });
                                fp += 1;
                                flushed = true;
                            }
                        }
                        [a, b] if a.is_float && b.is_float => {
                            if fp + 2 <= 8 {
                                pieces.push(Piece::FpScalar {
                                    loc: Loc::Fp(fp),
                                    src_off: a.off,
                                    size: a.size,
                                });
                                pieces.push(Piece::FpScalar {
                                    loc: Loc::Fp(fp + 1),
                                    src_off: b.off,
                                    size: b.size,
                                });
                                fp += 2;
                                flushed = true;
                            }
                        }
                        [a, b] if a.is_float != b.is_float => {
                            if fp < 8 && gp < 8 {
                                let (fl, il) = if a.is_float { (a, b) } else { (b, a) };
                                pieces.push(Piece::FpScalar {
                                    loc: Loc::Fp(fp),
                                    src_off: fl.off,
                                    size: fl.size,
                                });
                                pieces.push(Piece::GpScalar {
                                    loc: Loc::Gp(gp),
                                    src_off: il.off,
                                    size: il.size,
                                    signed: il.signed,
                                });
                                fp += 1;
                                gp += 1;
                                flushed = true;
                            }
                        }
                        _ => {}
                    }
                }
            }
            if !flushed {
                // Integer calling convention.
                if sz > 16 {
                    if gp < 8 {
                        pieces.push(Piece::ByRef {
                            loc: Loc::Gp(gp),
                            size: sz,
                            dynamic: false,
                        });
                        gp += 1;
                    } else {
                        let off = place_stack(&mut stack, 8, 8);
                        pieces.push(Piece::ByRef {
                            loc: off,
                            size: sz,
                            dynamic: false,
                        });
                    }
                } else {
                    let align_req = stack_align_for(&ty, model, structs);
                    let nchunks = if sz <= 8 { 1 } else { 2 };
                    for ci in 0..nchunks {
                        let src_off = ci * 8;
                        let len = (sz - src_off).min(8);
                        if gp < 8 {
                            pieces.push(Piece::Chunk {
                                loc: Loc::Gp(gp),
                                src_off,
                                len,
                            });
                            gp += 1;
                        } else {
                            let loc = place_stack(&mut stack, align_req, len);
                            pieces.push(Piece::Chunk { loc, src_off, len });
                        }
                    }
                }
            }
            args.push(ArgClass { pieces });
            continue;
        }
        // Scalar float
        if let Some(bits) = float_bits(&ty) {
            if bits == 32 || bits == 64 {
                let sz = if bits == 32 { 4 } else { 8 };
                let fp_ok = (bits == 32 && float_abi >= 2) || (bits == 64 && float_abi >= 4);
                if is_named && fp_ok && fp < 8 {
                    pieces.push(Piece::FpScalar {
                        loc: Loc::Fp(fp),
                        src_off: 0,
                        size: sz,
                    });
                    fp += 1;
                } else if gp < 8 {
                    pieces.push(Piece::GpScalar {
                        loc: Loc::Gp(gp),
                        src_off: 0,
                        size: sz,
                        signed: false,
                    });
                    gp += 1;
                } else {
                    let off = place_stack(&mut stack, 8, 8);
                    pieces.push(Piece::GpScalar {
                        loc: off,
                        src_off: 0,
                        size: sz,
                        signed: false,
                    });
                }
                args.push(ArgClass { pieces });
                continue;
            }
            // long double / binary128 (bits == 80 in this frontend): 16-byte scalar
            // passed via integer convention in two GP slots or stack.
            let align_req = stack_align_for(&ty, model, structs);
            for ci in 0..2usize {
                let src_off = ci * 8;
                if gp < 8 {
                    pieces.push(Piece::Chunk {
                        loc: Loc::Gp(gp),
                        src_off,
                        len: 8,
                    });
                    gp += 1;
                } else {
                    let loc = place_stack(&mut stack, align_req, 8);
                    pieces.push(Piece::Chunk { loc, src_off, len: 8 });
                }
            }
            args.push(ArgClass { pieces });
            continue;
        }
        // Scalar integer / pointer / bool / enum
        if ty.is_integer() || ty.is_pointer() {
            let sz = sz_opt.unwrap_or(8);
            if sz > 8 {
                // __int128 and friends: pair of XLEN chunks.
                let align_req = stack_align_for(&ty, model, structs);
                for ci in 0..2usize {
                    let src_off = ci * 8;
                    if gp < 8 {
                        pieces.push(Piece::Chunk {
                            loc: Loc::Gp(gp),
                            src_off,
                            len: 8,
                        });
                        gp += 1;
                    } else {
                        let loc = place_stack(&mut stack, align_req, 8);
                        pieces.push(Piece::Chunk { loc, src_off, len: 8 });
                    }
                }
            } else {
                let signed = scalar_signed(&ty, structs);
                if gp < 8 {
                    pieces.push(Piece::GpScalar {
                        loc: Loc::Gp(gp),
                        src_off: 0,
                        size: sz.max(1),
                        signed,
                    });
                    gp += 1;
                } else {
                    let off = place_stack(&mut stack, 8, 8);
                    pieces.push(Piece::GpScalar {
                        loc: off,
                        src_off: 0,
                        size: sz.max(1),
                        signed,
                    });
                }
            }
            args.push(ArgClass { pieces });
            continue;
        }
        // Anything else scalar-ish: pass as pointer-sized GP scalar.
        if gp < 8 {
            pieces.push(Piece::GpScalar {
                loc: Loc::Gp(gp),
                src_off: 0,
                size: 8,
                signed: true,
            });
            gp += 1;
        } else {
            let off = place_stack(&mut stack, 8, 8);
            pieces.push(Piece::GpScalar {
                loc: off,
                src_off: 0,
                size: 8,
                signed: true,
            });
        }
        args.push(ArgClass { pieces });
    }
    ArgsClass {
        args,
        gp_used: gp,
        fp_used: fp,
        stack_bytes: stack,
    }
}

/// Classify a return type. Hidden returns are aggregates larger than 2*XLEN
/// (callee receives the destination pointer in a0 and copies into it).
pub fn classify_return(ty: &Type, model: &DataModel, structs: &StructTable, float_abi: u8) -> RetClass {
    let ty = norm_ty(ty, structs);
    if ty.is_void() {
        return RetClass {
            hidden: false,
            pieces: Vec::new(),
            size: 0,
        };
    }
    if let Some(bits) = float_bits(&ty) {
        if bits == 32 || bits == 64 {
            let sz = if bits == 32 { 4 } else { 8 };
            let fp_ok = (bits == 32 && float_abi >= 2) || (bits == 64 && float_abi >= 4);
            if fp_ok {
                return RetClass {
                    hidden: false,
                    pieces: vec![Piece::FpScalar {
                        loc: Loc::Fp(0),
                        src_off: 0,
                        size: sz,
                    }],
                    size: sz,
                };
            }
            return RetClass {
                hidden: false,
                pieces: vec![Piece::GpScalar {
                    loc: Loc::Gp(0),
                    src_off: 0,
                    size: sz,
                    signed: false,
                }],
                size: sz,
            };
        }
        // long double: 16-byte scalar returned in a0/a1
        let sz = size_of(&ty, model, structs).unwrap_or(16);
        let mut pieces = Vec::new();
        for ci in 0..(sz / 8).max(1) {
            pieces.push(Piece::Chunk {
                loc: Loc::Gp(ci),
                src_off: ci * 8,
                len: 8.min(sz - ci * 8),
            });
        }
        return RetClass {
            hidden: false,
            pieces,
            size: sz,
        };
    }
    if is_agg(&ty) || ty.is_vector {
        let sz = size_of(&ty, model, structs).unwrap_or(0);
        if sz == 0 {
            return RetClass {
                hidden: false,
                pieces: Vec::new(),
                size: 0,
            };
        }
        if !ty.is_vector && float_abi >= 4 {
            let mut leaves = Vec::new();
            if flatten_leaves(&ty, 0, model, structs, &mut leaves).is_some() {
                match leaves.as_slice() {
                    [l] if l.is_float => {
                        return RetClass {
                            hidden: false,
                            pieces: vec![Piece::FpScalar {
                                loc: Loc::Fp(0),
                                src_off: l.off,
                                size: l.size,
                            }],
                            size: sz,
                        };
                    }
                    [a, b] if a.is_float && b.is_float => {
                        return RetClass {
                            hidden: false,
                            pieces: vec![
                                Piece::FpScalar {
                                    loc: Loc::Fp(0),
                                    src_off: a.off,
                                    size: a.size,
                                },
                                Piece::FpScalar {
                                    loc: Loc::Fp(1),
                                    src_off: b.off,
                                    size: b.size,
                                },
                            ],
                            size: sz,
                        };
                    }
                    [a, b] if a.is_float != b.is_float => {
                        let (fl, il) = if a.is_float { (a, b) } else { (b, a) };
                        return RetClass {
                            hidden: false,
                            pieces: vec![
                                Piece::FpScalar {
                                    loc: Loc::Fp(0),
                                    src_off: fl.off,
                                    size: fl.size,
                                },
                                Piece::GpScalar {
                                    loc: Loc::Gp(0),
                                    src_off: il.off,
                                    size: il.size,
                                    signed: il.signed,
                                },
                            ],
                            size: sz,
                        };
                    }
                    _ => {}
                }
            }
        }
        if sz > 16 {
            return RetClass {
                hidden: true,
                pieces: Vec::new(),
                size: sz,
            };
        }
        let mut pieces = Vec::new();
        if sz <= 8 {
            pieces.push(Piece::Chunk {
                loc: Loc::Gp(0),
                src_off: 0,
                len: sz,
            });
        } else {
            pieces.push(Piece::Chunk {
                loc: Loc::Gp(0),
                src_off: 0,
                len: 8,
            });
            pieces.push(Piece::Chunk {
                loc: Loc::Gp(1),
                src_off: 8,
                len: sz - 8,
            });
        }
        return RetClass {
            hidden: false,
            pieces,
            size: sz,
        };
    }
    // scalar integer / pointer
    let sz = size_of(&ty, model, structs).unwrap_or(8);
    if sz > 8 {
        let mut pieces = Vec::new();
        for ci in 0..2usize {
            pieces.push(Piece::Chunk {
                loc: Loc::Gp(ci),
                src_off: ci * 8,
                len: 8,
            });
        }
        return RetClass {
            hidden: false,
            pieces,
            size: sz,
        };
    }
    RetClass {
        hidden: false,
        pieces: vec![Piece::GpScalar {
            loc: Loc::Gp(0),
            src_off: 0,
            size: sz.max(1),
            signed: scalar_signed(&ty, structs),
        }],
        size: sz,
    }
}

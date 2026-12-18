//! Exact conversion of C floating literals to the target's `long double`
//! format.
//!
//! The IR keeps a `long double` literal as its source text so that no
//! precision is lost before codegen: x86 stores `long double` as the x87
//! 80-bit format (64-bit significand), while AArch64/RISC-V use IEEE
//! binary128 (113-bit significand). Both are rounded here from the exact
//! decimal value, so each target gets the correctly rounded constant.
//!
//! The decimal value is held as an arbitrary-precision integer times a power
//! of ten; rounding to a binary significand only needs multiplication and
//! division by small integers, which keeps the bignum tiny.

use std::cmp::Ordering;

/// Arbitrary-precision unsigned integer, little-endian base 2^32.
#[derive(Clone, Debug, Default, PartialEq)]
struct Big {
    limbs: Vec<u32>,
}

impl Big {
    fn mul_small(&mut self, m: u32) {
        if m == 1 {
            return;
        }
        let mut carry: u64 = 0;
        for l in self.limbs.iter_mut() {
            let v = (*l as u64) * (m as u64) + carry;
            *l = v as u32;
            carry = v >> 32;
        }
        while carry != 0 {
            self.limbs.push(carry as u32);
            carry >>= 32;
        }
    }

    fn add_small(&mut self, a: u32) {
        let mut carry = a as u64;
        for l in self.limbs.iter_mut() {
            let v = (*l as u64) + carry;
            *l = v as u32;
            carry = v >> 32;
            if carry == 0 {
                return;
            }
        }
        if carry != 0 {
            self.limbs.push(carry as u32);
        }
    }

    /// Divide by a small integer, returning the remainder.
    fn div_small(&mut self, d: u32) -> u32 {
        let mut rem: u64 = 0;
        for l in self.limbs.iter_mut().rev() {
            let cur = (rem << 32) | (*l as u64);
            *l = (cur / d as u64) as u32;
            rem = cur % d as u64;
        }
        while self.limbs.len() > 1 && *self.limbs.last().unwrap() == 0 {
            self.limbs.pop();
        }
        rem as u32
    }

    fn bit_len(&self) -> usize {
        match self.limbs.last() {
            None => 0,
            Some(&top) => {
                if top == 0 {
                    0
                } else {
                    (self.limbs.len() - 1) * 32 + (32 - top.leading_zeros() as usize)
                }
            }
        }
    }

    fn bit(&self, i: usize) -> bool {
        match self.limbs.get(i / 32) {
            Some(&l) => (l >> (i % 32)) & 1 != 0,
            None => false,
        }
    }

    /// True if any bit below `i` is set.
    fn any_below(&self, i: usize) -> bool {
        let full = i / 32;
        for w in 0..full.min(self.limbs.len()) {
            if self.limbs[w] != 0 {
                return true;
            }
        }
        if i % 32 != 0 {
            if let Some(&l) = self.limbs.get(full) {
                if l & ((1u32 << (i % 32)) - 1) != 0 {
                    return true;
                }
            }
        }
        false
    }

    /// The top `n` bits (value >> (bit_len - n)) as a u128, for
    /// `n <= 128` and `n <= bit_len`.
    fn top_u128(&self, n: usize) -> u128 {
        let bl = self.bit_len();
        debug_assert!(n <= bl && n <= 128);
        let shift = bl - n;
        let mut out: u128 = 0;
        for k in (0..n).rev() {
            out = (out << 1) | if self.bit(shift + k) { 1 } else { 0 };
        }
        out
    }
}

/// A parsed floating literal: `neg ? -big * 10^exp10 : big * 10^exp10`.
#[derive(Clone, Debug, PartialEq)]
struct DecLit {
    neg: bool,
    big: Big,
    exp10: i32,
}

fn mul_pow10(b: &mut Big, mut n: i32) {
    while n >= 9 {
        b.mul_small(1_000_000_000);
        n -= 9;
    }
    let mut p: u32 = 1;
    for _ in 0..n {
        p *= 10;
    }
    b.mul_small(p);
}

fn hex_val(c: u8) -> Option<u32> {
    match c {
        b'0'..=b'9' => Some((c - b'0') as u32),
        b'a'..=b'f' => Some((c - b'a' + 10) as u32),
        b'A'..=b'F' => Some((c - b'A' + 10) as u32),
        _ => None,
    }
}

/// Parse a C floating literal (decimal or hexadecimal, any suffix) into an
/// exact decimal form.
fn parse_dec_lit(text: &str) -> Option<DecLit> {
    let s = text.trim();
    let bytes = s.as_bytes();
    let mut i = 0usize;
    let mut neg = false;
    if i < bytes.len() && (bytes[i] == b'+' || bytes[i] == b'-') {
        neg = bytes[i] == b'-';
        i += 1;
    }
    let mut big = Big::default();
    let mut any = false;
    let mut frac_digits = 0i32;
    let mut seen_dot = false;
    let mut radix = 10u32;
    let mut exp = 0i32;
    if i + 1 < bytes.len() && bytes[i] == b'0' && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
        radix = 16;
        i += 2;
    }
    while i < bytes.len() {
        let c = bytes[i];
        if c == b'.' && !seen_dot {
            seen_dot = true;
            i += 1;
            continue;
        }
        let d = if radix == 16 { hex_val(c) } else if c.is_ascii_digit() { Some((c - b'0') as u32) } else { None };
        match d {
            Some(v) => {
                big.mul_small(radix);
                big.add_small(v);
                any = true;
                if seen_dot {
                    frac_digits += 1;
                }
                i += 1;
            }
            None => break,
        }
    }
    if !any {
        return None;
    }
    let exp_char = if radix == 16 { [b'p', b'P'] } else { [b'e', b'E'] };
    if i < bytes.len() && (bytes[i] == exp_char[0] || bytes[i] == exp_char[1]) {
        i += 1;
        let mut eneg = false;
        if i < bytes.len() && (bytes[i] == b'+' || bytes[i] == b'-') {
            eneg = bytes[i] == b'-';
            i += 1;
        }
        let mut e: i32 = 0;
        let mut edig = false;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            e = e.saturating_mul(10).saturating_add((bytes[i] - b'0') as i32);
            edig = true;
            i += 1;
        }
        if !edig {
            return None;
        }
        exp = if eneg { -e } else { e };
    }
    // Only a suffix may remain.
    while i < bytes.len() {
        match bytes[i] {
            b'u' | b'U' | b'l' | b'L' | b'f' | b'F' | b'i' | b'I' | b'j' | b'J' => i += 1,
            _ => return None,
        }
    }
    if radix == 16 {
        // value = big * 2^(exp - 4*frac_digits); 2^-k = 5^k / 10^k.
        let e2 = exp - 4 * frac_digits;
        if e2 >= 0 {
            for _ in 0..e2 {
                big.mul_small(2);
            }
            Some(DecLit { neg, big, exp10: 0 })
        } else {
            for _ in 0..(-e2) {
                big.mul_small(5);
            }
            Some(DecLit { neg, big, exp10: e2 })
        }
    } else {
        Some(DecLit { neg, big, exp10: exp - frac_digits })
    }
}

/// Leftover decimal fraction after integer division by 10^k.
#[derive(Clone, Copy)]
struct Frac {
    nonzero: bool,
    cmp_half: Ordering,
}

impl Frac {
    const EMPTY: Frac = Frac { nonzero: false, cmp_half: Ordering::Less };

    fn new(first: u32, more: bool) -> Frac {
        let cmp_half = match first {
            0..=4 => Ordering::Less,
            6..=9 => Ordering::Greater,
            _ => {
                if more {
                    Ordering::Greater
                } else {
                    Ordering::Equal
                }
            }
        };
        Frac { nonzero: first != 0 || more, cmp_half }
    }
}

/// A rounded binary value: `sig * 2^(exp - (prec-1))`.
struct BinFp {
    neg: bool,
    sig: u128,
    exp: i32,
    /// Value is below the smallest normal exponent (exponent field 0).
    sub: bool,
    inf: bool,
    zero: bool,
}

/// Target floating-point format.
#[derive(Clone, Copy)]
struct Fmt {
    /// Significand bits including the integer bit (x87) or hidden bit (IEEE).
    prec: u32,
    exp_bits: u32,
}

const X87: Fmt = Fmt { prec: 64, exp_bits: 15 };
const BINARY128: Fmt = Fmt { prec: 113, exp_bits: 15 };

fn exp_bias(fmt: Fmt) -> i32 {
    (1i32 << (fmt.exp_bits - 1)) - 1
}

fn exp_max(fmt: Fmt) -> i32 {
    exp_bias(fmt)
}

fn exp_min(fmt: Fmt) -> i32 {
    1 - exp_bias(fmt)
}

fn round_lit(lit: &DecLit, fmt: Fmt) -> BinFp {
    let prec = fmt.prec as usize;
    let mut q = lit.big.clone();
    let mut exp2 = 0i32;
    let mut frac = Frac::EMPTY;
    if lit.exp10 > 0 {
        if lit.exp10 > 4950 {
            return BinFp { neg: lit.neg, sig: 0, exp: 0, sub: false, inf: true, zero: false };
        }
        mul_pow10(&mut q, lit.exp10);
    } else if lit.exp10 < 0 {
        let k = (-lit.exp10) as usize;
        let bl = q.bit_len();
        // Dividing by 10^k drops about 3.32*k bits, so pad with enough
        // guard bits that the quotient keeps prec+2 significant bits.
        let s = (4 * k + prec + 2).saturating_sub(bl);
        for _ in 0..s {
            q.mul_small(2);
        }
        exp2 = -(s as i32);
        let mut first = 0u32;
        let mut more = false;
        for step in 0..k {
            let r = q.div_small(10);
            if step == 0 {
                first = r;
            } else if r != 0 {
                more = true;
            }
        }
        frac = Frac::new(first, more);
    }
    let bl = q.bit_len();
    if bl == 0 {
        return if frac.nonzero {
            // Below the smallest normalized value; the smallest subnormal.
            BinFp { neg: lit.neg, sig: 1, exp: exp_min(fmt), sub: true, inf: false, zero: false }
        } else {
            BinFp { neg: lit.neg, sig: 0, exp: exp_min(fmt), sub: true, inf: false, zero: true }
        };
    }
    let mut exp = bl as i32 - 1 + exp2;
    let (mut sig, shift) = if bl >= prec {
        (q.top_u128(prec), bl - prec)
    } else {
        (q.top_u128(bl) << (prec - bl), 0)
    };
    let cmp = if shift == 0 {
        frac.cmp_half
    } else {
        let disc = if !q.bit(shift - 1) {
            Ordering::Less
        } else if q.any_below(shift - 1) {
            Ordering::Greater
        } else {
            Ordering::Equal
        };
        match disc {
            Ordering::Greater => Ordering::Greater,
            Ordering::Less => Ordering::Less,
            Ordering::Equal => {
                if frac.nonzero {
                    Ordering::Greater
                } else {
                    Ordering::Equal
                }
            }
        }
    };
    let up = match cmp {
        Ordering::Greater => true,
        Ordering::Less => false,
        Ordering::Equal => sig & 1 == 1,
    };
    if up {
        sig += 1;
        if sig >> prec != 0 {
            sig >>= 1;
            exp += 1;
        }
    }
    let mut out = BinFp { neg: lit.neg, sig, exp, sub: false, inf: false, zero: false };
    if exp > exp_max(fmt) {
        out.inf = true;
        return out;
    }
    let emin = exp_min(fmt);
    if exp < emin {
        let k = (emin - exp) as usize;
        out.exp = emin;
        out.sub = true;
        if k >= prec {
            out.sig = 0;
            out.zero = true;
            return out;
        }
        let low_mask = (1u128 << k) - 1;
        let low = sig & low_mask;
        let half = 1u128 << (k - 1);
        let mut s = sig >> k;
        let up = low > half || (low == half && (s & 1 == 1 || frac.nonzero));
        if up {
            s += 1;
        }
        out.sig = s;
        if s == 0 {
            out.zero = true;
        }
    }
    out
}

fn pack(v: &BinFp, fmt: Fmt) -> (u128, u32) {
    let max_ef = (1u32 << fmt.exp_bits) - 1;
    if v.inf {
        return (1u128 << (fmt.prec - 1), max_ef);
    }
    if v.zero || v.sig == 0 {
        return (0, 0);
    }
    let ef = if v.sub { 0 } else { (v.exp + exp_bias(fmt)).clamp(1, max_ef as i32) as u32 };
    let sig = v.sig & ((1u128 << fmt.prec) - 1);
    (sig, ef)
}

/// Encode a C long double literal as the x87 80-bit format (10 bytes,
/// little-endian mantissa then exponent/sign). Returns None when the text is
/// not a floating literal this module understands.
pub fn x87_bytes(text: &str) -> Option<[u8; 10]> {
    let lit = parse_dec_lit(text)?;
    let v = round_lit(&lit, X87);
    let (sig, ef) = pack(&v, X87);
    let mut out = [0u8; 10];
    out[..8].copy_from_slice(&(sig as u64).to_le_bytes());
    out[8] = (ef & 0xff) as u8;
    out[9] = (((ef >> 8) & 0x7f) as u8) | if v.neg { 0x80 } else { 0 };
    Some(out)
}

/// Encode a C long double literal as IEEE binary128 (16 bytes, little endian).
pub fn binary128_bytes(text: &str) -> Option<[u8; 16]> {
    let lit = parse_dec_lit(text)?;
    let v = round_lit(&lit, BINARY128);
    let (sig, ef) = pack(&v, BINARY128);
    let mant = sig & ((1u128 << 112) - 1);
    let hi = (((ef as u64) << 48) | ((mant >> 64) as u64 & 0xffff_ffff_ffff))
        | if v.neg { 1u64 << 63 } else { 0 };
    let lo = mant as u64;
    let mut out = [0u8; 16];
    out[..8].copy_from_slice(&lo.to_le_bytes());
    out[8..].copy_from_slice(&hi.to_le_bytes());
    Some(out)
}

pub fn f64_to_binary128(f: f64) -> [u8; 16] {
    // IEEE binary64 -> binary128 conversion for long double initializers.
    let bits = f.to_bits();
    let sign = ((bits >> 63) & 1) as u64;
    let exp = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    let (hi, lo): (u64, u64) = if exp == 0x7ff {
        // Inf / NaN
        let mant = if frac == 0 { 0u128 } else { (1u128 << 111) | ((frac as u128) << 60) };
        ((sign << 63) | (0x7fffu64 << 48) | ((mant >> 64) as u64 & 0xffff_ffff_ffff), mant as u64)
    } else if exp == 0 {
        // Zero or subnormal double: treat as (signed) zero.
        (sign << 63, 0)
    } else {
        let ne = (exp - 1023 + 16383) as u64;
        let mant: u128 = ((1u128 << 52) | frac as u128) << 60;
        ((sign << 63) | (ne << 48) | ((mant >> 64) as u64 & 0xffff_ffff_ffff), mant as u64)
    };
    let mut out = [0u8; 16];
    out[..8].copy_from_slice(&lo.to_le_bytes());
    out[8..].copy_from_slice(&hi.to_le_bytes());
    out
}


#[cfg(test)]
mod tests {
    use super::*;

    /// Nearest f64 of the x87 bytes (compared against Rust's own parse).
fn x87_to_f64(b: &[u8; 10]) -> f64 {
    let mant = u64::from_le_bytes(b[..8].try_into().unwrap());
    let se = u16::from_le_bytes([b[8], b[9]]);
    let neg = se & 0x8000 != 0;
    let ef = (se & 0x7fff) as i32;
    if ef == 0x7fff {
        let val = if mant == 0x8000_0000_0000_0000 { f64::INFINITY } else { f64::NAN };
        return if neg { -val } else { val };
    }
    let val = if ef == 0 {
        (mant as f64) * 2f64.powi(-16382 - 63)
    } else {
        (mant as f64) * 2f64.powi(ef - 16383 - 63)
    };
    if neg { -val } else { val }
}

    /// Big-endian hex of the 10 x87 bytes, as gcc prints them.
    fn x87_hex(text: &str) -> String {
        let b = x87_bytes(text).unwrap();
        (0..10).rev().map(|i| format!("{:02x}", b[i])).collect()
    }

    #[test]
    fn x87_matches_gcc() {
        // Reference values produced by gcc on x86-64.
        for (lit, want) in [
            ("1.0", "3fff8000000000000000"),
            ("0.5", "3ffe8000000000000000"),
            ("-2.5", "c000a000000000000000"),
            ("0.1", "3ffbcccccccccccccccd"),
            ("1.0e-1", "3ffbcccccccccccccccd"),
            ("1.0e10", "40209502f90000000000"),
            ("1.0e-10", "3fdddbe6fecebdedd5bf"),
            ("1.0e-100", "3eb2dff9772470297ebd"),
            ("1.0e100", "414b924d692ca61be758"),
            ("3.246227249314560506416888624459105017194815445691347122192383e-06", "3fecd9d9c26d97df5000"),
            ("3.141592653589793", "4000c90fdaa22168bde9"),
            ("2.718281828459045", "4000adf85458a2bb465d"),
            ("1.2345678901234567890", "3fff9e06521462cfdb8d"),
            ("0.0000000000000000001", "3fbfec1e4a7db69561a5"),
            ("1e-4000", "0c179c3d73864f3805c0"),
            ("1e-4940", "00000000000663278e62"),
            ("1e-4950", "00000000000000000003"),
            ("3.6451995318824746025e-4951", "00000000000000000001"),
            ("1.189731495357231765e+4932", "7ffeffffffffffffffff"),
        ] {
            assert_eq!(x87_hex(lit), want, "literal {}", lit);
        }
    }

    #[test]
    fn x87_round_trips_through_f64() {
        for s in ["0.1", "1.0e-100", "1.0e100", "1.0e-10", "-2.5", "1.0e10"] {
            let got = x87_to_f64(&x87_bytes(s).unwrap());
            let want: f64 = s.parse().unwrap();
            assert_eq!(got, want, "literal {}", s);
        }
    }

    #[test]
    fn binary128_exact_values() {
        assert_eq!(
            binary128_bytes("1.0").unwrap(),
            [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0x3f]
        );
        // 0.1 at 113-bit precision: the exact mantissa from rational
        // arithmetic, not a widened double.
        let q = binary128_bytes("0.1").unwrap();
        let lo = u64::from_le_bytes(q[0..8].try_into().unwrap());
        let hi = u64::from_le_bytes(q[8..16].try_into().unwrap());
        assert_eq!(hi >> 48, 0x3ffb, "exponent field");
        let mant = (((hi & 0xffff_ffff_ffff) as u128) << 64) | lo as u128;
        assert_eq!(mant, 0x9999_9999_9999_9999_9999_9999_999a);
    }

    #[test]
    fn hex_float_literals() {
        assert_eq!(x87_hex("0x1.8p3"), x87_hex("12.0"));
        assert_eq!(x87_hex("0x1p-1"), "3ffe8000000000000000");
        // The exact hex value of the double pi, widened to x87.
        assert_eq!(x87_hex("0x1.921fb54442d18p+1"), "4000c90fdaa22168c000");
    }
}

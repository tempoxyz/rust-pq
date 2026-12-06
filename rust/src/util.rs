//! Small operations shared by the modules of the crate.
//!
//! `toInt` and `base_2b` are Algorithms 2 and 4 of FIPS 205 §4.4.

use alloc::vec::Vec;

/// The `i`-th `n`-byte block of `s`, `s[i·n .. (i + 1)·n]`.
///
/// # Panics
///
/// Panics if `(i + 1) * N` overflows or exceeds `s.len()`.
#[inline]
#[must_use]
pub fn block<const N: usize>(s: &[u8], i: usize) -> [u8; N] {
    let lo = i * N;
    let mut out = [0u8; N];
    out.copy_from_slice(s.get(lo..lo + N).expect("block index is in bounds"));
    out
}

/// Write `src` into the `i`-th `n`-byte block of `dst`.
///
/// # Panics
///
/// Panics if `(i + 1) * N` overflows or exceeds `dst.len()`.
#[inline]
pub fn set_block<const N: usize>(dst: &mut [u8], i: usize, src: &[u8; N]) {
    let lo = i * N;
    dst.get_mut(lo..lo + N)
        .expect("block index is in bounds")
        .copy_from_slice(src);
}

/// Algorithm 2, `toInt(X, n)`: big-endian unsigned integer (`x.len() <= 8`).
///
/// # Panics
///
/// Panics if internal slice indexing exceeds `x.len()` (unreachable).
#[must_use]
pub fn to_int(x: &[u8]) -> u64 {
    let mut total: u64 = 0;
    let mut i = 0;
    while i < x.len() {
        total = (total << 8) | u64::from(*x.get(i).expect("i < x.len()"));
        i += 1;
    }
    total
}

/// Algorithm 4, `base_2b(X, b, out_len)`: split the bit stream of `x` into
/// `out_len` big-endian `b`-bit integers (`1 <= b <= 16`).
///
/// # Panics
///
/// Panics if `x` has too few bytes for `out_len` `b`-bit digits.
#[must_use]
pub fn base_2b(x: &[u8], b: u32, out_len: usize) -> Vec<u32> {
    let mut input: usize = 0;
    let mut bits: u32 = 0;
    let mut total: u32 = 0;
    let mut out: Vec<u32> = Vec::new();
    let mask = (1u32 << b) - 1;
    let mut i = 0;
    while i < out_len {
        while bits < b {
            total = (total << 8) | u32::from(*x.get(input).expect("base_2b input has enough bytes"));
            input += 1;
            bits += 8;
        }
        bits -= b;
        out.push((total >> bits) & mask);
        i += 1;
    }
    out
}

/// Byte-slice equality in constant time (every byte of equal-length slices is
/// compared without short-circuiting).
#[must_use]
#[inline(always)]
#[allow(clippy::inline_always, reason = "constant-time: see encoding::secret_keys_equal")]
pub fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    ctutils::CtEq::ct_eq(a, b).to_bool()
}

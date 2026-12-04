//! Small byte-manipulation helpers.

use alloc::vec::Vec;

/// The `i`-th `N`-byte block of `s`.
///
/// # Panics
///
/// If the block is out of bounds. The Lean proofs show that no call
/// in the crate is.
#[must_use]
pub fn block<const N: usize>(s: &[u8], i: usize) -> [u8; N] {
    array_at::<N>(s, i.saturating_mul(N))
}

/// Write `src` as the `i`-th `N`-byte block of `dst`.
///
/// # Panics
///
/// If the block is out of bounds. The Lean proofs show that no call
/// in the crate is.
pub fn set_block<const N: usize>(dst: &mut [u8], i: usize, src: &[u8; N]) {
    copy_at(dst, i.saturating_mul(N), src);
}

/// `s[lo..lo + len]`.
///
/// # Panics
///
/// If the range is out of bounds. The Lean proofs show that no call
/// in the crate is.
#[must_use]
pub fn bytes_at(s: &[u8], lo: usize, len: usize) -> &[u8] {
    s.get(lo..lo.saturating_add(len)).expect("the range is in bounds")
}

/// `s[i]`.
///
/// # Panics
///
/// If the index is out of bounds. The Lean proofs show that no call
/// in the crate is.
#[inline]
#[must_use]
pub fn u32_at(s: &[u32], i: usize) -> u32 {
    *s.get(i).expect("the index is in bounds")
}

/// `s[i]`.
///
/// # Panics
///
/// If the index is out of bounds. The Lean proofs show that no call
/// in the crate is.
#[inline]
#[must_use]
pub fn node_at<const N: usize>(s: &[[u8; N]], i: usize) -> [u8; N] {
    *s.get(i).expect("the index is in bounds")
}

/// Copy `src` into `dst` at offset `lo`.
///
/// # Panics
///
/// If the destination range is out of bounds. The Lean proofs show that no call
/// in the crate is.
#[inline]
pub fn copy_at(dst: &mut [u8], lo: usize, src: &[u8]) {
    let hi = lo.saturating_add(src.len());
    assert!(hi <= dst.len(), "the destination range is in bounds");
    if let Some(d) = dst.get_mut(lo..hi) {
        d.copy_from_slice(src);
    }
}

/// `dst[i] = v`.
///
/// # Panics
///
/// If the index is out of bounds. The Lean proofs show that no call
/// in the crate is.
#[inline]
pub fn set_byte(dst: &mut [u8], i: usize, v: u8) {
    assert!(i < dst.len(), "the index is in bounds");
    if let Some(d) = dst.get_mut(i) {
        *d = v;
    }
}

/// `s[lo..lo + N]` as an array.
///
/// # Panics
///
/// If the range is out of bounds. The Lean proofs show that no call
/// in the crate is.
#[inline]
#[must_use]
pub fn array_at<const N: usize>(s: &[u8], lo: usize) -> [u8; N] {
    let mut out = [0u8; N];
    out.copy_from_slice(s.get(lo..lo.saturating_add(N)).expect("the range is in bounds"));
    out
}

/// `s[i]`.
///
/// # Panics
///
/// If the index is out of bounds. The Lean proofs show that no call
/// in the crate is.
#[inline]
#[must_use]
pub fn u64_at(s: &[u64], i: usize) -> u64 {
    *s.get(i).expect("the index is in bounds")
}

/// `s[i]`.
///
/// # Panics
///
/// If the index is out of bounds. The Lean proofs show that no call
/// in the crate is.
#[inline]
#[must_use]
pub fn byte_at(s: &[u8], i: usize) -> u8 {
    *s.get(i).expect("the index is in bounds")
}

/// FIPS 205 Algorithm 2, `toInt`: big-endian bytes to integer (at most 8 bytes).
#[must_use]
pub fn to_int(x: &[u8]) -> u64 {
    let mut total: u64 = 0;
    let mut i = 0;
    while i < x.len() {
        total = (total << 8) | u64::from(byte_at(x, i));
        i = i.saturating_add(1);
    }
    total
}

/// FIPS 205 Algorithm 4, `base_2^b`, for `b <= 16`.
///
/// The standard keeps `total` as an unbounded integer; only its low
/// `bits <= b + 7` bits are ever read, so a `u32` suffices.
#[must_use]
pub fn base_2b(x: &[u8], b: u32, out_len: usize) -> Vec<u32> {
    let mut input: usize = 0;
    let mut bits: u32 = 0;
    let mut total: u32 = 0;
    let mut out: Vec<u32> = Vec::new();
    let mut i = 0;
    while i < out_len {
        while bits < b {
            total = (total << 8) | u32::from(byte_at(x, input));
            input = input.saturating_add(1);
            bits = bits.saturating_add(8);
        }
        bits = bits.saturating_sub(b);
        out.push((total >> bits) & (1u32 << b).wrapping_sub(1));
        i = i.saturating_add(1);
    }
    out
}

/// Whether two byte strings are equal. Looks at every byte, wherever they
/// differ.
#[must_use]
pub fn bytes_eq(x: &[u8], y: &[u8]) -> bool {
    if x.len() != y.len() {
        return false;
    }
    let mut diff: u8 = 0;
    let mut i = 0;
    while i < x.len() {
        diff |= byte_at(x, i) ^ byte_at(y, i);
        i = i.saturating_add(1);
    }
    diff == 0
}

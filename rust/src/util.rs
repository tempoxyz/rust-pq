//! Small byte-manipulation helpers.

use alloc::vec::Vec;

/// The `i`-th `N`-byte block of `s`.
pub fn block<const N: usize>(s: &[u8], i: usize) -> [u8; N] {
    let mut out = [0u8; N];
    out.copy_from_slice(&s[i * N..i * N + N]);
    out
}

/// FIPS 205 Algorithm 2, `toInt`: big-endian bytes to integer (at most 8 bytes).
pub fn to_int(x: &[u8]) -> u64 {
    let mut total: u64 = 0;
    let mut i = 0;
    while i < x.len() {
        total = (total << 8) | (x[i] as u64);
        i += 1;
    }
    total
}

/// FIPS 205 Algorithm 4, `base_2^b`, for `b <= 16`.
///
/// The standard keeps `total` as an unbounded integer; only its low
/// `bits <= b + 7` bits are ever read, so a `u32` suffices.
pub fn base_2b(x: &[u8], b: u32, out_len: usize) -> Vec<u32> {
    let mut input: usize = 0;
    let mut bits: u32 = 0;
    let mut total: u32 = 0;
    let mut out: Vec<u32> = Vec::new();
    let mut i = 0;
    while i < out_len {
        while bits < b {
            total = (total << 8) | (x[input] as u32);
            input += 1;
            bits += 8;
        }
        bits -= b;
        out.push((total >> bits) & ((1u32 << b) - 1));
        i += 1;
    }
    out
}

/// Whether two byte strings are equal. Looks at every byte, wherever they
/// differ.
pub fn bytes_eq(x: &[u8], y: &[u8]) -> bool {
    if x.len() != y.len() {
        return false;
    }
    let mut diff: u8 = 0;
    let mut i = 0;
    while i < x.len() {
        diff |= x[i] ^ y[i];
        i += 1;
    }
    diff == 0
}

/// Runs `sign` twice, as run 0 and run 1, and returns its output only if both
/// runs produce the same bytes. The run index is the only input that tells the
/// two calls apart, so a fault model is any `sign` whose output depends on it.
pub(crate) fn compute_twice<F: Fn(u8) -> Vec<u8>>(sign: &F) -> Option<Vec<u8>> {
    let a = sign(0);
    let b = sign(1);
    if bytes_eq(&a, &b) {
        Some(a)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::compute_twice;
    use alloc::vec;
    use alloc::vec::Vec;
    use core::cell::RefCell;

    #[test]
    fn compute_twice_calls_run_0_then_run_1() {
        let runs = RefCell::new(Vec::new());
        let out = compute_twice(&|run: u8| {
            runs.borrow_mut().push(run);
            vec![1, 2, 3]
        });
        assert_eq!(out, Some(vec![1, 2, 3]));
        assert_eq!(*runs.borrow(), [0, 1]);
    }

    #[test]
    fn a_fault_in_either_run_releases_nothing() {
        for faulted in [0u8, 1] {
            let out = compute_twice(&|run: u8| {
                let mut sig = vec![0u8; 64];
                if run == faulted {
                    sig[40] ^= 1;
                }
                sig
            });
            assert_eq!(out, None);
        }
    }
}

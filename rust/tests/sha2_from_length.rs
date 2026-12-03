//! `sha256_from` / `sha512_from` with a large prefix length `pre`: the
//! length field must be the whole message length `pre + msg.len()` in bits,
//! modulo 2^64 for SHA-256 and exactly for SHA-512, on every target, with no
//! overflow panic. The reference pads by hand with 128-bit arithmetic and
//! uses only the public compression functions.

use slhdsa::{sha256, sha512};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn ref256(state: &[u32; 8], pre: usize, msg: &[u8]) -> [u8; 32] {
    let bits = ((pre as u128 + msg.len() as u128) * 8) as u64; // mod 2^64
    let mut p = msg.to_vec();
    p.push(0x80);
    while p.len() % 64 != 56 {
        p.push(0);
    }
    p.extend_from_slice(&bits.to_be_bytes());
    let mut st = *state;
    for o in (0..p.len()).step_by(64) {
        st = sha256::compress_portable(&st, &p, o);
    }
    sha256::digest(&st)
}

fn ref512(state: &[u64; 8], pre: usize, msg: &[u8]) -> [u8; 64] {
    let bits = (pre as u128 + msg.len() as u128) * 8;
    let mut p = msg.to_vec();
    p.push(0x80);
    while p.len() % 128 != 112 {
        p.push(0);
    }
    p.extend_from_slice(&bits.to_be_bytes());
    let mut st = *state;
    for o in (0..p.len()).step_by(128) {
        st = sha512::compress_portable(&st, &p, o);
    }
    sha512::digest(&st)
}

fn pres(block: usize) -> Vec<usize> {
    vec![0, block, 1 << 20, (u32::MAX as usize) & !(block - 1), usize::MAX & !(block - 1), (usize::MAX >> 1) & !(block - 1)]
}

#[test]
fn sha256_from_length_field() {
    let msg: Vec<u8> = (0..300u32).map(|i| (i * 7) as u8).collect();
    for pre in pres(64) {
        for len in [0usize, 5, 55, 56, 64, 100, 128, 200, 300] {
            let m = &msg[..len];
            let got = catch_unwind(AssertUnwindSafe(|| sha256::sha256_from(&sha256::H0, pre, m)));
            match got {
                Ok(d) => assert_eq!(d, ref256(&sha256::H0, pre, m), "sha256_from pre={pre:#x} len={len}"),
                Err(_) => panic!("sha256_from panicked at pre={pre:#x} len={len}"),
            }
        }
    }
}

#[test]
fn sha512_from_length_field() {
    let msg: Vec<u8> = (0..600u32).map(|i| (i * 13) as u8).collect();
    for pre in pres(128) {
        for len in [0usize, 5, 111, 112, 128, 200, 256, 400, 600] {
            let m = &msg[..len];
            let got = catch_unwind(AssertUnwindSafe(|| sha512::sha512_from(&sha512::H0, pre, m)));
            match got {
                Ok(d) => assert_eq!(d, ref512(&sha512::H0, pre, m), "sha512_from pre={pre:#x} len={len}"),
                Err(_) => panic!("sha512_from panicked at pre={pre:#x} len={len}"),
            }
        }
    }
}

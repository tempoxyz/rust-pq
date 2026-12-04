//! MGF1 (RFC 8017 B.2.1) as the crate implements it, for both hash functions,
//! and H_msg for each SHA-2 parameter set, compared with masks built from the
//! `sha2` crate.
//!
//! RFC 8017 B.2.1 step 1 bounds the mask length by 2^32 * hLen. Longer
//! requests panic with "mask too long" before any hashing; the check runs
//! each such call on its own thread and waits for that panic with a deadline,
//! which only bounds a call that starts producing the mask instead.

use sha2::{Digest, Sha256, Sha512};
use slhdsa::hash::{h_msg, mgf1_sha256, mgf1_sha512};
use slhdsa::params::Params;
use std::panic::catch_unwind;
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

type Mgf1 = fn(&[u8], usize) -> Vec<u8>;

const SEED: &[u8] = b"mgf1 seed of an arbitrary length";

/// MGF1 built from the `sha2` crate: the first `len` bytes of
/// `D(seed || 0) || D(seed || 1) || ...` with 4-byte big-endian counters.
fn mgf1_reference<D: Digest>(seed: &[u8], len: usize) -> Vec<u8> {
    let mut out = Vec::new();
    let mut counter = 0u32;
    while out.len() < len {
        let mut d = D::new();
        d.update(seed);
        d.update(counter.to_be_bytes());
        out.extend_from_slice(&d.finalize());
        counter += 1;
    }
    out.truncate(len);
    out
}

/// The lengths in `lens` for which `f` did not panic with "mask too long"
/// within the deadline. All calls run concurrently, one thread each.
fn not_rejected(f: Mgf1, lens: &[u64]) -> Vec<u64> {
    let (tx, rx) = mpsc::channel();
    for &len in lens {
        let tx = tx.clone();
        thread::spawn(move || {
            let message = catch_unwind(|| f(&[0x5a; 80], len as usize)).err().map(|e| {
                e.downcast_ref::<&str>()
                    .map(|s| s.to_string())
                    .or_else(|| e.downcast_ref::<String>().cloned())
                    .unwrap_or_default()
            });
            let _ = tx.send((len, message));
        });
    }
    drop(tx);
    let deadline = Instant::now() + Duration::from_secs(3);
    let mut rejected = Vec::new();
    while let Ok((len, message)) = rx.recv_timeout(deadline.saturating_duration_since(Instant::now())) {
        if message.is_some_and(|m| m.contains("mask too long")) {
            rejected.push(len);
        }
    }
    lens.iter().copied().filter(|len| !rejected.contains(len)).collect()
}

macro_rules! test_mgf1 {
    ($name:ident, $mgf1:path, $digest:ty, $hlen:expr) => {
        mod $name {
            use super::*;

            #[test]
            fn matches_reference_for_every_length_up_to_four_blocks() {
                for len in 0..=4 * $hlen + 1 {
                    assert_eq!($mgf1(SEED, len), mgf1_reference::<$digest>(SEED, len), "len {len}");
                }
            }

            #[test]
            #[cfg(target_pointer_width = "64")]
            fn rejects_masks_longer_than_2_pow_32_hlen() {
                let hlen = $hlen as u64;
                let max = hlen << 32;
                let lens = [max + 1, max + 2, max + hlen - 1, max + hlen, max + hlen + 1, 2 * max, usize::MAX as u64];
                assert_eq!(not_rejected($mgf1, &lens), [] as [u64; 0]);
            }
        }
    };
}

test_mgf1!(mgf1_sha256_tests, mgf1_sha256, Sha256, 32usize);
test_mgf1!(mgf1_sha512_tests, mgf1_sha512, Sha512, 64usize);

/// H_msg (FIPS 205 section 11.2) for the set `p`:
/// `MGF1-SHA-x(R || PK.seed || SHA-x(R || PK.seed || PK.root || M), m)`,
/// SHA-256 for n = 16 and SHA-512 otherwise, checked over message lengths
/// across several SHA-512 blocks.
fn h_msg_matches_reference<const N: usize>(p: &Params) {
    fn reference<D: Digest>(r: &[u8], pk_seed: &[u8], pk_root: &[u8], m: &[u8], len: usize) -> Vec<u8> {
        let inner = D::new().chain_update(r).chain_update(pk_seed).chain_update(pk_root).chain_update(m).finalize();
        let seed = [r, pk_seed, inner.as_slice()].concat();
        mgf1_reference::<D>(&seed, len)
    }
    let r: [u8; N] = core::array::from_fn(|i| i as u8);
    let pk_seed: [u8; N] = core::array::from_fn(|i| 0x40 + i as u8);
    let pk_root: [u8; N] = core::array::from_fn(|i| 0x80 + i as u8);
    let msg: Vec<u8> = (0..300u32).map(|i| (i * 7 + 1) as u8).collect();
    for len in 0..=msg.len() {
        let m = &msg[..len];
        let expected = if N == 16 {
            reference::<Sha256>(&r, &pk_seed, &pk_root, m, p.m)
        } else {
            reference::<Sha512>(&r, &pk_seed, &pk_root, m, p.m)
        };
        assert_eq!(h_msg::<N>(p, &r, &pk_seed, &pk_root, m), expected, "message length {len}");
    }
}

/// Stamps one `#[test]` per SHA-2 parameter set calling `$check::<N>(&PARAMS)`.
/// (The SHAKE sets do not use MGF1.)
macro_rules! test_sha2_parameter_sets {
    ($check:ident) => {
        mod $check {
            test_sha2_parameter_sets!(@sets $check: sha2_128s, sha2_128f, sha2_192s, sha2_192f, sha2_256s, sha2_256f);
        }
    };
    (@sets $check:ident: $($set:ident),*) => {
        $(
            #[test]
            fn $set() {
                super::$check::<{ slhdsa::$set::params::N }>(&slhdsa::$set::params::PARAMS);
            }
        )*
    };
}

test_sha2_parameter_sets!(h_msg_matches_reference);

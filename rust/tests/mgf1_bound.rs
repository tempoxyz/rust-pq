//! MGF1 (RFC 8017 B.2.1) as the crate implements it, for both hash functions,
//! and H_msg for each SHA-2 parameter set, compared with masks built from the
//! `sha2` crate.
//!
//! RFC 8017 B.2.1 step 1 bounds the mask length by 2^32 * hLen. Longer
//! requests panic immediately with `"mask too long"` before any hashing.

use proptest::prelude::*;
use sha2::{Digest, Sha256, Sha512};
use slhdsa::hash::{h_msg, mgf1_sha256, mgf1_sha512};
use slhdsa::params::Params;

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

macro_rules! test_mgf1 {
    ($name:ident, $mgf1:path, $digest:ty, $hlen:expr) => {
        mod $name {
            use super::*;

            #[cfg(target_pointer_width = "64")]
            const MAX_LEN: usize = ($hlen as usize) << 32;

            #[test]
            fn matches_reference_for_every_length_up_to_four_blocks() {
                for len in 0..=4 * $hlen + 1 {
                    assert_eq!($mgf1(SEED, len), mgf1_reference::<$digest>(SEED, len), "len {len}");
                }
            }

            #[test]
            #[cfg(target_pointer_width = "64")]
            #[should_panic(expected = "mask too long")]
            fn rejects_max_plus_one() {
                let _ = $mgf1(&[0x5a; 80], MAX_LEN + 1);
            }

            #[test]
            #[cfg(target_pointer_width = "64")]
            #[should_panic(expected = "mask too long")]
            fn rejects_max_plus_hlen() {
                let _ = $mgf1(&[0x5a; 80], MAX_LEN + $hlen);
            }

            #[test]
            #[cfg(target_pointer_width = "64")]
            #[should_panic(expected = "mask too long")]
            fn rejects_usize_max() {
                let _ = $mgf1(&[0x5a; 80], usize::MAX);
            }

            proptest! {
                #![proptest_config(ProptestConfig::with_cases(64))]

                #[test]
                fn arbitrary_seed_and_len_match_reference(
                    seed in prop::collection::vec(any::<u8>(), 0..=256),
                    len in 0usize..=300,
                ) {
                    prop_assert_eq!($mgf1(&seed, len), mgf1_reference::<$digest>(&seed, len));
                }
            }
        }
    };
}

test_mgf1!(mgf1_sha256_tests, mgf1_sha256, Sha256, 32usize);
test_mgf1!(mgf1_sha512_tests, mgf1_sha512, Sha512, 64usize);

fn h_msg_reference<D: Digest>(r: &[u8], pk_seed: &[u8], pk_root: &[u8], m: &[u8], len: usize) -> Vec<u8> {
    let inner = D::new()
        .chain_update(r)
        .chain_update(pk_seed)
        .chain_update(pk_root)
        .chain_update(m)
        .finalize();
    let seed = [r, pk_seed, inner.as_slice()].concat();
    mgf1_reference::<D>(&seed, len)
}

/// H_msg (FIPS 205 section 11.2) for the set `p`:
/// `MGF1-SHA-x(R || PK.seed || SHA-x(R || PK.seed || PK.root || M), m)`,
/// SHA-256 for n = 16 and SHA-512 otherwise, checked over message lengths
/// across several SHA-512 blocks.
fn h_msg_matches_reference<const N: usize>(p: &Params) {
    let r: [u8; N] = core::array::from_fn(|i| i as u8);
    let pk_seed: [u8; N] = core::array::from_fn(|i| 0x40 + i as u8);
    let pk_root: [u8; N] = core::array::from_fn(|i| 0x80 + i as u8);
    let msg: Vec<u8> = (0..300u32).map(|i| (i * 7 + 1) as u8).collect();
    for len in 0..=msg.len() {
        let m = &msg[..len];
        let expected = if N == 16 {
            h_msg_reference::<Sha256>(&r, &pk_seed, &pk_root, m, p.m)
        } else {
            h_msg_reference::<Sha512>(&r, &pk_seed, &pk_root, m, p.m)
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

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn h_msg_arbitrary_inputs_match_reference(
        r in prop::array::uniform32(any::<u8>()),
        pk_seed in prop::array::uniform32(any::<u8>()),
        pk_root in prop::array::uniform32(any::<u8>()),
        msg in prop::collection::vec(any::<u8>(), 0..=512),
    ) {
        let r16: [u8; 16] = r[..16].try_into().unwrap();
        let s16: [u8; 16] = pk_seed[..16].try_into().unwrap();
        let root16: [u8; 16] = pk_root[..16].try_into().unwrap();
        let p128 = &slhdsa::sha2_128f::params::PARAMS;
        prop_assert_eq!(
            h_msg::<16>(p128, &r16, &s16, &root16, &msg),
            h_msg_reference::<Sha256>(&r16, &s16, &root16, &msg, p128.m)
        );

        let r24: [u8; 24] = r[..24].try_into().unwrap();
        let s24: [u8; 24] = pk_seed[..24].try_into().unwrap();
        let root24: [u8; 24] = pk_root[..24].try_into().unwrap();
        let p192 = &slhdsa::sha2_192f::params::PARAMS;
        prop_assert_eq!(
            h_msg::<24>(p192, &r24, &s24, &root24, &msg),
            h_msg_reference::<Sha512>(&r24, &s24, &root24, &msg, p192.m)
        );

        let p256 = &slhdsa::sha2_256f::params::PARAMS;
        prop_assert_eq!(
            h_msg::<32>(p256, &r, &pk_seed, &pk_root, &msg),
            h_msg_reference::<Sha512>(&r, &pk_seed, &pk_root, &msg, p256.m)
        );
    }
}

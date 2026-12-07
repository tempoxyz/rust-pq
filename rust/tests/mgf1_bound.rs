//! MGF1 (RFC 8017 B.2.1) as the crate implements it, for both hash functions,
//! and `H_msg` for each SHA-2 parameter set, compared with masks built from the
//! `sha2` crate.
//!
//! RFC 8017 B.2.1 step 1 bounds the mask length by 2^32 * hLen. Longer
//! requests panic with "mask too long" before any hashing.
#![allow(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap,
    reason = "test and benchmark code: a panic is a failure report, and every input is fixed"
)]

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
            fn refuses_one_byte_past_the_bound() {
                let _ = $mgf1(&[0x5a; 80], MAX_LEN + 1);
            }

            #[test]
            #[cfg(target_pointer_width = "64")]
            #[should_panic(expected = "mask too long")]
            fn refuses_usize_max() {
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
    let inner = D::new().chain_update(r).chain_update(pk_seed).chain_update(pk_root).chain_update(m).finalize();
    let seed = [r, pk_seed, inner.as_slice()].concat();
    mgf1_reference::<D>(&seed, len)
}

/// For one SHA-2 parameter set: `H_msg` (FIPS 205 section 11.2),
/// `MGF1-SHA-x(R || PK.seed || SHA-x(R || PK.seed || PK.root || M), m)` with
/// SHA-256 for n = 16 and SHA-512 otherwise, equals the reference at any inputs.
macro_rules! test_h_msg {
    ($($set:ident => $digest:ty),+ $(,)?) => {$(
        mod $set {
            use super::*;

            const N: usize = slhdsa::$set::params::N;

            fn params() -> &'static Params {
                &slhdsa::$set::params::PARAMS
            }

            proptest! {
                #![proptest_config(ProptestConfig::with_cases(32))]

                #[test]
                fn h_msg_matches_reference(
                    r in any::<[u8; N]>(),
                    pk_seed in any::<[u8; N]>(),
                    pk_root in any::<[u8; N]>(),
                    msg in prop::collection::vec(any::<u8>(), 0..=400),
                ) {
                    prop_assert_eq!(
                        h_msg::<N>(params(), &r, &pk_seed, &pk_root, &msg),
                        h_msg_reference::<$digest>(&r, &pk_seed, &pk_root, &msg, params().m())
                    );
                }
            }
        }
    )+};
}

test_h_msg!(
    sha2_128s => Sha256,
    sha2_128f => Sha256,
    sha2_192s => Sha512,
    sha2_192f => Sha512,
    sha2_256s => Sha512,
    sha2_256f => Sha512,
);

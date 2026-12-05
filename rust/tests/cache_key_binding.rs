//! A `TopTreeCache` is bound to the whole signing key it was built from, not
//! only to its public half. A key that shares `PK.seed` and `PK.root` with the
//! cache's key but has another `SK.seed` is refused by `matches_key` and by
//! every method that fills or uses the cache. Cached signing with the cache's
//! own key equals uncached signing
//! byte for byte, and its top-layer XMSS signatures sign only roots built from
//! that key.
//!
//! Every check runs on all twelve parameter sets.
#![cfg(feature = "platform-sha2")]

use proptest::prelude::*;
use slhdsa::cache::{HashFamily, TopTreeCache};
use slhdsa::params::Params;

/// Stamps one `#[test]` per parameter set that calls `super::$check`.
/// The last argument is the number of messages each check signs (fewer for
/// the small-signature sets, whose signing is slower).
macro_rules! gen_test {
    ($check:ident, $set:ident, $family:ident, $rounds:expr) => {
        #[test]
        fn $set() {
            super::$check::<{ slhdsa::$set::params::N }>(
                HashFamily::$family,
                &slhdsa::$set::params::PARAMS,
                $rounds,
            );
        }
    };
}

/// Runs `$check` on all twelve parameter sets.
macro_rules! test_parameter_sets {
    ($check:ident) => {
        mod $check {
            use super::*;
            gen_test!($check, sha2_128s, Sha2, 2);
            gen_test!($check, sha2_128f, Sha2, 8);
            gen_test!($check, sha2_192s, Sha2, 2);
            gen_test!($check, sha2_192f, Sha2, 8);
            gen_test!($check, sha2_256s, Sha2, 2);
            gen_test!($check, sha2_256f, Sha2, 8);
            gen_test!($check, shake_128s, Shake, 2);
            gen_test!($check, shake_128f, Shake, 8);
            gen_test!($check, shake_192s, Shake, 2);
            gen_test!($check, shake_192f, Shake, 8);
            gen_test!($check, shake_256s, Shake, 2);
            gen_test!($check, shake_256f, Shake, 8);
        }
    };
}

// The uncached interface of the set's hash family.

fn keygen<const N: usize>(f: HashFamily, p: &Params, seeds: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let (mut sk, mut pk) = (vec![0u8; 4 * N], vec![0u8; 2 * N]);
    match f {
        HashFamily::Sha2 => slhdsa::api::keygen::<N>(p, seeds, &mut sk, &mut pk),
        HashFamily::Shake => slhdsa::shake::api::keygen::<N>(p, seeds, &mut sk, &mut pk),
    }
    (sk, pk)
}

fn sign<const N: usize>(f: HashFamily, p: &Params, m: &[u8], sk: &[u8], addrnd: &[u8; N]) -> Vec<u8> {
    match f {
        HashFamily::Sha2 => slhdsa::api::sign::<N>(p, m, CTX, sk, addrnd),
        HashFamily::Shake => slhdsa::shake::api::sign::<N>(p, m, CTX, sk, addrnd),
    }
    .unwrap()
}

fn sign_deterministic<const N: usize>(f: HashFamily, p: &Params, m: &[u8], sk: &[u8]) -> Vec<u8> {
    match f {
        HashFamily::Sha2 => slhdsa::api::sign_deterministic::<N>(p, m, CTX, sk),
        HashFamily::Shake => slhdsa::shake::api::sign_deterministic::<N>(p, m, CTX, sk),
    }
    .unwrap()
}

fn verify<const N: usize>(f: HashFamily, p: &Params, m: &[u8], sig: &[u8], pk: &[u8]) -> bool {
    match f {
        HashFamily::Sha2 => slhdsa::api::verify::<N>(p, m, sig, CTX, pk),
        HashFamily::Shake => slhdsa::shake::api::verify::<N>(p, m, sig, CTX, pk),
    }
}

const CTX: &[u8] = b"ctx";

/// A key pair, and a second signing key with the same `SK.prf`, `PK.seed` and
/// `PK.root` but another `SK.seed`.
fn keys<const N: usize>(f: HashFamily, p: &Params) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
    let seeds: Vec<u8> = (0..3 * N).map(|i| (i * 29 + 3) as u8).collect();
    let (sk, pk) = keygen::<N>(f, p, &seeds);
    let mut other = sk.clone();
    for b in other[..N].iter_mut() {
        *b ^= 0xa5;
    }
    (sk, pk, other)
}

fn new_cache<const N: usize>(f: HashFamily, p: &Params, sk: &[u8]) -> TopTreeCache<N> {
    TopTreeCache::<N>::new(f, p, sk).with_layer_d2_capacity(1 << p.hp)
}

fn message(i: u8) -> [u8; 33] {
    [i; 33]
}

/// `matches_key` accepts the cache's own key and refuses any change to its
/// `SK.seed`, `PK.seed` or `PK.root`, and any other length.
fn matches_key_binds_seed_and_public_key<const N: usize>(f: HashFamily, p: &Params, _rounds: u8) {
    let (sk, _, other) = keys::<N>(f, p);
    let c = new_cache::<N>(f, p, &sk);
    assert!(c.matches_key(&sk));
    assert!(!c.matches_key(&other));
    for pos in (0..N).chain(2 * N..4 * N) {
        for bit in [0x01u8, 0x80] {
            let mut k = sk.clone();
            k[pos] ^= bit;
            assert!(!c.matches_key(&k), "byte {pos}, bit {bit:#04x}");
        }
    }
    for len in [0, 4 * N - 1, 4 * N + 1] {
        let mut k = sk.clone();
        k.resize(len, 0);
        assert!(!c.matches_key(&k), "length {len}");
    }
}
test_parameter_sets!(matches_key_binds_seed_and_public_key);

/// Stamps one `#[should_panic(expected = "does not match the provided secret key")]`
/// test per cache method for each parameter set, without `catch_unwind`.
macro_rules! panic_tests_for_set {
    ($set:ident, $family:ident) => {
        mod $set {
            use super::*;
            const N: usize = slhdsa::$set::params::N;
            const F: HashFamily = HashFamily::$family;
            fn params() -> &'static Params {
                &slhdsa::$set::params::PARAMS
            }

            #[test]
            #[should_panic(expected = "does not match the provided secret key")]
            fn sign_refuses_other_sk_seed() {
                let p = params();
                let (sk, _, other) = keys::<N>(F, p);
                let c = new_cache::<N>(F, p, &sk);
                let _ = c.sign(p, &message(0), CTX, &other, &[0x3cu8; N]);
            }

            #[test]
            #[should_panic(expected = "does not match the provided secret key")]
            fn sign_deterministic_refuses_other_sk_seed() {
                let p = params();
                let (sk, _, other) = keys::<N>(F, p);
                let c = new_cache::<N>(F, p, &sk);
                let _ = c.sign_deterministic(p, &message(0), CTX, &other);
            }

            #[test]
            #[should_panic(expected = "does not match the provided secret key")]
            fn sign_mut_refuses_other_sk_seed() {
                let p = params();
                let (sk, _, other) = keys::<N>(F, p);
                let mut c = new_cache::<N>(F, p, &sk);
                let _ = c.sign_mut(p, &message(0), CTX, &other, &[0x3cu8; N]);
            }

            #[test]
            #[should_panic(expected = "does not match the provided secret key")]
            fn sign_deterministic_mut_refuses_other_sk_seed() {
                let p = params();
                let (sk, _, other) = keys::<N>(F, p);
                let mut c = new_cache::<N>(F, p, &sk);
                let _ = c.sign_deterministic_mut(p, &message(0), CTX, &other);
            }

            #[test]
            #[should_panic(expected = "does not match the provided secret key")]
            fn sign_internal_refuses_other_sk_seed() {
                let p = params();
                let (sk, _, other) = keys::<N>(F, p);
                let c = new_cache::<N>(F, p, &sk);
                let _ = c.sign_internal(p, &message(0), &other, &[0x3cu8; N]);
            }

            #[test]
            #[should_panic(expected = "does not match the provided secret key")]
            fn sign_internal_mut_refuses_other_sk_seed() {
                let p = params();
                let (sk, _, other) = keys::<N>(F, p);
                let mut c = new_cache::<N>(F, p, &sk);
                let _ = c.sign_internal_mut(p, &message(0), &other, &[0x3cu8; N]);
            }

            #[test]
            #[should_panic(expected = "does not match the provided secret key")]
            fn precompute_layer_d2_refuses_other_sk_seed() {
                let p = params();
                let (sk, _, other) = keys::<N>(F, p);
                let mut c = new_cache::<N>(F, p, &sk);
                c.precompute_layer_d2(p, &other);
            }
        }
    };
}

mod cache_methods_refuse_another_sk_seed {
    use super::*;
    panic_tests_for_set!(sha2_128s, Sha2);
    panic_tests_for_set!(sha2_128f, Sha2);
    panic_tests_for_set!(sha2_192s, Sha2);
    panic_tests_for_set!(sha2_192f, Sha2);
    panic_tests_for_set!(sha2_256s, Sha2);
    panic_tests_for_set!(sha2_256f, Sha2);
    panic_tests_for_set!(shake_128s, Shake);
    panic_tests_for_set!(shake_128f, Shake);
    panic_tests_for_set!(shake_192s, Shake);
    panic_tests_for_set!(shake_192f, Shake);
    panic_tests_for_set!(shake_256s, Shake);
    panic_tests_for_set!(shake_256f, Shake);
}

/// All four cached signing methods with the cache's own key give the uncached
/// signature byte for byte.
fn cached_signing_equals_uncached<const N: usize>(
    f: HashFamily,
    p: &Params,
    rounds: u8,
) {
    let (sk, pk, _) = keys::<N>(f, p);
    let mut c = new_cache::<N>(f, p, &sk);
    let addrnd = [0x3cu8; N];
    for i in 0..rounds {
        let m = message(i);
        let want = sign_deterministic::<N>(f, p, &m, &sk);
        assert_eq!(c.sign_deterministic(p, &m, CTX, &sk).unwrap(), want, "sign_deterministic, message {i}");
        assert_eq!(c.sign_deterministic_mut(p, &m, CTX, &sk).unwrap(), want, "sign_deterministic_mut, message {i}");
        assert!(verify::<N>(f, p, &m, &want, &pk));
        let want = sign::<N>(f, p, &m, &sk, &addrnd);
        assert_eq!(c.sign_mut(p, &m, CTX, &sk, &addrnd).unwrap(), want, "sign_mut, message {i}");
        assert_eq!(c.sign(p, &m, CTX, &sk, &addrnd).unwrap(), want, "sign, message {i}");
    }
}
test_parameter_sets!(cached_signing_equals_uncached);

/// A signature made with another `SK.seed` (same `SK.prf`, so the same
/// randomizer and tree indices) whose layer `d - 1` XMSS signature is replaced
/// by the one of a cached signature of the same message under the cache's key
/// does not verify under the cache's public key: the cached layer `d - 1`
/// signature signs the layer `d - 2` root of the cache's own key.
fn spliced_top_layer_signature_does_not_verify<const N: usize>(
    f: HashFamily,
    p: &Params,
    rounds: u8,
) {
    let (sk, pk, other) = keys::<N>(f, p);
    let mut c = new_cache::<N>(f, p, &sk);
    let xs = p.xmss_sig_bytes();
    for i in 0..rounds {
        let m = message(0x80 | i);
        let cached = c.sign_deterministic_mut(p, &m, CTX, &sk).unwrap();
        let mut spliced = sign_deterministic::<N>(f, p, &m, &other);
        let len = spliced.len();
        spliced[len - xs..].copy_from_slice(&cached[len - xs..]);
        assert!(!verify::<N>(f, p, &m, &spliced, &pk), "message {i}");
        assert!(verify::<N>(f, p, &m, &cached, &pk), "message {i}");
    }
}
test_parameter_sets!(spliced_top_layer_signature_does_not_verify);

fn prop_check_key_binding<const N: usize>(
    f: HashFamily,
    p: &Params,
    seeds: &[u8],
    msg: &[u8],
    flip_pos: usize,
    flip_mask: u8,
    bad_len: usize,
) -> Result<(), TestCaseError> {
    let (sk, pk) = keygen::<N>(f, p, seeds);
    let mut c = TopTreeCache::<N>::new(f, p, &sk);
    prop_assert!(c.matches_key(&sk));

    // Flipping any non-zero bit in SK.seed, PK.seed, or PK.root must be rejected.
    let bound_positions: Vec<usize> = (0..N).chain(2 * N..4 * N).collect();
    let pos = bound_positions[flip_pos % bound_positions.len()];
    let mut mutated = sk.clone();
    mutated[pos] ^= flip_mask;
    prop_assert!(!c.matches_key(&mutated));

    // Any wrong key length must be rejected.
    if bad_len != 4 * N {
        let mut wrong = sk.clone();
        wrong.resize(bad_len, 0);
        prop_assert!(!c.matches_key(&wrong));
    }

    // Cached signing matches uncached oracle byte for byte.
    let want = sign_deterministic::<N>(f, p, msg, &sk);
    let got = c.sign_deterministic_mut(p, msg, CTX, &sk).unwrap();
    prop_assert_eq!(&got, &want);
    prop_assert!(verify::<N>(f, p, msg, &got, &pk));
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(6))]

    #[test]
    fn key_binding_and_cached_parity_across_security_levels(
        seeds in prop::collection::vec(any::<u8>(), 96..=96),
        msg in prop::collection::vec(any::<u8>(), 0..=128),
        flip_pos in any::<usize>(),
        flip_mask in 1u8..=u8::MAX,
        bad_len in 0usize..=140,
    ) {
        prop_check_key_binding::<16>(
            HashFamily::Sha2,
            &slhdsa::sha2_128f::params::PARAMS,
            &seeds[..48],
            &msg,
            flip_pos,
            flip_mask,
            bad_len,
        )?;
        prop_check_key_binding::<24>(
            HashFamily::Sha2,
            &slhdsa::sha2_192f::params::PARAMS,
            &seeds[..72],
            &msg,
            flip_pos,
            flip_mask,
            bad_len,
        )?;
        prop_check_key_binding::<32>(
            HashFamily::Sha2,
            &slhdsa::sha2_256f::params::PARAMS,
            &seeds[..96],
            &msg,
            flip_pos,
            flip_mask,
            bad_len,
        )?;
        prop_check_key_binding::<16>(
            HashFamily::Shake,
            &slhdsa::shake_128f::params::PARAMS,
            &seeds[..48],
            &msg,
            flip_pos,
            flip_mask,
            bad_len,
        )?;
    }
}

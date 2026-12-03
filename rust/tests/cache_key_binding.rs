//! A `TopTreeCache` is bound to the whole secret key it was built from: a key
//! that shares only `PK.seed ‖ PK.root` (but has another `SK.seed`) is
//! rejected by `matches_key` and by every method that fills or uses the
//! cache, and cannot leave layer `d - 2` trees in it. After any such attempt,
//! cached signing with the genuine key equals uncached signing.
#![cfg(feature = "platform-sha2")]

use slhdsa::cache::{HashFamily, TopTreeCache};
use std::panic::{catch_unwind, AssertUnwindSafe};

macro_rules! binding_tests {
    ($($name:ident, $set:ident, $family:expr, $($api:ident)::+;)*) => {$(
        #[test]
        fn $name() {
            use slhdsa::$set::params::{N, PARAMS};
            use $($api)::+ as api;
            let seeds: Vec<u8> = (0..3 * N).map(|i| (i * 31 + 7) as u8).collect();
            let mut sk = [0u8; 4 * N];
            let mut pk = [0u8; 2 * N];
            api::keygen::<N>(&PARAMS, &seeds, &mut sk, &mut pk);
            // Same public half and SK.prf, different SK.seed.
            let mut other = sk;
            for b in other[..N].iter_mut() {
                *b ^= 0x5a;
            }
            let mut cache = TopTreeCache::<N>::new($family, &PARAMS, &sk).with_layer_d2_capacity(1 << PARAMS.hp);
            assert!(cache.matches_key(&sk), "genuine key rejected");
            assert!(!cache.matches_key(&other), "key with a different SK.seed accepted");

            let pre = catch_unwind(AssertUnwindSafe(|| cache.precompute_layer_d2(&PARAMS, &other)));
            assert!(pre.is_err(), "precompute_layer_d2 accepted a key with a different SK.seed");
            let mut cache = TopTreeCache::<N>::new($family, &PARAMS, &sk).with_layer_d2_capacity(1 << PARAMS.hp);
            for i in 0..4u8 {
                let m = [i; 40];
                let r = catch_unwind(AssertUnwindSafe(|| cache.sign_deterministic_mut(&PARAMS, &m, b"", &other)));
                assert!(r.is_err(), "sign_deterministic_mut accepted a key with a different SK.seed");
            }
            assert_eq!(cache.layer_d2_cached_trees(), 0, "foreign layer d-2 trees were cached");
            for i in 0..4u8 {
                let m = [i; 40];
                let want = api::sign_deterministic::<N>(&PARAMS, &m, b"", &sk).unwrap();
                assert_eq!(cache.sign_deterministic_mut(&PARAMS, &m, b"", &sk).unwrap(), want, "cached != uncached");
                assert_eq!(cache.sign_deterministic(&PARAMS, &m, b"", &sk).unwrap(), want, "cached != uncached");
            }
        }
    )*};
}

binding_tests! {
    sha2_128f, sha2_128f, HashFamily::Sha2, slhdsa::api;
    sha2_192f, sha2_192f, HashFamily::Sha2, slhdsa::api;
    shake_128f, shake_128f, HashFamily::Shake, slhdsa::shake::api;
    shake_256f, shake_256f, HashFamily::Shake, slhdsa::shake::api;
}

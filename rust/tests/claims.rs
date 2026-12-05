//! The claims of `slhdsa::claims` on fixed inputs, in whatever build the tests run in. Lean
//! proves them for every input of the default build; the fuzz target `claims` searches the
//! `parallel` build for inputs where one fails.
#![cfg(feature = "claims")]

use slhdsa::claims;

#[test]
fn compute_twice_releases_agreement() {
    let sig = vec![7u8; 64];
    assert!(claims::compute_twice_releases_agreement(&|_| sig.clone()));
    for faulted in [0u8, 1] {
        assert!(claims::compute_twice_releases_agreement(&|run: u8| {
            let mut out = sig.clone();
            if run == faulted {
                out[40] ^= 1;
            }
            out
        }));
    }
    assert!(claims::compute_twice_releases_agreement(&|run: u8| vec![0; 63 + run as usize]));
}

macro_rules! set_claims {
    ($($name:ident),*) => {$(
        #[test]
        fn $name() {
            use slhdsa::$name::params::{N, SEED_BYTES, SK_BYTES};
            let seeds = [3u8; SEED_BYTES];
            let addrnd = [9u8; N];
            // Short and segmented messages, the longest context and one too long.
            for (m, ctx) in [(&[][..], &[][..]), (&[5u8; 1100][..], &[1u8; 255][..]), (&b"m"[..], &[2u8; 256][..])] {
                assert!(claims::$name::complete(&seeds, m, ctx, &addrnd));
                assert!(claims::$name::sign_checked_is_sign(m, ctx, &[4u8; SK_BYTES], &addrnd));
            }
        }
    )*};
}

set_claims!(sha2_128f, sha2_192f, sha2_256f, shake_128f, shake_192f, shake_256f);

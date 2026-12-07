//! The generic verifiers (`slh::slh_verify`, `slh::slh_verify_internal` and their
//! SHAKE counterparts) take the public key as a slice: any length other than
//! `2 * N` bytes is refused, never panicked on, and never verifies.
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

macro_rules! pk_length_tests {
    ($($name:ident, $m:ident, $generic:path;)*) => {$(
        mod $name {
            use super::*;
            use std::sync::LazyLock;
            use $generic as g;
            use slhdsa::$m as s;
            use s::params::{N, PARAMS, PK_BYTES, SEED_BYTES, SK_BYTES};

            /// A key and signatures over a short and a long message (the long one
            /// takes the streaming path when `simd` is on).
            struct Fixture {
                pk: [u8; PK_BYTES],
                short: Vec<u8>,
                long: Vec<u8>,
                internal: Vec<u8>,
            }

            const LONG: [u8; 1500] = [0x6b; 1500];

            static FIXTURE: LazyLock<Fixture> = LazyLock::new(|| {
                let mut sk = [0u8; SK_BYTES];
                let mut pk = [0u8; PK_BYTES];
                s::keygen(&[0x42; SEED_BYTES], &mut sk, &mut pk);
                let addrnd = [9u8; N];
                Fixture {
                    pk,
                    short: s::slh_sign(b"m", b"ctx", &sk, &addrnd).expect("|ctx| <= 255"),
                    long: s::slh_sign(&LONG, b"ctx", &sk, &addrnd).expect("|ctx| <= 255"),
                    internal: s::slh_sign_internal(b"m", &sk, &addrnd),
                }
            });

            #[test]
            fn the_right_length_verifies() {
                let f = &*FIXTURE;
                assert!(g::slh_verify::<N>(&PARAMS, b"m", &f.short, b"ctx", &f.pk));
                assert!(g::slh_verify::<N>(&PARAMS, &LONG, &f.long, b"ctx", &f.pk));
                assert!(g::slh_verify_internal::<N>(&PARAMS, b"m", &f.internal, &f.pk));
            }

            /// The exact boundary: one byte short, one byte long, empty and doubled.
            #[test]
            fn boundary_lengths_are_refused() {
                let f = &*FIXTURE;
                for len in [0, PK_BYTES - 1, PK_BYTES + 1, 2 * PK_BYTES] {
                    let mut pk = f.pk.to_vec();
                    pk.resize(len, 0);
                    assert!(!g::slh_verify::<N>(&PARAMS, b"m", &f.short, b"ctx", &pk), "len {len}");
                    assert!(!g::slh_verify::<N>(&PARAMS, &LONG, &f.long, b"ctx", &pk), "len {len}");
                    assert!(!g::slh_verify_internal::<N>(&PARAMS, b"m", &f.internal, &pk), "len {len}");
                }
            }

            proptest! {
                #![proptest_config(ProptestConfig::with_cases(24))]

                /// A key of any other length, truncated or padded with any bytes
                /// after the real one, is refused.
                #[test]
                fn other_lengths_are_refused(len in 0..4 * N, fill in any::<u8>()) {
                    prop_assume!(len != PK_BYTES);
                    let f = &*FIXTURE;
                    let mut pk = f.pk.to_vec();
                    pk.resize(len, fill);
                    prop_assert!(!g::slh_verify::<N>(&PARAMS, b"m", &f.short, b"ctx", &pk));
                    prop_assert!(!g::slh_verify::<N>(&PARAMS, &LONG, &f.long, b"ctx", &pk));
                    prop_assert!(!g::slh_verify_internal::<N>(&PARAMS, b"m", &f.internal, &pk));
                }
            }
        }
    )*};
}

pk_length_tests! {
    sha2_128f, sha2_128f, slhdsa::slh;
    sha2_192f, sha2_192f, slhdsa::slh;
    sha2_256f, sha2_256f, slhdsa::slh;
    shake_128f, shake_128f, slhdsa::shake::slh;
    shake_192f, shake_192f, slhdsa::shake::slh;
    shake_256f, shake_256f, slhdsa::shake::slh;
}

//! Bytes from outside reach the verified crate only through checks: keys and
//! signatures parse only at their exact lengths, contexts over 255 bytes are
//! refused, and a seed or randomizer of the wrong length panics (as documented)
//! before any hashing. All twelve parameter sets.

use std::panic::catch_unwind;

macro_rules! test_parameter_sets {
    ($($name:ident: $ty:ident, $n:expr;)*) => {$(
        mod $name {
            use slh_dsa::{$ty, Signature, SigningKey, VerifyingKey};
            use super::catch_unwind;
            use signature::Keypair;
            const N: usize = $n;

            fn key() -> SigningKey<$ty> {
                SigningKey::<$ty>::slh_keygen_internal(&[1; N], &[2; N], &[3; N])
            }

            #[test]
            fn parse_rejects_wrong_lengths() {
                let sk = key();
                let sk_bytes = sk.to_bytes();
                let vk_bytes = sk.verifying_key().to_bytes();
                let sig = sk.try_sign_with_context(b"m", b"", None).unwrap();
                let sig_bytes = sig.to_bytes();
                assert!(SigningKey::<$ty>::try_from(&sk_bytes[..]).is_ok());
                assert!(VerifyingKey::<$ty>::try_from(&vk_bytes[..]).is_ok());
                assert!(Signature::<$ty>::try_from(&sig_bytes[..]).is_ok());
                for (bytes, kind) in [(&sk_bytes[..], 0), (&vk_bytes[..], 1), (&sig_bytes[..], 2)] {
                    let mut long = bytes.to_vec();
                    long.push(0);
                    for bad in [&bytes[..0], &bytes[..1], &bytes[..N], &bytes[..bytes.len() - 1], &long[..]] {
                        match kind {
                            0 => assert!(SigningKey::<$ty>::try_from(bad).is_err()),
                            1 => assert!(VerifyingKey::<$ty>::try_from(bad).is_err()),
                            _ => assert!(Signature::<$ty>::try_from(bad).is_err()),
                        }
                    }
                }
            }

            #[test]
            fn long_contexts_are_refused() {
                let sk = key();
                let vk = sk.verifying_key();
                let sig = sk.try_sign_with_context(b"m", b"", None).unwrap();
                let ctx = [0u8; 256];
                assert!(sk.try_sign_with_context(b"m", &ctx, None).is_err());
                assert!(sk.try_sign_with_context(b"m", &ctx, Some(&[4; N])).is_err());
                // The context is tested first: a long context with a short randomizer is an error, not a panic.
                assert!(sk.try_sign_with_context(b"m", &ctx, Some(&[4; 1])).is_err());
                assert!(vk.try_verify_with_context(b"m", &ctx, &sig).is_err());
                assert!(vk.try_verify_with_context(b"m", b"", &sig).is_ok());
            }

            #[test]
            fn wrong_seed_and_randomizer_lengths_panic() {
                let sk = key();
                for len in [0, 1, N - 1, N + 1] {
                    let r = vec![4u8; len];
                    assert!(catch_unwind(|| sk.try_sign_with_context(b"m", b"", Some(&r))).is_err());
                    assert!(catch_unwind(|| sk.slh_sign_internal(&[b"m"], Some(&r))).is_err());
                    assert!(catch_unwind(|| SigningKey::<$ty>::slh_keygen_internal(&r, &[2; N], &[3; N])).is_err());
                    assert!(catch_unwind(|| SigningKey::<$ty>::slh_keygen_internal(&[1; N], &r, &[3; N])).is_err());
                    assert!(catch_unwind(|| SigningKey::<$ty>::slh_keygen_internal(&[1; N], &[2; N], &r)).is_err());
                }
            }
        }
    )*};
}

test_parameter_sets! {
    sha2_128s: Sha2_128s, 16;
    sha2_128f: Sha2_128f, 16;
    sha2_192s: Sha2_192s, 24;
    sha2_192f: Sha2_192f, 24;
    sha2_256s: Sha2_256s, 32;
    sha2_256f: Sha2_256f, 32;
    shake_128s: Shake128s, 16;
    shake_128f: Shake128f, 16;
    shake_192s: Shake192s, 24;
    shake_192f: Shake192f, 24;
    shake_256s: Shake256s, 32;
    shake_256f: Shake256f, 32;
}

//! The byte entry points that are public without `hazmat` (the per-set modules,
//! their encodings and the batch verifier) refuse wrong lengths and long
//! contexts, for all twelve parameter sets.

macro_rules! test_parameter_sets {
    ($($m:ident: $batch:ident, $batch_all:ident;)*) => {$(
        mod $m {
            use slhdsa::$m as s;
            use s::params::{N, PK_BYTES, SIG_BYTES, SK_BYTES};

            fn wrong(len: usize) -> [usize; 5] {
                [0, 1, N, len - 1, len + 1]
            }

            fn key() -> ([u8; SK_BYTES], [u8; PK_BYTES]) {
                s::slh_keygen_internal(&[1; N], &[2; N], &[3; N])
            }

            #[test]
            fn verify_rejects_wrong_signature_lengths() {
                let (sk, pk) = key();
                let sig = s::sign_deterministic(b"m", b"", &sk).unwrap();
                assert!(s::verify(b"m", &sig, b"", &pk));
                for len in wrong(SIG_BYTES) {
                    let mut bad = sig.clone();
                    bad.resize(len, 0);
                    assert!(!s::verify(b"m", &bad, b"", &pk));
                    assert!(!s::slh_verify(b"m", &bad, b"", &pk));
                    assert!(!s::slh_verify_internal(b"\0\0m", &bad, &pk));
                    assert!(!s::signature_len_ok(&bad));
                }
            }

            #[test]
            fn long_contexts_are_refused() {
                let (sk, pk) = key();
                let sig = s::sign_deterministic(b"m", b"", &sk).unwrap();
                let ctx = [0u8; 256];
                assert!(s::sign(b"m", &ctx, &sk, &[4; N]).is_none());
                assert!(s::sign_deterministic(b"m", &ctx, &sk).is_none());
                assert!(s::slh_sign(b"m", &ctx, &sk, &[4; N]).is_none());
                assert!(!s::verify(b"m", &sig, &ctx, &pk));
                assert!(!s::slh_verify(b"m", &sig, &ctx, &pk));
            }

            #[test]
            fn decoders_reject_wrong_lengths() {
                let (sk, pk) = key();
                assert_eq!(s::secret_key_from(&sk), Some(sk));
                assert_eq!(s::public_key_from(&pk), Some(pk));
                for len in wrong(SK_BYTES) {
                    assert!(s::secret_key_from(&vec![0; len]).is_none());
                }
                for len in wrong(PK_BYTES) {
                    assert!(s::public_key_from(&vec![0; len]).is_none());
                }
                let mut der = [0u8; s::params::PKCS8_BYTES];
                s::pkcs8_encode(&sk, &mut der);
                let spki = s::spki_encode(&pk);
                let mut out = [0u8; SK_BYTES];
                assert!(s::pkcs8_decode(&der, &mut out) && out == sk);
                assert_eq!(s::spki_decode(&spki), Some(pk));
                for cut in [0, 1, der.len() - 1] {
                    assert!(!s::pkcs8_decode(&der[..cut], &mut [0; SK_BYTES]));
                }
                for cut in [0, 1, spki.len() - 1] {
                    assert!(s::spki_decode(&spki[..cut]).is_none());
                }
                let mut long = der.to_vec();
                long.push(0);
                assert!(!s::pkcs8_decode(&long, &mut [0; SK_BYTES]));
                let mut long = spki.to_vec();
                long.push(0);
                assert!(s::spki_decode(&long).is_none());
            }

            #[cfg(feature = "parallel")]
            #[test]
            fn batch_verifier_rejects_bad_items() {
                use slhdsa::batch_api::VerifyItem;
                let (sk, pk) = key();
                let sig = s::sign_deterministic(b"m", b"", &sk).unwrap();
                let good = VerifyItem::new(b"m", &sig, b"", &pk);
                assert!(slhdsa::batch_api::$batch_all(&[good, good]));
                let mut bad_items = Vec::new();
                let pks: Vec<Vec<u8>> = wrong(PK_BYTES).iter().map(|&l| { let mut p = pk.to_vec(); p.resize(l, 0); p }).collect();
                let sigs: Vec<Vec<u8>> = wrong(SIG_BYTES).iter().map(|&l| { let mut x = sig.clone(); x.resize(l, 0); x }).collect();
                let ctx = [0u8; 256];
                for p in &pks { bad_items.push(VerifyItem::new(b"m", &sig, b"", p)); }
                for x in &sigs { bad_items.push(VerifyItem::new(b"m", x, b"", &pk)); }
                bad_items.push(VerifyItem::new(b"m", &sig, &ctx, &pk));
                for bad in &bad_items {
                    let items = [good, *bad, good];
                    assert_eq!(slhdsa::batch_api::$batch(&items), [true, false, true]);
                    assert!(!slhdsa::batch_api::$batch(&items[1..2])[0]);
                    assert!(!slhdsa::batch_api::$batch_all(&items));
                    assert!(!slhdsa::batch_api::$batch_all(&items[1..2]));
                }
            }
        }
    )*};
}

test_parameter_sets! {
    sha2_128s: verify_sha2_128s, verify_all_sha2_128s;
    sha2_128f: verify_sha2_128f, verify_all_sha2_128f;
    sha2_192s: verify_sha2_192s, verify_all_sha2_192s;
    sha2_192f: verify_sha2_192f, verify_all_sha2_192f;
    sha2_256s: verify_sha2_256s, verify_all_sha2_256s;
    sha2_256f: verify_sha2_256f, verify_all_sha2_256f;
    shake_128s: verify_shake_128s, verify_all_shake_128s;
    shake_128f: verify_shake_128f, verify_all_shake_128f;
    shake_192s: verify_shake_192s, verify_all_shake_192s;
    shake_192f: verify_shake_192f, verify_all_shake_192f;
    shake_256s: verify_shake_256s, verify_all_shake_256s;
    shake_256f: verify_shake_256f, verify_all_shake_256f;
}

//! The NIST ACVP signature-verification vectors of all twelve SLH-DSA sets
//! (six SHA-2 and six SHAKE, pure external interface), HashSLH-DSA prehash
//! verification tests, and rejection of altered inputs.

use serde_json::Value;

fn vectors(family: &str, set: &str) -> Value {
    let path = format!("{}/../vectors/slh-dsa-{}-{}.json", env!("CARGO_MANIFEST_DIR"), family, set);
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

fn h(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap()).unwrap()
}

macro_rules! set {
    ($name:ident, $family:literal, $set:literal) => {
        mod $name {
            use super::{h, vectors};
            #[cfg(target_arch = "x86_64")]
            use slhdsa_verify::PreHash;
            #[cfg(target_arch = "x86_64")]
            use slhdsa_verify::$name::{hash_slh_verify, hash_slh_verify_prehashed};
            use slhdsa_verify::$name::{verify, PK_BYTES, SIG_BYTES};

            #[test]
            fn sigver() {
                let v = vectors($family, $set);
                let (mut pass, mut fail) = (0, 0);
                for g in v["sigVer"].as_array().unwrap() {
                    if g["signatureInterface"] == "internal" {
                        continue;
                    }
                    for t in g["tests"].as_array().unwrap() {
                        let pk: [u8; PK_BYTES] = h(&t["pk"]).try_into().unwrap();
                        let (msg, sig, ctx) = (h(&t["message"]), h(&t["signature"]), h(&t["context"]));
                        let expected = t["testPassed"].as_bool().unwrap();
                        assert_eq!(verify(&msg, &sig, &ctx, &pk), expected, "{}-{} tcId {} ({})", $family, $set, t["tcId"], t["reason"]);
                        if !expected {
                            fail += 1;
                            continue;
                        }
                        pass += 1;
                        assert_eq!(sig.len(), SIG_BYTES);
                        // A valid case stops verifying when any one input changes.
                        let mut other = sig.clone();
                        for pos in [0, PK_BYTES / 2, SIG_BYTES / 2, SIG_BYTES - 1] {
                            other[pos] ^= 1;
                            assert!(!verify(&msg, &other, &ctx, &pk));
                            other[pos] ^= 1;
                        }
                        assert!(!verify(&msg, &sig[..SIG_BYTES - 1], &ctx, &pk));
                        let mut longer = sig.clone();
                        longer.push(0);
                        assert!(!verify(&msg, &longer, &ctx, &pk));
                        let mut key = pk;
                        key[PK_BYTES - 1] ^= 1;
                        assert!(!verify(&msg, &sig, &ctx, &key));
                        let mut message = msg.clone();
                        message.push(0);
                        assert!(!verify(&message, &sig, &ctx, &pk));
                        let mut context = ctx.clone();
                        context.push(0);
                        assert!(!verify(&msg, &sig, &context, &pk));
                        assert!(!verify(&msg, &sig, &[0; 256], &pk));
                    }
                }
                assert!(pass > 0 && fail > 0, "{} passing and {} failing cases", pass, fail);
            }

            #[cfg(target_arch = "x86_64")]
            #[test]
            fn prehash_sigver() {
                let v = vectors($family, $set);
                let t = v["sigVer"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .filter(|g| g["signatureInterface"] != "internal")
                    .flat_map(|g| g["tests"].as_array().unwrap().iter())
                    .find(|t| t["testPassed"].as_bool() == Some(true))
                    .expect("at least one passing pure sigVer vector");
                let pk: [u8; PK_BYTES] = h(&t["pk"]).try_into().unwrap();
                let (vmsg, sig, vctx) = (h(&t["message"]), h(&t["signature"]), h(&t["context"]));
                assert!(verify(&vmsg, &sig, &vctx, &pk));
                // Valid pure signature must not verify under HashSLH-DSA (domain separation).
                for ph in [PreHash::Sha256, PreHash::Sha512, PreHash::Shake128, PreHash::Shake256] {
                    assert!(!hash_slh_verify(&vmsg, &sig, &vctx, ph, &pk));
                    assert!(!hash_slh_verify(&vmsg, &sig, &[0u8; 256], ph, &pk));
                    assert!(!hash_slh_verify(&vmsg, &sig[..SIG_BYTES - 1], &vctx, ph, &pk));
                    let digest = ph.hash(&vmsg);
                    assert!(!hash_slh_verify_prehashed(&digest, &sig, &vctx, ph, &pk));
                    assert!(!hash_slh_verify_prehashed(&digest[..digest.len() - 1], &sig, &vctx, ph, &pk));
                    assert!(!hash_slh_verify_prehashed(&digest, &sig, &[0u8; 256], ph, &pk));
                }
                // Generate one HashSLH-DSA signature via slhdsa::prehash and verify through slhdsa_verify.
                let seeds = [0x42u8; slhdsa::sets::$name::params::SEED_BYTES];
                let mut sk = [0u8; slhdsa::sets::$name::params::SK_BYTES];
                let mut gpk = [0u8; PK_BYTES];
                slhdsa::sets::$name::keygen(&seeds, &mut sk, &mut gpk);
                let msg = b"hash-slh-dsa verify check";
                let ctx = b"ctx";
                let ph = PreHash::Sha256;
                let ph_sig = slhdsa::prehash::$name::hash_slh_sign_deterministic(msg, ctx, ph, &sk)
                    .expect("valid context");
                assert!(hash_slh_verify(msg, &ph_sig, ctx, ph, &gpk));
                let digest = ph.hash(msg);
                assert!(hash_slh_verify_prehashed(&digest, &ph_sig, ctx, ph, &gpk));
                // Domain separation and tampering checks.
                assert!(!verify(msg, &ph_sig, ctx, &gpk));
                assert!(!hash_slh_verify(msg, &ph_sig, ctx, PreHash::Sha512, &gpk));
                assert!(!hash_slh_verify(b"other", &ph_sig, ctx, ph, &gpk));
                assert!(!hash_slh_verify(msg, &ph_sig, b"bad", ph, &gpk));
                let mut bad_pk = gpk;
                bad_pk[0] ^= 1;
                assert!(!hash_slh_verify(msg, &ph_sig, ctx, ph, &bad_pk));
                let mut bad_sig = ph_sig.clone();
                bad_sig[0] ^= 1;
                assert!(!hash_slh_verify(msg, &bad_sig, ctx, ph, &gpk));
                let mut bad_digest = digest.clone();
                bad_digest[0] ^= 1;
                assert!(!hash_slh_verify_prehashed(&bad_digest, &ph_sig, ctx, ph, &gpk));
            }
        }
    };
}

set!(sha2_128s, "sha2", "128s");
set!(sha2_128f, "sha2", "128f");
set!(sha2_192s, "sha2", "192s");
set!(sha2_192f, "sha2", "192f");
set!(sha2_256s, "sha2", "256s");
set!(sha2_256f, "sha2", "256f");

set!(shake_128s, "shake", "128s");
set!(shake_128f, "shake", "128f");
set!(shake_192s, "shake", "192s");
set!(shake_192f, "shake", "192f");
set!(shake_256s, "shake", "256s");
set!(shake_256f, "shake", "256f");

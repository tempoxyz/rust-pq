//! Key generation on the Metal backend, for all twelve parameter sets: for every ACVP keyGen
//! case, the typed `keygen_internal` and `keygen` and the generic `MetalSigner::keygen` /
//! `shake_keygen` all give the expected private and public keys.

use serde_json::Value;
use slhdsa_metal::MetalSigner;
use std::sync::OnceLock;

fn shared_gpu() -> &'static MetalSigner {
    static GPU: OnceLock<MetalSigner> = OnceLock::new();
    GPU.get_or_init(|| MetalSigner::new().expect("failed to initialize Metal GPU signer"))
}

fn vectors(set: &str) -> Value {
    let path = format!("{}/../vectors/slh-dsa-{}.json", env!("CARGO_MANIFEST_DIR"), set);
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

fn h(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap()).unwrap()
}

/// Stamps one `#[test]` per parameter set, in a module named after the check, whose body is the
/// check (a macro) for that set's module and its generic key-generation method.
macro_rules! test_parameter_sets {
    ($check:ident) => {
        mod $check {
            #[test]
            fn sha2_128s() {
                $check!(sha2_128s, keygen);
            }
            #[test]
            fn sha2_128f() {
                $check!(sha2_128f, keygen);
            }
            #[test]
            fn sha2_192s() {
                $check!(sha2_192s, keygen);
            }
            #[test]
            fn sha2_192f() {
                $check!(sha2_192f, keygen);
            }
            #[test]
            fn sha2_256s() {
                $check!(sha2_256s, keygen);
            }
            #[test]
            fn sha2_256f() {
                $check!(sha2_256f, keygen);
            }
            #[test]
            fn shake_128s() {
                $check!(shake_128s, shake_keygen);
            }
            #[test]
            fn shake_128f() {
                $check!(shake_128f, shake_keygen);
            }
            #[test]
            fn shake_192s() {
                $check!(shake_192s, shake_keygen);
            }
            #[test]
            fn shake_192f() {
                $check!(shake_192f, shake_keygen);
            }
            #[test]
            fn shake_256s() {
                $check!(shake_256s, shake_keygen);
            }
            #[test]
            fn shake_256f() {
                $check!(shake_256f, shake_keygen);
            }
        }
    };
}

macro_rules! keygen_paths_agree {
    ($set:ident, $keygen:ident) => {{
        use slhdsa_metal::$set as m;
        use m::params::{N, PARAMS, PK_BYTES, SEED_BYTES, SK_BYTES};
        let gpu = crate::shared_gpu();
        let v = crate::vectors(&stringify!($set).replace('_', "-"));
        let mut cases = 0;
        for g in v["keyGen"].as_array().unwrap() {
            for t in g["tests"].as_array().unwrap() {
                let sk_seed: [u8; N] = crate::h(&t["skSeed"]).try_into().unwrap();
                let sk_prf: [u8; N] = crate::h(&t["skPrf"]).try_into().unwrap();
                let pk_seed: [u8; N] = crate::h(&t["pkSeed"]).try_into().unwrap();
                let want_sk: [u8; SK_BYTES] = crate::h(&t["sk"]).try_into().unwrap();
                let want_pk: [u8; PK_BYTES] = crate::h(&t["pk"]).try_into().unwrap();
                let seeds: [u8; SEED_BYTES] = [sk_seed, sk_prf, pk_seed].concat().try_into().unwrap();

                let (sk, pk) = m::keygen_internal(gpu, &sk_seed, &sk_prf, &pk_seed).unwrap();
                assert_eq!((sk, pk), (want_sk, want_pk), "tcId {}", t["tcId"]);

                let (mut sk, mut pk) = ([0u8; SK_BYTES], [0u8; PK_BYTES]);
                m::keygen(gpu, &seeds, &mut sk, &mut pk).unwrap();
                assert_eq!((sk, pk), (want_sk, want_pk), "tcId {}", t["tcId"]);

                let (mut sk, mut pk) = ([0u8; SK_BYTES], [0u8; PK_BYTES]);
                gpu.$keygen::<N>(&PARAMS, &seeds, &mut sk, &mut pk).unwrap();
                assert_eq!((sk, pk), (want_sk, want_pk), "tcId {}", t["tcId"]);
                cases += 1;
            }
        }
        assert_eq!(cases, 10);
    }};
}
test_parameter_sets!(keygen_paths_agree);

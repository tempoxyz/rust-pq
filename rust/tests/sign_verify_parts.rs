//! The pure signing and verifying functions of every parameter set, for a whole message and for
//! a message given in parts.
//!
//! For each of the twelve sets: `sign` and `slh_sign` agree for the same randomness, and
//! `sign_deterministic` is `slh_sign` with `PK.seed` as the randomness; the signatures verify,
//! and a shortened or changed message, another context, or a context longer than 255 bytes is
//! refused. `slh_sign_parts` and `slh_verify_parts` treat the parts as their concatenation: the
//! ACVP sigGen and sigVer cases (external interface) give the expected answer with the message
//! cut into parts, and a generated message gives the same signature as `slh_sign` and is accepted
//! at every cut point. `prf_msg_parts` and `h_msg_parts` equal `prf_msg` and `h_msg` on the
//! concatenation around every hash-block boundary.

use serde_json::Value;

/// Stamps one `#[test]` per parameter set, in a module named after the check, whose body is the
/// check (a macro) for that set's module and, for SHAKE, its family.
macro_rules! test_parameter_sets {
    ($check:ident) => {
        mod $check {
            #[test]
            fn sha2_128s() {
                $check!(sha2_128s);
            }
            #[test]
            fn sha2_128f() {
                $check!(sha2_128f);
            }
            #[test]
            fn sha2_192s() {
                $check!(sha2_192s);
            }
            #[test]
            fn sha2_192f() {
                $check!(sha2_192f);
            }
            #[test]
            fn sha2_256s() {
                $check!(sha2_256s);
            }
            #[test]
            fn sha2_256f() {
                $check!(sha2_256f);
            }
            #[test]
            fn shake_128s() {
                $check!(shake_128s, shake);
            }
            #[test]
            fn shake_128f() {
                $check!(shake_128f, shake);
            }
            #[test]
            fn shake_192s() {
                $check!(shake_192s, shake);
            }
            #[test]
            fn shake_192f() {
                $check!(shake_192f, shake);
            }
            #[test]
            fn shake_256s() {
                $check!(shake_256s, shake);
            }
            #[test]
            fn shake_256f() {
                $check!(shake_256f, shake);
            }
        }
    };
}

const CTX: &[u8] = b"context";
const MSG_LEN: usize = 1000;

fn message() -> Vec<u8> {
    (0..MSG_LEN).map(|i| (i.wrapping_mul(7) ^ (i >> 8)) as u8).collect()
}

fn vectors(set: &str) -> Value {
    let path = format!("{}/../vectors/slh-dsa-{}.json", env!("CARGO_MANIFEST_DIR"), set);
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

fn h(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap()).unwrap()
}

/// `m` cut into an empty part, its first third, its second third, an empty part, and the rest.
fn thirds(m: &[u8]) -> [&[u8]; 5] {
    let (a, b) = (m.len() / 3, 2 * m.len() / 3);
    [&m[..0], &m[..a], &m[a..b], &m[b..b], &m[b..]]
}

macro_rules! sign_and_verify_agree {
    ($set:ident $(, $family:ident)?) => {{
        use slhdsa::$set as s;
        use s::params::{N, PK_BYTES, SEED_BYTES, SK_BYTES};
        let seeds: [u8; SEED_BYTES] = core::array::from_fn(|i| (i as u8).wrapping_mul(0x9d) ^ 0x3c);
        let (mut sk, mut pk) = ([0u8; SK_BYTES], [0u8; PK_BYTES]);
        s::keygen(&seeds, &mut sk, &mut pk);
        let addrnd: [u8; N] = core::array::from_fn(|i| (i as u8) ^ 0xa5);
        let pk_seed: [u8; N] = pk[..N].try_into().unwrap();
        let msg = crate::message();
        let ctx = crate::CTX;

        let hedged = s::sign(&msg, ctx, &sk, &addrnd).unwrap();
        assert!(s::slh_sign(&msg, ctx, &sk, &addrnd).unwrap() == hedged);
        let det = s::sign_deterministic(&msg, ctx, &sk).unwrap();
        assert!(s::slh_sign(&msg, ctx, &sk, &pk_seed).unwrap() == det);
        assert!(det != hedged);
        for sig in [&hedged, &det] {
            assert!(s::verify(&msg, sig, ctx, &pk));
            assert!(s::slh_verify(&msg, sig, ctx, &pk));
            assert!(!s::verify(&msg[..msg.len() - 1], sig, ctx, &pk));
            assert!(!s::verify(&msg, sig, b"other", &pk));
            assert!(!s::verify(&msg, sig, b"", &pk));
            let mut changed = msg.clone();
            changed[500] ^= 1;
            assert!(!s::verify(&changed, sig, ctx, &pk));
            assert!(!s::slh_verify(&changed, sig, ctx, &pk));
        }
        assert!(s::sign(&msg, &[0; 256], &sk, &addrnd).is_none());
        assert!(s::sign_deterministic(&msg, &[0; 256], &sk).is_none());
        assert!(!s::verify(&msg, &hedged, &[0; 256], &pk));
    }};
}
test_parameter_sets!(sign_and_verify_agree);

macro_rules! parts_match_acvp {
    ($set:ident $(, $family:ident)?) => {{
        use slhdsa::$set as s;
        use s::params::{N, PARAMS};
        let v = crate::vectors(&stringify!($set).replace('_', "-"));
        let mut cases = 0;
        for g in v["sigGen"].as_array().unwrap() {
            if g["signatureInterface"] != "external" {
                continue;
            }
            let det = g["deterministic"].as_bool().unwrap();
            for t in g["tests"].as_array().unwrap() {
                let sk = crate::h(&t["sk"]);
                let rnd: [u8; N] =
                    if det { sk[2 * N..3 * N].try_into().unwrap() } else { crate::h(&t["additionalRandomness"]).try_into().unwrap() };
                let msg = crate::h(&t["message"]);
                let ctx = crate::h(&t["context"]);
                let sig = slhdsa::$($family::)?slh::slh_sign_parts::<N>(&PARAMS, &crate::thirds(&msg), &ctx, &sk, &rnd).unwrap();
                assert!(sig == crate::h(&t["signature"]), "tcId {}", t["tcId"]);
                cases += 1;
            }
        }
        for g in v["sigVer"].as_array().unwrap() {
            if g["signatureInterface"] != "external" {
                continue;
            }
            for t in g["tests"].as_array().unwrap() {
                let (pk, msg, sig, ctx) = (crate::h(&t["pk"]), crate::h(&t["message"]), crate::h(&t["signature"]), crate::h(&t["context"]));
                let ok = slhdsa::$($family::)?slh::slh_verify_parts::<N>(&PARAMS, &crate::thirds(&msg), &sig, &ctx, &pk);
                assert_eq!(ok, t["testPassed"].as_bool().unwrap(), "tcId {}", t["tcId"]);
                cases += 1;
            }
        }
        assert_eq!(cases, 28);
    }};
}
test_parameter_sets!(parts_match_acvp);

macro_rules! parts_match_whole_message {
    ($set:ident $(, $family:ident)?) => {{
        use slhdsa::$set as s;
        use s::params::{N, PARAMS, PK_BYTES, SEED_BYTES, SK_BYTES};
        use slhdsa::$($family::)?slh::{slh_sign_parts, slh_verify_parts};
        let seeds: [u8; SEED_BYTES] = core::array::from_fn(|i| (i as u8).wrapping_mul(0x9d) ^ 0x3c);
        let (mut sk, mut pk) = ([0u8; SK_BYTES], [0u8; PK_BYTES]);
        s::keygen(&seeds, &mut sk, &mut pk);
        let addrnd: [u8; N] = core::array::from_fn(|i| (i as u8) ^ 0xa5);
        let msg = crate::message();
        let ctx = crate::CTX;
        let whole = s::slh_sign(&msg, ctx, &sk, &addrnd).unwrap();

        // Empty parts, parts ending inside and exactly at 64- and 128-byte blocks, one byte at
        // a time across the first blocks.
        let mut bytes: Vec<&[u8]> = msg[..300].chunks(1).collect();
        bytes.push(&msg[300..]);
        let cuts: [&[&[u8]]; 4] = [
            &[&msg[..0], &msg[..63], &msg[63..129], &msg[129..129], &msg[129..700], &msg[700..]],
            &[&msg[..64], &msg[64..128], &msg[128..256], &msg[256..], &[]],
            &[],
            &bytes,
        ];
        for parts in cuts {
            if parts.is_empty() {
                // No parts: the empty message.
                let empty = s::slh_sign(&[], ctx, &sk, &addrnd).unwrap();
                assert!(slh_sign_parts::<N>(&PARAMS, &[], ctx, &sk, &addrnd).unwrap() == empty);
                assert!(slh_verify_parts::<N>(&PARAMS, &[], &empty, ctx, &pk));
                continue;
            }
            assert!(slh_sign_parts::<N>(&PARAMS, parts, ctx, &sk, &addrnd).unwrap() == whole);
            assert!(slh_verify_parts::<N>(&PARAMS, parts, &whole, ctx, &pk));
        }
        for cut in 0..=msg.len() {
            assert!(slh_verify_parts::<N>(&PARAMS, &[&msg[..cut], &msg[cut..]], &whole, ctx, &pk), "cut at {cut}");
        }
        // Refused: a shortened message, a byte repeated at a cut, a changed byte, another
        // context, a context longer than 255 bytes, a signature of the wrong length.
        assert!(!slh_verify_parts::<N>(&PARAMS, &[&msg[..msg.len() - 1]], &whole, ctx, &pk));
        assert!(!slh_verify_parts::<N>(&PARAMS, &[&msg[..500], &msg[499..]], &whole, ctx, &pk));
        let mut changed = msg.clone();
        changed[64] ^= 1;
        assert!(!slh_verify_parts::<N>(&PARAMS, &[&changed[..64], &changed[64..]], &whole, ctx, &pk));
        assert!(!slh_verify_parts::<N>(&PARAMS, &[&msg[..]], &whole, b"other", &pk));
        assert!(!slh_verify_parts::<N>(&PARAMS, &[&msg[..]], &whole, &[0; 256], &pk));
        assert!(!slh_verify_parts::<N>(&PARAMS, &[&msg[..]], &whole[..whole.len() - 1], ctx, &pk));
        assert!(slh_sign_parts::<N>(&PARAMS, &[&msg[..]], &[0; 256], &sk, &addrnd).is_none());
    }};
}
test_parameter_sets!(parts_match_whole_message);

/// `prf_msg_parts` and `h_msg_parts` (SHA-2 sets) against `prf_msg` and `h_msg` on
/// `0 || |ctx| || ctx || M`, with `M` cut in two at every point of its first 300 bytes and its
/// length running across the first blocks.
#[test]
fn sha2_prf_msg_parts_and_h_msg_parts_match_whole_message() {
    use slhdsa::hash::{h_msg, h_msg_parts, prf_msg, prf_msg_parts};
    use slhdsa::params::{Params, SHA2_128F, SHA2_128S, SHA2_192F, SHA2_192S, SHA2_256F, SHA2_256S};
    fn check<const N: usize>(p: &Params) {
        let data: Vec<u8> = (0..700u32).map(|i| (i * 31 + 7) as u8).collect();
        let k: [u8; N] = data[0..N].try_into().unwrap();
        let o: [u8; N] = data[N..2 * N].try_into().unwrap();
        let s: [u8; N] = data[2 * N..3 * N].try_into().unwrap();
        let m = &data[3 * N..3 * N + 300];
        for ctx in [&b""[..], CTX, &[0x33; 255]] {
            let domain = [0, ctx.len() as u8];
            for len in [0, 1, 63, 64, 65, 127, 128, 129, 300] {
                let mp = [&domain[..], ctx, &m[..len]].concat();
                let want_r = prf_msg::<N>(&k, &o, &mp);
                let want_d = h_msg::<N>(p, &want_r, &s, &o, &mp);
                for cut in 0..=len {
                    let parts: [&[u8]; 3] = [&m[..cut], &[], &m[cut..len]];
                    assert_eq!(prf_msg_parts::<N>(&k, &o, &domain, ctx, &parts), want_r, "n = {N}, len {len}, cut {cut}");
                    assert_eq!(h_msg_parts::<N>(p, &want_r, &s, &o, &domain, ctx, &parts), want_d, "n = {N}, len {len}, cut {cut}");
                }
            }
        }
    }
    check::<16>(&SHA2_128S);
    check::<16>(&SHA2_128F);
    check::<24>(&SHA2_192S);
    check::<24>(&SHA2_192F);
    check::<32>(&SHA2_256S);
    check::<32>(&SHA2_256F);
}

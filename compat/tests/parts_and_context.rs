//! Signing and verifying a message given in parts, and with a context string, through the
//! RustCrypto interface, for all twelve parameter sets.
//!
//! A message given in parts is the concatenation of its parts: `multipart_sign` gives the same
//! signature as `sign` on the concatenation, whatever the cut points (empty parts, parts that
//! end inside or exactly at a hash block, one byte at a time), and `multipart_verify` accepts
//! the signature at every cut point. Randomized multipart signing draws the same randomizer as
//! randomized signing of the joined message. These tests cover the multipart path, which loops
//! over the parts in this crate, outside the code translated to Lean. A signature made with a context verifies with that context
//! only, and a context longer than 255 bytes is refused.

mod common;

use common::TestRng;
use hybrid_array::typenum::Unsigned;
use slh_dsa::signature::{MultipartSigner, MultipartVerifier, RandomizedMultipartSigner, RandomizedSigner, Signer, Verifier};
use slh_dsa::{ParameterSet, Signature, SigningKey, SigningKeyLen};

/// Stamps one `#[test]` per parameter set, in a module named after the check, that calls the
/// check for that set's type.
macro_rules! test_parameter_sets {
    ($check:ident) => {
        mod $check {
            #[test]
            fn sha2_128s() {
                super::$check::<slh_dsa::Sha2_128s>()
            }
            #[test]
            fn sha2_128f() {
                super::$check::<slh_dsa::Sha2_128f>()
            }
            #[test]
            fn sha2_192s() {
                super::$check::<slh_dsa::Sha2_192s>()
            }
            #[test]
            fn sha2_192f() {
                super::$check::<slh_dsa::Sha2_192f>()
            }
            #[test]
            fn sha2_256s() {
                super::$check::<slh_dsa::Sha2_256s>()
            }
            #[test]
            fn sha2_256f() {
                super::$check::<slh_dsa::Sha2_256f>()
            }
            #[test]
            fn shake_128s() {
                super::$check::<slh_dsa::Shake128s>()
            }
            #[test]
            fn shake_128f() {
                super::$check::<slh_dsa::Shake128f>()
            }
            #[test]
            fn shake_192s() {
                super::$check::<slh_dsa::Shake192s>()
            }
            #[test]
            fn shake_192f() {
                super::$check::<slh_dsa::Shake192f>()
            }
            #[test]
            fn shake_256s() {
                super::$check::<slh_dsa::Shake256s>()
            }
            #[test]
            fn shake_256f() {
                super::$check::<slh_dsa::Shake256f>()
            }
        }
    };
}

const MSG_LEN: usize = 1000;
const CTX: &[u8] = b"context";

fn message() -> Vec<u8> {
    (0..MSG_LEN).map(|i| (i.wrapping_mul(7) ^ (i >> 8)) as u8).collect()
}

/// A key from fixed seeds.
fn key<P: ParameterSet>() -> SigningKey<P> {
    let n = <P as SigningKeyLen>::SkLen::USIZE / 4;
    let seeds: Vec<u8> = (0..3 * n).map(|i| (i as u8).wrapping_mul(0x9d) ^ 0x3c).collect();
    SigningKey::<P>::slh_keygen_internal(&seeds[..n], &seeds[n..2 * n], &seeds[2 * n..])
}

fn multipart_sign_matches_sign<P: ParameterSet>() {
    let key = key::<P>();
    let vk = key.as_ref();
    let msg = message();
    let whole = key.sign(&msg);
    assert!(vk.verify(&msg, &whole).is_ok());

    // Empty parts, and parts ending inside and exactly at 64- and 128-byte blocks.
    let cuts: [&[&[u8]]; 3] = [
        &[&msg[..0], &msg[..63], &msg[63..129], &msg[129..129], &msg[129..700], &msg[700..]],
        &[&msg[..64], &msg[64..128], &msg[128..256], &msg[256..], &[]],
        &[&[], &[], &msg[..]],
    ];
    for parts in cuts {
        assert!(key.multipart_sign(parts) == whole);
    }
    // One byte at a time, across the first blocks.
    let mut parts: Vec<&[u8]> = msg[..300].chunks(1).collect();
    parts.push(&msg[300..]);
    assert!(key.multipart_sign(&parts) == whole);

    // The hedged path draws the same randomizer from the same source.
    let hedged = key.sign_with_rng(&mut TestRng(7), &msg);
    assert!(key.multipart_sign_with_rng(&mut TestRng(7), &[&msg[..1], &msg[1..500], &[], &msg[500..]]) == hedged);
    assert!(hedged != whole);
    assert!(vk.verify(&msg, &hedged).is_ok());
}
test_parameter_sets!(multipart_sign_matches_sign);

fn multipart_verify_accepts_every_cut<P: ParameterSet>() {
    let key = key::<P>();
    let vk = key.as_ref();
    let msg = message();
    let sig = key.sign(&msg);
    for cut in 0..=MSG_LEN {
        assert!(vk.multipart_verify(&[&msg[..cut], &msg[cut..]], &sig).is_ok(), "cut at {cut}");
    }
    for cut in (0..MSG_LEN).step_by(37) {
        let mid = (cut + 129).min(MSG_LEN);
        assert!(vk.multipart_verify(&[&msg[..cut], &[], &msg[cut..mid], &msg[mid..]], &sig).is_ok(), "cut at {cut}");
    }
}
test_parameter_sets!(multipart_verify_accepts_every_cut);

fn multipart_verify_rejects_other_messages<P: ParameterSet>() {
    let key = key::<P>();
    let vk = key.as_ref();
    let msg = message();
    let sig = key.sign(&msg);
    // Shortened, lengthened, and one byte repeated at a cut.
    assert!(vk.multipart_verify(&[&msg[..MSG_LEN - 1]], &sig).is_err());
    assert!(vk.multipart_verify(&[&msg[..], &[0]], &sig).is_err());
    assert!(vk.multipart_verify(&[&msg[..500], &msg[499..]], &sig).is_err());
    assert!(vk.verify(&msg[1..], &sig).is_err());
    // One byte of the message changed, at the start, at a block edge and at the end.
    for at in [0, 63, 64, 127, 128, MSG_LEN - 1] {
        let mut changed = msg.clone();
        changed[at] ^= 1;
        assert!(vk.multipart_verify(&[&changed[..at], &changed[at..]], &sig).is_err(), "changed at {at}");
    }
    // One byte of the signature changed.
    let mut bytes = sig.to_bytes();
    let last = bytes.len() - 1;
    for at in [0, last / 2, last] {
        bytes[at] ^= 1;
        let changed = Signature::<P>::try_from(&bytes[..]).unwrap();
        assert!(vk.multipart_verify(&[&msg[..]], &changed).is_err(), "signature changed at {at}");
        bytes[at] ^= 1;
    }
}
test_parameter_sets!(multipart_verify_rejects_other_messages);

fn context_round_trip<P: ParameterSet>() {
    let key = key::<P>();
    let vk = key.as_ref();
    let msg = message();
    let sig = key.try_sign_with_context(&msg, CTX, None).unwrap();
    assert!(vk.try_verify_with_context(&msg, CTX, &sig).is_ok());
    assert!(vk.try_verify_with_context(&msg, b"contexT", &sig).is_err());
    assert!(vk.try_verify_with_context(&msg, b"", &sig).is_err());
    assert!(vk.verify(&msg, &sig).is_err());
    assert!(vk.try_verify_with_context(&msg[..MSG_LEN - 1], CTX, &sig).is_err());
    // The empty context is the one `sign` uses.
    let plain = key.try_sign_with_context(&msg, b"", None).unwrap();
    assert!(plain == key.sign(&msg));
    // A context of 255 bytes is the longest accepted.
    let long = [0x5a; 255];
    let sig = key.try_sign_with_context(&msg[..10], &long, None).unwrap();
    assert!(vk.try_verify_with_context(&msg[..10], &long, &sig).is_ok());
    let too_long = [0x5a; 256];
    assert!(key.try_sign_with_context(&msg[..10], &too_long, None).is_err());
    assert!(vk.try_verify_with_context(&msg[..10], &too_long, &sig).is_err());
}
test_parameter_sets!(context_round_trip);

/// A one-byte part, between empty parts, at every multiple of n: verify over the whole
/// message, sign and randomized sign over the first two SHA-512 blocks (256 bytes), against the
/// same operations on the joined message.
fn one_byte_part_at_every_n_boundary<P: ParameterSet>() {
    let key = key::<P>();
    let vk = key.as_ref();
    let n = <P as SigningKeyLen>::SkLen::USIZE / 4;
    let msg = message();
    let whole = key.sign(&msg);
    let hedged = key.sign_with_rng(&mut TestRng(11), &msg);
    let split = |k: usize| -> [&[u8]; 5] { [&msg[..k], &[], &msg[k..k + 1], &[], &msg[k + 1..]] };
    for k in (0..MSG_LEN).step_by(n) {
        assert!(vk.multipart_verify(&split(k), &whole).is_ok(), "verify, one-byte part at {k}");
    }
    for k in (0..=256).step_by(n) {
        assert!(key.multipart_sign(&split(k)) == whole, "sign, one-byte part at {k}");
        assert!(key.multipart_sign_with_rng(&mut TestRng(11), &split(k)) == hedged, "randomized sign, one-byte part at {k}");
    }
}
test_parameter_sets!(one_byte_part_at_every_n_boundary);

//! Misuse resistance of the public interface: wrong lengths are refused, not
//! panicked on; private keys are checked on import; typed keys keep the
//! parameter sets apart.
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

use slhdsa::params::{SHA2_128F, SHA2_128S};
use slhdsa::{adapter, sha2_128f, sha2_128s, shake_128f};

const SEEDS: [u8; 48] = [7; 48];

#[test]
fn typed_keys_sign_and_verify() {
    let (sk, vk) = sha2_128f::SigningKey::generate(&SEEDS);
    let sig = sk.sign_deterministic(b"msg", b"ctx").unwrap();
    assert!(vk.verify(b"msg", &sig, b"ctx"));
    assert!(!vk.verify(b"msg", &sig, b"other"));
    let hedged = sk.sign(b"msg", b"", &[1; 16]).unwrap();
    assert!(vk.verify(b"msg", &hedged, b""));
    assert!(sk.sign_deterministic(b"msg", &[0; 256]).is_none());

    let mut sk_arr = [0u8; 64];
    let mut pk_arr = [0u8; 32];
    sha2_128f::keygen(&SEEDS, &mut sk_arr, &mut pk_arr);
    assert_eq!(sk.as_bytes(), &sk_arr);
    assert_eq!(vk.as_bytes(), &pk_arr);
    assert_eq!(sk.verifying_key().as_bytes(), &pk_arr);
}

#[test]
fn signing_key_import_checks_the_root() {
    let (sk, _) = sha2_128s::SigningKey::generate(&SEEDS);
    let back = sha2_128s::SigningKey::from_bytes(sk.as_bytes()).expect("well-formed key");
    assert!(back.ct_eq(&sk));

    // SK.prf (bytes 16..32) does not enter PK.root.
    for i in [0, 15, 32, 47, 48, 63] {
        let mut bad = *sk.as_bytes();
        bad[i] ^= 0x80;
        assert!(sha2_128s::SigningKey::from_bytes(&bad).is_none(), "byte {i}");
    }
    assert!(sha2_128s::SigningKey::from_bytes(&sk.as_bytes()[..63]).is_none());

    assert!(sha2_128f::SigningKey::from_bytes(sk.as_bytes()).is_none());
    assert!(shake_128f::SigningKey::from_bytes(sk.as_bytes()).is_none());
}

#[test]
fn verifying_key_lengths() {
    assert!(sha2_128s::VerifyingKey::from_bytes(&[0; 31]).is_none());
    assert!(sha2_128s::VerifyingKey::from_bytes(&[0; 33]).is_none());
    assert!(sha2_128s::VerifyingKey::from_bytes(&[0; 32]).is_some());
}

#[test]
fn adapter_refuses_wrong_lengths_without_panicking() {
    let mut sk = [0u8; 64];
    let mut pk = [0u8; 32];
    assert!(adapter::keygen_into::<16>(&SHA2_128F, &SEEDS, &mut sk, &mut pk));
    let mut sig = vec![0u8; SHA2_128F.sig_bytes()];

    assert!(!adapter::sign_into::<16>(&SHA2_128F, b"m", b"", &sk, Some(&[0; 15]), &mut sig));
    assert!(!adapter::sign_into::<16>(&SHA2_128F, b"m", b"", &sk, Some(&[0; 17]), &mut sig));
    assert!(sig.iter().all(|&b| b == 0), "nothing written");
    assert!(!adapter::sign_into::<16>(&SHA2_128F, b"m", b"", &sk[..63], None, &mut sig));
    assert!(!adapter::sign_into::<16>(&SHA2_128F, b"m", b"", &sk, None, &mut sig[1..]));
    assert!(!adapter::sign_into::<24>(&SHA2_128F, b"m", b"", &sk, None, &mut sig));
    assert!(adapter::sign_into::<16>(&SHA2_128F, b"m", b"", &sk, Some(&[9; 16]), &mut sig));
    assert!(adapter::verify::<16>(&SHA2_128F, b"m", &sig, b"", &pk));
    assert!(!adapter::verify::<16>(&SHA2_128F, b"m", &sig, b"", &pk[..31]));
    assert!(!adapter::verify::<16>(&SHA2_128S, b"m", &sig, b"", &pk));

    let mut sk2 = [0u8; 64];
    let mut pk2 = [0u8; 32];
    assert!(!adapter::keygen_into::<16>(&SHA2_128F, &SEEDS[..47], &mut sk2, &mut pk2));
    assert!(!adapter::keygen_into::<16>(&SHA2_128F, &SEEDS, &mut sk2[..63], &mut pk2));
    assert_eq!(sk2, [0; 64]);

    let mut out = [0u8; 10];
    assert!(!adapter::der_encode_into(&[1, 2], &pk, &mut out));
}

#[test]
fn byte_comparison_needs_equal_lengths() {
    assert!(!adapter::bytes_equal(b"abc", b"abcd"));
    assert!(!adapter::bytes_equal(b"abcd", b"abc"));
    assert!(adapter::bytes_equal(b"abc", b"abc"));
    assert!(!slhdsa::encoding::secret_keys_equal(&[1, 2], &[1, 2, 3]));
}

#[test]
fn checked_import_through_the_adapter() {
    let mut sk = [0u8; 64];
    let mut pk = [0u8; 32];
    assert!(adapter::keygen_into::<16>(&SHA2_128F, &SEEDS, &mut sk, &mut pk));
    let mut sk2 = [0u8; 64];
    let mut pk2 = [0u8; 32];
    assert!(adapter::signing_key_from_checked::<16>(&SHA2_128F, &sk, &mut sk2, &mut pk2));
    assert_eq!((sk2, pk2), (sk, pk));
    let mut bad = sk;
    bad[63] ^= 1;
    let mut sk3 = [0u8; 64];
    assert!(!adapter::signing_key_from_checked::<16>(&SHA2_128F, &bad, &mut sk3, &mut pk2));
    assert_eq!(sk3, [0; 64]);
    assert!(adapter::signing_key_from::<16>(&bad, &mut sk3, &mut pk2));
}

#[test]
fn signing_keys_implement_zeroize_on_drop() {
    fn assert_zod<T: zeroize::ZeroizeOnDrop>() {}
    assert_zod::<slhdsa::sets::sha2_128s::SigningKey>();
    assert_zod::<slhdsa::sets::sha2_128f::SigningKey>();
    assert_zod::<slhdsa::sets::sha2_192s::SigningKey>();
    assert_zod::<slhdsa::sets::sha2_192f::SigningKey>();
    assert_zod::<slhdsa::sets::sha2_256s::SigningKey>();
    assert_zod::<slhdsa::sets::sha2_256f::SigningKey>();
    assert_zod::<slhdsa::sets::shake_128s::SigningKey>();
    assert_zod::<slhdsa::sets::shake_128f::SigningKey>();
    assert_zod::<slhdsa::sets::shake_192s::SigningKey>();
    assert_zod::<slhdsa::sets::shake_192f::SigningKey>();
    assert_zod::<slhdsa::sets::shake_256s::SigningKey>();
    assert_zod::<slhdsa::sets::shake_256f::SigningKey>();

    let (sk, _) = slhdsa::sets::sha2_128f::SigningKey::generate(&[0xA5u8; 48]);
    assert_ne!(sk.as_bytes(), &[0u8; 64]);
    drop(sk);
}

#[test]
fn adapter_join_concatenates_parts() {
    assert_eq!(adapter::join(&[]), Vec::<u8>::new());
    assert_eq!(adapter::join(&[b"hello", b"", b" ", b"world"]), b"hello world");
}

#[test]
fn parameter_set_trait_matches_constants() {
    use slhdsa::params::ParameterSet;
    fn check<P: ParameterSet>() {
        assert_eq!(P::PARAMS.n(), P::N);
        assert_eq!(P::PARAMS.pk_bytes(), P::PK_BYTES);
        assert_eq!(P::PARAMS.sk_bytes(), P::SK_BYTES);
        assert_eq!(P::PARAMS.seed_bytes(), P::SEED_BYTES);
        assert_eq!(P::PARAMS.sig_bytes(), P::SIG_BYTES);
    }
    check::<slhdsa::sets::sha2_128s::Set>();
    check::<slhdsa::sets::sha2_128f::Set>();
    check::<slhdsa::sets::sha2_192s::Set>();
    check::<slhdsa::sets::sha2_192f::Set>();
    check::<slhdsa::sets::sha2_256s::Set>();
    check::<slhdsa::sets::sha2_256f::Set>();
    check::<slhdsa::sets::shake_128s::Set>();
    check::<slhdsa::sets::shake_128f::Set>();
    check::<slhdsa::sets::shake_192s::Set>();
    check::<slhdsa::sets::shake_192f::Set>();
    check::<slhdsa::sets::shake_256s::Set>();
    check::<slhdsa::sets::shake_256f::Set>();
}

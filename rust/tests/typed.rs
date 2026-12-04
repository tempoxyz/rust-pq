//! The typed interface over all twelve parameter sets: lengths are checked
//! once, when bytes are parsed, and a value of a key or signature type always
//! has its set's length. Known answers for these types are in `acvp.rs`.

use proptest::prelude::*;
use slhdsa::{LengthError, ParameterSet, Signature, SigningKey, VerifyingKey};

/// A signing key whose seeds are the bytes `0, 1, 2, …`.
fn signing_key<P: ParameterSet>() -> SigningKey<P> {
    let bytes: Vec<u8> = (0..P::SK_BYTES).map(|i| i as u8).collect();
    let k = SigningKey::<P>::try_from(&bytes[..]).unwrap();
    SigningKey::from_seeds(k.sk_seed(), k.sk_prf(), k.pk_seed())
}

/// Lengths around `len` that are not `len`.
fn wrong_lengths(len: usize, n: usize) -> [usize; 6] {
    [0, 1, n, len - 1, len + 1, 2 * len]
}

fn sign_and_verify<P: ParameterSet>() {
    let sk = signing_key::<P>();
    let vk = sk.verifying_key();
    assert_eq!(vk.pk_seed(), sk.pk_seed());
    assert_eq!(vk.pk_root(), sk.pk_root());

    let sig = sk.sign_deterministic(b"message", b"context").unwrap();
    assert!(vk.verify(b"message", &sig, b"context"));
    assert!(!vk.verify(b"messagf", &sig, b"context"));
    assert!(!vk.verify(b"message", &sig, b"contexu"));
    // The deterministic variant is the hedged signer with PK.seed as its randomness.
    assert_eq!(sk.sign(b"message", b"context", sk.pk_seed()).unwrap(), sig);

    let hedged = sk.sign(b"message", b"context", sk.sk_prf()).unwrap();
    assert!(vk.verify(b"message", &hedged, b"context"));
    assert_ne!(hedged, sig);

    let internal = sk.sign_internal(b"message", sk.pk_seed());
    assert!(vk.verify_internal(b"message", &internal));
    assert!(!vk.verify_internal(b"message", &sig));

    // A context string over 255 bytes is refused by signing and verification.
    assert!(sk.sign_deterministic(b"message", &[0; 256]).is_none());
    assert!(sk.sign(b"message", &[0; 256], sk.pk_seed()).is_none());
    assert!(!vk.verify(b"message", &sig, &[0; 256]));

    // The parts of a signature: R, then FORS, then one XMSS signature per layer.
    let bytes = sig.as_bytes();
    assert_eq!(bytes.len(), P::SIG_BYTES);
    let fors = sig.fors_signature();
    assert_eq!(fors.len(), P::K as usize * (1 + P::A as usize) * P::N);
    let mut joined = sig.randomizer().as_ref().to_vec();
    joined.extend_from_slice(fors);
    for layer in 0..P::D {
        let x = sig.xmss_signature(layer).unwrap();
        assert_eq!(x.len(), (P::LEN + P::HP as usize) * P::N);
        joined.extend_from_slice(x);
    }
    assert!(sig.xmss_signature(P::D).is_none());
    assert!(joined == bytes);

    // A flipped bit anywhere is rejected.
    for pos in [0, P::N, P::N + fors.len(), P::SIG_BYTES - 1] {
        let mut b = bytes.to_vec();
        b[pos] ^= 1;
        assert!(!vk.verify(b"message", &Signature::try_from(&b[..]).unwrap(), b"context"));
    }
}

fn encodings_round_trip<P: ParameterSet>() {
    let sk = signing_key::<P>();
    assert_eq!(sk.as_bytes().len(), P::SK_BYTES);
    assert_eq!(SigningKey::<P>::try_from(sk.as_bytes()).unwrap(), sk);
    assert_eq!(SigningKey::<P>::from_bytes(&sk.to_bytes()), sk);

    let vk = sk.verifying_key();
    assert_eq!(vk.as_bytes().len(), P::PK_BYTES);
    assert_eq!(VerifyingKey::<P>::try_from(vk.as_bytes()).unwrap(), vk);
    assert_eq!(VerifyingKey::<P>::from_bytes(&vk.to_bytes()), vk);
    assert!(sk.as_bytes().ends_with(vk.as_bytes()));

    let sig = sk.sign_deterministic(b"", b"").unwrap();
    assert_eq!(Signature::<P>::try_from(sig.as_bytes()).unwrap(), sig);
    assert_eq!(sig.to_vec(), sig.as_bytes());

    // Debug output of a signing key leaves the secret seeds out.
    let shown = format!("{sk:?}");
    assert!(shown.contains(P::NAME));
    assert!(!shown.contains(&format!("{:?}", sk.sk_seed())));
}

fn parse_rejects_wrong_lengths<P: ParameterSet>() {
    for len in wrong_lengths(P::SK_BYTES, P::N) {
        let err = SigningKey::<P>::try_from(&vec![7u8; len][..]).unwrap_err();
        assert_eq!(err, LengthError { expected: P::SK_BYTES, actual: len });
    }
    for len in wrong_lengths(P::PK_BYTES, P::N) {
        let err = VerifyingKey::<P>::try_from(&vec![7u8; len][..]).unwrap_err();
        assert_eq!(err, LengthError { expected: P::PK_BYTES, actual: len });
    }
    for len in wrong_lengths(P::SIG_BYTES, P::N) {
        let err = Signature::<P>::try_from(&vec![7u8; len][..]).unwrap_err();
        assert_eq!(err, LengthError { expected: P::SIG_BYTES, actual: len });
    }
}

fn sizes_are_table_2<P: ParameterSet>() {
    assert_eq!(P::H, P::D * P::HP);
    assert_eq!(P::LEN, 2 * P::N + 3);
    assert_eq!(P::SK_BYTES, 4 * P::N);
    assert_eq!(P::PK_BYTES, 2 * P::N);
    assert_eq!(P::SIG_BYTES, (1 + P::K as usize * (1 + P::A as usize) + P::D as usize * (P::LEN + P::HP as usize)) * P::N);
    let md = (P::K * P::A).div_ceil(8) as usize;
    let tree = (P::H - P::HP).div_ceil(8) as usize;
    let leaf = P::HP.div_ceil(8) as usize;
    assert_eq!(P::M, md + tree + leaf);
}

macro_rules! test_parameter_sets {
    ($name:ident, $test:ident) => {
        mod $name {
            use super::$test;
            #[test]
            fn sha2_128s() { $test::<slhdsa::Sha2_128s>() }
            #[test]
            fn sha2_128f() { $test::<slhdsa::Sha2_128f>() }
            #[test]
            fn sha2_192s() { $test::<slhdsa::Sha2_192s>() }
            #[test]
            fn sha2_192f() { $test::<slhdsa::Sha2_192f>() }
            #[test]
            fn sha2_256s() { $test::<slhdsa::Sha2_256s>() }
            #[test]
            fn sha2_256f() { $test::<slhdsa::Sha2_256f>() }
            #[test]
            fn shake_128s() { $test::<slhdsa::Shake128s>() }
            #[test]
            fn shake_128f() { $test::<slhdsa::Shake128f>() }
            #[test]
            fn shake_192s() { $test::<slhdsa::Shake192s>() }
            #[test]
            fn shake_192f() { $test::<slhdsa::Shake192f>() }
            #[test]
            fn shake_256s() { $test::<slhdsa::Shake256s>() }
            #[test]
            fn shake_256f() { $test::<slhdsa::Shake256f>() }
        }
    };
}

test_parameter_sets!(sign_verify, sign_and_verify);
test_parameter_sets!(round_trip, encodings_round_trip);
test_parameter_sets!(wrong_lengths_rejected, parse_rejects_wrong_lengths);
test_parameter_sets!(table_2, sizes_are_table_2);

/// The byte-taking verification functions of the per-set modules return false,
/// without panicking, for a signature of any wrong length.
macro_rules! byte_verify_rejects_wrong_lengths {
    ($($m:ident),*) => {$(
        #[test]
        fn $m() {
            use slhdsa::$m as s;
            let (sk, pk) = s::slh_keygen_internal(&[1; s::params::N], &[2; s::params::N], &[3; s::params::N]);
            let sig = s::sign_deterministic(b"m", b"", &sk).unwrap();
            assert!(s::verify(b"m", &sig, b"", &pk));
            for len in super::wrong_lengths(s::params::SIG_BYTES, s::params::N) {
                let mut bad = sig.clone();
                bad.resize(len, 0);
                assert!(!s::verify(b"m", &bad, b"", &pk));
                assert!(!s::slh_verify(b"m", &bad, b"", &pk));
                assert!(!s::slh_verify_internal(b"\0\0m", &bad, &pk));
                assert!(!s::signature_len_ok(&bad));
            }
        }
    )*};
}

mod byte_verify {
    byte_verify_rejects_wrong_lengths!(sha2_128f, sha2_192f, sha2_256f, shake_128f, shake_192f, shake_256f);
}

fn parses_exactly<P: ParameterSet>(len: usize) {
    let bytes = vec![0x5a; len];
    assert_eq!(SigningKey::<P>::try_from(&bytes[..]).is_ok(), len == P::SK_BYTES);
    assert_eq!(VerifyingKey::<P>::try_from(&bytes[..]).is_ok(), len == P::PK_BYTES);
    assert_eq!(Signature::<P>::try_from(&bytes[..]).is_ok(), len == P::SIG_BYTES);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn keys_parse_exactly_their_length(len in 0usize..160) {
        parses_exactly::<slhdsa::Sha2_128s>(len);
        parses_exactly::<slhdsa::Sha2_192f>(len);
        parses_exactly::<slhdsa::Shake256s>(len);
    }

    #[test]
    fn signatures_parse_exactly_their_length(delta in -64isize..64) {
        parses_exactly::<slhdsa::Sha2_128s>((7856 + delta) as usize);
        parses_exactly::<slhdsa::Shake192f>((35664 + delta) as usize);
        parses_exactly::<slhdsa::Sha2_256f>((49856 + delta) as usize);
    }
}

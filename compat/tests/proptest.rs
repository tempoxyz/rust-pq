#![allow(clippy::pedantic, clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing, reason = "test code")]
//! Property-based tests for `slhdsa-compat`: round-trips, context limits,
//! tamper rejection, and differential parity with upstream `slh-dsa`.

use proptest::prelude::*;
use slh_dsa::signature::Keypair;
use slh_dsa::{ParameterSet, Sha2_128f, Sha2_192f, Sha2_256f, Shake128f, Signature, SigningKey, VerifyingKey};

proptest! {
    #![proptest_config(ProptestConfig::with_cases(8))]

    #[test]
    fn compat_matches_upstream_sign_verify_and_context_limits(
        seed_bytes in prop::collection::vec(any::<u8>(), 48..=48),
        msg in prop::collection::vec(any::<u8>(), 0..256),
        ctx in prop::collection::vec(any::<u8>(), 0..=255),
        flip_pos in any::<usize>(),
        flip_bit in 0u8..8,
    ) {
        let seeds: [u8; 48] = seed_bytes.try_into().unwrap();
        let mut pk_buf = [0u8; 32];
        let mut sk_buf = [0u8; 64];
        slhdsa::sha2_128f::keygen(&seeds, &mut sk_buf, &mut pk_buf);

        let sk = SigningKey::<Sha2_128f>::try_from(sk_buf.as_slice()).unwrap();
        let vk = sk.verifying_key();
        let up_sk = upstream::SigningKey::<upstream::Sha2_128f>::try_from(sk_buf.as_slice()).unwrap();
        let up_vk = up_sk.verifying_key();

        let (vk_b, up_vk_b) = (vk.to_bytes(), up_vk.to_bytes());
        prop_assert_eq!(vk_b.as_slice(), up_vk_b.as_slice());

        let sig = sk.try_sign_with_context(&msg, &ctx, None).unwrap();
        let up_sig = up_sk.try_sign_with_context(&msg, &ctx, None).unwrap();
        let (sig_b, up_sig_b) = (sig.to_bytes(), up_sig.to_bytes());
        prop_assert_eq!(sig_b.as_slice(), up_sig_b.as_slice());
        prop_assert!(vk.try_verify_with_context(&msg, &ctx, &sig).is_ok());

        // Single-bit signature tamper must be rejected.
        let mut bad_bytes = sig_b.as_slice().to_vec();
        let idx = flip_pos % bad_bytes.len();
        bad_bytes[idx] ^= 1u8 << flip_bit;
        let bad_sig = Signature::<Sha2_128f>::try_from(bad_bytes.as_slice()).unwrap();
        prop_assert!(vk.try_verify_with_context(&msg, &ctx, &bad_sig).is_err());

        // Oversized context (> 255 bytes) must be rejected.
        let long_ctx = vec![0x5Au8; 256];
        prop_assert!(sk.try_sign_with_context(&msg, &long_ctx, None).is_err());
        prop_assert!(vk.try_verify_with_context(&msg, &long_ctx, &sig).is_err());

        // Raw key round-trip.
        let vk2 = VerifyingKey::<Sha2_128f>::try_from(vk_b.as_slice()).unwrap();
        let vk2_b = vk2.to_bytes();
        prop_assert_eq!(vk2_b.as_slice(), vk_b.as_slice());
    }

    #[test]
    fn compat_shake128f_matches_upstream(
        seed_bytes in prop::collection::vec(any::<u8>(), 48..=48),
        msg in prop::collection::vec(any::<u8>(), 0..256),
        ctx in prop::collection::vec(any::<u8>(), 0..=255),
    ) {
        let seeds: [u8; 48] = seed_bytes.try_into().unwrap();
        let mut sk_buf = [0u8; 64];
        let mut pk_buf = [0u8; 32];
        slhdsa::shake_128f::keygen(&seeds, &mut sk_buf, &mut pk_buf);

        let sk = SigningKey::<Shake128f>::try_from(sk_buf.as_slice()).unwrap();
        let vk = sk.verifying_key();
        let up_sk = upstream::SigningKey::<upstream::Shake128f>::try_from(sk_buf.as_slice()).unwrap();

        let sig = sk.try_sign_with_context(&msg, &ctx, None).unwrap();
        let up_sig = up_sk.try_sign_with_context(&msg, &ctx, None).unwrap();
        let (sig_b, up_sig_b) = (sig.to_bytes(), up_sig.to_bytes());
        prop_assert_eq!(sig_b.as_slice(), up_sig_b.as_slice());
        prop_assert!(vk.try_verify_with_context(&msg, &ctx, &sig).is_ok());
    }
}

#[cfg(feature = "alloc")]
proptest! {
    #![proptest_config(ProptestConfig::with_cases(8))]

    #[test]
    fn pkcs8_and_spki_der_roundtrip(
        seed_bytes in prop::collection::vec(any::<u8>(), 48..=48),
    ) {
        use pkcs8::{DecodePrivateKey, DecodePublicKey, EncodePrivateKey, EncodePublicKey};

        let seeds: [u8; 48] = seed_bytes.try_into().unwrap();
        let mut sk_buf = [0u8; 64];
        let mut pk_buf = [0u8; 32];
        slhdsa::sha2_128f::keygen(&seeds, &mut sk_buf, &mut pk_buf);

        let sk = SigningKey::<Sha2_128f>::try_from(sk_buf.as_slice()).unwrap();
        let vk = sk.verifying_key();

        let sk_der = sk.to_pkcs8_der().unwrap();
        let sk_dec = SigningKey::<Sha2_128f>::from_pkcs8_der(sk_der.as_bytes()).unwrap();
        let (sk_dec_b, sk_b) = (sk_dec.to_bytes(), sk.to_bytes());
        prop_assert_eq!(sk_dec_b.as_slice(), sk_b.as_slice());

        let vk_der = vk.to_public_key_der().unwrap();
        let vk_dec = VerifyingKey::<Sha2_128f>::from_public_key_der(vk_der.as_bytes()).unwrap();
        let (vk_dec_b, vk_b) = (vk_dec.to_bytes(), vk.to_bytes());
        prop_assert_eq!(vk_dec_b.as_slice(), vk_b.as_slice());
    }
}

fn check_wrong_lengths<P: ParameterSet>(
    sk_len: usize,
    vk_len: usize,
    sig_len: usize,
    bad_sk: &[u8],
    bad_vk: &[u8],
    bad_sig: &[u8],
) -> Result<(), TestCaseError> {
    use pkcs8::der::asn1::{BitStringRef, OctetStringRef};
    use pkcs8::der::Encode;
    use pkcs8::spki::{self, AlgorithmIdentifierRef};
    use pkcs8::{DecodePrivateKey, DecodePublicKey, KeyError, PrivateKeyInfoRef, SubjectPublicKeyInfoRef};

    let alg = AlgorithmIdentifierRef {
        oid: <P as ParameterSet>::ALGORITHM_OID,
        parameters: None,
    };

    if bad_sk.len() != sk_len {
        prop_assert!(SigningKey::<P>::try_from(bad_sk).is_err());
        let der = PrivateKeyInfoRef::new(alg, OctetStringRef::new(bad_sk).unwrap())
            .to_der()
            .unwrap();
        prop_assert!(matches!(
            SigningKey::<P>::from_pkcs8_der(&der),
            Err(pkcs8::Error::KeyMalformed(KeyError::Invalid))
        ));
    }

    if bad_vk.len() != vk_len {
        prop_assert!(VerifyingKey::<P>::try_from(bad_vk).is_err());
        let der = SubjectPublicKeyInfoRef {
            algorithm: alg,
            subject_public_key: BitStringRef::from_bytes(bad_vk).unwrap(),
        }
        .to_der()
        .unwrap();
        prop_assert!(matches!(
            VerifyingKey::<P>::from_public_key_der(&der),
            Err(spki::Error::KeyMalformed)
        ));
    }

    if bad_sig.len() != sig_len {
        prop_assert!(Signature::<P>::try_from(bad_sig).is_err());
    }
    Ok(())
}

fn check_arbitrary_alg_params<P: ParameterSet>(
    sk_bytes: &[u8],
    vk_bytes: &[u8],
    param_payload: &[u8],
) -> Result<(), TestCaseError> {
    use pkcs8::der::asn1::{AnyRef, BitStringRef, OctetStringRef};
    use pkcs8::der::{Encode, ErrorKind, Tag};
    use pkcs8::spki::{self, AlgorithmIdentifierRef};
    use pkcs8::{DecodePrivateKey, DecodePublicKey, PrivateKeyInfoRef, SubjectPublicKeyInfoRef};

    let octets = OctetStringRef::new(param_payload).unwrap();
    let alg = AlgorithmIdentifierRef {
        oid: <P as ParameterSet>::ALGORITHM_OID,
        parameters: Some(AnyRef::from(octets)),
    };

    let spki = SubjectPublicKeyInfoRef {
        algorithm: alg,
        subject_public_key: BitStringRef::from_bytes(vk_bytes).unwrap(),
    };
    let spki_der = spki.to_der().unwrap();
    for res in [
        VerifyingKey::<P>::try_from(spki),
        VerifyingKey::<P>::from_public_key_der(&spki_der),
    ] {
        match res {
            Err(spki::Error::Asn1(e)) => {
                prop_assert_eq!(e.kind(), ErrorKind::Value { tag: Tag::Sequence });
            }
            other => prop_assert!(false, "expected spki Asn1(Value {{ Sequence }}), got {other:?}"),
        }
    }

    let pkcs8 = PrivateKeyInfoRef::new(alg, OctetStringRef::new(sk_bytes).unwrap());
    let pkcs8_der = pkcs8.to_der().unwrap();
    prop_assert!(matches!(
        SigningKey::<P>::try_from(pkcs8),
        Err(pkcs8::Error::ParametersMalformed)
    ));
    prop_assert!(matches!(
        SigningKey::<P>::from_pkcs8_der(&pkcs8_der),
        Err(pkcs8::Error::ParametersMalformed)
    ));
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn wrong_lengths_rejected_across_security_levels(
        bad_sk in prop::collection::vec(any::<u8>(), 0..=160),
        bad_vk in prop::collection::vec(any::<u8>(), 0..=80),
        bad_sig in prop::collection::vec(any::<u8>(), 0..=512),
    ) {
        check_wrong_lengths::<Sha2_128f>(64, 32, 17088, &bad_sk, &bad_vk, &bad_sig)?;
        check_wrong_lengths::<Sha2_192f>(96, 48, 35664, &bad_sk, &bad_vk, &bad_sig)?;
        check_wrong_lengths::<Sha2_256f>(128, 64, 49856, &bad_sk, &bad_vk, &bad_sig)?;
        check_wrong_lengths::<Shake128f>(64, 32, 17088, &bad_sk, &bad_vk, &bad_sig)?;
    }

    #[test]
    fn arbitrary_algorithm_parameters_rejected_across_security_levels(
        sk_128 in prop::collection::vec(any::<u8>(), 64..=64),
        sk_192 in prop::collection::vec(any::<u8>(), 96..=96),
        sk_256 in prop::collection::vec(any::<u8>(), 128..=128),
        param_payload in prop::collection::vec(any::<u8>(), 0..=64),
    ) {
        check_arbitrary_alg_params::<Sha2_128f>(&sk_128, &sk_128[32..], &param_payload)?;
        check_arbitrary_alg_params::<Sha2_192f>(&sk_192, &sk_192[48..], &param_payload)?;
        check_arbitrary_alg_params::<Sha2_256f>(&sk_256, &sk_256[64..], &param_payload)?;
        check_arbitrary_alg_params::<Shake128f>(&sk_128, &sk_128[32..], &param_payload)?;
    }
}

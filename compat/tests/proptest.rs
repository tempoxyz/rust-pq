//! Property-based tests for `slhdsa-compat`: round-trips, context limits,
//! tamper rejection, and differential parity with upstream `slh-dsa`.

use proptest::prelude::*;
use slh_dsa::signature::Keypair;
use slh_dsa::{Sha2_128f, Shake128f, Signature, SigningKey, VerifyingKey};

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

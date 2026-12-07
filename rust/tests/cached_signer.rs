#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::pedantic,
    reason = "test code: panics are failure reports and inputs are fixed"
)]

//! `CachedSigner` covers every cached signing mode without the `hazmat` functions
//! that take a cache and a separate private key.

#![cfg(feature = "cache")]

macro_rules! cached_signer_matches {
    ($test:ident, $set:ident) => {
        #[test]
        fn $test() {
            use slhdsa::$set::params::N;
            let seeds = [0x5au8; 3 * N];
            let (sk, vk) = slhdsa::$set::SigningKey::generate(&seeds);
            let mut signer = slhdsa::cache::$set::CachedSigner::new(&sk).unwrap();
            assert_eq!(signer.verifying_key().as_bytes(), vk.as_bytes());
            let msg = b"cached signer";
            let ctx = b"ctx";
            let addrnd = [0x33u8; N];
            let want = sk.sign(msg, ctx, &addrnd).unwrap();
            let want_det = sk.sign_deterministic(msg, ctx).unwrap();

            assert_eq!(signer.sign(msg, ctx, &addrnd).unwrap(), want);
            assert_eq!(signer.sign_deterministic(msg, ctx).unwrap(), want_det);
            assert_eq!(signer.sign_mut(msg, ctx, &addrnd).unwrap(), want);
            assert_eq!(signer.sign_deterministic_mut(msg, ctx).unwrap(), want_det);
            assert_eq!(signer.layer_d2_cached_trees(), 0);
            let mut signer = signer.with_layer_d2_capacity(2);
            assert_eq!(signer.sign_mut(msg, ctx, &addrnd).unwrap(), want);
            assert_eq!(signer.layer_d2_cached_trees(), 1);
            assert_eq!(signer.sign_deterministic_mut(msg, ctx).unwrap(), want_det);
            assert!(signer.layer_d2_cached_trees() >= 1);
            signer.set_layer_d2_capacity(0);
            assert_eq!(signer.layer_d2_cached_trees(), 0);
            signer.precompute_layer_d2();
            assert!(signer.layer_d2_cached_trees() > 0);
            assert_eq!(signer.sign(msg, ctx, &addrnd).unwrap(), want);
            assert!(vk.verify(msg, &want, ctx));

            let long_ctx = [0u8; 256];
            assert!(signer.sign(msg, &long_ctx, &addrnd).is_none());
            assert!(signer.sign_mut(msg, &long_ctx, &addrnd).is_none());

            #[cfg(feature = "prehash")]
            {
                use sha2::Digest;
                use slhdsa::PreHash;
                let ph = PreHash::Sha256;
                let want = slhdsa::prehash::$set::hash_slh_sign(msg, ctx, ph, sk.as_bytes(), &addrnd).unwrap();
                assert_eq!(signer.hash_slh_sign(msg, ctx, ph, &addrnd).unwrap(), want);
                let want = slhdsa::prehash::$set::hash_slh_sign_deterministic(msg, ctx, ph, sk.as_bytes()).unwrap();
                assert_eq!(signer.hash_slh_sign_deterministic(msg, ctx, ph).unwrap(), want);
                let digest = sha2::Sha256::digest(msg);
                let want = slhdsa::prehash::$set::hash_slh_sign_prehashed(&digest, ctx, ph, sk.as_bytes(), &addrnd).unwrap();
                assert_eq!(signer.hash_slh_sign_prehashed(&digest, ctx, ph, &addrnd).unwrap(), want);
                let want = slhdsa::prehash::$set::hash_slh_sign_prehashed_deterministic(&digest, ctx, ph, sk.as_bytes()).unwrap();
                assert_eq!(signer.hash_slh_sign_prehashed_deterministic(&digest, ctx, ph).unwrap(), want);
                assert!(slhdsa::prehash::$set::hash_slh_verify(msg, &signer.hash_slh_sign_deterministic(msg, ctx, ph).unwrap(), ctx, ph, vk.as_bytes()));
            }
        }
    };
}

cached_signer_matches!(sha2_128f_cached_signer_matches_uncached, sha2_128f);
cached_signer_matches!(shake_128f_cached_signer_matches_uncached, shake_128f);
cached_signer_matches!(sha2_192f_cached_signer_matches_uncached, sha2_192f);

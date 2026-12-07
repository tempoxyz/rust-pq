#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::pedantic,
    reason = "test code: panics are failure reports and inputs are fixed"
)]

//! Verifies that orthogonal optional features (`cache`, `prehash`, `simd`, `threads`)
//! compile and work independently of the historical `platform-sha2` / `parallel` umbrellas.

#[cfg(feature = "cache")]
#[test]
fn cache_feature_standalone_matches_uncached_signing() {
    let seeds = [0x42u8; 48];
    let (signer, vk) = slhdsa::cache::sha2_128f::CachedSigner::generate(&seeds).unwrap();
    let (sk, _) = slhdsa::sha2_128f::SigningKey::generate(&seeds);
    let msg = b"standalone cache feature";
    let ctx = b"ctx";
    let sig_cached = signer.sign_deterministic(msg, ctx).unwrap();
    let sig_plain = sk.sign_deterministic(msg, ctx).unwrap();
    assert_eq!(sig_cached, sig_plain);
    assert!(vk.verify(msg, &sig_cached, ctx));
}

#[cfg(feature = "prehash")]
#[test]
fn prehash_feature_standalone_signs_and_verifies() {
    let seeds = [0x37u8; 48];
    let mut sk = [0u8; 64];
    let mut pk = [0u8; 32];
    slhdsa::shake_128f::keygen(&seeds, &mut sk, &mut pk);
    let msg = b"standalone prehash feature";
    let ctx = b"ph";
    let sig = slhdsa::prehash::shake_128f::hash_slh_sign_deterministic(
        msg,
        ctx,
        slhdsa::PreHash::Sha256,
        &sk,
    )
    .unwrap();
    assert!(slhdsa::prehash::shake_128f::hash_slh_verify(
        msg,
        &sig,
        ctx,
        slhdsa::PreHash::Sha256,
        &pk,
    ));
}

#[cfg(all(feature = "threads", not(target_os = "none")))]
#[test]
fn threads_feature_standalone_batch_verify() {
    let seeds = [0x19u8; 48];
    let mut sk = [0u8; 64];
    let mut pk = [0u8; 32];
    slhdsa::sha2_128f::keygen(&seeds, &mut sk, &mut pk);
    let msg = b"standalone threads feature";
    let sig = slhdsa::sha2_128f::sign_deterministic(msg, b"", &sk).unwrap();
    let item = slhdsa::batch_api::VerifyItem::new(msg, &sig, b"", &pk);
    assert_eq!(slhdsa::batch_api::verify_sha2_128f(&[item, item]), vec![true, true]);
}

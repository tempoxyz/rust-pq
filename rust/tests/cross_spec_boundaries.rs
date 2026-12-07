//! Boundary-branch cross-specification differential tests.
//!
//! Exercises every structural absorption, padding, squeeze, and domain-separation
//! branch across SHA-256, SHA-512, HMAC, MGF1, SHAKE256, FIPS 205 `PRF_msg` /
//! `H_msg`, and pure SLH-DSA sign/verify against independent reference crates
//! (`sha2`, `hmac`, `sha3`, and RustCrypto `slh-dsa`).
//!
//! Run across feature tiers (`default`, `hw-sha2`, `simd`, `platform-sha2`,
//! `parallel`) to cover portable and runtime-dispatched hardware backends.
#![allow(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap,
    reason = "test code: a panic is a failure report, and every input is fixed"
)]

use hmac::{Hmac, Mac};
use sha2::{Digest, Sha256, Sha512};
use sha3::digest::{ExtendableOutput, Update};
use sha3::Shake256;
use upstream::signature::Keypair;

fn pattern_with_seed(len: usize, seed: u8) -> Vec<u8> {
    let mut state = 0x9e37_79b9_7f4a_7c15u64 ^ u64::from(seed).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    (0..len)
        .map(|_| {
            state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            ((z ^ (z >> 31)) >> 56) as u8
        })
        .collect()
}

fn pattern(len: usize) -> Vec<u8> {
    pattern_with_seed(len, 0)
}

fn ref_mgf1_sha256(seed: &[u8], len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    let mut counter = 0u32;
    while out.len() < len {
        let mut h = Sha256::new();
        Digest::update(&mut h, seed);
        Digest::update(&mut h, counter.to_be_bytes());
        let block = h.finalize();
        let take = (len - out.len()).min(block.len());
        out.extend_from_slice(&block[..take]);
        counter += 1;
    }
    out
}

fn ref_mgf1_sha512(seed: &[u8], len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    let mut counter = 0u32;
    while out.len() < len {
        let mut h = Sha512::new();
        Digest::update(&mut h, seed);
        Digest::update(&mut h, counter.to_be_bytes());
        let block = h.finalize();
        let take = (len - out.len()).min(block.len());
        out.extend_from_slice(&block[..take]);
        counter += 1;
    }
    out
}

/// SHA-256 block (64 B), padding (55/56 B), and SIMD multi-block stream (>= 8 blocks)
/// boundary lengths.
#[test]
fn sha256_block_padding_and_stream_boundaries() {
    let lengths = [
        0, 1, 8, 31, 32, 54, 55, 56, 57, 63, 64, 65, 118, 119, 120, 121, 127, 128, 129, 191, 192,
        193, 511, 512, 513, 1023, 1024, 1025,
    ];
    for len in lengths {
        let msg = pattern(len);
        let expected: [u8; 32] = Sha256::digest(&msg).into();
        assert_eq!(slhdsa::sha256::sha256(&msg), expected, "sha256 len={len}");
    }
}

/// SHA-512 block (128 B), padding (111/112 B), and SIMD multi-block stream
/// boundary lengths.
#[test]
fn sha512_block_padding_and_stream_boundaries() {
    let lengths = [
        0, 1, 16, 63, 64, 110, 111, 112, 113, 127, 128, 129, 238, 239, 240, 241, 255, 256, 257,
        511, 512, 513, 1023, 1024, 1025, 2047, 2048, 2049,
    ];
    for len in lengths {
        let msg = pattern(len);
        let expected: [u8; 64] = Sha512::digest(&msg).into();
        assert_eq!(slhdsa::sha512::sha512(&msg), expected, "sha512 len={len}");
    }
}

/// HMAC-SHA256 (keys up to 64 B) and HMAC-SHA512 (keys up to 128 B) across
/// key-length and message-padding boundaries.
#[test]
fn hmac_sha2_key_and_message_boundaries() {
    let key_lens_256 = [0, 1, 16, 24, 32, 63, 64];
    let key_lens_512 = [0, 1, 16, 24, 32, 63, 64, 65, 127, 128];
    let msg_lens = [0, 1, 55, 56, 64, 111, 112, 128, 512, 1025];

    for klen in key_lens_256 {
        let key = pattern(klen);
        for mlen in msg_lens {
            let msg = pattern(mlen);
            let mut mac256 = <Hmac<Sha256> as Mac>::new_from_slice(&key).unwrap();
            mac256.update(&msg);
            let want256: [u8; 32] = mac256.finalize().into_bytes().into();
            assert_eq!(
                slhdsa::sha256::hmac_sha256(&key, &msg),
                want256,
                "hmac_sha256 klen={klen} mlen={mlen}"
            );
        }
    }

    for klen in key_lens_512 {
        let key = pattern(klen);
        for mlen in msg_lens {
            let msg = pattern(mlen);
            let mut mac512 = <Hmac<Sha512> as Mac>::new_from_slice(&key).unwrap();
            mac512.update(&msg);
            let want512: [u8; 64] = mac512.finalize().into_bytes().into();
            assert_eq!(
                slhdsa::sha512::hmac_sha512(&key, &msg),
                want512,
                "hmac_sha512 klen={klen} mlen={mlen}"
            );
        }
    }
}

/// MGF1-SHA256 and MGF1-SHA512 across seed padding boundaries (accounting for
/// the 4-byte counter suffix) and all output-length branches (zero, sub-block,
/// exact multiple, remainder).
#[test]
fn mgf1_sha2_seed_and_output_structure_boundaries() {
    let seed_lens = [0, 1, 51, 52, 55, 56, 60, 64, 107, 108, 111, 112, 124, 128];
    let out_lens_256 = [0, 1, 16, 31, 32, 33, 49, 63, 64, 65, 96, 97];
    let out_lens_512 = [0, 1, 32, 63, 64, 65, 127, 128, 129, 192, 193];

    for slen in seed_lens {
        let seed = pattern(slen);
        for olen in out_lens_256 {
            assert_eq!(
                slhdsa::hash::mgf1_sha256(&seed, olen),
                ref_mgf1_sha256(&seed, olen),
                "mgf1_sha256 slen={slen} olen={olen}"
            );
        }
        for olen in out_lens_512 {
            assert_eq!(
                slhdsa::hash::mgf1_sha512(&seed, olen),
                ref_mgf1_sha512(&seed, olen),
                "mgf1_sha512 slen={slen} olen={olen}"
            );
        }
    }
}

/// SHAKE256 (rate = 136 B) across absorb rate boundaries (including the
/// `>= 2 * RATE` multi-block path) and squeeze lengths spanning zero/sub-rate,
/// exact rate multiples, and multi-block outputs with remainder.
#[test]
fn shake256_absorb_and_squeeze_rate_boundaries() {
    const RATE: usize = 136;
    let in_lens = [
        0,
        1,
        8,
        RATE / 2,
        RATE - 1,
        RATE,
        RATE + 1,
        2 * RATE - 1,
        2 * RATE,
        2 * RATE + 1,
        3 * RATE - 1,
        3 * RATE,
        3 * RATE + 1,
        5 * RATE + 7,
    ];
    let out_lens = [
        0,
        1,
        RATE / 2,
        RATE - 1,
        RATE,
        2 * RATE,
        3 * RATE,
        RATE + 1,
        2 * RATE + 7,
        4 * RATE - 1,
    ];

    for ilen in in_lens {
        let input = pattern(ilen);
        for olen in out_lens {
            let mut want = vec![0u8; olen];
            Shake256::default()
                .chain(&input)
                .finalize_xof_into(&mut want);
            let mut got = vec![0u8; olen];
            slhdsa::shake256::shake256(&input, &mut got);
            assert_eq!(got, want, "shake256 ilen={ilen} olen={olen}");
        }
    }
}

/// Message lengths that hit block, padding, and 8-block continuation thresholds
/// after accounting for a fixed `prefix` prepended to `M` before hashing.
fn prefix_adjusted_msg_lens(block: usize, pad_thresh: usize, prefix: usize) -> Vec<usize> {
    let mut lens = vec![0, 1];
    let targets = [
        pad_thresh,
        block,
        block + pad_thresh,
        2 * block,
        8 * block,
        9 * block,
    ];
    for t in targets {
        for delta in [-1isize, 0, 1] {
            let eff = t.saturating_add_signed(delta);
            if let Some(m) = eff.checked_sub(prefix) {
                lens.push(m);
            }
        }
    }
    lens.sort_unstable();
    lens.dedup();
    lens
}

fn check_sha2_prf_and_h_msg<const N: usize>(p: &slhdsa::params::Params) {
    let sk_prf = [0x11u8; N];
    let opt_rand = [0x22u8; N];
    let r = [0x33u8; N];
    let pk_seed = [0x44u8; N];
    let pk_root = [0x55u8; N];

    let (block, pad_thresh) = if N == 16 { (64, 55) } else { (128, 111) };

    // FIPS 205 §11.2.1 / §11.2.2: PRF_msg = Trunc_n(HMAC-SHA{256,512}(SK.prf, opt_rand || M))
    // Inner hash absorbs one key block plus `opt_rand` (prefix = N) before `M`.
    for mlen in prefix_adjusted_msg_lens(block, pad_thresh, N) {
        let msg = pattern(mlen);
        let mut prf_in = Vec::with_capacity(N + mlen);
        prf_in.extend_from_slice(&opt_rand);
        prf_in.extend_from_slice(&msg);
        let want_prf: [u8; N] = if N == 16 {
            let mut mac = <Hmac<Sha256> as Mac>::new_from_slice(&sk_prf).unwrap();
            mac.update(&prf_in);
            mac.finalize().into_bytes()[..N].try_into().unwrap()
        } else {
            let mut mac = <Hmac<Sha512> as Mac>::new_from_slice(&sk_prf).unwrap();
            mac.update(&prf_in);
            mac.finalize().into_bytes()[..N].try_into().unwrap()
        };
        assert_eq!(
            slhdsa::hash::prf_msg::<N>(&sk_prf, &opt_rand, &msg),
            want_prf,
            "prf_msg N={N} mlen={mlen}"
        );
    }

    // FIPS 205 §11.2.1 / §11.2.2: H_msg = MGF1-SHA{256,512}(R || PK.seed || SHA{256,512}(R || PK.seed || PK.root || M), m)
    // Inner hash absorbs `R || PK.seed || PK.root` (prefix = 3 * N) before `M`.
    for mlen in prefix_adjusted_msg_lens(block, pad_thresh, 3 * N) {
        let msg = pattern(mlen);
        let mut inner = Vec::with_capacity(3 * N + mlen);
        inner.extend_from_slice(&r);
        inner.extend_from_slice(&pk_seed);
        inner.extend_from_slice(&pk_root);
        inner.extend_from_slice(&msg);
        if inner.len() >= 9 * block {
            for a in 1..9 {
                for b in (a + 1)..9 {
                    assert_ne!(
                        &inner[a * block..(a + 1) * block],
                        &inner[b * block..(b + 1) * block],
                        "continuation blocks {a} and {b} must be distinct"
                    );
                }
            }
        }
        let mut mgf_seed = Vec::with_capacity(2 * N + 64);
        mgf_seed.extend_from_slice(&r);
        mgf_seed.extend_from_slice(&pk_seed);
        let want_hmsg = if N == 16 {
            mgf_seed.extend_from_slice(&Sha256::digest(&inner));
            ref_mgf1_sha256(&mgf_seed, p.m())
        } else {
            mgf_seed.extend_from_slice(&Sha512::digest(&inner));
            ref_mgf1_sha512(&mgf_seed, p.m())
        };
        assert_eq!(
            slhdsa::hash::h_msg::<N>(p, &r, &pk_seed, &pk_root, &msg),
            want_hmsg,
            "h_msg N={N} mlen={mlen}"
        );
    }
}

/// FIPS 205 SHA-2 `PRF_msg` and `H_msg` across all three security levels
/// (N = 16, 24, 32) and message block/padding/SIMD-stream boundaries.
#[test]
fn fips205_sha2_prf_msg_and_h_msg_boundaries() {
    check_sha2_prf_and_h_msg::<16>(&slhdsa::sha2_128f::params::PARAMS);
    check_sha2_prf_and_h_msg::<24>(&slhdsa::sha2_192f::params::PARAMS);
    check_sha2_prf_and_h_msg::<32>(&slhdsa::sha2_256f::params::PARAMS);
}

/// End-to-end pure SLH-DSA sign/verify agreement with RustCrypto `slh-dsa`
/// across message-length and context-length boundaries (exercising both
/// contiguous and segmented `simd` domain-separation paths).
#[test]
fn pure_slh_dsa_context_and_message_boundaries_match_upstream() {
    macro_rules! check_set {
        ($m:ident, $up:ident, $seed_byte:expr) => {{
            use s::params::N;
            use slhdsa::$m as s;
            type P = upstream::$up;

            let seed: u8 = $seed_byte;
            let sk_seed = [seed; N];
            let sk_prf = [seed.wrapping_add(1); N];
            let pk_seed = [seed.wrapping_add(2); N];
            let (ours_sk, ours_pk) = s::slh_keygen_internal(&sk_seed, &sk_prf, &pk_seed);
            let theirs =
                upstream::SigningKey::<P>::slh_keygen_internal(&sk_seed, &sk_prf, &pk_seed);
            let theirs_vk = theirs.verifying_key();
            assert_eq!(&ours_sk[..], &theirs.to_bytes()[..]);
            assert_eq!(&ours_pk[..], &theirs_vk.to_bytes()[..]);

            let pairs: &[(usize, usize)] = &[
                (0, 0),
                (1, 56),
                (64, 16),
                (255, 1025),
            ];
            let opt_rand = [seed.wrapping_add(7); N];

            for &(clen, mlen) in pairs {
                let ctx = pattern_with_seed(clen, 0xA5);
                let msg = pattern_with_seed(mlen, 0x3C);
                let ours_sig = s::api::sign(&msg, &ctx, &ours_sk, &opt_rand).unwrap();
                let theirs_sig = theirs
                    .try_sign_with_context(&msg, &ctx, Some(&opt_rand))
                    .unwrap();
                assert_eq!(
                    &ours_sig[..],
                    &theirs_sig.to_bytes()[..],
                    "{} clen={clen} mlen={mlen}",
                    stringify!($m)
                );
                assert!(s::api::verify(&msg, &ours_sig, &ctx, &ours_pk));
                assert!(theirs_vk
                    .try_verify_with_context(&msg, &ctx, &theirs_sig)
                    .is_ok());
            }
        }};
    }

    check_set!(sha2_128f, Sha2_128f, 0x31);
    check_set!(shake_128f, Shake128f, 0x61);
}

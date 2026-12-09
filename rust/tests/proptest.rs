//! Property-based tests covering FIPS 205 address encoding, hash/WOTS+
//! primitives, accelerated-vs-portable differential checks, and pure sign/verify
//! round-trips across 128-, 192-, and 256-bit parameter sets.
#![allow(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::cast_possible_truncation,
    reason = "test code: a panic is a failure report, and every index is bounded by the generated input"
)]

use hmac::{Hmac, Mac};
use proptest::prelude::*;
use sha2::{Digest, Sha256, Sha512};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use slhdsa::address::Adrs;
use slhdsa::hash::{chain_blocks, chain_blocks_portable, seed_ctx, short_block};
use slhdsa::sha256;
use slhdsa::sha512;
use slhdsa::shake256;
use slhdsa::wots::{wots_digits, wots_pk_from_sig, wots_pk_gen, wots_sign};

#[derive(Debug, Clone, Copy)]
struct AdrsFields {
    layer: u32,
    tree: u64,
    typ: u32,
    keypair: u32,
    word2: u32,
    word3: u32,
}

impl AdrsFields {
    fn to_adrs(self) -> Adrs {
        Adrs::new()
            .with_layer(self.layer)
            .with_tree(self.tree)
            .with_type(self.typ)
            .with_keypair(self.keypair)
            .with_word2(self.word2)
            .with_word3(self.word3)
    }
}

fn arb_adrs() -> impl Strategy<Value = AdrsFields> {
    (
        any::<u32>(),
        any::<u64>(),
        any::<u32>(),
        any::<u32>(),
        any::<u32>(),
        any::<u32>(),
    )
        .prop_map(|(layer, tree, typ, keypair, word2, word3)| AdrsFields {
            layer,
            tree,
            typ,
            keypair,
            word2,
            word3,
        })
}

proptest! {
    #[test]
    fn adrs_full_and_compressed_layouts_match_fips205(fields in arb_adrs()) {
        let adrs = fields.to_adrs();
        let full = adrs.full();
        prop_assert_eq!(&full[0..4], &adrs.layer.to_be_bytes());
        prop_assert_eq!(&full[4..8], &[0u8; 4]);
        prop_assert_eq!(&full[8..16], &adrs.tree.to_be_bytes());
        prop_assert_eq!(&full[16..20], &adrs.typ.to_be_bytes());
        prop_assert_eq!(&full[20..24], &adrs.keypair.to_be_bytes());
        prop_assert_eq!(&full[24..28], &adrs.word2.to_be_bytes());
        prop_assert_eq!(&full[28..32], &adrs.word3.to_be_bytes());

        let comp = adrs.compress();
        prop_assert_eq!(comp[0], full[3]);
        prop_assert_eq!(&comp[1..9], &full[8..16]);
        prop_assert_eq!(comp[9], full[19]);
        prop_assert_eq!(&comp[10..22], &full[20..32]);
    }

    #[test]
    fn adrs_with_type_preserves_layer_tree_and_clears_tail(fields in arb_adrs(), new_typ in any::<u32>()) {
        let adrs = fields.to_adrs();
        let cleared = adrs.with_type(new_typ);
        prop_assert_eq!(cleared.layer, adrs.layer);
        prop_assert_eq!(cleared.tree, adrs.tree);
        prop_assert_eq!(cleared.typ, new_typ);
        prop_assert_eq!(cleared.keypair, 0);
        prop_assert_eq!(cleared.word2, 0);
        prop_assert_eq!(cleared.word3, 0);
    }

    #[test]
    fn sha256_matches_rustcrypto_and_portable_compress(
        msg in prop::collection::vec(any::<u8>(), 0..512),
        key in prop::collection::vec(any::<u8>(), 0..=64),
        state in prop::array::uniform8(any::<u32>()),
        block in prop::array::uniform32(any::<u16>()),
    ) {
        let expected: [u8; 32] = Sha256::digest(&msg).into();
        prop_assert_eq!(sha256::sha256(&msg), expected);

        let mut mac = <Hmac<Sha256> as Mac>::new_from_slice(&key).unwrap();
        mac.update(&msg);
        let expected_hmac: [u8; 32] = mac.finalize().into_bytes().into();
        prop_assert_eq!(sha256::hmac_sha256(&key, &msg), expected_hmac);

        let mut raw = [0u8; 64];
        for (i, w) in block.iter().enumerate() {
            let b = w.to_be_bytes();
            raw[2 * i] = b[0];
            raw[2 * i + 1] = b[1];
        }
        prop_assert_eq!(
            sha256::compress(&state, &raw, 0),
            sha256::compress_portable(&state, &raw, 0),
        );
    }

    #[test]
    fn sha512_matches_rustcrypto_and_portable_compress(
        msg in prop::collection::vec(any::<u8>(), 0..512),
        key in prop::collection::vec(any::<u8>(), 0..=128),
        state in prop::array::uniform8(any::<u64>()),
        block in prop::collection::vec(any::<u8>(), 128..=128),
    ) {
        let expected: [u8; 64] = Sha512::digest(&msg).into();
        prop_assert_eq!(sha512::sha512(&msg), expected);

        let mut mac = <Hmac<Sha512> as Mac>::new_from_slice(&key).unwrap();
        mac.update(&msg);
        let expected_hmac: [u8; 64] = mac.finalize().into_bytes().into();
        prop_assert_eq!(sha512::hmac_sha512(&key, &msg), expected_hmac);

        prop_assert_eq!(
            sha512::compress(&state, &block, 0),
            sha512::compress_portable(&state, &block, 0),
        );
    }

    #[test]
    fn shake256_matches_rustcrypto(
        msg in prop::collection::vec(any::<u8>(), 0..512),
        out_len in 0usize..256,
    ) {
        let mut got = vec![0u8; out_len];
        shake256::shake256(&msg, &mut got);

        let mut hasher = sha3::Shake256::default();
        hasher.update(&msg);
        let mut expected = vec![0u8; out_len];
        hasher.finalize_xof().read(&mut expected);
        prop_assert_eq!(got, expected);
    }

    #[test]
    fn chain_blocks_matches_portable_across_all_n(
        pk_seed16 in prop::array::uniform16(any::<u8>()),
        pk_seed24 in prop::array::uniform24(any::<u8>()),
        pk_seed32 in prop::array::uniform32(any::<u8>()),
        fields in arb_adrs(),
        lanes in 1usize..=8,
        starts in prop::collection::vec(0u32..16, 8..=8),
        steps in prop::collection::vec(0u32..16, 8..=8),
        vals in prop::collection::vec(prop::array::uniform32(any::<u8>()), 8..=8),
    ) {
        let adrs = fields.to_adrs();
        let ends: Vec<u32> = starts.iter().zip(&steps)
            .map(|(&s, &d)| (s + d).min(15))
            .collect();

        // N = 16
        let s16 = seed_ctx(&pk_seed16);
        let mut a16: Vec<[u8; 64]> = (0..lanes)
            .map(|i| short_block(&adrs.with_word2(i as u32), &vals[i][..16]))
            .collect();
        let mut b16 = a16.clone();
        chain_blocks::<16>(&s16.state, &mut a16, &starts[..lanes], &ends[..lanes]);
        chain_blocks_portable::<16>(&s16.state, &mut b16, &starts[..lanes], &ends[..lanes]);
        prop_assert_eq!(a16, b16);

        // N = 24
        let s24 = seed_ctx(&pk_seed24);
        let mut a24: Vec<[u8; 64]> = (0..lanes)
            .map(|i| short_block(&adrs.with_word2(i as u32), &vals[i][..24]))
            .collect();
        let mut b24 = a24.clone();
        chain_blocks::<24>(&s24.state, &mut a24, &starts[..lanes], &ends[..lanes]);
        chain_blocks_portable::<24>(&s24.state, &mut b24, &starts[..lanes], &ends[..lanes]);
        prop_assert_eq!(a24, b24);

        // N = 32
        let s32 = seed_ctx(&pk_seed32);
        let mut a32: Vec<[u8; 64]> = (0..lanes)
            .map(|i| short_block(&adrs.with_word2(i as u32), &vals[i][..32]))
            .collect();
        let mut b32 = a32.clone();
        chain_blocks::<32>(&s32.state, &mut a32, &starts[..lanes], &ends[..lanes]);
        chain_blocks_portable::<32>(&s32.state, &mut b32, &starts[..lanes], &ends[..lanes]);
        prop_assert_eq!(a32, b32);
    }

    #[test]
    fn wots_sign_recovers_pk_and_digits_in_range(
        sk_seed16 in prop::array::uniform16(any::<u8>()),
        pk_seed16 in prop::array::uniform16(any::<u8>()),
        msg16 in prop::array::uniform16(any::<u8>()),
        sk_seed24 in prop::array::uniform24(any::<u8>()),
        pk_seed24 in prop::array::uniform24(any::<u8>()),
        msg24 in prop::array::uniform24(any::<u8>()),
        sk_seed32 in prop::array::uniform32(any::<u8>()),
        pk_seed32 in prop::array::uniform32(any::<u8>()),
        msg32 in prop::array::uniform32(any::<u8>()),
        fields in arb_adrs(),
    ) {
        let adrs = fields.to_adrs().with_type(0);
        for d in wots_digits(&msg16) { prop_assert!(d < 16); }
        for d in wots_digits(&msg24) { prop_assert!(d < 16); }
        for d in wots_digits(&msg32) { prop_assert!(d < 16); }

        let s16 = seed_ctx(&pk_seed16);
        let pk16 = wots_pk_gen(&sk_seed16, &s16, adrs);
        let sig16 = wots_sign(&msg16, &sk_seed16, &s16, adrs);
        prop_assert_eq!(wots_pk_from_sig(&sig16, &msg16, &s16, adrs), pk16);

        let s24 = seed_ctx(&pk_seed24);
        let pk24 = wots_pk_gen(&sk_seed24, &s24, adrs);
        let sig24 = wots_sign(&msg24, &sk_seed24, &s24, adrs);
        prop_assert_eq!(wots_pk_from_sig(&sig24, &msg24, &s24, adrs), pk24);

        let s32 = seed_ctx(&pk_seed32);
        let pk32 = wots_pk_gen(&sk_seed32, &s32, adrs);
        let sig32 = wots_sign(&msg32, &sk_seed32, &s32, adrs);
        prop_assert_eq!(wots_pk_from_sig(&sig32, &msg32, &s32, adrs), pk32);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(8))]

    #[test]
    fn pure_sign_verify_roundtrip_and_tamper_rejection_sha2_128f(
        seeds in prop::collection::vec(any::<u8>(), 48..=48),
        msg in prop::collection::vec(any::<u8>(), 0..256),
        ctx in prop::collection::vec(any::<u8>(), 0..=255),
        opt_rand in prop::array::uniform16(any::<u8>()),
        flip_pos in any::<usize>(),
        flip_bit in 0u8..8,
    ) {
        use slhdsa::sha2_128f as s;
        let seeds: [u8; 48] = seeds.try_into().unwrap();
        let mut sk = [0u8; s::params::SK_BYTES];
        let mut pk = [0u8; s::params::PK_BYTES];
        s::keygen(&seeds, &mut sk, &mut pk);

        let sig = s::sign(&msg, &ctx, &sk, &opt_rand).expect("valid context");
        prop_assert!(s::verify(&msg, &sig, &ctx, &pk));

        // Single-bit signature tamper must be rejected.
        let mut bad_sig = sig.clone();
        let idx = flip_pos % bad_sig.len();
        bad_sig[idx] ^= 1u8 << flip_bit;
        prop_assert!(!s::verify(&msg, &bad_sig, &ctx, &pk));

        // Oversized context (> 255 bytes) must be rejected by both sign and verify.
        let long_ctx = vec![0xA5u8; 256];
        prop_assert!(s::sign(&msg, &long_ctx, &sk, &opt_rand).is_none());
        prop_assert!(!s::verify(&msg, &sig, &long_ctx, &pk));
    }

    #[test]
    fn pure_sign_verify_roundtrip_and_tamper_rejection_shake_128f(
        seeds in prop::collection::vec(any::<u8>(), 48..=48),
        msg in prop::collection::vec(any::<u8>(), 0..256),
        ctx in prop::collection::vec(any::<u8>(), 0..=255),
        opt_rand in prop::array::uniform16(any::<u8>()),
        flip_pos in any::<usize>(),
        flip_bit in 0u8..8,
    ) {
        use slhdsa::shake_128f as s;
        let seeds: [u8; 48] = seeds.try_into().unwrap();
        let mut sk = [0u8; s::params::SK_BYTES];
        let mut pk = [0u8; s::params::PK_BYTES];
        s::keygen(&seeds, &mut sk, &mut pk);

        let sig = s::sign(&msg, &ctx, &sk, &opt_rand).expect("valid context");
        prop_assert!(s::verify(&msg, &sig, &ctx, &pk));

        let mut bad_sig = sig.clone();
        let idx = flip_pos % bad_sig.len();
        bad_sig[idx] ^= 1u8 << flip_bit;
        prop_assert!(!s::verify(&msg, &bad_sig, &ctx, &pk));
    }
}

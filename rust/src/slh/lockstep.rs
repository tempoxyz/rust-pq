//! Several SHA-2 verifications with `n = 16` advanced together, one hypertree layer at a time.
//!
//! Inside one verification the WOTS+ chains of a layer already fill the SIMD lanes, but the
//! hashes that follow them are a chain of dependent steps: the ten blocks of the WOTS+ public
//! key, then one block per level of the authentication path. Across signatures those steps
//! are independent, so sixteen verifications in step put one signature in each lane. Each
//! lane carries its own `PK.seed` state.
//!
//! Every lane computes exactly what [`super::slh_verify`] computes for its item; the items
//! do not interact.

use alloc::vec::Vec;

use super::{digest_leaf, digest_tree, with_context};
use crate::address::{Adrs, FORS_TREE, TREE, WOTS_HASH, WOTS_PK};
use crate::fors::fors_pk_from_sig;
use crate::hash::{chain_blocks, h_msg, pair_block, seed_ctx, short_block, trunc, Seed};
use crate::params::{Params, LEN2, LEN_MAX, W};
use crate::sha256::compress;
use crate::util::block;
use crate::wots::wots_digits;

const N: usize = 16;
/// Chains in a WOTS+ key.
const LEN: usize = 2 * N + LEN2;
/// `ADRSc`, the chain endpoints and the padding of the WOTS+ public key hash.
const KEY_BYTES: usize = (22 + N * LEN + 9 + 63) / 64 * 64;

/// Verifications advanced together.
pub(crate) const LANES: usize = 16;

/// One verification input: message, signature, context and public key.
pub(crate) type Item<'a> = (&'a [u8], &'a [u8], &'a [u8], &'a [u8]);

/// Whether stepping verifications together is faster than running them one by one here.
pub(crate) fn available() -> bool {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        crate::sha256::x86::avx512_available()
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
    {
        false
    }
}

struct Lane<'a> {
    index: usize,
    seed: Seed<N>,
    root: [u8; N],
    /// The hypertree part of the signature.
    sig: &'a [u8],
    node: [u8; N],
    tree: u64,
    leaf: u32,
}

/// One hash per lane: `len / 64` compressions of `inputs[i]` from `seeds[i]`.
fn lane_digests<const L: usize>(
    seeds: &[[u32; 8]],
    inputs: &[[u8; L]],
    len: usize,
    out: &mut [[u8; N]],
) {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    if crate::sha256::x86::avx512_available() {
        return crate::sha256::x86::lane_digests(seeds, inputs, len, out);
    }
    let mut i = 0;
    while i < inputs.len() {
        let mut state = seeds[i];
        let mut off = 0;
        while off < len {
            state = compress(&state, &inputs[i], off);
            off += 64;
        }
        out[i] = trunc::<N>(&state);
        i += 1;
    }
}

/// The chain endpoints of Algorithm 8 (lines 1–14), each in bytes 22.. of its block.
fn endpoints(seed: &Seed<N>, adrs: Adrs, sig: &[u8], digits: &[u32], out: &mut [[u8; 64]; LEN_MAX]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    if crate::sha256::x86::avx512_available() {
        crate::sha256::x86::recover::<N>(&seed.state, adrs, sig, digits, out);
        return;
    }
    let mut i = 0;
    while i < LEN {
        out[i] = short_block(&adrs.with_word2(i as u32), &block::<N>(sig, i));
        i += 1;
    }
    chain_blocks::<N>(&seed.state, &mut out[0..LEN], digits, &[W - 1; LEN_MAX]);
}

/// Algorithm 24 for up to [`LANES`] items of an `n = 16` SHA-2 parameter set: `verdicts[i]`
/// is what [`super::slh_verify`] returns for `items[i]`, and a public key of the wrong
/// length gives `false`.
pub(crate) fn verify_group(p: &Params, items: &[Item<'_>], verdicts: &mut [bool]) {
    assert!(p.n as usize == N && items.len() <= LANES && verdicts.len() == items.len());
    let sig_bytes = p.sig_bytes();
    let fors_end = N + p.fors_sig_bytes();
    let mut lanes: Vec<Lane<'_>> = Vec::with_capacity(items.len());
    for (index, &(msg, sig, ctx, pk)) in items.iter().enumerate() {
        verdicts[index] = false;
        if ctx.len() > 255 || sig.len() != sig_bytes || pk.len() != 2 * N {
            continue;
        }
        if msg.len() >= 1024 {
            // Long messages take the segmented path, which hashes the message its own way.
            verdicts[index] = super::slh_verify::<N>(p, msg, sig, ctx, pk);
            continue;
        }
        let pk_seed = block::<N>(pk, 0);
        let root = block::<N>(pk, 1);
        let r = block::<N>(sig, 0);
        let digest = h_msg::<N>(p, &r, &pk_seed, &root, &with_context(msg, ctx));
        let tree = digest_tree(p, &digest);
        let leaf = digest_leaf(p, &digest);
        let adrs = Adrs::new().with_tree(tree).with_type(FORS_TREE).with_keypair(leaf);
        let seed = seed_ctx::<N>(&pk_seed);
        let node = fors_pk_from_sig::<N>(p, &sig[N..fors_end], &digest[0..p.md_bytes()], &seed, adrs);
        lanes.push(Lane { index, seed, root, sig: &sig[fors_end..], node, tree, leaf });
    }
    let count = lanes.len();
    if count == 0 {
        return;
    }

    let mut states = [[0u32; 8]; LANES];
    for (state, lane) in states.iter_mut().zip(&lanes) {
        *state = lane.seed.state;
    }
    // The padding of the public key hash is the same in every lane and every layer.
    let mut keys = [[0u8; KEY_BYTES]; LANES];
    let key_message = 22 + N * LEN;
    let key_bits = (64 + key_message) * 8;
    for key in keys.iter_mut().take(count) {
        key[key_message] = 0x80;
        key[KEY_BYTES - 2] = (key_bits >> 8) as u8;
        key[KEY_BYTES - 1] = key_bits as u8;
    }
    let mut pairs = [[0u8; 64]; LANES];
    let mut nodes = [[0u8; N]; LANES];
    let mut ends = [[0u8; 64]; LEN_MAX];
    let xs = p.xmss_sig_bytes();

    let mut j: u32 = 0;
    while j < p.d {
        let off = j as usize * xs;
        // Algorithm 8: the chains of each lane, then every lane's public key hash together.
        for (lane, key) in lanes.iter().zip(keys.iter_mut()) {
            let adrs = Adrs::new().with_layer(j).with_tree(lane.tree);
            let wots = adrs.with_type(WOTS_HASH).with_keypair(lane.leaf);
            let digits = wots_digits::<N>(&lane.node);
            endpoints(&lane.seed, wots, &lane.sig[off..off + xs], &digits, &mut ends);
            let pk_adrs = wots.with_type(WOTS_PK).with_keypair(wots.keypair);
            key[0..22].copy_from_slice(&pk_adrs.compress());
            let mut c = 0;
            while c < LEN {
                key[22 + N * c..22 + N * c + N].copy_from_slice(&ends[c][22..22 + N]);
                c += 1;
            }
        }
        lane_digests(&states[..count], &keys[..count], KEY_BYTES, &mut nodes[..count]);
        // Algorithm 11, lines 8–18: one level of every lane's path at a time.
        let mut k: u32 = 0;
        while k < p.hp {
            for (i, lane) in lanes.iter().enumerate() {
                let adrs = Adrs::new().with_layer(j).with_tree(lane.tree).with_type(TREE);
                let index = lane.leaf >> k;
                let a = adrs.with_word2(k + 1).with_word3(index >> 1);
                let sibling = block::<N>(&lane.sig[off..off + xs], LEN + k as usize);
                pairs[i] = if index & 1 == 0 {
                    pair_block::<N>(&a, &nodes[i], &sibling)
                } else {
                    pair_block::<N>(&a, &sibling, &nodes[i])
                };
            }
            lane_digests(&states[..count], &pairs[..count], 64, &mut nodes[..count]);
            k += 1;
        }
        for (lane, node) in lanes.iter_mut().zip(&nodes) {
            lane.node = *node;
            lane.leaf = (lane.tree & ((1u64 << p.hp) - 1)) as u32;
            lane.tree >>= p.hp;
        }
        j += 1;
    }
    for lane in &lanes {
        verdicts[lane.index] = lane.node == lane.root;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::vec::Vec;

    struct Case {
        msg: Vec<u8>,
        sig: Vec<u8>,
        ctx: Vec<u8>,
        pk: Vec<u8>,
    }

    macro_rules! cases {
        ($set:ident, $count:expr) => {{
            use crate::$set::{api, params::*};
            let mut cases: Vec<Case> = Vec::new();
            for i in 0..$count {
                // A different key in every lane.
                let seeds: [u8; SEED_BYTES] = core::array::from_fn(|b| (b * 7 + i * 31 + 1) as u8);
                let mut sk = [0u8; SK_BYTES];
                let mut pk = [0u8; PK_BYTES];
                api::keygen(&seeds, &mut sk, &mut pk);
                let msg: Vec<u8> = (0..(i * 5 % 90)).map(|b| (b + i) as u8).collect();
                let ctx: Vec<u8> = (0..(i % 4)).map(|b| (b * 3 + i) as u8).collect();
                let sig = api::sign_deterministic(&msg, &ctx, &sk).unwrap();
                cases.push(Case { msg, sig, ctx, pk: pk.to_vec() });
            }
            (PARAMS, cases)
        }};
    }

    fn agree(p: &Params, cases: &[Case]) {
        for size in 1..=cases.len().min(LANES) {
            let items: Vec<Item<'_>> =
                cases[..size].iter().map(|c| (&c.msg[..], &c.sig[..], &c.ctx[..], &c.pk[..])).collect();
            let mut verdicts = [true; LANES];
            verify_group(p, &items, &mut verdicts[..size]);
            for (i, c) in cases[..size].iter().enumerate() {
                let alone = c.pk.len() == 2 * N && super::super::slh_verify::<N>(p, &c.msg, &c.sig, &c.ctx, &c.pk);
                assert_eq!(verdicts[i], alone, "item {i} of {size}");
            }
        }
    }

    fn damage(p: &Params, cases: &mut [Case]) {
        let fors_end = N + p.fors_sig_bytes();
        let xs = p.xmss_sig_bytes();
        let last = cases[0].sig.len() - 1;
        // One fault per region of the signature, and one per other input.
        cases[1].sig[3] ^= 1; // randomizer
        cases[2].sig[N + 5] ^= 0x80; // FORS
        cases[3].sig[fors_end + 7] ^= 2; // first WOTS+ signature
        cases[4].sig[fors_end + N * LEN + 1] ^= 4; // first authentication path
        cases[5].sig[fors_end + xs * (p.d as usize - 1) + 9] ^= 8; // top layer
        cases[6].sig[last] ^= 0x10; // last path node
        cases[7].msg.push(0);
        cases[8].ctx.push(1);
        cases[9].pk[N + 2] ^= 1; // root
        cases[10].pk[0] ^= 1; // seed
        cases[11].pk.pop();
        cases[12].sig.pop();
        cases[13].ctx = std::vec![0u8; 256];
        cases[14].msg = std::vec![7u8; 1500];
    }

    #[test]
    fn valid_groups_of_every_size_match_single_verification() {
        let (p, cases) = cases!(sha2_128f, 16);
        agree(&p, &cases);
        assert!(cases.iter().all(|c| super::super::slh_verify::<N>(&p, &c.msg, &c.sig, &c.ctx, &c.pk)));
    }

    #[test]
    fn damaged_items_match_single_verification_and_leave_neighbours_alone() {
        let (p, mut cases) = cases!(sha2_128f, 16);
        damage(&p, &mut cases);
        agree(&p, &cases);
        let items: Vec<Item<'_>> =
            cases.iter().map(|c| (&c.msg[..], &c.sig[..], &c.ctx[..], &c.pk[..])).collect();
        let mut verdicts = [false; LANES];
        verify_group(&p, &items, &mut verdicts);
        let expected: [bool; LANES] = core::array::from_fn(|i| i == 0 || i == 15);
        assert_eq!(verdicts, expected);
    }

    #[test]
    fn long_messages_take_the_segmented_path() {
        let (p, mut cases) = cases!(sha2_128f, 3);
        use crate::sha2_128f::{api, params::*};
        let mut sk = [0u8; SK_BYTES];
        let mut pk = [0u8; PK_BYTES];
        api::keygen(&[9u8; SEED_BYTES], &mut sk, &mut pk);
        cases[1].msg = std::vec![3u8; 4000];
        cases[1].sig = api::sign_deterministic(&cases[1].msg, &cases[1].ctx, &sk).unwrap();
        cases[1].pk = pk.to_vec();
        agree(&p, &cases);
    }

    #[test]
    fn small_set_matches_single_verification() {
        let (p, mut cases) = cases!(sha2_128s, 4);
        cases[2].sig[N + p.fors_sig_bytes() + 40] ^= 1;
        agree(&p, &cases);
    }
}

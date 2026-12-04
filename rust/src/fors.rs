//! FORS few-time signatures (FIPS 205 §8).

use alloc::vec::Vec;
use crate::address::{Adrs, FORS_PRF, FORS_ROOTS};
use crate::hash::{chain_blocks, pair_block, short_block, thash, thash_pair, thash_short, value, Seed};
use crate::params::{Params, K_MAX};
use crate::util::{base_2b, block, node_at, u32_at};
use crate::xmss::hash2;

/// Algorithm 14, `fors_skGen`.
#[must_use]
pub fn fors_sk_gen<const N: usize>(sk_seed: &[u8; N], seed: &Seed<N>, adrs: Adrs, idx: u32) -> [u8; N] {
    let sk_adrs = adrs.with_type(FORS_PRF).with_keypair(adrs.keypair).with_word3(idx);
    thash_short::<N>(seed, &sk_adrs, sk_seed)
}

/// Height of the subtrees that are computed in one batch: 128 leaves.
const BATCH_HEIGHT: u32 = 7;
const BATCH: usize = 128;

/// The node at height `z <= BATCH_HEIGHT`, index `i`: its `2^z` leaves
/// together, then one level at a time.
///
/// A leaf is `F` of `PRF` at the same tree index, and the two blocks differ
/// only in the address type. So each of the two is one step of
/// [`chain_blocks`] on all the leaf blocks, numbered by the tree index. A
/// node above the leaves is `H` of its children. For `n = 16` that is a
/// single SHA-256 block whose last address word is its tree index: again one
/// step, on the blocks of a level. For `n > 16` it is one SHA-512 block,
/// computed in groups where a platform backend supports it.
fn fors_batch<const N: usize>(sk_seed: &[u8; N], i: u32, z: u32, seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
    #[cfg(all(feature = "platform-sha2", target_arch = "x86_64", target_feature = "sse2"))]
    if z >= 3 && matches!(N, 16 | 24 | 32) && crate::sha256::x86::avx512_available() {
        return wide::subtree(sk_seed, i, z, seed, adrs);
    }
    #[cfg(all(feature = "platform-sha2", target_arch = "aarch64", target_endian = "little"))]
    if matches!(N, 16 | 24 | 32) && crate::sha256::arm_wide::available() {
        return arm::subtree(sk_seed, i, z, seed, adrs);
    }
    let n = 1usize << z;
    let prf_adrs = adrs.with_type(FORS_PRF).with_keypair(adrs.keypair);
    let mut blocks = [[0u8; 64]; BATCH];
    let mut start = [0u32; BATCH];
    let mut end = [0u32; BATCH];
    let mut j = 0;
    while j < n {
        let idx = (i << z).saturating_add(u32::try_from(j).expect("a batch has at most 128 leaves"));
        if let Some(b) = blocks.get_mut(j) {
            *b = short_block(&prf_adrs.with_word3(idx), sk_seed);
        }
        if let Some(x) = start.get_mut(j) {
            *x = idx;
        }
        if let Some(x) = end.get_mut(j) {
            *x = idx.saturating_add(1);
        }
        j = j.saturating_add(1);
    }
    if let Some(bs) = blocks.get_mut(0..n) {
        chain_blocks::<N>(&seed.state, bs, &start, &end);
    }
    let typ = adrs.typ.to_be_bytes()[3];
    let mut j = 0;
    while j < n {
        if let Some(b) = blocks.get_mut(j) {
            b[9] = typ;
        }
        j = j.saturating_add(1);
    }
    if let Some(bs) = blocks.get_mut(0..n) {
        chain_blocks::<N>(&seed.state, bs, &start, &end);
    }
    let mut vals = [[0u8; N]; BATCH];
    values_into::<N>(&mut vals, &blocks, n);
    let mut lvl: u32 = 1;
    let mut cnt = n >> 1;
    while lvl <= z {
        if N == 16 {
            let mut j = 0;
            while j < cnt {
                let idx = (i << z.saturating_sub(lvl)).saturating_add(u32::try_from(j).expect("a batch has at most 128 leaves"));
                let left = node_at(&vals, j.saturating_mul(2));
                let right = node_at(&vals, j.saturating_mul(2).saturating_add(1));
                if let Some(b) = blocks.get_mut(j) {
                    *b = pair_block::<N>(&adrs.with_word2(lvl).with_word3(idx), &left, &right);
                }
                if let Some(x) = start.get_mut(j) {
                    *x = idx;
                }
                if let Some(x) = end.get_mut(j) {
                    *x = idx.saturating_add(1);
                }
                j = j.saturating_add(1);
            }
            if let Some(bs) = blocks.get_mut(0..cnt) {
                chain_blocks::<N>(&seed.state, bs, &start, &end);
            }
            values_into::<N>(&mut vals, &blocks, cnt);
        } else {
            #[cfg(all(feature = "platform-sha2", any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little"))))]
            let mut j = crate::sha512::parents::parents(&seed.state512, adrs.with_word2(lvl), i << z.saturating_sub(lvl), &mut vals, cnt);
            #[cfg(not(all(feature = "platform-sha2", any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little")))))]
            let mut j = 0;
            while j < cnt {
                let idx = (i << z.saturating_sub(lvl)).saturating_add(u32::try_from(j).expect("a batch has at most 128 leaves"));
                let left = node_at(&vals, j.saturating_mul(2));
                let right = node_at(&vals, j.saturating_mul(2).saturating_add(1));
                if let Some(v) = vals.get_mut(j) {
                    *v = thash_pair::<N>(seed, &adrs.with_word2(lvl).with_word3(idx), &left, &right);
                }
                j = j.saturating_add(1);
            }
        }
        cnt >>= 1;
        lvl = lvl.saturating_add(1);
    }
    vals[0]
}

/// `vals[j] = value(blocks[j])` for `j < cnt`.
fn values_into<const N: usize>(vals: &mut [[u8; N]], blocks: &[[u8; 64]], cnt: usize) {
    let mut j = 0;
    while j < cnt {
        let x = value::<N>(&node_at(blocks, j));
        if let Some(v) = vals.get_mut(j) {
            *v = x;
        }
        j = j.saturating_add(1);
    }
}

/// Algorithm 15, `fors_node`: the node at height `z`, index `i`.
#[must_use]
pub fn fors_node<const N: usize>(sk_seed: &[u8; N], i: u32, z: u32, seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
    if z <= BATCH_HEIGHT {
        fors_batch::<N>(sk_seed, i, z, seed, adrs)
    } else {
        let lnode = fors_node::<N>(sk_seed, i.wrapping_mul(2), z.saturating_sub(1), seed, adrs);
        let rnode = fors_node::<N>(sk_seed, i.wrapping_mul(2).saturating_add(1), z.saturating_sub(1), seed, adrs);
        hash2::<N>(seed, &adrs.with_word2(z).with_word3(i), &lnode, &rnode)
    }
}

/// Algorithm 16, `fors_sign`. `md` holds at least ceil(k·a/8) bytes.
#[must_use]
pub fn fors_sign<const N: usize>(p: &Params, md: &[u8], sk_seed: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> Vec<u8> {
    let log_t = p.a;
    let indices = base_2b(md, log_t, p.k as usize);
    let mut sig: Vec<u8> = Vec::new();
    let mut i: u32 = 0;
    while i < p.k {
        let idx = u32_at(&indices, i as usize);
        let sk = fors_sk_gen::<N>(sk_seed, seed, adrs, (i << log_t).saturating_add(idx));
        sig.extend_from_slice(&sk);
        let mut j: u32 = 0;
        while j < log_t {
            let sib = (idx >> j) ^ 1;
            let node = fors_node::<N>(sk_seed, (i << log_t.saturating_sub(j)).saturating_add(sib), j, seed, adrs);
            sig.extend_from_slice(&node);
            j = j.saturating_add(1);
        }
        i = i.saturating_add(1);
    }
    sig
}

/// Algorithm 17, `fors_pkFromSig`. `sig` holds `k·(1 + a)` blocks.
///
/// The `k` trees are independent, so they are climbed together: the leaves
/// are one step of [`chain_blocks`] on `k` blocks, and for `n = 16` so is
/// each level of the authentication paths. (For `n > 16` a level is `k`
/// SHA-512 blocks, one after another.)
///
/// # Panics
///
/// Only if `p` is not one of the FIPS 205 parameter sets: an index
/// bound stated in an `expect` would fail. The Lean proofs show it
/// holds for every set.
#[must_use]
pub fn fors_pk_from_sig<const N: usize>(p: &Params, sig: &[u8], md: &[u8], seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
    #[cfg(all(feature = "platform-sha2", target_arch = "aarch64", target_endian = "little"))]
    if matches!(N, 16 | 24 | 32) && crate::sha256::arm_wide::available() {
        return arm::pk_from_sig(p, sig, md, seed, adrs);
    }
    let log_t = p.a;
    let k = p.k as usize;
    let stride = (log_t as usize).saturating_add(1);
    let indices = base_2b(md, log_t, k);
    let mut blocks = [[0u8; 64]; K_MAX];
    let mut idx = [0u32; K_MAX];
    let mut end = [0u32; K_MAX];
    let mut i = 0;
    while i < k {
        let leaf = (u32::try_from(i).expect("there are at most 35 FORS trees") << log_t).saturating_add(u32_at(&indices, i));
        let sk = block::<N>(sig, i.saturating_mul(stride));
        if let Some(b) = blocks.get_mut(i) {
            *b = short_block(&adrs.with_word2(0).with_word3(leaf), &sk);
        }
        if let Some(x) = idx.get_mut(i) {
            *x = leaf;
        }
        if let Some(x) = end.get_mut(i) {
            *x = leaf.saturating_add(1);
        }
        i = i.saturating_add(1);
    }
    if let Some(bs) = blocks.get_mut(0..k) {
        chain_blocks::<N>(&seed.state, bs, &idx, &end);
    }
    let mut vals = [[0u8; N]; K_MAX];
    values_into::<N>(&mut vals, &blocks, k);
    let mut height: u32 = 0;
    while height < log_t {
        if N == 16 {
            let mut i = 0;
            while i < k {
                let sibling = block::<N>(sig, i.saturating_mul(stride).saturating_add(1).saturating_add(height as usize));
                let cur = u32_at(&idx, i);
                let parent = cur >> 1;
                let adr = adrs.with_word2(height.saturating_add(1)).with_word3(parent);
                let node = node_at(&vals, i);
                if let Some(b) = blocks.get_mut(i) {
                    if cur & 1 == 0 {
                        *b = pair_block::<N>(&adr, &node, &sibling);
                    } else {
                        *b = pair_block::<N>(&adr, &sibling, &node);
                    }
                }
                if let Some(x) = idx.get_mut(i) {
                    *x = parent;
                }
                if let Some(x) = end.get_mut(i) {
                    *x = parent.saturating_add(1);
                }
                i = i.saturating_add(1);
            }
            if let Some(bs) = blocks.get_mut(0..k) {
                chain_blocks::<N>(&seed.state, bs, &idx, &end);
            }
            values_into::<N>(&mut vals, &blocks, k);
        } else {
            #[cfg(all(feature = "platform-sha2", any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little"))))]
            let mut i = match vals.get_mut(..k) {
                Some(vs) => crate::sha512::parents::path_parents(&seed.state512, adrs.with_word2(height.saturating_add(1)), vs, &mut idx, sig, log_t as usize, height as usize),
                None => 0,
            };
            #[cfg(not(all(feature = "platform-sha2", any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little")))))]
            let mut i = 0;
            while i < k {
                let sibling = block::<N>(sig, i.saturating_mul(stride).saturating_add(1).saturating_add(height as usize));
                let cur = u32_at(&idx, i);
                let parent = cur >> 1;
                let adr = adrs.with_word2(height.saturating_add(1)).with_word3(parent);
                let node = node_at(&vals, i);
                if let Some(v) = vals.get_mut(i) {
                    if cur & 1 == 0 {
                        *v = thash_pair::<N>(seed, &adr, &node, &sibling);
                    } else {
                        *v = thash_pair::<N>(seed, &adr, &sibling, &node);
                    }
                }
                if let Some(x) = idx.get_mut(i) {
                    *x = parent;
                }
                i = i.saturating_add(1);
            }
        }
        height = height.saturating_add(1);
    }
    let mut roots: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < k {
        roots.extend_from_slice(&node_at(&vals, i));
        i = i.saturating_add(1);
    }
    let pk_adrs = adrs.with_type(FORS_ROOTS).with_keypair(adrs.keypair);
    thash::<N>(seed, &pk_adrs, &roots)
}

#[cfg(all(feature = "platform-sha2", target_arch = "x86_64", target_feature = "sse2"))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
mod wide;

#[cfg(all(feature = "platform-sha2", target_arch = "aarch64", target_endian = "little"))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
mod arm;

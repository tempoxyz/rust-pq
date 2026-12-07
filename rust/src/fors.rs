//! FORS few-time signatures (FIPS 205 §8).

use alloc::vec::Vec;
use crate::address::{Adrs, FORS_PRF, FORS_ROOTS};
use crate::hash::{chain_blocks, pair_block, short_block, thash, thash_pair, thash_short, value, Seed};
use crate::params::{Params, K_MAX};
use crate::util::{base_2b, block};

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
///
/// # Panics
///
/// Panics if `z` exceeds the batch height bound or internal slice indexing overflows (unreachable for FIPS 205 parameters).
fn fors_batch<const N: usize>(sk_seed: &[u8; N], i: u32, z: u32, seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
    #[cfg(feature = "simd")]
    if let Some(root) = crate::backend::sha2_fors_batch(sk_seed, i, z, seed, adrs) {
        return root;
    }
    let n = 1usize << z;
    let prf_adrs = adrs.with_type(FORS_PRF).with_keypair(adrs.keypair);
    let mut blocks = [[0u8; 64]; BATCH];
    let mut start = [0u32; BATCH];
    let mut end = [0u32; BATCH];
    let mut j = 0;
    while j < n {
        let idx = (i << z).checked_add(u32::try_from(j).expect("a batch has at most 128 leaves")).expect("FORS leaf index fits in u32");
        *blocks.get_mut(j).expect("j < n <= BATCH") = short_block(&prf_adrs.with_word3(idx), sk_seed);
        *start.get_mut(j).expect("j < n <= BATCH") = idx;
        *end.get_mut(j).expect("j < n <= BATCH") = idx + 1;
        j += 1;
    }
    chain_blocks::<N>(&seed.state, blocks.get_mut(0..n).expect("n <= BATCH"), &start, &end);
    let typ = adrs.typ.to_be_bytes()[3];
    let mut j = 0;
    while j < n {
        blocks.get_mut(j).expect("j < n <= BATCH")[9] = typ;
        j += 1;
    }
    chain_blocks::<N>(&seed.state, blocks.get_mut(0..n).expect("n <= BATCH"), &start, &end);
    let mut vals = [[0u8; N]; BATCH];
    values_into::<N>(&mut vals, &blocks, n);
    let mut lvl: u32 = 1;
    let mut cnt = n >> 1;
    while lvl <= z {
        if N == 16 {
            let mut j = 0;
            while j < cnt {
                let idx = (i << (z - lvl)).checked_add(u32::try_from(j).expect("a batch has at most 128 leaves")).expect("FORS node index fits in u32");
                let left = *vals.get(2 * j).expect("2*j < 2*cnt <= BATCH");
                let right = *vals.get(2 * j + 1).expect("2*j + 1 < 2*cnt <= BATCH");
                *blocks.get_mut(j).expect("j < cnt <= BATCH") = pair_block::<N>(&adrs.with_word2(lvl).with_word3(idx), &left, &right);
                *start.get_mut(j).expect("j < cnt <= BATCH") = idx;
                *end.get_mut(j).expect("j < cnt <= BATCH") = idx + 1;
                j += 1;
            }
            chain_blocks::<N>(&seed.state, blocks.get_mut(0..cnt).expect("cnt <= BATCH"), &start, &end);
            values_into::<N>(&mut vals, &blocks, cnt);
        } else {
            #[cfg(feature = "simd")]
            let mut j = crate::backend::sha512_parents(&seed.state512, adrs.with_word2(lvl), i << (z - lvl), &mut vals, cnt);
            #[cfg(not(feature = "simd"))]
            let mut j = 0;
            while j < cnt {
                let idx = (i << (z - lvl)).checked_add(u32::try_from(j).expect("a batch has at most 128 leaves")).expect("FORS node index fits in u32");
                let left = *vals.get(2 * j).expect("2*j < 2*cnt <= BATCH");
                let right = *vals.get(2 * j + 1).expect("2*j + 1 < 2*cnt <= BATCH");
                *vals.get_mut(j).expect("j < cnt <= BATCH") = thash_pair::<N>(seed, &adrs.with_word2(lvl).with_word3(idx), &left, &right);
                j += 1;
            }
        }
        cnt >>= 1;
        lvl += 1;
    }
    vals[0]
}

/// `vals[j] = value(blocks[j])` for `j < cnt`.
///
/// # Panics
///
/// Panics if `cnt` exceeds `vals.len()` or `blocks.len()`.
fn values_into<const N: usize>(vals: &mut [[u8; N]], blocks: &[[u8; 64]], cnt: usize) {
    let mut j = 0;
    while j < cnt {
        let x = value::<N>(blocks.get(j).expect("j < cnt <= blocks.len()"));
        *vals.get_mut(j).expect("j < cnt <= vals.len()") = x;
        j += 1;
    }
}

/// Algorithm 15, `fors_node`: the node at height `z`, index `i`.
///
/// # Panics
///
/// Panics unless the node's leaves, and the index one past its last leaf, are
/// 32-bit tree indices: `(i + 1) * 2^z <= 2^32 - 1`. Every node of a FIPS 205
/// parameter set satisfies this.
#[must_use]
pub fn fors_node<const N: usize>(sk_seed: &[u8; N], i: u32, z: u32, seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
    assert!(
        z < 32 && i < u32::MAX >> z,
        "fors_node: leaf indices fit in u32"
    );
    fors_subtree::<N>(sk_seed, i, z, seed, adrs)
}

/// `fors_node` once its index has been checked.
fn fors_subtree<const N: usize>(sk_seed: &[u8; N], i: u32, z: u32, seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
    if z <= BATCH_HEIGHT {
        fors_batch::<N>(sk_seed, i, z, seed, adrs)
    } else {
        let lnode = fors_subtree::<N>(sk_seed, 2 * i, z - 1, seed, adrs);
        let rnode = fors_subtree::<N>(sk_seed, 2 * i + 1, z - 1, seed, adrs);
        thash_pair::<N>(seed, &adrs.with_word2(z).with_word3(i), &lnode, &rnode)
    }
}

/// Algorithm 16, `fors_sign`. `md` holds at least ceil(k·a/8) bytes.
#[must_use]
/// # Panics
///
/// Panics if FORS leaf or node indices overflow `u32` (unreachable for FIPS 205 parameters).
pub fn fors_sign<const N: usize>(p: &Params, md: &[u8], sk_seed: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> Vec<u8> {
    let log_t = p.a;
    let indices = base_2b(md, log_t, p.k as usize);
    let mut sig: Vec<u8> = Vec::new();
    let mut i: u32 = 0;
    while i < p.k {
        let idx = *indices.get(i as usize).expect("i < p.k == indices.len()");
        let sk = fors_sk_gen::<N>(sk_seed, seed, adrs, (i << log_t).checked_add(idx).expect("FORS leaf index fits in u32"));
        sig.extend_from_slice(&sk);
        let mut j: u32 = 0;
        while j < log_t {
            let sib = (idx >> j) ^ 1;
            let node = fors_node::<N>(sk_seed, (i << (log_t - j)).checked_add(sib).expect("FORS node index fits in u32"), j, seed, adrs);
            sig.extend_from_slice(&node);
            j += 1;
        }
        i += 1;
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
    #[cfg(feature = "simd")]
    if let Some(pk) = crate::backend::sha2_fors_pk_from_sig(p, sig, md, seed, adrs) {
        return pk;
    }
    let log_t = p.a;
    let k = p.k as usize;
    let stride = log_t as usize + 1;
    let indices = base_2b(md, log_t, k);
    let mut blocks = [[0u8; 64]; K_MAX];
    let mut idx = [0u32; K_MAX];
    let mut end = [0u32; K_MAX];
    let mut i = 0;
    while i < k {
        let leaf = (u32::try_from(i).expect("there are at most 35 FORS trees") << log_t).checked_add(indices.get(i).copied().expect("i < k == indices.len()")).expect("FORS leaf index fits in u32");
        let sk = block::<N>(sig, i * stride);
        *blocks.get_mut(i).expect("i < k <= K_MAX") = short_block(&adrs.with_word2(0).with_word3(leaf), &sk);
        *idx.get_mut(i).expect("i < k <= K_MAX") = leaf;
        *end.get_mut(i).expect("i < k <= K_MAX") = leaf + 1;
        i += 1;
    }
    chain_blocks::<N>(&seed.state, blocks.get_mut(0..k).expect("k <= K_MAX"), &idx, &end);
    let mut vals = [[0u8; N]; K_MAX];
    values_into::<N>(&mut vals, &blocks, k);
    let mut height: u32 = 0;
    while height < log_t {
        if N == 16 {
            let mut i = 0;
            while i < k {
                let sibling = block::<N>(sig, i * stride + 1 + height as usize);
                let cur = idx.get(i).copied().expect("i < k <= K_MAX");
                let parent = cur >> 1;
                let adr = adrs.with_word2(height.checked_add(1).expect("FORS height fits in u32")).with_word3(parent);
                let node = vals.get(i).copied().expect("i < k <= K_MAX");
                let slot = blocks.get_mut(i).expect("i < k <= K_MAX");
                if cur & 1 == 0 {
                    *slot = pair_block::<N>(&adr, &node, &sibling);
                } else {
                    *slot = pair_block::<N>(&adr, &sibling, &node);
                }
                *idx.get_mut(i).expect("i < k <= K_MAX") = parent;
                *end.get_mut(i).expect("i < k <= K_MAX") = parent + 1;
                i += 1;
            }
            chain_blocks::<N>(&seed.state, blocks.get_mut(0..k).expect("k <= K_MAX"), &idx, &end);
            values_into::<N>(&mut vals, &blocks, k);
        } else {
            #[cfg(feature = "simd")]
            let mut i = crate::backend::sha512_path_parents(&seed.state512, adrs.with_word2(height.checked_add(1).expect("FORS height fits in u32")), vals.get_mut(..k).expect("k <= K_MAX"), &mut idx, sig, log_t as usize, height as usize);
            #[cfg(not(feature = "simd"))]
            let mut i = 0;
            while i < k {
                let sibling = block::<N>(sig, i * stride + 1 + height as usize);
                let cur = idx.get(i).copied().expect("i < k <= K_MAX");
                let parent = cur >> 1;
                let adr = adrs.with_word2(height.checked_add(1).expect("FORS height fits in u32")).with_word3(parent);
                let node = vals.get(i).copied().expect("i < k <= K_MAX");
                let (left, right) = if cur & 1 == 0 { (node, sibling) } else { (sibling, node) };
                *vals.get_mut(i).expect("i < k <= K_MAX") = thash_pair::<N>(seed, &adr, &left, &right);
                *idx.get_mut(i).expect("i < k <= K_MAX") = parent;
                i += 1;
            }
        }
        height += 1;
    }
    let mut roots: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < k {
        roots.extend_from_slice(vals.get(i).expect("i < k <= K_MAX"));
        i += 1;
    }
    let pk_adrs = adrs.with_type(FORS_ROOTS).with_keypair(adrs.keypair);
    thash::<N>(seed, &pk_adrs, &roots)
}

#[cfg(all(feature = "simd", target_arch = "x86_64", target_feature = "sse2"))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
pub(crate) mod wide;

#[cfg(all(feature = "simd", target_arch = "aarch64", target_endian = "little"))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
pub(crate) mod arm;

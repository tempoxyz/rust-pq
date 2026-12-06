//! XMSS Merkle trees over WOTS+ keys (FIPS 205 §6).

use alloc::vec::Vec;
use crate::address::{Adrs, TREE, WOTS_HASH};
use crate::family::{Family, Sha2, XmssNode};
use crate::hash::Seed;
use crate::params::{Params, LEN2};
use crate::util::block;

/// Generic `H(PK.seed, ADRS, left ‖ right)` for hash family `F`.
#[inline]
#[must_use]
pub(crate) fn hash2_with<F: Family<N>, const N: usize>(
    seed: &F::Seed,
    adrs: &Adrs,
    left: &[u8; N],
    right: &[u8; N],
) -> [u8; N] {
    F::thash_pair(seed, adrs, left, right)
}

/// Generic Algorithm 9, `xmss_node`, for hash family `F`.
#[must_use]
pub(crate) fn xmss_node_with<F: Family<N>, const N: usize>(
    sk_seed: &[u8; N],
    i: u32,
    z: u32,
    seed: &F::Seed,
    adrs: Adrs,
) -> [u8; N] {
    if z == 0 {
        F::wots_pk_gen(sk_seed, seed, adrs.with_type(WOTS_HASH).with_keypair(i))
    } else {
        let lnode = xmss_node_with::<F, N>(sk_seed, 2 * i, z - 1, seed, adrs);
        let rnode = xmss_node_with::<F, N>(sk_seed, 2 * i + 1, z - 1, seed, adrs);
        let a = adrs.with_type(TREE).with_word2(z).with_word3(i);
        hash2_with::<F, N>(seed, &a, &lnode, &rnode)
    }
}

/// Generic Algorithm 10, `xmss_sign`, for hash family `F`.
#[must_use]
pub(crate) fn xmss_sign_with<F: XmssNode<N>, const N: usize>(
    p: &Params,
    m: &[u8; N],
    sk_seed: &[u8; N],
    idx: u32,
    seed: &F::Seed,
    adrs: Adrs,
) -> Vec<u8> {
    let mut sig = F::wots_sign(m, sk_seed, seed, adrs.with_type(WOTS_HASH).with_keypair(idx));
    let mut j: u32 = 0;
    while j < p.hp {
        let k = (idx >> j) ^ 1;
        let node = F::xmss_node(sk_seed, k, j, seed, adrs);
        sig.extend_from_slice(&node);
        j += 1;
    }
    sig
}

/// Generic authentication-path climb (Algorithm 11 lines 8–18) for hash family `F`.
///
/// # Panics
///
/// Panics if `height` overflows `u32` (unreachable for FIPS 205 parameters).
#[must_use]
pub(crate) fn climb_with<F: Family<N>, const N: usize>(
    node: [u8; N],
    idx: u32,
    auth: &[u8],
    first: usize,
    height: u32,
    seed: &F::Seed,
    adrs: Adrs,
) -> [u8; N] {
    let mut node = node;
    let mut index = idx;
    let mut k: u32 = 0;
    while k < height {
        let sibling = block::<N>(auth, first + k as usize);
        let parent = index >> 1;
        let a = adrs
            .with_word2(k.checked_add(1).expect("tree height fits in u32"))
            .with_word3(parent);
        if index & 1 == 0 {
            node = hash2_with::<F, N>(seed, &a, &node, &sibling);
        } else {
            node = hash2_with::<F, N>(seed, &a, &sibling, &node);
        }
        index = parent;
        k += 1;
    }
    node
}

/// Generic Algorithm 11, `xmss_pkFromSig`, for hash family `F`.
#[must_use]
pub(crate) fn xmss_pk_from_sig_with<F: Family<N>, const N: usize>(
    p: &Params,
    idx: u32,
    sig: &[u8],
    m: &[u8; N],
    seed: &F::Seed,
    adrs: Adrs,
) -> [u8; N] {
    let node = F::wots_pk_from_sig(sig, m, seed, adrs.with_type(WOTS_HASH).with_keypair(idx));
    climb_with::<F, N>(node, idx, sig, 2 * N + LEN2, p.hp, seed, adrs.with_type(TREE))
}

/// `H(PK.seed, ADRS, left ‖ right)`.
#[must_use]
pub fn hash2<const N: usize>(seed: &Seed<N>, adrs: &Adrs, left: &[u8; N], right: &[u8; N]) -> [u8; N] {
    crate::hash::thash_pair(seed, adrs, left, right)
}

/// Algorithm 9, `xmss_node`: the node at height `z`, index `i`.
#[must_use]
pub fn xmss_node<const N: usize>(sk_seed: &[u8; N], i: u32, z: u32, seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
    #[cfg(feature = "simd")]
    if let Some(root) = crate::backend::sha2_xmss_node(sk_seed, i, z, seed, adrs) {
        return root;
    }
    xmss_node_with::<Sha2, N>(sk_seed, i, z, seed, adrs)
}

/// Algorithm 10, `xmss_sign`: WOTS+ signature followed by the authentication path.
#[must_use]
pub fn xmss_sign<const N: usize>(
    p: &Params,
    m: &[u8; N],
    sk_seed: &[u8; N],
    idx: u32,
    seed: &Seed<N>,
    adrs: Adrs,
) -> Vec<u8> {
    xmss_sign_with::<Sha2, N>(p, m, sk_seed, idx, seed, adrs)
}

/// Climb an authentication path of `height` nodes, starting from `node` at
/// index `idx` on level 0. `auth` holds the path from block `first` onward.
/// (Algorithm 11 lines 8–18.)
///
/// # Panics
///
/// Panics if `height` overflows `u32` (unreachable for FIPS 205 parameters).
#[must_use]
pub fn climb<const N: usize>(
    node: [u8; N],
    idx: u32,
    auth: &[u8],
    first: usize,
    height: u32,
    seed: &Seed<N>,
    adrs: Adrs,
) -> [u8; N] {
    climb_with::<Sha2, N>(node, idx, auth, first, height, seed, adrs)
}

/// Algorithm 11, `xmss_pkFromSig`. `sig` holds `len + h'` blocks.
#[must_use]
pub fn xmss_pk_from_sig<const N: usize>(
    p: &Params,
    idx: u32,
    sig: &[u8],
    m: &[u8; N],
    seed: &Seed<N>,
    adrs: Adrs,
) -> [u8; N] {
    xmss_pk_from_sig_with::<Sha2, N>(p, idx, sig, m, seed, adrs)
}

#[cfg(all(feature = "simd", target_arch = "x86_64", target_feature = "sse2"))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
pub(crate) mod wide;
#[cfg(all(feature = "simd", target_arch = "aarch64", target_endian = "little"))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
pub(crate) mod arm;

//! The hypertree (FIPS 205 §7).

use alloc::vec::Vec;
use crate::address::Adrs;
use crate::family::{Sha2, XmssOps};
use crate::hash::Seed;
use crate::params::Params;

/// Generic Algorithm 12, `ht_sign`, for hash family `F`.
///
/// # Panics
///
/// Only if `p` is not one of the FIPS 205 parameter sets: an index
/// bound stated in an `expect` would fail. The Lean proofs show it
/// holds for every set.
#[must_use]
pub(crate) fn ht_sign_with<F: XmssOps<N>, const N: usize>(
    p: &Params,
    m: &[u8; N],
    sk_seed: &[u8; N],
    seed: &F::Seed,
    idx_tree: u64,
    idx_leaf: u32,
) -> Vec<u8> {
    let mut sig: Vec<u8> = Vec::new();
    let mut root = *m;
    let mut tree = idx_tree;
    let mut leaf = idx_leaf;
    let mut j: u32 = 0;
    while j < p.d {
        let adrs = Adrs::new().with_layer(j).with_tree(tree);
        #[cfg(feature = "simd")]
        if let Some((s, next)) = F::xmss_sign_root(p, &root, sk_seed, leaf, seed, adrs) {
            root = next;
            sig.extend_from_slice(&s);
            leaf = u32::try_from(tree & ((1u64 << p.hp) - 1)).expect("the leaf index is below 2^hp <= 2^9");
            tree >>= p.hp;
            j += 1;
            continue;
        }
        let s = F::xmss_sign(p, &root, sk_seed, leaf, seed, adrs);
        root = next_message_with::<F, N>(p, j, leaf, &s, &root, seed, adrs);
        sig.extend_from_slice(&s);
        leaf = u32::try_from(tree & ((1u64 << p.hp) - 1)).expect("the leaf index is below 2^hp <= 2^9");
        tree >>= p.hp;
        j += 1;
    }
    sig
}

// The next layer signs this root. The final layer has no successor.
fn next_message_with<F: XmssOps<N>, const N: usize>(
    p: &Params,
    j: u32,
    leaf: u32,
    sig: &[u8],
    message: &[u8; N],
    seed: &F::Seed,
    adrs: Adrs,
) -> [u8; N] {
    if j + 1 < p.d {
        F::xmss_pk_from_sig(p, leaf, sig, message, seed, adrs)
    } else {
        *message
    }
}

/// Generic Algorithm 13, `ht_verify`, for hash family `F`.
///
/// # Panics
///
/// Only if `p` is not one of the FIPS 205 parameter sets: an index
/// bound stated in an `expect` would fail. The Lean proofs show it
/// holds for every set.
#[must_use]
pub(crate) fn ht_verify_with<F: XmssOps<N>, const N: usize>(
    p: &Params,
    m: &[u8; N],
    sig: &[u8],
    seed: &F::Seed,
    idx_tree: u64,
    idx_leaf: u32,
    pk_root: &[u8; N],
) -> bool {
    let xs = p.xmss_sig_bytes();
    let mut node = *m;
    let mut tree = idx_tree;
    let mut leaf = idx_leaf;
    let mut j: u32 = 0;
    while j < p.d {
        let adrs = Adrs::new().with_layer(j).with_tree(tree);
        let off = (j as usize) * xs;
        let Some(layer) = sig.get(off..off + xs) else {
            return false;
        };
        node = F::xmss_pk_from_sig(p, leaf, layer, &node, seed, adrs);
        leaf = u32::try_from(tree & ((1u64 << p.hp) - 1)).expect("the leaf index is below 2^hp <= 2^9");
        tree >>= p.hp;
        j += 1;
    }
    node == *pk_root
}

/// Algorithm 12, `ht_sign`.
///
/// # Panics
///
/// Only if `p` is not one of the FIPS 205 parameter sets: an index
/// bound stated in an `expect` would fail. The Lean proofs show it
/// holds for every set.
#[must_use]
pub fn ht_sign<const N: usize>(
    p: &Params,
    m: &[u8; N],
    sk_seed: &[u8; N],
    seed: &Seed<N>,
    idx_tree: u64,
    idx_leaf: u32,
) -> Vec<u8> {
    ht_sign_with::<Sha2, N>(p, m, sk_seed, seed, idx_tree, idx_leaf)
}

/// Algorithm 13, `ht_verify`. `sig` holds `d` XMSS signatures.
///
/// # Panics
///
/// Only if `p` is not one of the FIPS 205 parameter sets: an index
/// bound stated in an `expect` would fail. The Lean proofs show it
/// holds for every set.
#[must_use]
pub fn ht_verify<const N: usize>(
    p: &Params,
    m: &[u8; N],
    sig: &[u8],
    seed: &Seed<N>,
    idx_tree: u64,
    idx_leaf: u32,
    pk_root: &[u8; N],
) -> bool {
    ht_verify_with::<Sha2, N>(p, m, sig, seed, idx_tree, idx_leaf, pk_root)
}

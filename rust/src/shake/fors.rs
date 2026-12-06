//! FORS with SHAKE256, FIPS 205 Algorithms 14–17.
use super::hash::{digest, start, thash, thash_pair, Seed};
use crate::address::{Adrs, FORS_PRF, FORS_ROOTS};
use crate::params::Params;
use crate::util::{base_2b, block};
use alloc::vec::Vec;

pub(crate) fn fors_sk_gen<const N: usize>(sk: &[u8; N], seed: &Seed<N>, adrs: Adrs, idx: u32) -> [u8; N] {
    let a = adrs
        .with_type(FORS_PRF)
        .with_keypair(adrs.keypair)
        .with_word3(idx);
    thash(seed, &a, sk)
}

pub(crate) fn fors_node<const N: usize>(sk: &[u8; N], i: u32, z: u32, seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
    #[cfg(feature = "simd")]
    if let Some(node) = crate::backend::shake_fors_node(sk, i, z, seed, adrs) {
        return node;
    }
    let a = adrs.with_word2(z).with_word3(i);
    if z == 0 {
        thash(seed, &a, &fors_sk_gen(sk, seed, adrs, i))
    } else {
        let left = fors_node(sk, 2 * i, z - 1, seed, adrs);
        let right = fors_node(sk, 2 * i + 1, z - 1, seed, adrs);
        thash_pair(seed, &a, &left, &right)
    }
}

/// Algorithm 16, `fors_sign`. `md` holds at least ceil(k·a/8) bytes.
///
/// # Panics
///
/// Panics if `p` is not a valid FIPS 205 parameter set or `md` is too short for `p.k` `p.a`-bit indices.
#[must_use]
pub fn fors_sign<const N: usize>(
    p: &Params,
    md: &[u8],
    sk_seed: &[u8; N],
    seed: &Seed<N>,
    adrs: Adrs,
) -> Vec<u8> {
    let log_t = p.a;
    let indices = base_2b(md, log_t, p.k as usize);
    #[cfg(feature = "simd")]
    if let Some(sig) = crate::backend::shake_fors_sign(p, &indices, sk_seed, seed, adrs) { return sig; }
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

/// # Panics
///
/// Panics if `p` is not a valid FIPS 205 parameter set or `md` is too short for `p.k` `p.a`-bit indices.
pub(crate) fn fors_pk_from_sig<const N: usize>(
    p: &Params,
    sig: &[u8],
    md: &[u8],
    seed: &Seed<N>,
    adrs: Adrs,
) -> [u8; N] {
    let indices = base_2b(md, p.a, p.k as usize);
    #[cfg(feature = "simd")]
    if let Some(pk) = crate::backend::shake_fors_pk_from_sig(p, &indices, sig, seed, adrs) { return pk; }
    let mut roots = start(seed, &adrs.with_type(FORS_ROOTS).with_keypair(adrs.keypair));
    let mut i = 0;
    while i < indices.len() {
        let offset = i * (p.a as usize + 1);
        let idx = (u32::try_from(i).expect("there are at most 35 FORS trees") << p.a).checked_add(*indices.get(i).expect("i < indices.len()")).expect("FORS leaf index fits in u32");
        let value = thash(
            seed,
            &adrs.with_word2(0).with_word3(idx),
            &block(sig, offset),
        );
        let mut root = value;
        let mut index = idx;
        let mut h: u32 = 0;
        while h < p.a {
            let sibling = block::<N>(sig, offset + 1 + h as usize);
            let parent = index >> 1;
            let a = adrs
                .with_word2(h.checked_add(1).expect("FORS height fits in u32"))
                .with_word3(parent);
            if index & 1 == 0 {
                root = thash_pair(seed, &a, &root, &sibling);
            } else {
                root = thash_pair(seed, &a, &sibling, &root);
            }
            index = parent;
            h += 1;
        }
        roots.absorb(&root);
        i += 1;
    }
    digest(roots)
}

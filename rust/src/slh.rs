//! SLH-DSA key generation, signing and verification (FIPS 205 §9, §10),
//! for any parameter set.
//!
//! Private key: SK.seed ‖ SK.prf ‖ PK.seed ‖ PK.root (4n bytes). Public key:
//! PK.seed ‖ PK.root (2n bytes). Randomness is always supplied by the
//! caller. `N` must be `p.n`. Keys are slices here and must have those
//! lengths; the modules `sha2_128s` … `sha2_256f` wrap these functions with
//! fixed-size array types.

use alloc::vec::Vec;
use crate::address::{Adrs, FORS_TREE};
use crate::family::{Family, HtOps, Sha2, SlhInternalOps, XmssNode};
use crate::params::Params;
use crate::util::{block, set_block, to_int};

/// Generic Algorithm 18, `slh_keygen_internal`, for hash family `F`.
///
/// # Panics
///
/// Panics if `p.d == 0` (unreachable for FIPS 205 parameters).
#[inline(never)]
pub(crate) fn slh_keygen_internal_with<F: XmssNode<N>, const N: usize>(
    p: &Params,
    sk_seed: &[u8; N],
    sk_prf: &[u8; N],
    pk_seed: &[u8; N],
    sk: &mut [u8],
    pk: &mut [u8],
) {
    let adrs = Adrs::new().with_layer(p.d.checked_sub(1).expect("FIPS 205 sets have d >= 1"));
    let seed = F::seed_ctx(pk_seed);
    #[cfg(all(feature = "threads", not(target_os = "none")))]
    let pk_root = F::parallel_keygen(p, sk_seed, &seed, adrs)
        .unwrap_or_else(|| F::xmss_node(sk_seed, 0, p.hp, &seed, adrs));
    #[cfg(not(all(feature = "threads", not(target_os = "none"))))]
    let pk_root = F::xmss_node(sk_seed, 0, p.hp, &seed, adrs);
    set_block::<N>(sk, 0, sk_seed);
    set_block::<N>(sk, 1, sk_prf);
    set_block::<N>(sk, 2, pk_seed);
    set_block::<N>(sk, 3, &pk_root);
    set_block::<N>(pk, 0, pk_seed);
    set_block::<N>(pk, 1, &pk_root);
}

/// The tree index encoded in the message digest: h − h/d bits (at most 64).
///
/// # Panics
///
/// Panics if `digest` has fewer than `p.md_bytes() + p.tree_bytes()` bytes.
fn digest_tree(p: &Params, digest: &[u8]) -> u64 {
    to_int(
        digest
            .get(p.md_bytes()..p.md_bytes() + p.tree_bytes())
            .expect("digest covers tree bytes"),
    ) & (u64::MAX >> (64 - p.tree_bits()))
}

/// The leaf index encoded in the message digest: h/d bits.
///
/// # Panics
///
/// Panics if `digest` has fewer than `p.md_bytes() + p.tree_bytes() + p.leaf_bytes()`
/// bytes or if `p.hp > 32`.
fn digest_leaf(p: &Params, digest: &[u8]) -> u32 {
    let lo = p.md_bytes() + p.tree_bytes();
    u32::try_from(
        to_int(digest.get(lo..lo + p.leaf_bytes()).expect("digest covers leaf bytes"))
            & ((1u64 << p.hp) - 1),
    )
    .expect("the leaf index is below 2^hp <= 2^9")
}

// These bodies also expand in the segmented-message entry points. Keeping
// the expansion here preserves the MIR translated by the existing proofs.
macro_rules! sign_digest {
    ($F:ty, $N:ident, $p:ident, $sk_seed:ident, $pk_seed:ident, $r:ident, $digest:ident) => {{
        let idx_tree = digest_tree($p, &$digest);
        let idx_leaf = digest_leaf($p, &$digest);
        let adrs = Adrs::new().with_tree(idx_tree).with_type(FORS_TREE).with_keypair(idx_leaf);
        let seed = <$F as Family<$N>>::seed_ctx(&$pk_seed);
        let md = &$digest[0..$p.md_bytes()];
        #[cfg(all(feature = "threads", not(target_os = "none")))]
        if let Some(sig) = <$F as Family<$N>>::parallel_sign($p, md, &$sk_seed, &seed, adrs, &$r, idx_tree, idx_leaf) {
            return sig;
        }
        let sig_fors = <$F as Family<$N>>::fors_sign($p, md, &$sk_seed, &seed, adrs);
        let pk_fors = <$F as Family<$N>>::fors_pk_from_sig($p, &sig_fors, md, &seed, adrs); #[cfg(all(feature = "ct-declassify", not(target_os = "none")))] crate::ct_declassify::public(&pk_fors);
        let sig_ht = <$F as HtOps<$N>>::ht_sign($p, &pk_fors, &$sk_seed, &seed, idx_tree, idx_leaf);
        let mut sig: Vec<u8> = Vec::new();
        sig.extend_from_slice(&$r);
        sig.extend_from_slice(&sig_fors);
        sig.extend_from_slice(&sig_ht);
        sig
    }};
}

macro_rules! verify_digest {
    ($F:ty, $N:ident, $p:ident, $pk_seed:ident, $pk_root:ident, $sig:ident, $sig_bytes:ident, $fors_end:ident, $digest:ident) => {{
        let idx_tree = digest_tree($p, &$digest);
        let idx_leaf = digest_leaf($p, &$digest);
        let adrs = Adrs::new().with_tree(idx_tree).with_type(FORS_TREE).with_keypair(idx_leaf);
        let seed = <$F as Family<$N>>::seed_ctx(&$pk_seed);
        let pk_fors = <$F as Family<$N>>::fors_pk_from_sig(
            $p,
            &$sig[$N..$fors_end],
            &$digest[0..$p.md_bytes()],
            &seed,
            adrs,
        );
        <$F as HtOps<$N>>::ht_verify($p, &pk_fors, &$sig[$fors_end..$sig_bytes], &seed, idx_tree, idx_leaf, &$pk_root)
    }};
}

/// Generic Algorithm 19, `slh_sign_internal`, for hash family `F`.
#[inline(never)]
#[must_use]
pub(crate) fn slh_sign_internal_with<F: HtOps<N>, const N: usize>(
    p: &Params,
    m: &[u8],
    sk: &[u8],
    addrnd: &[u8; N],
) -> Vec<u8> {
    let sk_seed = block::<N>(sk, 0);
    let sk_prf = block::<N>(sk, 1);
    let pk_seed = block::<N>(sk, 2);
    let pk_root = block::<N>(sk, 3);
    let r = F::prf_msg(&sk_prf, addrnd, m); #[cfg(all(feature = "ct-declassify", not(target_os = "none")))] crate::ct_declassify::public(&r);
    let digest = F::h_msg(p, &r, &pk_seed, &pk_root, m);
    sign_digest!(F, N, p, sk_seed, pk_seed, r, digest)
}

/// Generic Algorithm 20, `slh_verify_internal`, for hash family `F`.
#[must_use]
pub(crate) fn slh_verify_internal_with<F: HtOps<N>, const N: usize>(
    p: &Params,
    m: &[u8],
    sig: &[u8],
    pk: &[u8],
) -> bool {
    let sig_bytes = p.sig_bytes();
    if sig.len() != sig_bytes {
        return false;
    }
    let fors_end = N + p.fors_sig_bytes();
    let pk_seed = block::<N>(pk, 0);
    let pk_root = block::<N>(pk, 1);
    let r = block::<N>(sig, 0);
    let digest = F::h_msg(p, &r, &pk_seed, &pk_root, m);
    verify_digest!(F, N, p, pk_seed, pk_root, sig, sig_bytes, fors_end, digest)
}

/// `M' = toByte(0, 1) ‖ toByte(|ctx|, 1) ‖ ctx ‖ M` (Algorithms 22 and 24).
///
/// # Panics
///
/// Panics if `ctx.len() > 255` (all callers check `ctx.len() <= 255` first).
pub(crate) fn with_context(m: &[u8], ctx: &[u8]) -> Vec<u8> {
    let mut mp: Vec<u8> = Vec::new();
    mp.push(0);
    mp.push(u8::try_from(ctx.len()).expect("the callers check |ctx| <= 255"));
    mp.extend_from_slice(ctx);
    mp.extend_from_slice(m);
    mp
}

/// Generic Algorithm 22, `slh_sign`, for hash family `F`.
#[must_use]
pub(crate) fn slh_sign_with<F: SlhInternalOps<N>, const N: usize>(
    p: &Params,
    m: &[u8],
    ctx: &[u8],
    sk: &[u8],
    addrnd: &[u8; N],
) -> Option<Vec<u8>> {
    if ctx.len() > 255 {
        return None;
    }
    #[cfg(feature = "simd")]
    if let Some(sig) = F::slh_sign_fast(p, m, ctx, sk, addrnd) {
        return Some(sig);
    }
    let mp = with_context(m, ctx);
    Some(F::slh_sign_internal(p, &mp, sk, addrnd))
}

/// Generic Algorithm 24, `slh_verify`, for hash family `F`.
#[must_use]
pub(crate) fn slh_verify_with<F: SlhInternalOps<N>, const N: usize>(
    p: &Params,
    m: &[u8],
    sig: &[u8],
    ctx: &[u8],
    pk: &[u8],
) -> bool {
    if ctx.len() > 255 || sig.len() != p.sig_bytes() {
        return false;
    }
    #[cfg(feature = "simd")]
    if let Some(ok) = F::slh_verify_fast(p, m, sig, ctx, pk) {
        return ok;
    }
    let mp = with_context(m, ctx);
    F::slh_verify_internal(p, &mp, sig, pk)
}

/// Algorithm 18, `slh_keygen_internal`. Writes `SK` (4n bytes) to `sk` and
/// `PK` (2n bytes) to `pk`.
///
/// # Panics
///
/// Panics if `p.d == 0` (unreachable for FIPS 205 parameters).
#[inline(never)]
pub fn slh_keygen_internal<const N: usize>(
    p: &Params,
    sk_seed: &[u8; N],
    sk_prf: &[u8; N],
    pk_seed: &[u8; N],
    sk: &mut [u8],
    pk: &mut [u8],
) {
    slh_keygen_internal_with::<Sha2, N>(p, sk_seed, sk_prf, pk_seed, sk, pk);
}

/// Algorithm 19, `slh_sign_internal`. `addrnd` is the per-signature
/// randomness; pass `PK.seed` for the deterministic variant.
#[inline(never)]
#[must_use]
pub fn slh_sign_internal<const N: usize>(p: &Params, m: &[u8], sk: &[u8], addrnd: &[u8; N]) -> Vec<u8> {
    slh_sign_internal_with::<Sha2, N>(p, m, sk, addrnd)
}

/// Algorithm 20, `slh_verify_internal`.
#[must_use]
pub fn slh_verify_internal<const N: usize>(p: &Params, m: &[u8], sig: &[u8], pk: &[u8]) -> bool {
    slh_verify_internal_with::<Sha2, N>(p, m, sig, pk)
}

/// Algorithm 22, `slh_sign` (pure signing), with caller-supplied randomness.
/// Returns `None` if the context string is longer than 255 bytes.
#[must_use]
pub fn slh_sign<const N: usize>(p: &Params, m: &[u8], ctx: &[u8], sk: &[u8], addrnd: &[u8; N]) -> Option<Vec<u8>> {
    slh_sign_with::<Sha2, N>(p, m, ctx, sk, addrnd)
}

/// Algorithm 24, `slh_verify` (pure verification).
#[must_use]
pub fn slh_verify<const N: usize>(p: &Params, m: &[u8], sig: &[u8], ctx: &[u8], pk: &[u8]) -> bool {
    slh_verify_with::<Sha2, N>(p, m, sig, ctx, pk)
}

#[cfg(feature = "simd")]
pub(crate) fn shake_sign_ctx<const N: usize>(
    p: &Params,
    m: &[u8],
    ctx: &[u8],
    sk: &[u8],
    addrnd: &[u8; N],
) -> Vec<u8> {
    let sk_seed = block::<N>(sk, 0);
    let sk_prf = block::<N>(sk, 1);
    let pk_seed = block::<N>(sk, 2);
    let pk_root = block::<N>(sk, 3);
    let r = crate::shake::hash::prf_msg_ctx::<N>(&sk_prf, addrnd, ctx, m); #[cfg(all(feature = "ct-declassify", not(target_os = "none")))] crate::ct_declassify::public(&r);
    let digest = crate::shake::hash::h_msg_ctx::<N>(p, &r, &pk_seed, &pk_root, ctx, m);
    sign_digest!(crate::family::Shake, N, p, sk_seed, pk_seed, r, digest)
}

#[cfg(feature = "simd")]
pub(crate) fn shake_verify_ctx<const N: usize>(
    p: &Params,
    m: &[u8],
    ctx: &[u8],
    sig: &[u8],
    pk: &[u8],
) -> bool {
    let sig_bytes = p.sig_bytes();
    if sig.len() != sig_bytes {
        return false;
    }
    let fors_end = N + p.fors_sig_bytes();
    let pk_seed = block::<N>(pk, 0);
    let pk_root = block::<N>(pk, 1);
    let r = block::<N>(sig, 0);
    let digest = crate::shake::hash::h_msg_ctx::<N>(p, &r, &pk_seed, &pk_root, ctx, m);
    verify_digest!(crate::family::Shake, N, p, pk_seed, pk_root, sig, sig_bytes, fors_end, digest)
}

#[cfg(any(feature = "simd", feature = "cache"))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
pub(crate) mod message;

#[cfg(all(feature = "threads", not(target_os = "none")))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
pub(crate) mod parallel;

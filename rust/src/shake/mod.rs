//! SLH-DSA with SHAKE256 (FIPS 205 §11.1).
//!
//! Shares XMSS, hypertree, SLH-DSA, API, and adapter logic with the SHA-2
//! family via the `Family` trait, instantiated at
//! `Shake`.

pub mod hash;
pub mod wots;
pub mod fors;

#[cfg(all(
    feature = "simd",
    any(
        all(target_arch = "aarch64", target_endian = "little"),
        all(target_arch = "x86_64", target_feature = "sse2")
    )
))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
pub(crate) mod batch;
#[cfg(all(
    feature = "simd",
    any(
        all(target_arch = "aarch64", target_endian = "little"),
        all(target_arch = "x86_64", target_feature = "sse2")
    )
))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
pub(crate) mod fors_batch;

/// XMSS Merkle trees instantiated for SHAKE256.
pub mod xmss {
    use alloc::vec::Vec;
    use crate::address::Adrs;
    use crate::family::Shake;
    use crate::params::Params;
    use crate::shake::hash::Seed;

    /// `H(PK.seed, ADRS, left ‖ right)`.
    #[must_use]
    pub fn hash2<const N: usize>(seed: &Seed<N>, adrs: &Adrs, left: &[u8; N], right: &[u8; N]) -> [u8; N] {
        super::hash::thash_pair(seed, adrs, left, right)
    }

    /// Algorithm 9, `xmss_node`.
    #[must_use]
    pub fn xmss_node<const N: usize>(sk_seed: &[u8; N], i: u32, z: u32, seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
        crate::xmss::xmss_node_with::<Shake, N>(sk_seed, i, z, seed, adrs)
    }

    /// Algorithm 10, `xmss_sign`.
    #[must_use]
    pub fn xmss_sign<const N: usize>(
        p: &Params,
        m: &[u8; N],
        sk_seed: &[u8; N],
        idx: u32,
        seed: &Seed<N>,
        adrs: Adrs,
    ) -> Vec<u8> {
        #[cfg(feature = "simd")]
        if let Some(sig) = crate::backend::shake_xmss_sign(p, m, sk_seed, idx, seed, adrs) {
            return sig;
        }
        #[cfg(feature = "simd")]
        if let Some(sig) = crate::backend::shake_xmss_sign(p, m, sk_seed, idx, seed, adrs) {
            return sig;
        }
        crate::xmss::xmss_sign_with::<Shake, N>(p, m, sk_seed, idx, seed, adrs)
    }

    /// Climb an authentication path of `height` nodes (Algorithm 11 lines 8–18).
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
        crate::xmss::climb_with::<Shake, N>(node, idx, auth, first, height, seed, adrs)
    }

    /// Algorithm 11, `xmss_pkFromSig`.
    #[must_use]
    pub fn xmss_pk_from_sig<const N: usize>(
        p: &Params,
        idx: u32,
        sig: &[u8],
        m: &[u8; N],
        seed: &Seed<N>,
        adrs: Adrs,
    ) -> [u8; N] {
        crate::xmss::xmss_pk_from_sig_with::<Shake, N>(p, idx, sig, m, seed, adrs)
    }
}

/// Hypertree operations instantiated for SHAKE256.
pub mod ht {
    use alloc::vec::Vec;
    use crate::family::Shake;
    use crate::params::Params;
    use crate::shake::hash::Seed;

    /// Algorithm 12, `ht_sign`.
    ///
    /// # Panics
    ///
    /// Only if `p` is not one of the FIPS 205 parameter sets.
    #[must_use]
    pub fn ht_sign<const N: usize>(
        p: &Params,
        m: &[u8; N],
        sk_seed: &[u8; N],
        seed: &Seed<N>,
        idx_tree: u64,
        idx_leaf: u32,
    ) -> Vec<u8> {
        crate::ht::ht_sign_with::<Shake, N>(p, m, sk_seed, seed, idx_tree, idx_leaf)
    }

    /// Algorithm 13, `ht_verify`.
    ///
    /// # Panics
    ///
    /// Only if `p` is not one of the FIPS 205 parameter sets.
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
        crate::ht::ht_verify_with::<Shake, N>(p, m, sig, seed, idx_tree, idx_leaf, pk_root)
    }
}

/// SLH-DSA core operations instantiated for SHAKE256.
pub mod slh {
    use alloc::vec::Vec;
    use crate::family::Shake;
    use crate::params::Params;

    /// Algorithm 18, `slh_keygen_internal`.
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
        crate::slh::slh_keygen_internal_with::<Shake, N>(p, sk_seed, sk_prf, pk_seed, sk, pk);
    }

    /// Algorithm 19, `slh_sign_internal`.
    #[inline(never)]
    #[must_use]
    pub fn slh_sign_internal<const N: usize>(p: &Params, m: &[u8], sk: &[u8], addrnd: &[u8; N]) -> Vec<u8> {
        crate::slh::slh_sign_internal_with::<Shake, N>(p, m, sk, addrnd)
    }

    /// Algorithm 20, `slh_verify_internal`.
    #[must_use]
    pub fn slh_verify_internal<const N: usize>(p: &Params, m: &[u8], sig: &[u8], pk: &[u8]) -> bool {
        crate::slh::slh_verify_internal_with::<Shake, N>(p, m, sig, pk)
    }

    /// Algorithm 22, `slh_sign`.
    #[must_use]
    pub fn slh_sign<const N: usize>(p: &Params, m: &[u8], ctx: &[u8], sk: &[u8], addrnd: &[u8; N]) -> Option<Vec<u8>> {
        crate::slh::slh_sign_with::<Shake, N>(p, m, ctx, sk, addrnd)
    }

    /// Algorithm 24, `slh_verify`.
    #[must_use]
    pub fn slh_verify<const N: usize>(p: &Params, m: &[u8], sig: &[u8], ctx: &[u8], pk: &[u8]) -> bool {
        crate::slh::slh_verify_with::<Shake, N>(p, m, sig, ctx, pk)
    }
}

/// High-level API instantiated for SHAKE256.
pub mod api {
    use alloc::vec::Vec;
    use crate::params::{Params, SecurityParam, ValidSecurityParam};
    use crate::util::block;
    use super::slh::{slh_keygen_internal, slh_sign, slh_verify};

    pub use crate::api::public_key;

    /// Algorithm 21, `slh_keygen`.
    #[inline(never)]
    pub fn keygen<const N: usize>(p: &Params, seeds: &[u8], sk: &mut [u8], pk: &mut [u8])
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        let sk_seed = block::<N>(seeds, 0);
        let sk_prf = block::<N>(seeds, 1);
        let pk_seed = block::<N>(seeds, 2);
        slh_keygen_internal::<N>(p, &sk_seed, &sk_prf, &pk_seed, sk, pk);
    }

    /// Algorithm 22, `slh_sign` (hedged).
    #[must_use]
    pub fn sign<const N: usize>(p: &Params, m: &[u8], ctx: &[u8], sk: &[u8], addrnd: &[u8; N]) -> Option<Vec<u8>>
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        slh_sign::<N>(p, m, ctx, sk, addrnd)
    }

    /// Algorithm 22, `slh_sign` (deterministic).
    #[must_use]
    pub fn sign_deterministic<const N: usize>(p: &Params, m: &[u8], ctx: &[u8], sk: &[u8]) -> Option<Vec<u8>>
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        let pk_seed = block::<N>(sk, 2);
        slh_sign::<N>(p, m, ctx, sk, &pk_seed)
    }

    /// Algorithm 24, `slh_verify`.
    #[must_use]
    pub fn verify<const N: usize>(p: &Params, m: &[u8], sig: &[u8], ctx: &[u8], pk: &[u8]) -> bool
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        slh_verify::<N>(p, m, sig, ctx, pk)
    }
}

/// RustCrypto-style adapter instantiated for SHAKE256.
pub mod adapter {
    use crate::family::Shake;
    use crate::params::{Params, SecurityParam, ValidSecurityParam};

    pub use crate::adapter::{
        bytes_equal, join, der_encode_into, public_key_from, signature_from, signing_key_from,
    };

    /// Algorithm 22 into `sig`.
    #[must_use]
    pub fn sign_into<const N: usize>(
        p: &Params,
        m: &[u8],
        ctx: &[u8],
        sk: &[u8],
        addrnd: Option<&[u8]>,
        sig: &mut [u8],
    ) -> bool
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        crate::adapter::sign_into_with::<Shake, N>(p, m, ctx, sk, addrnd, sig)
    }

    /// Algorithm 19 into `sig` (feature `hazmat`).
    #[cfg(feature = "hazmat")]
    #[must_use]
    pub fn sign_internal_into<const N: usize>(
        p: &Params,
        m: &[u8],
        sk: &[u8],
        addrnd: Option<&[u8]>,
        sig: &mut [u8],
    ) -> bool
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        crate::adapter::sign_internal_into_with::<Shake, N>(p, m, sk, addrnd, sig)
    }

    /// Algorithm 20 (feature `hazmat`).
    #[cfg(feature = "hazmat")]
    #[must_use]
    pub fn verify_internal<const N: usize>(p: &Params, m: &[u8], sig: &[u8], pk: &[u8]) -> bool
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        crate::adapter::verify_internal_with::<Shake, N>(p, m, sig, pk)
    }

    /// Algorithm 21 into `sk` and `pk`.
    #[inline(never)]
    #[must_use]
    pub fn keygen_into<const N: usize>(p: &Params, seeds: &[u8], sk: &mut [u8], pk: &mut [u8]) -> bool
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        crate::adapter::keygen_into_with::<Shake, N>(p, seeds, sk, pk)
    }

    /// Algorithm 18 into `sk` and `pk`.
    #[inline(never)]
    #[must_use]
    pub fn keygen_seeds<const N: usize>(
        p: &Params,
        sk_seed: &[u8],
        sk_prf: &[u8],
        pk_seed: &[u8],
        sk: &mut [u8],
        pk: &mut [u8],
    ) -> bool
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        crate::adapter::keygen_seeds_with::<Shake, N>(p, sk_seed, sk_prf, pk_seed, sk, pk)
    }

    /// Algorithm 24.
    #[must_use]
    pub fn verify<const N: usize>(p: &Params, m: &[u8], sig: &[u8], ctx: &[u8], pk: &[u8]) -> bool
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        crate::adapter::verify_with::<Shake, N>(p, m, sig, ctx, pk)
    }

    /// Checked signing-key deserialization.
    ///
    /// # Panics
    ///
    /// Only if `N > 32` (outside FIPS 205, where `N ∈ {16, 24, 32}`).
    #[inline(never)]
    #[must_use]
    pub fn signing_key_from_checked<const N: usize>(
        p: &Params,
        bytes: &[u8],
        sk: &mut [u8],
        pk: &mut [u8],
    ) -> bool
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        crate::adapter::signing_key_from_checked_with::<Shake, N>(p, bytes, sk, pk)
    }
}

#[cfg(all(
    feature = "threads",
    not(target_os = "none"),
    feature = "simd",
    any(
        all(target_arch = "aarch64", target_endian = "little"),
        all(target_arch = "x86_64", target_feature = "sse2")
    )
))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in parallel SIMD helper")]
pub(crate) fn fors_simd_secrets<const N: usize>(
    sk: &[u8; N],
    seed: &[u8; N],
    addr: crate::address::Adrs,
    indices: [u32; crate::shake256::parallel::WIDTH],
    active: usize,
) -> [[u8; N]; crate::shake256::parallel::WIDTH] {
    let prf = addr
        .with_type(crate::address::FORS_PRF)
        .with_keypair(addr.keypair);
    batch::short_active(
        seed,
        &indices.map(|i| prf.with_word3(i)),
        &[*sk; crate::shake256::parallel::WIDTH],
        active,
    )
}

#[cfg(all(
    feature = "threads",
    not(target_os = "none"),
    feature = "simd",
    any(
        all(target_arch = "aarch64", target_endian = "little"),
        all(target_arch = "x86_64", target_feature = "sse2")
    )
))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in parallel SIMD helper")]
pub(crate) fn fors_simd_nodes_active<const N: usize>(
    sk: &[u8; N],
    seed: &[u8; N],
    addr: crate::address::Adrs,
    indices: [u32; crate::shake256::parallel::WIDTH],
    active: usize,
    level: u32,
) -> [[u8; N]; crate::shake256::parallel::WIDTH] {
    use crate::shake256::parallel::WIDTH;
    if WIDTH == 8 && level >= 3 {
        let mut out = [[0u8; N]; WIDTH];
        for lane in 0..active {
            out[lane] = fors_batch::fors_subtree_horiz(sk, seed, addr, indices[lane], level);
        }
        return out;
    }
    if level == 0 {
        fors_batch::fors_leaves_fused(sk, seed, addr, &indices, active)
    } else {
        let left = fors_simd_nodes_active(sk, seed, addr, indices.map(|i| i * 2), active, level - 1);
        let right = fors_simd_nodes_active(
            sk,
            seed,
            addr,
            indices.map(|i| i * 2 + 1),
            active,
            level - 1,
        );
        let addresses = indices.map(|i| addr.with_word2(level).with_word3(i));
        batch::pair_active(seed, &addresses, &left, &right, active)
    }
}

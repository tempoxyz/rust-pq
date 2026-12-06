//! The two hash families of FIPS 205.

use alloc::vec::Vec;
use crate::address::Adrs;
use crate::params::Params;

/// The underlying hash family of an SLH-DSA parameter set.
#[cfg(any(feature = "cache", feature = "prehash"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HashFamily {
    /// FIPS 205 §11.2 SHA-2 instantiation (SHA-256 / SHA-512).
    Sha2,
    /// FIPS 205 §11.1 SHAKE instantiation (SHAKE256).
    Shake,
}

/// Marker type for the FIPS 205 §11.2 SHA-2 hash family.
pub(crate) struct Sha2;

/// Marker type for the FIPS 205 §11.1 SHAKE256 hash family.
pub(crate) struct Shake;

/// Family-specific cryptographic primitives shared by XMSS, hypertree, SLH-DSA,
/// API, and adapter layers via static monomorphization.
pub(crate) trait Family<const N: usize> {
    /// Precomputed public-seed context passed through tree and signature operations.
    type Seed;

    /// Precompute the seed context for `pk_seed`.
    fn seed_ctx(pk_seed: &[u8; N]) -> Self::Seed;

    /// Two-child tweakable hash `H(PK.seed, ADRS, left || right)`.
    fn thash_pair(seed: &Self::Seed, adrs: &Adrs, left: &[u8; N], right: &[u8; N]) -> [u8; N];

    /// Algorithm 6, `wots_pkGen`.
    fn wots_pk_gen(sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> [u8; N];

    /// Algorithm 7, `wots_sign`.
    fn wots_sign(m: &[u8; N], sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> Vec<u8>;

    /// Algorithm 8, `wots_pkFromSig`.
    fn wots_pk_from_sig(sig: &[u8], m: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> [u8; N];

    /// Algorithm 16, `fors_sign`.
    fn fors_sign(p: &Params, md: &[u8], sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> Vec<u8>;

    /// Algorithm 17, `fors_pkFromSig`.
    fn fors_pk_from_sig(p: &Params, sig: &[u8], md: &[u8], seed: &Self::Seed, adrs: Adrs) -> [u8; N];

    /// `PRF_msg(SK.prf, opt_rand, M)`.
    fn prf_msg(sk_prf: &[u8; N], opt_rand: &[u8; N], m: &[u8]) -> [u8; N];

    /// `H_msg(R, PK.seed, PK.root, M)`.
    fn h_msg(p: &Params, r: &[u8; N], pk_seed: &[u8; N], pk_root: &[u8; N], m: &[u8]) -> Vec<u8>;

    /// Optional SIMD fast path for `xmss_node` at every recursive level.
    #[cfg(feature = "simd")]
    fn xmss_node_simd(
        sk_seed: &[u8; N],
        i: u32,
        z: u32,
        seed: &Self::Seed,
        adrs: Adrs,
    ) -> Option<[u8; N]>;






    /// Optional threaded fast path for key generation.
    #[cfg(all(feature = "threads", not(target_os = "none")))]
    fn parallel_keygen(p: &Params, sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> Option<[u8; N]>;

    /// Optional threaded fast path for signing.
    #[cfg(all(feature = "threads", not(target_os = "none")))]
    #[allow(clippy::too_many_arguments, reason = "signing state of slh_sign_internal")]
    fn parallel_sign(
        p: &Params,
        md: &[u8],
        sk_seed: &[u8; N],
        seed: &Self::Seed,
        adrs: Adrs,
        r: &[u8; N],
        idx_tree: u64,
        idx_leaf: u32,
    ) -> Option<Vec<u8>>;

    /// Algorithm 14, `fors_skGen` (used by parallel signing).
    #[cfg(all(feature = "threads", not(target_os = "none")))]
    fn fors_sk_gen(sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs, idx: u32) -> [u8; N];

    /// Algorithm 15, `fors_node` (used by parallel signing).
    #[cfg(all(feature = "threads", not(target_os = "none")))]
    fn fors_node(sk_seed: &[u8; N], i: u32, z: u32, seed: &Self::Seed, adrs: Adrs) -> [u8; N];

    /// Whether SHAKE SIMD FORS batching is active for this family and CPU.
    #[cfg(all(
        feature = "threads",
        not(target_os = "none"),
        feature = "simd",
        any(
            all(target_arch = "aarch64", target_endian = "little"),
            all(target_arch = "x86_64", target_feature = "sse2")
        )
    ))]
    fn shake_fors_simd_available() -> bool;

    /// Compute `active` FORS secret values in parallel SIMD lanes (SHAKE only).
    #[cfg(all(
        feature = "threads",
        not(target_os = "none"),
        feature = "simd",
        any(
            all(target_arch = "aarch64", target_endian = "little"),
            all(target_arch = "x86_64", target_feature = "sse2")
        )
    ))]
    fn shake_fors_simd_secrets(
        sk: &[u8; N],
        seed: &Self::Seed,
        addr: Adrs,
        indices: [u32; crate::shake256::parallel::WIDTH],
        active: usize,
    ) -> [[u8; N]; crate::shake256::parallel::WIDTH];

    /// Compute `active` FORS tree nodes at `level` in parallel SIMD lanes (SHAKE only).
    #[cfg(all(
        feature = "threads",
        not(target_os = "none"),
        feature = "simd",
        any(
            all(target_arch = "aarch64", target_endian = "little"),
            all(target_arch = "x86_64", target_feature = "sse2")
        )
    ))]
    fn shake_fors_simd_nodes_active(
        sk: &[u8; N],
        seed: &Self::Seed,
        addr: Adrs,
        indices: [u32; crate::shake256::parallel::WIDTH],
        active: usize,
        level: u32,
    ) -> [[u8; N]; crate::shake256::parallel::WIDTH];
}

impl<const N: usize> Family<N> for Sha2 {
    type Seed = crate::hash::Seed<N>;

    #[inline]
    fn seed_ctx(pk_seed: &[u8; N]) -> Self::Seed {
        crate::hash::seed_ctx::<N>(pk_seed)
    }

    #[inline]
    fn thash_pair(seed: &Self::Seed, adrs: &Adrs, left: &[u8; N], right: &[u8; N]) -> [u8; N] {
        crate::hash::thash_pair::<N>(seed, adrs, left, right)
    }

    #[inline]
    fn wots_pk_gen(sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> [u8; N] {
        crate::wots::wots_pk_gen::<N>(sk_seed, seed, adrs)
    }

    #[inline]
    fn wots_sign(m: &[u8; N], sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> Vec<u8> {
        crate::wots::wots_sign::<N>(m, sk_seed, seed, adrs)
    }

    #[inline]
    fn wots_pk_from_sig(sig: &[u8], m: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> [u8; N] {
        crate::wots::wots_pk_from_sig::<N>(sig, m, seed, adrs)
    }

    #[inline]
    fn fors_sign(p: &Params, md: &[u8], sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> Vec<u8> {
        crate::fors::fors_sign::<N>(p, md, sk_seed, seed, adrs)
    }

    #[inline]
    fn fors_pk_from_sig(p: &Params, sig: &[u8], md: &[u8], seed: &Self::Seed, adrs: Adrs) -> [u8; N] {
        crate::fors::fors_pk_from_sig::<N>(p, sig, md, seed, adrs)
    }

    #[inline]
    fn prf_msg(sk_prf: &[u8; N], opt_rand: &[u8; N], m: &[u8]) -> [u8; N] {
        crate::hash::prf_msg::<N>(sk_prf, opt_rand, m)
    }

    #[inline]
    fn h_msg(p: &Params, r: &[u8; N], pk_seed: &[u8; N], pk_root: &[u8; N], m: &[u8]) -> Vec<u8> {
        crate::hash::h_msg::<N>(p, r, pk_seed, pk_root, m)
    }

    #[cfg(feature = "simd")]
    #[inline]
    fn xmss_node_simd(
        sk_seed: &[u8; N],
        i: u32,
        z: u32,
        seed: &Self::Seed,
        adrs: Adrs,
    ) -> Option<[u8; N]> {
        crate::backend::sha2_xmss_node(sk_seed, i, z, seed, adrs)
    }






    #[cfg(all(feature = "threads", not(target_os = "none")))]
    #[inline]
    fn parallel_keygen(p: &Params, sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> Option<[u8; N]> {
        crate::slh::parallel::keygen::<Self, N>(p, sk_seed, seed, adrs)
    }

    #[cfg(all(feature = "threads", not(target_os = "none")))]
    #[inline]
    fn parallel_sign(
        p: &Params,
        md: &[u8],
        sk_seed: &[u8; N],
        seed: &Self::Seed,
        adrs: Adrs,
        r: &[u8; N],
        idx_tree: u64,
        idx_leaf: u32,
    ) -> Option<Vec<u8>> {
        crate::slh::parallel::sign::<Self, N>(p, md, sk_seed, seed, adrs, r, idx_tree, idx_leaf)
    }

    #[cfg(all(feature = "threads", not(target_os = "none")))]
    #[inline]
    fn fors_sk_gen(sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs, idx: u32) -> [u8; N] {
        crate::fors::fors_sk_gen::<N>(sk_seed, seed, adrs, idx)
    }

    #[cfg(all(feature = "threads", not(target_os = "none")))]
    #[inline]
    fn fors_node(sk_seed: &[u8; N], i: u32, z: u32, seed: &Self::Seed, adrs: Adrs) -> [u8; N] {
        crate::fors::fors_node::<N>(sk_seed, i, z, seed, adrs)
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
    #[inline]
    fn shake_fors_simd_available() -> bool {
        false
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
    #[inline]
    fn shake_fors_simd_secrets(
        _sk: &[u8; N],
        _seed: &Self::Seed,
        _addr: Adrs,
        _indices: [u32; crate::shake256::parallel::WIDTH],
        _active: usize,
    ) -> [[u8; N]; crate::shake256::parallel::WIDTH] {
        [[0u8; N]; crate::shake256::parallel::WIDTH]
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
    #[inline]
    fn shake_fors_simd_nodes_active(
        _sk: &[u8; N],
        _seed: &Self::Seed,
        _addr: Adrs,
        _indices: [u32; crate::shake256::parallel::WIDTH],
        _active: usize,
        _level: u32,
    ) -> [[u8; N]; crate::shake256::parallel::WIDTH] {
        [[0u8; N]; crate::shake256::parallel::WIDTH]
    }
}

impl<const N: usize> Family<N> for Shake {
    type Seed = crate::shake::hash::Seed<N>;

    #[inline]
    fn seed_ctx(pk_seed: &[u8; N]) -> Self::Seed {
        crate::shake::hash::seed_ctx::<N>(pk_seed)
    }

    #[inline]
    fn thash_pair(seed: &Self::Seed, adrs: &Adrs, left: &[u8; N], right: &[u8; N]) -> [u8; N] {
        crate::shake::hash::thash_pair::<N>(seed, adrs, left, right)
    }

    #[inline]
    fn wots_pk_gen(sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> [u8; N] {
        crate::shake::wots::wots_pk_gen::<N>(sk_seed, seed, adrs)
    }

    #[inline]
    fn wots_sign(m: &[u8; N], sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> Vec<u8> {
        crate::shake::wots::wots_sign::<N>(m, sk_seed, seed, adrs)
    }

    #[inline]
    fn wots_pk_from_sig(sig: &[u8], m: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> [u8; N] {
        crate::shake::wots::wots_pk_from_sig::<N>(sig, m, seed, adrs)
    }

    #[inline]
    fn fors_sign(p: &Params, md: &[u8], sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> Vec<u8> {
        crate::shake::fors::fors_sign::<N>(p, md, sk_seed, seed, adrs)
    }

    #[inline]
    fn fors_pk_from_sig(p: &Params, sig: &[u8], md: &[u8], seed: &Self::Seed, adrs: Adrs) -> [u8; N] {
        crate::shake::fors::fors_pk_from_sig::<N>(p, sig, md, seed, adrs)
    }

    #[inline]
    fn prf_msg(sk_prf: &[u8; N], opt_rand: &[u8; N], m: &[u8]) -> [u8; N] {
        crate::shake::hash::prf_msg::<N>(sk_prf, opt_rand, m)
    }

    #[inline]
    fn h_msg(p: &Params, r: &[u8; N], pk_seed: &[u8; N], pk_root: &[u8; N], m: &[u8]) -> Vec<u8> {
        crate::shake::hash::h_msg::<N>(p, r, pk_seed, pk_root, m)
    }

    #[cfg(feature = "simd")]
    #[inline]
    fn xmss_node_simd(
        sk_seed: &[u8; N],
        i: u32,
        z: u32,
        seed: &Self::Seed,
        adrs: Adrs,
    ) -> Option<[u8; N]> {
        crate::backend::shake_xmss_node(sk_seed, seed, i, z, adrs)
    }






    #[cfg(all(feature = "threads", not(target_os = "none")))]
    #[inline]
    fn parallel_keygen(p: &Params, sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> Option<[u8; N]> {
        crate::slh::parallel::keygen::<Self, N>(p, sk_seed, seed, adrs)
    }

    #[cfg(all(feature = "threads", not(target_os = "none")))]
    #[inline]
    fn parallel_sign(
        p: &Params,
        md: &[u8],
        sk_seed: &[u8; N],
        seed: &Self::Seed,
        adrs: Adrs,
        r: &[u8; N],
        idx_tree: u64,
        idx_leaf: u32,
    ) -> Option<Vec<u8>> {
        crate::slh::parallel::sign::<Self, N>(p, md, sk_seed, seed, adrs, r, idx_tree, idx_leaf)
    }

    #[cfg(all(feature = "threads", not(target_os = "none")))]
    #[inline]
    fn fors_sk_gen(sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs, idx: u32) -> [u8; N] {
        crate::shake::fors::fors_sk_gen::<N>(sk_seed, seed, adrs, idx)
    }

    #[cfg(all(feature = "threads", not(target_os = "none")))]
    #[inline]
    fn fors_node(sk_seed: &[u8; N], i: u32, z: u32, seed: &Self::Seed, adrs: Adrs) -> [u8; N] {
        crate::shake::fors::fors_node::<N>(sk_seed, i, z, seed, adrs)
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
    #[inline]
    fn shake_fors_simd_available() -> bool {
        crate::shake::batch::available::<N>()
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
    #[inline]
    fn shake_fors_simd_secrets(
        sk: &[u8; N],
        seed: &Self::Seed,
        addr: Adrs,
        indices: [u32; crate::shake256::parallel::WIDTH],
        active: usize,
    ) -> [[u8; N]; crate::shake256::parallel::WIDTH] {
        crate::shake::fors_simd_secrets(sk, seed, addr, indices, active)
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
    #[inline]
    fn shake_fors_simd_nodes_active(
        sk: &[u8; N],
        seed: &Self::Seed,
        addr: Adrs,
        indices: [u32; crate::shake256::parallel::WIDTH],
        active: usize,
        level: u32,
    ) -> [[u8; N]; crate::shake256::parallel::WIDTH] {
        crate::shake::fors_simd_nodes_active(sk, seed, addr, indices, active, level)
    }
}

/// XMSS tree-node layer boundary, routing through each family's public
/// `xmss_node` wrapper so platform-specialized proofs can substitute at the
/// XMSS boundary.
pub(crate) trait XmssNode<const N: usize>: Family<N> {
    /// Algorithm 9, `xmss_node`.
    fn xmss_node(sk_seed: &[u8; N], i: u32, z: u32, seed: &Self::Seed, adrs: Adrs) -> [u8; N];
}

impl<const N: usize> XmssNode<N> for Sha2 {
    #[inline]
    fn xmss_node(sk_seed: &[u8; N], i: u32, z: u32, seed: &Self::Seed, adrs: Adrs) -> [u8; N] {
        crate::xmss::xmss_node::<N>(sk_seed, i, z, seed, adrs)
    }
}

impl<const N: usize> XmssNode<N> for Shake {
    #[inline]
    fn xmss_node(sk_seed: &[u8; N], i: u32, z: u32, seed: &Self::Seed, adrs: Adrs) -> [u8; N] {
        crate::shake::xmss::xmss_node::<N>(sk_seed, i, z, seed, adrs)
    }
}

/// XMSS signing and verification layer boundary used by the hypertree layer.
pub(crate) trait XmssOps<const N: usize> {
    /// Precomputed public-seed context.
    type Seed;

    /// Algorithm 10, `xmss_sign`.
    fn xmss_sign(
        p: &Params,
        m: &[u8; N],
        sk_seed: &[u8; N],
        idx: u32,
        seed: &Self::Seed,
        adrs: Adrs,
    ) -> Vec<u8>;

    /// Algorithm 11, `xmss_pkFromSig`.
    fn xmss_pk_from_sig(
        p: &Params,
        idx: u32,
        sig: &[u8],
        m: &[u8; N],
        seed: &Self::Seed,
        adrs: Adrs,
    ) -> [u8; N];

    /// `xmss_sign` together with the root the signature authenticates, where
    /// a batched signer already holds the signing leaf's public key.
    #[cfg(feature = "simd")]
    #[inline]
    fn xmss_sign_root(
        _p: &Params,
        _m: &[u8; N],
        _sk_seed: &[u8; N],
        _idx: u32,
        _seed: &Self::Seed,
        _adrs: Adrs,
    ) -> Option<(Vec<u8>, [u8; N])> {
        None
    }
}

impl<const N: usize> XmssOps<N> for Sha2 {
    type Seed = crate::hash::Seed<N>;

    #[inline]
    fn xmss_sign(
        p: &Params,
        m: &[u8; N],
        sk_seed: &[u8; N],
        idx: u32,
        seed: &Self::Seed,
        adrs: Adrs,
    ) -> Vec<u8> {
        crate::xmss::xmss_sign::<N>(p, m, sk_seed, idx, seed, adrs)
    }

    #[cfg(feature = "simd")]
    #[inline]
    fn xmss_sign_root(
        p: &Params,
        m: &[u8; N],
        sk_seed: &[u8; N],
        idx: u32,
        seed: &Self::Seed,
        adrs: Adrs,
    ) -> Option<(Vec<u8>, [u8; N])> {
        crate::backend::sha2_xmss_sign_root(p, m, sk_seed, idx, seed, adrs)
    }

    #[inline]
    fn xmss_pk_from_sig(
        p: &Params,
        idx: u32,
        sig: &[u8],
        m: &[u8; N],
        seed: &Self::Seed,
        adrs: Adrs,
    ) -> [u8; N] {
        crate::xmss::xmss_pk_from_sig::<N>(p, idx, sig, m, seed, adrs)
    }
}

impl<const N: usize> XmssOps<N> for Shake {
    type Seed = crate::shake::hash::Seed<N>;

    #[inline]
    fn xmss_sign(
        p: &Params,
        m: &[u8; N],
        sk_seed: &[u8; N],
        idx: u32,
        seed: &Self::Seed,
        adrs: Adrs,
    ) -> Vec<u8> {
        crate::shake::xmss::xmss_sign::<N>(p, m, sk_seed, idx, seed, adrs)
    }

    #[cfg(feature = "simd")]
    #[inline]
    fn xmss_sign_root(
        p: &Params,
        m: &[u8; N],
        sk_seed: &[u8; N],
        idx: u32,
        seed: &Self::Seed,
        adrs: Adrs,
    ) -> Option<(Vec<u8>, [u8; N])> {
        crate::backend::shake_xmss_sign_root(p, m, sk_seed, idx, seed, adrs)
    }

    #[inline]
    fn xmss_pk_from_sig(
        p: &Params,
        idx: u32,
        sig: &[u8],
        m: &[u8; N],
        seed: &Self::Seed,
        adrs: Adrs,
    ) -> [u8; N] {
        crate::shake::xmss::xmss_pk_from_sig::<N>(p, idx, sig, m, seed, adrs)
    }
}

/// Hypertree layer boundary used by SLH-DSA internal signing and verification.
pub(crate) trait HtOps<const N: usize>: Family<N> {
    /// Algorithm 12, `ht_sign`.
    fn ht_sign(
        p: &Params,
        m: &[u8; N],
        sk_seed: &[u8; N],
        seed: &Self::Seed,
        idx_tree: u64,
        idx_leaf: u32,
    ) -> Vec<u8>;

    /// Algorithm 13, `ht_verify`.
    fn ht_verify(
        p: &Params,
        m: &[u8; N],
        sig: &[u8],
        seed: &Self::Seed,
        idx_tree: u64,
        idx_leaf: u32,
        pk_root: &[u8; N],
    ) -> bool;
}

impl<const N: usize> HtOps<N> for Sha2 {
    #[inline]
    fn ht_sign(
        p: &Params,
        m: &[u8; N],
        sk_seed: &[u8; N],
        seed: &Self::Seed,
        idx_tree: u64,
        idx_leaf: u32,
    ) -> Vec<u8> {
        crate::ht::ht_sign::<N>(p, m, sk_seed, seed, idx_tree, idx_leaf)
    }

    #[inline]
    fn ht_verify(
        p: &Params,
        m: &[u8; N],
        sig: &[u8],
        seed: &Self::Seed,
        idx_tree: u64,
        idx_leaf: u32,
        pk_root: &[u8; N],
    ) -> bool {
        crate::ht::ht_verify::<N>(p, m, sig, seed, idx_tree, idx_leaf, pk_root)
    }
}

impl<const N: usize> HtOps<N> for Shake {
    #[inline]
    fn ht_sign(
        p: &Params,
        m: &[u8; N],
        sk_seed: &[u8; N],
        seed: &Self::Seed,
        idx_tree: u64,
        idx_leaf: u32,
    ) -> Vec<u8> {
        crate::shake::ht::ht_sign::<N>(p, m, sk_seed, seed, idx_tree, idx_leaf)
    }

    #[inline]
    fn ht_verify(
        p: &Params,
        m: &[u8; N],
        sig: &[u8],
        seed: &Self::Seed,
        idx_tree: u64,
        idx_leaf: u32,
        pk_root: &[u8; N],
    ) -> bool {
        crate::shake::ht::ht_verify::<N>(p, m, sig, seed, idx_tree, idx_leaf, pk_root)
    }
}

/// Internal SLH-DSA layer boundary used by pure signing/verification and the
/// adapter layer.
pub(crate) trait SlhInternalOps<const N: usize> {
    /// Algorithm 18, `slh_keygen_internal`.
    fn slh_keygen_internal(
        p: &Params,
        sk_seed: &[u8; N],
        sk_prf: &[u8; N],
        pk_seed: &[u8; N],
        sk: &mut [u8],
        pk: &mut [u8],
    );

    /// Algorithm 19, `slh_sign_internal`.
    fn slh_sign_internal(p: &Params, m: &[u8], sk: &[u8], addrnd: &[u8; N]) -> Vec<u8>;

    /// Algorithm 20, `slh_verify_internal`.
    fn slh_verify_internal(p: &Params, m: &[u8], sig: &[u8], pk: &[u8]) -> bool;

    /// Optional SIMD segmented-message fast path for `slh_sign`.
    #[cfg(feature = "simd")]
    fn slh_sign_fast(
        p: &Params,
        m: &[u8],
        ctx: &[u8],
        sk: &[u8],
        addrnd: &[u8; N],
    ) -> Option<Vec<u8>>;

    /// Optional SIMD segmented-message fast path for `slh_verify`.
    #[cfg(feature = "simd")]
    fn slh_verify_fast(
        p: &Params,
        m: &[u8],
        sig: &[u8],
        ctx: &[u8],
        pk: &[u8],
    ) -> Option<bool>;
}

impl<const N: usize> SlhInternalOps<N> for Sha2 {
    #[inline]
    fn slh_keygen_internal(
        p: &Params,
        sk_seed: &[u8; N],
        sk_prf: &[u8; N],
        pk_seed: &[u8; N],
        sk: &mut [u8],
        pk: &mut [u8],
    ) {
        crate::slh::slh_keygen_internal::<N>(p, sk_seed, sk_prf, pk_seed, sk, pk);
    }

    #[inline]
    fn slh_sign_internal(p: &Params, m: &[u8], sk: &[u8], addrnd: &[u8; N]) -> Vec<u8> {
        crate::slh::slh_sign_internal::<N>(p, m, sk, addrnd)
    }

    #[inline]
    fn slh_verify_internal(p: &Params, m: &[u8], sig: &[u8], pk: &[u8]) -> bool {
        crate::slh::slh_verify_internal::<N>(p, m, sig, pk)
    }

    #[cfg(feature = "simd")]
    #[inline]
    fn slh_sign_fast(
        p: &Params,
        m: &[u8],
        ctx: &[u8],
        sk: &[u8],
        addrnd: &[u8; N],
    ) -> Option<Vec<u8>> {
        if m.len() >= 1024 {
            Some(crate::slh::message::sign(p, m, ctx, sk, addrnd))
        } else {
            None
        }
    }

    #[cfg(feature = "simd")]
    #[inline]
    fn slh_verify_fast(
        p: &Params,
        m: &[u8],
        sig: &[u8],
        ctx: &[u8],
        pk: &[u8],
    ) -> Option<bool> {
        if m.len() >= 1024 {
            Some(crate::slh::message::verify::<N>(p, m, ctx, sig, pk))
        } else {
            None
        }
    }
}

impl<const N: usize> SlhInternalOps<N> for Shake {
    #[inline]
    fn slh_keygen_internal(
        p: &Params,
        sk_seed: &[u8; N],
        sk_prf: &[u8; N],
        pk_seed: &[u8; N],
        sk: &mut [u8],
        pk: &mut [u8],
    ) {
        crate::shake::slh::slh_keygen_internal::<N>(p, sk_seed, sk_prf, pk_seed, sk, pk);
    }

    #[inline]
    fn slh_sign_internal(p: &Params, m: &[u8], sk: &[u8], addrnd: &[u8; N]) -> Vec<u8> {
        crate::shake::slh::slh_sign_internal::<N>(p, m, sk, addrnd)
    }

    #[inline]
    fn slh_verify_internal(p: &Params, m: &[u8], sig: &[u8], pk: &[u8]) -> bool {
        crate::shake::slh::slh_verify_internal::<N>(p, m, sig, pk)
    }

    #[cfg(feature = "simd")]
    #[inline]
    fn slh_sign_fast(
        p: &Params,
        m: &[u8],
        ctx: &[u8],
        sk: &[u8],
        addrnd: &[u8; N],
    ) -> Option<Vec<u8>> {
        if m.is_empty() {
            None
        } else {
            Some(crate::slh::shake_sign_ctx::<N>(p, m, ctx, sk, addrnd))
        }
    }

    #[cfg(feature = "simd")]
    #[inline]
    fn slh_verify_fast(
        p: &Params,
        m: &[u8],
        sig: &[u8],
        ctx: &[u8],
        pk: &[u8],
    ) -> Option<bool> {
        if m.is_empty() {
            None
        } else {
            Some(crate::slh::shake_verify_ctx::<N>(p, m, ctx, sig, pk))
        }
    }
}

/// Pure SLH-DSA layer boundary used by the adapter layer.
pub(crate) trait SlhPublicOps<const N: usize>: SlhInternalOps<N> {
    /// Algorithm 24, `slh_verify`.
    fn slh_verify(p: &Params, m: &[u8], sig: &[u8], ctx: &[u8], pk: &[u8]) -> bool;

    /// Optional SIMD segmented-message fast path for `adapter::sign_into`.
    #[cfg(feature = "simd")]
    fn sign_into_fast(
        p: &Params,
        m: &[u8],
        ctx: &[u8],
        sk: &[u8],
        rand: &[u8; N],
        sig: &mut [u8],
    ) -> Option<bool>;
}

impl<const N: usize> SlhPublicOps<N> for Sha2 {
    #[inline]
    fn slh_verify(p: &Params, m: &[u8], sig: &[u8], ctx: &[u8], pk: &[u8]) -> bool {
        crate::slh::slh_verify::<N>(p, m, sig, ctx, pk)
    }

    #[cfg(feature = "simd")]
    #[inline]
    fn sign_into_fast(
        p: &Params,
        m: &[u8],
        ctx: &[u8],
        sk: &[u8],
        rand: &[u8; N],
        sig: &mut [u8],
    ) -> Option<bool> {
        if m.len() >= 1024 {
            Some(match crate::slh::slh_sign(p, m, ctx, sk, rand) {
                Some(s) => {
                    sig.copy_from_slice(&s);
                    true
                }
                None => false,
            })
        } else {
            None
        }
    }
}

impl<const N: usize> SlhPublicOps<N> for Shake {
    #[inline]
    fn slh_verify(p: &Params, m: &[u8], sig: &[u8], ctx: &[u8], pk: &[u8]) -> bool {
        crate::shake::slh::slh_verify::<N>(p, m, sig, ctx, pk)
    }

    #[cfg(feature = "simd")]
    #[inline]
    fn sign_into_fast(
        _p: &Params,
        _m: &[u8],
        _ctx: &[u8],
        _sk: &[u8],
        _rand: &[u8; N],
        _sig: &mut [u8],
    ) -> Option<bool> {
        None
    }
}

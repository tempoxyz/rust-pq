//! The decisions of the RustCrypto-style adapter (`../compat`), made here so
//! that they are translated and proved with the rest of the crate.
//!
//! The adapter's types hold byte arrays of the set's lengths; its methods
//! forward to these functions. Everything that decides something is here:
//! appending the parts of a multi-part message, the order of the argument
//! checks (a context over 255 bytes is refused before anything else is looked
//! at), which randomness the deterministic variants use, writing the
//! signature into the caller's buffer, reading the three seeds of key
//! generation, which bytes are accepted as keys and signatures and which part
//! of a private key is its public key, and the comparisons of keys,
//! signatures and algorithm identifiers. What the adapter keeps is the trait
//! plumbing, the random source, the calls into the `pkcs8` crate, and the
//! wiping (`../compat/README.md`).
//!
//! No function here panics on its arguments. `N` must be `p.n` and every
//! buffer must have the length its comment gives; a call that breaks either
//! rule returns `false` and writes nothing.

use alloc::vec::Vec;
use crate::api::public_key;
use crate::encoding::{secret_key_from, secret_keys_equal, signature_len_ok};
use crate::family::{Sha2, SlhInternalOps, SlhPublicOps};
use crate::params::{Params, SecurityParam, ValidSecurityParam};
use crate::slh::with_context;
use crate::util::block;

/// Concatenate all message slices in order into a single `Vec<u8>`.
#[must_use]
pub fn join(parts: &[&[u8]]) -> Vec<u8> {
    let mut message = Vec::new();
    for part in parts {
        message.extend_from_slice(part);
    }
    message
}

/// Whether `sk` is a private key of the set: `N` is `p.n` and `sk` is `4n` bytes.
fn sk_ok<const N: usize>(p: &Params, sk: &[u8]) -> bool {
    N == p.n && sk.len() == 4 * N
}

/// Whether `pk` is a public key of the set: `N` is `p.n` and `pk` is `2n` bytes.
fn pk_ok<const N: usize>(p: &Params, pk: &[u8]) -> bool {
    N == p.n && pk.len() == 2 * N
}

/// Whether the optional randomizer is usable: absent (`None`), or `Some` with `N` bytes.
fn addrnd_ok<const N: usize>(addrnd: Option<&[u8]>) -> bool {
    match addrnd {
        None => true,
        Some(r) => r.len() == N,
    }
}

/// The randomizer: `r` if `Some(r)`, else `PK.seed`, the third block of the
/// private key. The caller has checked [`addrnd_ok`] and [`sk_ok`].
fn randomizer<const N: usize>(sk: &[u8], addrnd: Option<&[u8]>) -> [u8; N] {
    match addrnd {
        Some(r) => block::<N>(r, 0),
        None => block::<N>(sk, 2),
    }
}

/// Generic Algorithm 22 into `sig` for hash family `F`.
#[must_use]
pub(crate) fn sign_into_with<F: SlhPublicOps<N>, const N: usize>(
    p: &Params,
    m: &[u8],
    ctx: &[u8],
    sk: &[u8],
    addrnd: Option<&[u8]>,
    sig: &mut [u8],
) -> bool {
    if ctx.len() > 255 {
        return false;
    }
    if !sk_ok::<N>(p, sk) || !addrnd_ok::<N>(addrnd) || sig.len() != p.sig_bytes() {
        return false;
    }
    let rand = randomizer::<N>(sk, addrnd);
    #[cfg(feature = "simd")]
    if let Some(ok) = F::sign_into_fast(p, m, ctx, sk, &rand, sig) {
        return ok;
    }
    let mp = with_context(m, ctx);
    let s = F::slh_sign_internal(p, &mp, sk, &rand);
    sig.copy_from_slice(&s);
    true
}

/// Generic Algorithm 19 into `sig` for hash family `F`.
#[cfg(feature = "hazmat")]
#[must_use]
pub(crate) fn sign_internal_into_with<F: SlhInternalOps<N>, const N: usize>(
    p: &Params,
    m: &[u8],
    sk: &[u8],
    addrnd: Option<&[u8]>,
    sig: &mut [u8],
) -> bool {
    if !sk_ok::<N>(p, sk) || !addrnd_ok::<N>(addrnd) || sig.len() != p.sig_bytes() {
        return false;
    }
    let rand = randomizer::<N>(sk, addrnd);
    let s = F::slh_sign_internal(p, m, sk, &rand);
    sig.copy_from_slice(&s);
    true
}

/// Generic Algorithm 20 for hash family `F`.
#[cfg(feature = "hazmat")]
#[must_use]
pub(crate) fn verify_internal_with<F: SlhInternalOps<N>, const N: usize>(
    p: &Params,
    m: &[u8],
    sig: &[u8],
    pk: &[u8],
) -> bool {
    pk_ok::<N>(p, pk) && F::slh_verify_internal(p, m, sig, pk)
}

/// Generic Algorithm 21 into `sk` and `pk` for hash family `F`.
#[inline(never)]
#[must_use]
pub(crate) fn keygen_into_with<F: SlhInternalOps<N>, const N: usize>(
    p: &Params,
    seeds: &[u8],
    sk: &mut [u8],
    pk: &mut [u8],
) -> bool {
    if N != p.n || seeds.len() != 3 * N || sk.len() != 4 * N || pk.len() != 2 * N {
        return false;
    }
    let a = block::<N>(seeds, 0);
    let b = block::<N>(seeds, 1);
    let c = block::<N>(seeds, 2);
    F::slh_keygen_internal(p, &a, &b, &c, sk, pk);
    true
}

/// Generic Algorithm 18 into `sk` and `pk` for hash family `F`.
#[inline(never)]
#[must_use]
pub(crate) fn keygen_seeds_with<F: SlhInternalOps<N>, const N: usize>(
    p: &Params,
    sk_seed: &[u8],
    sk_prf: &[u8],
    pk_seed: &[u8],
    sk: &mut [u8],
    pk: &mut [u8],
) -> bool {
    if N != p.n
        || sk_seed.len() != N
        || sk_prf.len() != N
        || pk_seed.len() != N
        || sk.len() != 4 * N
        || pk.len() != 2 * N
    {
        return false;
    }
    let a = block::<N>(sk_seed, 0);
    let b = block::<N>(sk_prf, 0);
    let c = block::<N>(pk_seed, 0);
    F::slh_keygen_internal(p, &a, &b, &c, sk, pk);
    true
}

/// Generic Algorithm 24 for hash family `F`.
#[must_use]
pub(crate) fn verify_with<F: SlhPublicOps<N>, const N: usize>(
    p: &Params,
    m: &[u8],
    sig: &[u8],
    ctx: &[u8],
    pk: &[u8],
) -> bool {
    pk_ok::<N>(p, pk) && F::slh_verify(p, m, sig, ctx, pk)
}

/// Generic checked signing-key deserialization for hash family `F`.
///
/// # Panics
///
/// Only if `N > 32` (outside FIPS 205, where `N ∈ {16, 24, 32}`).
#[inline(never)]
#[must_use]
pub(crate) fn signing_key_from_checked_with<F: SlhInternalOps<N>, const N: usize>(
    p: &Params,
    bytes: &[u8],
    sk: &mut [u8],
    pk: &mut [u8],
) -> bool {
    let n4 = 4 * N;
    let n2 = 2 * N;
    if N != p.n || bytes.len() != n4 || sk.len() != n4 || pk.len() != n2 {
        return false;
    }
    let sk_seed = block::<N>(bytes, 0);
    let sk_prf = block::<N>(bytes, 1);
    let pk_seed = block::<N>(bytes, 2);
    let mut sk2 = [0u8; 128];
    let mut pk2 = [0u8; 64];
    let sk_out = sk2.get_mut(0..n4).expect("4*N <= 128 for FIPS 205");
    let pk_out = pk2.get_mut(0..n2).expect("2*N <= 64 for FIPS 205");
    F::slh_keygen_internal(p, &sk_seed, &sk_prf, &pk_seed, sk_out, pk_out);
    let ok = secret_keys_equal(sk2.get(0..n4).expect("4*N <= 128 for FIPS 205"), bytes);
    zeroize::Zeroize::zeroize(&mut sk2);
    if !ok {
        return false;
    }
    sk.copy_from_slice(bytes);
    pk.copy_from_slice(pk2.get(0..n2).expect("2*N <= 64 for FIPS 205"));
    true
}

/// Algorithm 22 on the message `m`, hedged with `addrnd` or, if
/// `addrnd` is `None`, deterministic. `false`, with `sig` untouched, if
/// `ctx` is longer than 255 bytes (tested first), if a randomizer is given
/// that is not `n` bytes, or if `sk` or `sig` has the wrong length.
/// Otherwise the signature is written to `sig` (`p.sig_bytes()` bytes).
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
    sign_into_with::<Sha2, N>(p, m, ctx, sk, addrnd, sig)
}

/// Algorithm 19 on the message `m`, with `addrnd` or `PK.seed`. The
/// signature is written to `sig`. `false`, with `sig` untouched, if a
/// randomizer is given that is not `n` bytes or a buffer has the wrong length.
///
/// The internal signer: no context and no domain separation. Only for test
/// vectors (feature `hazmat`).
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
    sign_internal_into_with::<Sha2, N>(p, m, sk, addrnd, sig)
}

/// Algorithm 20 on the message `m`. `false` for a public key of the wrong
/// length as for an invalid signature.
///
/// The internal verifier: no context and no domain separation. Only for test
/// vectors (feature `hazmat`).
#[cfg(feature = "hazmat")]
#[must_use]
pub fn verify_internal<const N: usize>(p: &Params, m: &[u8], sig: &[u8], pk: &[u8]) -> bool
where
    SecurityParam<N>: ValidSecurityParam,
{
    verify_internal_with::<Sha2, N>(p, m, sig, pk)
}

/// Algorithm 21 given its random bytes `seeds = SK.seed ‖ SK.prf ‖ PK.seed`
/// (`3n` bytes): `SK` to `sk` (4n bytes), `PK` to `pk` (2n bytes). `false`,
/// writing nothing, if a length is wrong.
#[inline(never)]
#[must_use]
pub fn keygen_into<const N: usize>(p: &Params, seeds: &[u8], sk: &mut [u8], pk: &mut [u8]) -> bool
where
    SecurityParam<N>: ValidSecurityParam,
{
    keygen_into_with::<Sha2, N>(p, seeds, sk, pk)
}

/// Algorithm 18 on three seeds given separately, each `n` bytes: `SK` to `sk`
/// (4n bytes), `PK` to `pk` (2n bytes). `false`, writing nothing, if a length
/// is wrong.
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
    keygen_seeds_with::<Sha2, N>(p, sk_seed, sk_prf, pk_seed, sk, pk)
}

/// Algorithm 24. `false` for a public key of the wrong length, as for an
/// invalid signature or a context over 255 bytes.
#[must_use]
pub fn verify<const N: usize>(p: &Params, m: &[u8], sig: &[u8], ctx: &[u8], pk: &[u8]) -> bool
where
    SecurityParam<N>: ValidSecurityParam,
{
    verify_with::<Sha2, N>(p, m, sig, ctx, pk)
}

/// A private key and the public key it holds, from the caller's bytes: any
/// `4n` bytes and nothing else. `false`, with `sk` and `pk` untouched, if a
/// length is wrong.
///
/// Does not check that `PK.root` is the root that `SK.seed` and `PK.seed`
/// determine; [`signing_key_from_checked`] does.
#[must_use]
pub fn signing_key_from<const N: usize>(bytes: &[u8], sk: &mut [u8], pk: &mut [u8]) -> bool
where
    SecurityParam<N>: ValidSecurityParam,
{
    if sk.len() != 4 * N || pk.len() != 2 * N || !secret_key_from(bytes, sk) {
        return false;
    }
    public_key::<N>(sk, pk);
    true
}

/// [`signing_key_from`], and the key is accepted only if it is the key that
/// key generation makes from its first three blocks: `PK.root` must be the
/// root of the top XMSS tree under `SK.seed` and `PK.seed`. This costs about
/// as much as key generation. `false`, with `sk` and `pk` untouched,
/// otherwise.
///
/// # Panics
///
/// Only if `N > 32` (outside FIPS 205, where `N ∈ {16, 24, 32}`).
#[inline(never)]
#[must_use]
pub fn signing_key_from_checked<const N: usize>(p: &Params, bytes: &[u8], sk: &mut [u8], pk: &mut [u8]) -> bool
where
    SecurityParam<N>: ValidSecurityParam,
{
    signing_key_from_checked_with::<Sha2, N>(p, bytes, sk, pk)
}

/// A public key from the caller's bytes: any `2n` bytes (the length of
/// `pk`), and nothing else.
#[must_use]
pub fn public_key_from(bytes: &[u8], pk: &mut [u8]) -> bool {
    crate::encoding::public_key_from(bytes, pk)
}

/// A signature from the caller's bytes: any `p.sig_bytes()` bytes, and
/// nothing else. `false`, with `sig` untouched, otherwise.
#[must_use]
pub fn signature_from(p: &Params, bytes: &[u8], sig: &mut [u8]) -> bool {
    if !signature_len_ok(p, bytes) || sig.len() != bytes.len() {
        return false;
    }
    sig.copy_from_slice(bytes);
    true
}

/// `prefix ‖ key` into `out`: the PKCS#8 or `SubjectPublicKeyInfo`
/// encoding of a key, given the set's prefix. `false`, writing nothing,
/// unless `out` is exactly `|prefix| + |key|` bytes.
#[must_use]
pub fn der_encode_into(prefix: &[u8], key: &[u8], out: &mut [u8]) -> bool {
    if out.len() != prefix.len() + key.len() {
        return false;
    }
    crate::encoding::der_encode(prefix, key, out);
    true
}

/// Whether two byte strings are equal: the same length and the same bytes.
/// Looks at every byte, wherever they differ. Used for private keys, public
/// keys, signatures and algorithm identifiers.
#[inline]
#[must_use]
pub fn bytes_equal(a: &[u8], b: &[u8]) -> bool {
    secret_keys_equal(a, b)
}

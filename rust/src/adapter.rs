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
use super::api::public_key;
use crate::encoding::{secret_key_from, secret_keys_equal, signature_len_ok};
use crate::params::Params;
use super::slh::{slh_keygen_internal, slh_sign_internal, with_context};
use crate::util::{block, bytes_at};

/// One part of a multi-part message appended to the parts before it: the
/// adapter joins a message by calling this on each part in turn. (A function
/// that takes all the parts, `&[&[u8]]`, has nested borrows, which Aeneas
/// does not translate; so the loop over the parts stays in the adapter.)
pub fn append(m: &mut Vec<u8>, part: &[u8]) {
    m.extend_from_slice(part);
}

/// Whether `sk` is a private key of the set: `N` is `p.n` and `sk` is `4n` bytes.
fn sk_ok<const N: usize>(p: &Params, sk: &[u8]) -> bool {
    N == p.n && sk.len() == 4usize.saturating_mul(N)
}

/// Whether `pk` is a public key of the set: `N` is `p.n` and `pk` is `2n` bytes.
fn pk_ok<const N: usize>(p: &Params, pk: &[u8]) -> bool {
    N == p.n && pk.len() == 2usize.saturating_mul(N)
}

/// Whether the optional randomizer is usable: absent, or exactly `n` bytes.
fn addrnd_ok<const N: usize>(has_addrnd: bool, addrnd: &[u8]) -> bool {
    !has_addrnd || addrnd.len() == N
}

/// The randomizer: `addrnd` if `has_addrnd`, else `PK.seed`, the third block
/// of the private key. (The adapter's `Option<&[u8]>` is passed as the pair
/// `has_addrnd, addrnd`.) The caller has checked [`addrnd_ok`] and [`sk_ok`].
fn randomizer<const N: usize>(sk: &[u8], has_addrnd: bool, addrnd: &[u8]) -> [u8; N] {
    if has_addrnd {
        block::<N>(addrnd, 0)
    } else {
        block::<N>(sk, 2)
    }
}

/// Algorithm 22 on the message `m`, hedged with `addrnd` or, if
/// `has_addrnd` is false, deterministic. `false`, with `sig` untouched, if
/// `ctx` is longer than 255 bytes (tested first), if a randomizer is given
/// that is not `n` bytes, or if `sk` or `sig` has the wrong length.
/// Otherwise the signature is written to `sig` (`p.sig_bytes()` bytes).
#[must_use]
pub fn sign_into<const N: usize>(
    p: &Params,
    m: &[u8],
    ctx: &[u8],
    sk: &[u8],
    has_addrnd: bool,
    addrnd: &[u8],
    sig: &mut [u8],
) -> bool {
    if ctx.len() > 255 {
        return false;
    }
    if !sk_ok::<N>(p, sk) || !addrnd_ok::<N>(has_addrnd, addrnd) || sig.len() != p.sig_bytes() {
        return false;
    }
    let rand = randomizer::<N>(sk, has_addrnd, addrnd);
    sha2_only! {
        #[cfg(feature = "platform-sha2")]
        if m.len() >= 1024 {
            return match super::slh::slh_sign(p, m, ctx, sk, &rand) {
                Some(s) => {
                    sig.copy_from_slice(&s);
                    true
                }
                None => false,
            };
        }
    }
    let mp = with_context(m, ctx);
    let s = slh_sign_internal::<N>(p, &mp, sk, &rand);
    sig.copy_from_slice(&s);
    true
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
    has_addrnd: bool,
    addrnd: &[u8],
    sig: &mut [u8],
) -> bool {
    if !sk_ok::<N>(p, sk) || !addrnd_ok::<N>(has_addrnd, addrnd) || sig.len() != p.sig_bytes() {
        return false;
    }
    let rand = randomizer::<N>(sk, has_addrnd, addrnd);
    let s = slh_sign_internal::<N>(p, m, sk, &rand);
    sig.copy_from_slice(&s);
    true
}

/// Algorithm 20 on the message `m`. `false` for a public key of the wrong
/// length as for an invalid signature.
///
/// The internal verifier: no context and no domain separation. Only for test
/// vectors (feature `hazmat`).
#[cfg(feature = "hazmat")]
#[must_use]
pub fn verify_internal<const N: usize>(p: &Params, m: &[u8], sig: &[u8], pk: &[u8]) -> bool {
    pk_ok::<N>(p, pk) && super::slh::slh_verify_internal::<N>(p, m, sig, pk)
}

/// Algorithm 21 given its random bytes `seeds = SK.seed ‖ SK.prf ‖ PK.seed`
/// (`3n` bytes): `SK` to `sk` (4n bytes), `PK` to `pk` (2n bytes). `false`,
/// writing nothing, if a length is wrong.
#[inline(never)]
#[must_use]
pub fn keygen_into<const N: usize>(p: &Params, seeds: &[u8], sk: &mut [u8], pk: &mut [u8]) -> bool {
    if N != p.n || seeds.len() != 3usize.saturating_mul(N) || sk.len() != 4usize.saturating_mul(N) || pk.len() != 2usize.saturating_mul(N) {
        return false;
    }
    let a = block::<N>(seeds, 0);
    let b = block::<N>(seeds, 1);
    let c = block::<N>(seeds, 2);
    slh_keygen_internal::<N>(p, &a, &b, &c, sk, pk);
    true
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
) -> bool {
    if N != p.n || sk_seed.len() != N || sk_prf.len() != N || pk_seed.len() != N || sk.len() != 4usize.saturating_mul(N) || pk.len() != 2usize.saturating_mul(N) {
        return false;
    }
    let a = block::<N>(sk_seed, 0);
    let b = block::<N>(sk_prf, 0);
    let c = block::<N>(pk_seed, 0);
    slh_keygen_internal::<N>(p, &a, &b, &c, sk, pk);
    true
}

/// Algorithm 24. `false` for a public key of the wrong length, as for an
/// invalid signature or a context over 255 bytes.
#[must_use]
pub fn verify<const N: usize>(p: &Params, m: &[u8], sig: &[u8], ctx: &[u8], pk: &[u8]) -> bool {
    pk_ok::<N>(p, pk) && super::slh::slh_verify::<N>(p, m, sig, ctx, pk)
}

/// A private key and the public key it holds, from the caller's bytes: any
/// `4n` bytes and nothing else. `false`, with `sk` and `pk` untouched, if a
/// length is wrong.
///
/// Does not check that `PK.root` is the root that `SK.seed` and `PK.seed`
/// determine; [`signing_key_from_checked`] does.
#[must_use]
pub fn signing_key_from<const N: usize>(bytes: &[u8], sk: &mut [u8], pk: &mut [u8]) -> bool {
    if sk.len() != 4usize.saturating_mul(N) || pk.len() != 2usize.saturating_mul(N) || !secret_key_from(bytes, sk) {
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
#[inline(never)]
#[must_use]
pub fn signing_key_from_checked<const N: usize>(p: &Params, bytes: &[u8], sk: &mut [u8], pk: &mut [u8]) -> bool {
    let n4 = 4usize.saturating_mul(N);
    let n2 = 2usize.saturating_mul(N);
    if N != p.n || bytes.len() != n4 || sk.len() != n4 || pk.len() != n2 {
        return false;
    }
    let sk_seed = block::<N>(bytes, 0);
    let sk_prf = block::<N>(bytes, 1);
    let pk_seed = block::<N>(bytes, 2);
    let mut sk2 = [0u8; 128];
    let mut pk2 = [0u8; 64];
    let mut made = false;
    if let Some(sk_out) = sk2.get_mut(0..n4) {
        if let Some(pk_out) = pk2.get_mut(0..n2) {
            slh_keygen_internal::<N>(p, &sk_seed, &sk_prf, &pk_seed, sk_out, pk_out);
            made = true;
        }
    }
    let ok = made && secret_keys_equal(bytes_at(&sk2, 0, n4), bytes);
    let mut i = 0;
    while i < sk2.len() {
        if let Some(b) = sk2.get_mut(i) {
            *b = 0;
        }
        i = i.saturating_add(1);
    }
    if !ok {
        return false;
    }
    sk.copy_from_slice(bytes);
    pk.copy_from_slice(bytes_at(&pk2, 0, n2));
    true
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
    if out.len() != prefix.len().saturating_add(key.len()) {
        return false;
    }
    crate::encoding::der_encode(prefix, key, out);
    true
}

/// Whether two byte strings are equal: the same length and the same bytes.
/// Looks at every byte, wherever they differ. Used for private keys, public
/// keys, signatures and algorithm identifiers.
#[must_use]
pub fn bytes_equal(a: &[u8], b: &[u8]) -> bool {
    secret_keys_equal(a, b)
}

//! Keys and signatures as types: the twelve parameter sets of FIPS 205 as
//! the types [`Sha2_128s`] … [`Shake256f`], and [`SigningKey`],
//! [`VerifyingKey`] and [`Signature`] over them. Each holds a byte array of
//! exactly its set's length, so a value of these types always has the right
//! length: bytes are checked once, when they are parsed (`TryFrom<&[u8]>`),
//! and nothing after that looks at a length again.
//!
//! The set is a type parameter, and only these twelve types implement
//! [`ParameterSet`]:
//!
//! ```compile_fail
//! struct Mine;
//! impl slhdsa::ParameterSet for Mine {
//!     const NAME: &'static str = "mine";
//!     const N: usize = 16; const H: u32 = 64; const D: u32 = 8; const HP: u32 = 8;
//!     const A: u32 = 14; const K: u32 = 22; const LEN: usize = 35; const M: usize = 47;
//!     const SK_BYTES: usize = 64; const PK_BYTES: usize = 32; const SIG_BYTES: usize = 7856;
//! }
//! ```
//!
//! A key of one set is not a key of another:
//!
//! ```compile_fail
//! use slhdsa::{Sha2_128f, Sha2_128s, SigningKey, VerifyingKey};
//! let sk = SigningKey::<Sha2_128s>::from_seeds(&[1; 16], &[2; 16], &[3; 16]);
//! let vk: VerifyingKey<Sha2_128f> = sk.verifying_key();
//! ```
//!
//! The methods forward to the per-set functions of [`crate::sets`] (which
//! are translated to Lean and proved); this module only moves bytes between
//! arrays.

use alloc::vec::Vec;
use core::fmt;

/// Bytes of the wrong length for the key or signature type they were given as.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LengthError {
    /// The length the type has.
    pub expected: usize,
    /// The length of the bytes given.
    pub actual: usize,
}

impl fmt::Display for LengthError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "expected {} bytes, got {}", self.expected, self.actual)
    }
}

mod sealed {
    use alloc::vec::Vec;

    /// A byte array of a fixed length: `[u8; K]` for some `K`.
    pub trait Bytes: Copy + Eq + core::fmt::Debug + AsRef<[u8]> + AsMut<[u8]> + 'static {
        const LEN: usize;
        fn zeroed() -> Self;
        fn ref_from(s: &[u8]) -> &Self;
    }

    impl<const K: usize> Bytes for [u8; K] {
        const LEN: usize = K;
        fn zeroed() -> Self {
            [0u8; K]
        }
        // Only called on subslices whose length the caller's type fixes.
        fn ref_from(s: &[u8]) -> &Self {
            s.try_into().expect("subslice of a fixed-length array")
        }
    }

    /// What a parameter set does, at its array types. Implemented by the
    /// twelve set types only, by forwarding to [`crate::sets`].
    pub trait Sealed: Sized + 'static {
        /// `[u8; n]`.
        type Hash: Bytes;
        /// `[u8; 4n]`.
        type Sk: Bytes;
        /// `[u8; 2n]`.
        type Pk: Bytes;
        /// `[u8; sig_bytes]`.
        type Sig: Bytes;

        fn keygen(sk_seed: &Self::Hash, sk_prf: &Self::Hash, pk_seed: &Self::Hash) -> (Self::Sk, Self::Pk);
        fn public_key(sk: &Self::Sk) -> Self::Pk;
        fn sign(m: &[u8], ctx: &[u8], sk: &Self::Sk, addrnd: &Self::Hash) -> Option<Vec<u8>>;
        fn sign_deterministic(m: &[u8], ctx: &[u8], sk: &Self::Sk) -> Option<Vec<u8>>;
        fn sign_internal(m: &[u8], sk: &Self::Sk, addrnd: &Self::Hash) -> Vec<u8>;
        fn verify(m: &[u8], sig: &Self::Sig, ctx: &[u8], pk: &Self::Pk) -> bool;
        fn verify_internal(m: &[u8], sig: &Self::Sig, pk: &Self::Pk) -> bool;
        fn secret_keys_equal(a: &Self::Sk, b: &Self::Sk) -> bool;
    }
}

use sealed::Bytes;

/// One of the twelve parameter sets of FIPS 205 (Table 2), with its sizes.
/// Sealed: implemented by [`Sha2_128s`] … [`Shake256f`] and nothing else.
pub trait ParameterSet: sealed::Sealed {
    /// The name FIPS 205 gives the set, such as `SLH-DSA-SHA2-128s`.
    const NAME: &'static str;
    /// Security parameter: hash output length in bytes.
    const N: usize;
    /// Total hypertree height.
    const H: u32;
    /// Number of hypertree layers.
    const D: u32;
    /// Height of each XMSS tree (h' = h / d).
    const HP: u32;
    /// FORS tree height.
    const A: u32;
    /// Number of FORS trees.
    const K: u32;
    /// WOTS+ chains: `2n + 3`.
    const LEN: usize;
    /// Message digest length in bytes.
    const M: usize;
    /// Private key length: `4n`.
    const SK_BYTES: usize;
    /// Public key length: `2n`.
    const PK_BYTES: usize;
    /// Signature length: `n + k(1 + a)n + d(len + h')n`.
    const SIG_BYTES: usize;
}

fn parse<B: Bytes>(bytes: &[u8]) -> Result<B, LengthError> {
    if bytes.len() != B::LEN {
        return Err(LengthError { expected: B::LEN, actual: bytes.len() });
    }
    let mut out = B::zeroed();
    out.as_mut().copy_from_slice(bytes);
    Ok(out)
}

/// An SLH-DSA private key: `SK.seed ‖ SK.prf ‖ PK.seed ‖ PK.root`, `4n` bytes.
pub struct SigningKey<P: ParameterSet> {
    bytes: P::Sk,
}

/// An SLH-DSA public key: `PK.seed ‖ PK.root`, `2n` bytes.
pub struct VerifyingKey<P: ParameterSet> {
    bytes: P::Pk,
}

/// An SLH-DSA signature: `R ‖ SIG_FORS ‖ SIG_HT`, exactly `P::SIG_BYTES` bytes.
pub struct Signature<P: ParameterSet> {
    bytes: P::Sig,
}

impl<P: ParameterSet> SigningKey<P> {
    /// Algorithm 18, `slh_keygen_internal`, on the three seeds of Algorithm 21
    /// (fresh random `n`-byte strings, drawn in this order).
    pub fn from_seeds(sk_seed: &P::Hash, sk_prf: &P::Hash, pk_seed: &P::Hash) -> Self {
        let (bytes, _) = P::keygen(sk_seed, sk_prf, pk_seed);
        Self { bytes }
    }

    /// The key whose encoding is `bytes`. Any `4n` bytes are a private key.
    pub fn from_bytes(bytes: &P::Sk) -> Self {
        Self { bytes: *bytes }
    }

    /// The `4n`-byte encoding.
    pub fn to_bytes(&self) -> P::Sk {
        self.bytes
    }

    /// The `4n`-byte encoding, borrowed.
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_ref()
    }

    /// `SK.seed`.
    pub fn sk_seed(&self) -> &P::Hash {
        P::Hash::ref_from(&self.bytes.as_ref()[0..P::N])
    }

    /// `SK.prf`.
    pub fn sk_prf(&self) -> &P::Hash {
        P::Hash::ref_from(&self.bytes.as_ref()[P::N..2 * P::N])
    }

    /// `PK.seed`.
    pub fn pk_seed(&self) -> &P::Hash {
        P::Hash::ref_from(&self.bytes.as_ref()[2 * P::N..3 * P::N])
    }

    /// `PK.root`.
    pub fn pk_root(&self) -> &P::Hash {
        P::Hash::ref_from(&self.bytes.as_ref()[3 * P::N..4 * P::N])
    }

    /// The public key this private key holds.
    pub fn verifying_key(&self) -> VerifyingKey<P> {
        VerifyingKey { bytes: P::public_key(&self.bytes) }
    }

    /// Algorithm 22, `slh_sign`, hedged with `addrnd` (`n` fresh random
    /// bytes). `None` if `ctx` is longer than 255 bytes.
    pub fn sign(&self, m: &[u8], ctx: &[u8], addrnd: &P::Hash) -> Option<Signature<P>> {
        P::sign(m, ctx, &self.bytes, addrnd).map(Signature::from_vec)
    }

    /// Algorithm 22, `slh_sign`, deterministic variant. `None` if `ctx` is
    /// longer than 255 bytes.
    pub fn sign_deterministic(&self, m: &[u8], ctx: &[u8]) -> Option<Signature<P>> {
        P::sign_deterministic(m, ctx, &self.bytes).map(Signature::from_vec)
    }

    /// Algorithm 19, `slh_sign_internal`. Pass `PK.seed` as `addrnd` for the
    /// deterministic variant.
    pub fn sign_internal(&self, m: &[u8], addrnd: &P::Hash) -> Signature<P> {
        Signature::from_vec(P::sign_internal(m, &self.bytes, addrnd))
    }
}

/// Any `4n` bytes, and nothing else.
impl<P: ParameterSet> TryFrom<&[u8]> for SigningKey<P> {
    type Error = LengthError;
    fn try_from(bytes: &[u8]) -> Result<Self, LengthError> {
        parse(bytes).map(|bytes| Self { bytes })
    }
}

impl<P: ParameterSet> Clone for SigningKey<P> {
    fn clone(&self) -> Self {
        Self { bytes: self.bytes }
    }
}

/// Compares every byte, wherever the keys differ.
impl<P: ParameterSet> PartialEq for SigningKey<P> {
    fn eq(&self, other: &Self) -> bool {
        P::secret_keys_equal(&self.bytes, &other.bytes)
    }
}

impl<P: ParameterSet> Eq for SigningKey<P> {}

/// Shows the set and `PK.root` only.
impl<P: ParameterSet> fmt::Debug for SigningKey<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SigningKey").field("set", &P::NAME).field("pk_root", self.pk_root()).finish_non_exhaustive()
    }
}

impl<P: ParameterSet> VerifyingKey<P> {
    /// The key whose encoding is `bytes`. Any `2n` bytes are a public key.
    pub fn from_bytes(bytes: &P::Pk) -> Self {
        Self { bytes: *bytes }
    }

    /// The `2n`-byte encoding.
    pub fn to_bytes(&self) -> P::Pk {
        self.bytes
    }

    /// The `2n`-byte encoding, borrowed.
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_ref()
    }

    /// `PK.seed`.
    pub fn pk_seed(&self) -> &P::Hash {
        P::Hash::ref_from(&self.bytes.as_ref()[0..P::N])
    }

    /// `PK.root`.
    pub fn pk_root(&self) -> &P::Hash {
        P::Hash::ref_from(&self.bytes.as_ref()[P::N..2 * P::N])
    }

    /// Algorithm 24, `slh_verify`. `false` also if `ctx` is longer than 255 bytes.
    pub fn verify(&self, m: &[u8], sig: &Signature<P>, ctx: &[u8]) -> bool {
        P::verify(m, &sig.bytes, ctx, &self.bytes)
    }

    /// Algorithm 20, `slh_verify_internal`.
    pub fn verify_internal(&self, m: &[u8], sig: &Signature<P>) -> bool {
        P::verify_internal(m, &sig.bytes, &self.bytes)
    }
}

/// Any `2n` bytes, and nothing else.
impl<P: ParameterSet> TryFrom<&[u8]> for VerifyingKey<P> {
    type Error = LengthError;
    fn try_from(bytes: &[u8]) -> Result<Self, LengthError> {
        parse(bytes).map(|bytes| Self { bytes })
    }
}

impl<P: ParameterSet> Clone for VerifyingKey<P> {
    fn clone(&self) -> Self {
        Self { bytes: self.bytes }
    }
}

impl<P: ParameterSet> PartialEq for VerifyingKey<P> {
    fn eq(&self, other: &Self) -> bool {
        self.bytes == other.bytes
    }
}

impl<P: ParameterSet> Eq for VerifyingKey<P> {}

impl<P: ParameterSet> fmt::Debug for VerifyingKey<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VerifyingKey").field("set", &P::NAME).field("bytes", &self.as_bytes()).finish()
    }
}

impl<P: ParameterSet> Signature<P> {
    // The signers return exactly `SIG_BYTES` bytes.
    fn from_vec(v: Vec<u8>) -> Self {
        let mut bytes = P::Sig::zeroed();
        bytes.as_mut().copy_from_slice(&v);
        Self { bytes }
    }

    /// The signature with encoding `bytes`.
    pub fn from_bytes(bytes: &P::Sig) -> Self {
        Self { bytes: *bytes }
    }

    /// The encoding, borrowed.
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_ref()
    }

    /// The encoding, copied into a vector.
    pub fn to_vec(&self) -> Vec<u8> {
        self.bytes.as_ref().to_vec()
    }

    /// The randomizer `R` (`n` bytes).
    pub fn randomizer(&self) -> &P::Hash {
        P::Hash::ref_from(&self.bytes.as_ref()[0..P::N])
    }

    /// The FORS signature: `k` blocks of `1 + a` values of `n` bytes.
    pub fn fors_signature(&self) -> &[u8] {
        let fors = P::K as usize * (1 + P::A as usize) * P::N;
        &self.bytes.as_ref()[P::N..P::N + fors]
    }

    /// The XMSS signature of hypertree layer `layer` (`len + h'` values of
    /// `n` bytes), or `None` if `layer >= d`.
    pub fn xmss_signature(&self, layer: u32) -> Option<&[u8]> {
        if layer >= P::D {
            return None;
        }
        let xmss = (P::LEN + P::HP as usize) * P::N;
        let start = P::SIG_BYTES - (P::D - layer) as usize * xmss;
        Some(&self.bytes.as_ref()[start..start + xmss])
    }
}

/// Any `SIG_BYTES` bytes, and nothing else. (Nothing more about a signature
/// can be checked without verifying it.)
impl<P: ParameterSet> TryFrom<&[u8]> for Signature<P> {
    type Error = LengthError;
    fn try_from(bytes: &[u8]) -> Result<Self, LengthError> {
        parse(bytes).map(|bytes| Self { bytes })
    }
}

impl<P: ParameterSet> Clone for Signature<P> {
    fn clone(&self) -> Self {
        Self { bytes: self.bytes }
    }
}

impl<P: ParameterSet> PartialEq for Signature<P> {
    fn eq(&self, other: &Self) -> bool {
        self.bytes == other.bytes
    }
}

impl<P: ParameterSet> Eq for Signature<P> {}

impl<P: ParameterSet> fmt::Debug for Signature<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Signature").field("set", &P::NAME).field("len", &P::SIG_BYTES).finish_non_exhaustive()
    }
}

macro_rules! set_type {
    ($ty:ident, $m:ident, $name:literal) => {
        #[doc = concat!("SLH-DSA-", $name, " (FIPS 205).")]
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
        pub struct $ty;

        impl ParameterSet for $ty {
            const NAME: &'static str = concat!("SLH-DSA-", $name);
            const N: usize = crate::$m::params::N;
            const H: u32 = crate::$m::params::PARAMS.h;
            const D: u32 = crate::$m::params::PARAMS.d;
            const HP: u32 = crate::$m::params::PARAMS.hp;
            const A: u32 = crate::$m::params::PARAMS.a;
            const K: u32 = crate::$m::params::PARAMS.k;
            const LEN: usize = 2 * crate::$m::params::N + crate::params::LEN2;
            const M: usize = crate::$m::params::PARAMS.m;
            const SK_BYTES: usize = crate::$m::params::SK_BYTES;
            const PK_BYTES: usize = crate::$m::params::PK_BYTES;
            const SIG_BYTES: usize = crate::$m::params::SIG_BYTES;
        }

        impl sealed::Sealed for $ty {
            type Hash = [u8; crate::$m::params::N];
            type Sk = [u8; crate::$m::params::SK_BYTES];
            type Pk = [u8; crate::$m::params::PK_BYTES];
            type Sig = [u8; crate::$m::params::SIG_BYTES];

            fn keygen(sk_seed: &Self::Hash, sk_prf: &Self::Hash, pk_seed: &Self::Hash) -> (Self::Sk, Self::Pk) {
                crate::$m::slh_keygen_internal(sk_seed, sk_prf, pk_seed)
            }
            fn public_key(sk: &Self::Sk) -> Self::Pk {
                crate::$m::public_key(sk)
            }
            fn sign(m: &[u8], ctx: &[u8], sk: &Self::Sk, addrnd: &Self::Hash) -> Option<Vec<u8>> {
                crate::$m::sign(m, ctx, sk, addrnd)
            }
            fn sign_deterministic(m: &[u8], ctx: &[u8], sk: &Self::Sk) -> Option<Vec<u8>> {
                crate::$m::sign_deterministic(m, ctx, sk)
            }
            fn sign_internal(m: &[u8], sk: &Self::Sk, addrnd: &Self::Hash) -> Vec<u8> {
                crate::$m::slh_sign_internal(m, sk, addrnd)
            }
            fn verify(m: &[u8], sig: &Self::Sig, ctx: &[u8], pk: &Self::Pk) -> bool {
                crate::$m::verify(m, sig, ctx, pk)
            }
            fn verify_internal(m: &[u8], sig: &Self::Sig, pk: &Self::Pk) -> bool {
                crate::$m::slh_verify_internal(m, sig, pk)
            }
            fn secret_keys_equal(a: &Self::Sk, b: &Self::Sk) -> bool {
                crate::$m::secret_keys_equal(a, b)
            }
        }
    };
}

set_type!(Sha2_128s, sha2_128s, "SHA2-128s");
set_type!(Sha2_128f, sha2_128f, "SHA2-128f");
set_type!(Sha2_192s, sha2_192s, "SHA2-192s");
set_type!(Sha2_192f, sha2_192f, "SHA2-192f");
set_type!(Sha2_256s, sha2_256s, "SHA2-256s");
set_type!(Sha2_256f, sha2_256f, "SHA2-256f");
set_type!(Shake128s, shake_128s, "SHAKE-128s");
set_type!(Shake128f, shake_128f, "SHAKE-128f");
set_type!(Shake192s, shake_192s, "SHAKE-192s");
set_type!(Shake192f, shake_192f, "SHAKE-192f");
set_type!(Shake256s, shake_256s, "SHAKE-256s");
set_type!(Shake256f, shake_256f, "SHAKE-256f");

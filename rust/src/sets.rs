//! The twelve FIPS 205 parameter sets with fixed-size, type-separated keys.
//!
//! Each module wraps the generic functions of `slh`, `api` and `encoding` at
//! one parameter set, so that key and seed lengths are fixed by the types,
//! and exposes distinct [`sha2_128s::SigningKey`] and [`sha2_128s::VerifyingKey`]
//! types per set.
//!
//! # Examples
//!
//! ```
//! use slhdsa::sets::sha2_128f::{SigningKey, VerifyingKey};
//!
//! let (sk, vk): (SigningKey, VerifyingKey) = SigningKey::generate(&[1u8; 48]);
//! let sig = sk.sign_deterministic(b"hello", b"ctx").expect("context <= 255 bytes");
//! assert!(vk.verify(b"hello", &sig, b"ctx"));
//! assert!(sk.ct_eq(&sk));
//! ```
//!
//! Parameter-set boundaries are enforced at compile time — a key from one set
//! cannot be used where another set is expected, even when byte lengths match:
//!
//! ```compile_fail,E0308
//! use slhdsa::sets::{sha2_128f, sha2_128s};
//!
//! fn take_128s(_: &sha2_128s::VerifyingKey) {}
//! let (_, vk_f) = sha2_128f::SigningKey::generate(&[1u8; 48]);
//! take_128s(&vk_f);
//! ```
//!
//! `SigningKey` intentionally omits `Debug`, `Clone`, and `PartialEq` so secret
//! key material is not accidentally logged, copied, or compared non-uniformly:
//!
//! ```compile_fail,E0277
//! use slhdsa::sets::sha2_128f::SigningKey;
//!
//! let (sk, _) = SigningKey::generate(&[1u8; 48]);
//! let _ = format!("{sk:?}");
//! ```
//!
//! ```compile_fail,E0369
//! use slhdsa::sets::sha2_128f::SigningKey;
//!
//! let (sk1, _) = SigningKey::generate(&[1u8; 48]);
//! let (sk2, _) = SigningKey::generate(&[1u8; 48]);
//! let _ = sk1 == sk2;
//! ```

macro_rules! parameter_set {
    ($name:ident, $([$family:ident])? $params:ident, $n:expr, $doc:expr,
     pkcs8: [$($pk8:expr),*], spki: [$($spki:expr),*]) => {
        #[doc = $doc]
        pub mod $name {
            use alloc::vec::Vec;
            use crate::$($family::)?slh;

            /// The sizes of this parameter set (FIPS 205, Table 2).
            pub mod params {
                /// The parameter set as the generic functions take it.
                pub const PARAMS: crate::params::Params = crate::params::$params;
                /// Security parameter: seed and hash length in bytes.
                pub const N: usize = $n;
                pub const PK_BYTES: usize = 2 * N;
                pub const SK_BYTES: usize = 4 * N;
                /// The random bytes key generation consumes: `SK.seed ‖ SK.prf ‖ PK.seed`.
                pub const SEED_BYTES: usize = 3 * N;
                pub const SIG_BYTES: usize = PARAMS.sig_bytes();
                /// Length of the PKCS#8 encoding of a private key, and of the
                /// `SubjectPublicKeyInfo` encoding of a public key.
                pub const PKCS8_BYTES: usize = super::PKCS8_PREFIX.len() + SK_BYTES;
                pub const SPKI_BYTES: usize = super::SPKI_PREFIX.len() + PK_BYTES;
            }

            use params::{N, PARAMS, PK_BYTES, SEED_BYTES, SK_BYTES};

            /// Algorithm 18, `slh_keygen_internal`. Returns `(SK, PK)`.
            /// Feature `hazmat`: for test vectors; use [`SigningKey::generate`].
            #[cfg(feature = "hazmat")]
            #[inline(never)]
            #[must_use]
            pub fn slh_keygen_internal(
                sk_seed: &[u8; N],
                sk_prf: &[u8; N],
                pk_seed: &[u8; N],
            ) -> ([u8; SK_BYTES], [u8; PK_BYTES]) {
                let mut sk = [0u8; SK_BYTES];
                let mut pk = [0u8; PK_BYTES];
                slh::slh_keygen_internal::<N>(&PARAMS, sk_seed, sk_prf, pk_seed, &mut sk, &mut pk);
                (sk, pk)
            }

            /// Algorithm 19, `slh_sign_internal`. `addrnd` is the per-signature
            /// randomness; pass `PK.seed` for the deterministic variant.
            ///
            /// Feature `hazmat`: no context and no domain separation, so a
            /// signature over attacker-chosen bytes can also be a valid pure
            /// or pre-hash signature. For test vectors only.
            #[cfg(feature = "hazmat")]
            #[inline(never)]
            #[must_use]
            pub fn slh_sign_internal(m: &[u8], sk: &[u8; SK_BYTES], addrnd: &[u8; N]) -> Vec<u8> {
                slh::slh_sign_internal::<N>(&PARAMS, m, sk, addrnd)
            }

            /// Algorithm 20, `slh_verify_internal`. Feature `hazmat`: for test
            /// vectors only (no context, no domain separation).
            #[cfg(feature = "hazmat")]
            #[must_use]
            pub fn slh_verify_internal(m: &[u8], sig: &[u8], pk: &[u8; PK_BYTES]) -> bool {
                slh::slh_verify_internal::<N>(&PARAMS, m, sig, pk)
            }

            /// Algorithm 22, `slh_sign` (pure signing), with caller-supplied
            /// randomness. `None` if the context is longer than 255 bytes.
            #[must_use]
            pub fn slh_sign(m: &[u8], ctx: &[u8], sk: &[u8; SK_BYTES], addrnd: &[u8; N]) -> Option<Vec<u8>> {
                slh::slh_sign::<N>(&PARAMS, m, ctx, sk, addrnd)
            }

            /// Algorithm 24, `slh_verify` (pure verification).
            #[must_use]
            pub fn slh_verify(m: &[u8], sig: &[u8], ctx: &[u8], pk: &[u8; PK_BYTES]) -> bool {
                slh::slh_verify::<N>(&PARAMS, m, sig, ctx, pk)
            }

            /// Zero-sized parameter-set marker implementing [`crate::params::ParameterSet`].
            pub struct Set;

            impl crate::params::Sealed for Set {}

            impl crate::params::ParameterSet for Set {
                const PARAMS: crate::params::Params = PARAMS;
                const N: usize = N;
                const PK_BYTES: usize = PK_BYTES;
                const SK_BYTES: usize = SK_BYTES;
                const SEED_BYTES: usize = SEED_BYTES;
                const SIG_BYTES: usize = params::SIG_BYTES;
                const PKCS8_BYTES: usize = params::PKCS8_BYTES;
                const SPKI_BYTES: usize = params::SPKI_BYTES;
                type Sk = [u8; SK_BYTES];
                type Pk = [u8; PK_BYTES];
                type Seed = [u8; SEED_BYTES];
                type Rand = [u8; N];
            }

            /// The interface to use (see `crate::api`), at this parameter set.
            pub mod api {
                use alloc::vec::Vec;
                use super::params::{N, PARAMS, PK_BYTES, SEED_BYTES, SK_BYTES};

                /// Algorithm 21, `slh_keygen`, given its random bytes
                /// `SK.seed ‖ SK.prf ‖ PK.seed`. Writes the private key to `sk`
                /// and the public key to `pk`.
                #[inline(never)]
                pub fn keygen(seeds: &[u8; SEED_BYTES], sk: &mut [u8; SK_BYTES], pk: &mut [u8; PK_BYTES]) {
                    crate::$($family::)?api::keygen::<N>(&PARAMS, seeds, sk, pk)
                }

                /// The public key held in a private key: `PK.seed ‖ PK.root`.
                #[inline]
                #[must_use]
                pub fn public_key(sk: &[u8; SK_BYTES]) -> [u8; PK_BYTES] {
                    let mut pk = [0u8; PK_BYTES];
                    crate::$($family::)?api::public_key::<N>(sk, &mut pk);
                    pk
                }

                /// Algorithm 22, `slh_sign`, hedged. `None` if `ctx` is longer than 255 bytes.
                #[must_use]
                pub fn sign(m: &[u8], ctx: &[u8], sk: &[u8; SK_BYTES], addrnd: &[u8; N]) -> Option<Vec<u8>> {
                    crate::$($family::)?api::sign::<N>(&PARAMS, m, ctx, sk, addrnd)
                }

                /// Algorithm 22, `slh_sign`, deterministic variant.
                #[must_use]
                pub fn sign_deterministic(m: &[u8], ctx: &[u8], sk: &[u8; SK_BYTES]) -> Option<Vec<u8>> {
                    crate::$($family::)?api::sign_deterministic::<N>(&PARAMS, m, ctx, sk)
                }

                /// Algorithm 24, `slh_verify`.
                #[must_use]
                pub fn verify(m: &[u8], sig: &[u8], ctx: &[u8], pk: &[u8; PK_BYTES]) -> bool {
                    crate::$($family::)?api::verify::<N>(&PARAMS, m, sig, ctx, pk)
                }
            }

            /// Byte encodings at this parameter set (see `crate::encoding`).
            pub mod encoding {
                use super::params::{PARAMS, PK_BYTES, PKCS8_BYTES, SK_BYTES, SPKI_BYTES};

                /// `SEQUENCE { INTEGER 0, SEQUENCE { OID }, OCTET STRING(4n) …`
                pub const PKCS8_PREFIX: [u8; [$($pk8),*].len()] = [$($pk8),*];
                /// `SEQUENCE { SEQUENCE { OID }, BIT STRING(2n + 1), 0 unused bits …`
                pub const SPKI_PREFIX: [u8; [$($spki),*].len()] = [$($spki),*];

                /// A private key from its bytes: any `4n` bytes, and nothing else.
                #[inline]
                #[must_use]
                pub fn secret_key_from(bytes: &[u8]) -> Option<[u8; SK_BYTES]> {
                    let mut sk = [0u8; SK_BYTES];
                    if crate::encoding::secret_key_from(bytes, &mut sk) {
                        Some(sk)
                    } else {
                        None
                    }
                }

                /// A public key from its bytes: any `2n` bytes, and nothing else.
                #[inline]
                #[must_use]
                pub fn public_key_from(bytes: &[u8]) -> Option<[u8; PK_BYTES]> {
                    let mut pk = [0u8; PK_BYTES];
                    if crate::encoding::public_key_from(bytes, &mut pk) {
                        Some(pk)
                    } else {
                        None
                    }
                }

                /// Whether `bytes` has the length of a signature.
                #[must_use]
                pub fn signature_len_ok(bytes: &[u8]) -> bool {
                    crate::encoding::signature_len_ok(&PARAMS, bytes)
                }

                /// Whether two private keys are equal. Looks at every byte.
                #[must_use]
                pub fn secret_keys_equal(a: &[u8; SK_BYTES], b: &[u8; SK_BYTES]) -> bool {
                    crate::encoding::secret_keys_equal(a, b)
                }

                /// The PKCS#8 (`OneAsymmetricKey`) DER encoding of a private key, written to `out`.
                pub fn pkcs8_encode(sk: &[u8; SK_BYTES], out: &mut [u8; PKCS8_BYTES]) {
                    crate::encoding::der_encode(&PKCS8_PREFIX, sk, out)
                }

                /// The private key in a PKCS#8 DER encoding, written to `sk`.
                /// `false`, with `sk` untouched, unless `der` is exactly an
                /// encoding [`pkcs8_encode`] produces.
                #[must_use]
                pub fn pkcs8_decode(der: &[u8], sk: &mut [u8; SK_BYTES]) -> bool {
                    crate::encoding::der_decode(&PKCS8_PREFIX, der, sk)
                }

                /// The `SubjectPublicKeyInfo` DER encoding of a public key.
                #[must_use]
                pub fn spki_encode(pk: &[u8; PK_BYTES]) -> [u8; SPKI_BYTES] {
                    let mut out = [0u8; SPKI_BYTES];
                    crate::encoding::der_encode(&SPKI_PREFIX, pk, &mut out);
                    out
                }

                /// The public key in a `SubjectPublicKeyInfo` DER encoding, if
                /// `der` is exactly an encoding [`spki_encode`] produces.
                #[must_use]
                pub fn spki_decode(der: &[u8]) -> Option<[u8; PK_BYTES]> {
                    let mut pk = [0u8; PK_BYTES];
                    if crate::encoding::der_decode(&SPKI_PREFIX, der, &mut pk) {
                        Some(pk)
                    } else {
                        None
                    }
                }
            }

            pub use api::{keygen, public_key, sign, sign_deterministic, verify};
            pub use encoding::{
                pkcs8_decode, pkcs8_encode, public_key_from, secret_key_from, secret_keys_equal, signature_len_ok,
                spki_decode, spki_encode, PKCS8_PREFIX, SPKI_PREFIX,
            };

            /// A private key of this parameter set.
            ///
            /// A distinct type per set, so a key of one set cannot be passed
            /// to another set's functions although the byte lengths agree
            /// (128s and 128f, SHA-2 and SHAKE). It has no `Debug`, `Clone`
            /// or `PartialEq`: copy it out with [`SigningKey::as_bytes`] and
            /// compare with [`SigningKey::ct_eq`]. Its bytes are zeroized on
            /// drop via [`zeroize::ZeroizeOnDrop`].
            pub struct SigningKey {
                bytes: [u8; SK_BYTES],
            }

            impl Drop for SigningKey {
                fn drop(&mut self) {
                    zeroize::Zeroize::zeroize(&mut self.bytes);
                }
            }

            impl zeroize::ZeroizeOnDrop for SigningKey {}

            /// A public key of this parameter set.
            pub struct VerifyingKey {
                bytes: [u8; PK_BYTES],
            }

            impl SigningKey {
                /// Algorithm 21: the key pair made from the random bytes
                /// `SK.seed ‖ SK.prf ‖ PK.seed`.
                #[must_use]
                pub fn generate(seeds: &[u8; SEED_BYTES]) -> (SigningKey, VerifyingKey) {
                    let mut sk = SigningKey { bytes: [0u8; SK_BYTES] };
                    let mut pk = [0u8; PK_BYTES];
                    keygen(seeds, &mut sk.bytes, &mut pk);
                    (sk, VerifyingKey { bytes: pk })
                }

                /// The private key in `bytes`, if it is `4n` bytes and its
                /// `PK.root` is the root that its `SK.seed` and `PK.seed`
                /// determine. Costs about as much as key generation.
                #[must_use]
                pub fn from_bytes(bytes: &[u8]) -> Option<SigningKey> {
                    let mut sk = SigningKey { bytes: [0u8; SK_BYTES] };
                    let mut pk = [0u8; PK_BYTES];
                    if crate::$($family::)?adapter::signing_key_from_checked::<N>(&PARAMS, bytes, &mut sk.bytes, &mut pk) {
                        Some(sk)
                    } else {
                        None
                    }
                }

                /// The private key's bytes, `SK.seed ‖ SK.prf ‖ PK.seed ‖ PK.root`.
                #[must_use]
                pub fn as_bytes(&self) -> &[u8; SK_BYTES] {
                    &self.bytes
                }

                /// The public key held in this private key.
                #[must_use]
                pub fn verifying_key(&self) -> VerifyingKey {
                    VerifyingKey { bytes: public_key(&self.bytes) }
                }

                /// Whether two private keys are equal. Looks at every byte.
                #[must_use]
                pub fn ct_eq(&self, other: &SigningKey) -> bool {
                    secret_keys_equal(&self.bytes, &other.bytes)
                }

                /// Algorithm 22, hedged: `addrnd` must be `n` fresh random
                /// bytes. `None` if `ctx` is longer than 255 bytes.
                #[must_use]
                pub fn sign(&self, m: &[u8], ctx: &[u8], addrnd: &[u8; N]) -> Option<Vec<u8>> {
                    sign(m, ctx, &self.bytes, addrnd)
                }

                /// Algorithm 22, deterministic variant. `None` if `ctx` is
                /// longer than 255 bytes.
                #[must_use]
                pub fn sign_deterministic(&self, m: &[u8], ctx: &[u8]) -> Option<Vec<u8>> {
                    sign_deterministic(m, ctx, &self.bytes)
                }
            }

            impl VerifyingKey {
                /// The public key in `bytes`, if it is `2n` bytes.
                #[must_use]
                pub fn from_bytes(bytes: &[u8]) -> Option<VerifyingKey> {
                    match public_key_from(bytes) {
                        Some(pk) => Some(VerifyingKey { bytes: pk }),
                        None => None,
                    }
                }

                /// The public key's bytes, `PK.seed ‖ PK.root`.
                #[must_use]
                pub fn as_bytes(&self) -> &[u8; PK_BYTES] {
                    &self.bytes
                }

                /// Algorithm 24: whether `sig` is a signature of `m` under
                /// this key with context `ctx`.
                #[must_use]
                pub fn verify(&self, m: &[u8], sig: &[u8], ctx: &[u8]) -> bool {
                    verify(m, sig, ctx, &self.bytes)
                }
            }


        }
    };
}

parameter_set!(sha2_128s, SHA2_128S, 16, "SLH-DSA-SHA2-128s.",
    pkcs8: [0x30, 0x52, 0x02, 0x01, 0x00, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x14, 0x04, 0x40],
    spki: [0x30, 0x30, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x14, 0x03, 0x21, 0x00]);
parameter_set!(sha2_128f, SHA2_128F, 16, "SLH-DSA-SHA2-128f.",
    pkcs8: [0x30, 0x52, 0x02, 0x01, 0x00, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x15, 0x04, 0x40],
    spki: [0x30, 0x30, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x15, 0x03, 0x21, 0x00]);
parameter_set!(sha2_192s, SHA2_192S, 24, "SLH-DSA-SHA2-192s.",
    pkcs8: [0x30, 0x72, 0x02, 0x01, 0x00, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x16, 0x04, 0x60],
    spki: [0x30, 0x40, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x16, 0x03, 0x31, 0x00]);
parameter_set!(sha2_192f, SHA2_192F, 24, "SLH-DSA-SHA2-192f.",
    pkcs8: [0x30, 0x72, 0x02, 0x01, 0x00, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x17, 0x04, 0x60],
    spki: [0x30, 0x40, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x17, 0x03, 0x31, 0x00]);
parameter_set!(sha2_256s, SHA2_256S, 32, "SLH-DSA-SHA2-256s.",
    pkcs8: [0x30, 0x81, 0x93, 0x02, 0x01, 0x00, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x18, 0x04, 0x81, 0x80],
    spki: [0x30, 0x50, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x18, 0x03, 0x41, 0x00]);
parameter_set!(sha2_256f, SHA2_256F, 32, "SLH-DSA-SHA2-256f.",
    pkcs8: [0x30, 0x81, 0x93, 0x02, 0x01, 0x00, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x19, 0x04, 0x81, 0x80],
    spki: [0x30, 0x50, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x19, 0x03, 0x41, 0x00]);

parameter_set!(shake_128s, [shake] SHA2_128S, 16, "SLH-DSA-SHAKE-128s.",
    pkcs8: [0x30, 0x52, 0x02, 0x01, 0x00, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1a, 0x04, 0x40],
    spki: [0x30, 0x30, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1a, 0x03, 0x21, 0x00]);
parameter_set!(shake_128f, [shake] SHA2_128F, 16, "SLH-DSA-SHAKE-128f.",
    pkcs8: [0x30, 0x52, 0x02, 0x01, 0x00, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1b, 0x04, 0x40],
    spki: [0x30, 0x30, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1b, 0x03, 0x21, 0x00]);
parameter_set!(shake_192s, [shake] SHA2_192S, 24, "SLH-DSA-SHAKE-192s.",
    pkcs8: [0x30, 0x72, 0x02, 0x01, 0x00, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1c, 0x04, 0x60],
    spki: [0x30, 0x40, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1c, 0x03, 0x31, 0x00]);
parameter_set!(shake_192f, [shake] SHA2_192F, 24, "SLH-DSA-SHAKE-192f.",
    pkcs8: [0x30, 0x72, 0x02, 0x01, 0x00, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1d, 0x04, 0x60],
    spki: [0x30, 0x40, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1d, 0x03, 0x31, 0x00]);
parameter_set!(shake_256s, [shake] SHA2_256S, 32, "SLH-DSA-SHAKE-256s.",
    pkcs8: [0x30, 0x81, 0x93, 0x02, 0x01, 0x00, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1e, 0x04, 0x81, 0x80],
    spki: [0x30, 0x50, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1e, 0x03, 0x41, 0x00]);
parameter_set!(shake_256f, [shake] SHA2_256F, 32, "SLH-DSA-SHAKE-256f.",
    pkcs8: [0x30, 0x81, 0x93, 0x02, 0x01, 0x00, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1f, 0x04, 0x81, 0x80],
    spki: [0x30, 0x50, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1f, 0x03, 0x41, 0x00]);

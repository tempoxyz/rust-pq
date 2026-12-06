//! SLH-DSA signature verification (FIPS 205, Algorithm 24 `slh_verify` and
//! Algorithm 25 `hash_slh_verify`) for all twelve parameter sets (six SHA-2
//! and six SHAKE), and nothing else.
//!
//! Each `verify`, `hash_slh_verify`, and `hash_slh_verify_prehashed` below is
//! the function of the same name in the `slhdsa` crate, re-exported, not
//! wrapped (`hash_slh_verify` and `hash_slh_verify_prehashed` are exported on
//! x86-64). Within the Lean message-length bounds, each returns the verdict
//! FIPS 205 defines and does not panic:
//!
//! - SHA-2 `verify`: `m.len() + 409 <= usize::MAX` and `m.len() + 409 < 2^61` (`Room m.len() 409`)
//! - SHAKE `verify`: `ctx.len() <= 255` implies `2 + ctx.len() + m.len() <= usize::MAX` (`ContextFits`)
//! - `hash_slh_verify`: `m.len() + 72 <= usize::MAX` and `< 2^61` for `PreHash::Sha256`,
//!   `m.len() + 144 <= usize::MAX` for `PreHash::Sha512`, and unconditional for
//!   `PreHash::Shake128` / `PreHash::Shake256` (`HashRoom`)
//! - `hash_slh_verify_prehashed`: unconditional (any slice lengths)
//!
//! Each statement is a Lean theorem about the Rust source, recorded in
//! `proof/<target>.txt`. `scripts/check-verify.sh` checks the theorems against
//! the source as compiled for Linux on x86-64 and on AArch64, and `proof/`
//! lists what they rest on.
//!
//! A verifier holds no secret, so this crate has no key generation, signing,
//! caching or thread pool. Verifying many signatures is one call per
//! signature; the calls are independent and can run on any threads.
//!
//! ```
//! use slhdsa_verify::sha2_128s;
//! let pk = [0u8; sha2_128s::PK_BYTES];
//! let sig = [0u8; sha2_128s::SIG_BYTES];
//! assert!(!sha2_128s::verify(b"message", &sig, b"", &pk));
//! ```
#![no_std]
#![forbid(unsafe_code)]

/// Pre-hash algorithms supported by HashSLH-DSA (FIPS 205 §10.2.1).
#[cfg(target_arch = "x86_64")]
pub use slhdsa::prehash::PreHash;

macro_rules! parameter_set {
    ($name:ident, $title:literal) => {
        #[doc = $title]
        pub mod $name {
            /// Length of a public key in bytes.
            pub use slhdsa::sets::$name::params::PK_BYTES;
            /// Length of a signature in bytes.
            pub use slhdsa::sets::$name::params::SIG_BYTES;
            /// FIPS 205 Algorithm 24: whether `sig` is a signature of the message
            /// `m` with the context string `ctx` under the public key `pk`.
            /// A signature of the wrong length or a context longer than 255
            /// bytes is rejected.
            pub use slhdsa::sets::$name::verify;
            /// FIPS 205 Algorithm 25 (`hash_slh_verify`): hashes `m` with `ph`
            /// and verifies `sig` under `pk` and `ctx`.
            #[cfg(target_arch = "x86_64")]
            pub use slhdsa::prehash::$name::hash_slh_verify;
            /// FIPS 205 Algorithm 25 (`hash_slh_verify`) on a caller-supplied
            /// pre-hash digest `PH(m)`.
            #[cfg(target_arch = "x86_64")]
            pub use slhdsa::prehash::$name::hash_slh_verify_prehashed;
        }
    };
}

parameter_set!(sha2_128s, "SLH-DSA-SHA2-128s.");
parameter_set!(sha2_128f, "SLH-DSA-SHA2-128f.");
parameter_set!(sha2_192s, "SLH-DSA-SHA2-192s.");
parameter_set!(sha2_192f, "SLH-DSA-SHA2-192f.");
parameter_set!(sha2_256s, "SLH-DSA-SHA2-256s.");
parameter_set!(sha2_256f, "SLH-DSA-SHA2-256f.");

parameter_set!(shake_128s, "SLH-DSA-SHAKE-128s.");
parameter_set!(shake_128f, "SLH-DSA-SHAKE-128f.");
parameter_set!(shake_192s, "SLH-DSA-SHAKE-192s.");
parameter_set!(shake_192f, "SLH-DSA-SHAKE-192f.");
parameter_set!(shake_256s, "SLH-DSA-SHAKE-256s.");
parameter_set!(shake_256f, "SLH-DSA-SHAKE-256f.");

//! What the crate claims, stated in Rust.
//!
//! Every function of this module and of its submodules returns `true` on every input, for every
//! implementation of its traits whose functions return. `lean/Slhdsa/Claims.lean` proves it for
//! the Lean translation of each function, and `#check_claims` (`lean/Slhdsa/ClaimCheck.lean`) fails
//! the build if a function has no proof, or a proof of anything else. The fuzz target `claims`
//! (`rust/fuzz`) runs the same functions on builds that are not translated, such as `parallel`.
//!
//! For a message longer than `usize::MAX - 1024` or `2^60` bytes, whose length with padding
//! would overflow, each claim returns `true` without running anything.

use crate::util::{bytes_eq, compute_twice};
use alloc::vec::Vec;

/// **Compute twice.** `compute_twice` releases only a signature that both runs returned, and
/// withholds one only when the runs differ. A fault is a `sign` whose output depends on the run.
pub fn compute_twice_releases_agreement<F: Fn(u8) -> Vec<u8>>(sign: &F) -> bool {
    let a = sign(0);
    let b = sign(1);
    match compute_twice(sign) {
        Some(s) => bytes_eq(&s, &a) && bytes_eq(&s, &b),
        None => !bytes_eq(&a, &b),
    }
}

macro_rules! set_claims {
    ($($name:ident),*) => {$(
        /// The claims at one parameter set.
        pub mod $name {
            use crate::sets::$name::params::{N, PK_BYTES, SEED_BYTES, SK_BYTES};
            use crate::sets::$name::{keygen, sign, sign_checked, verify};
            use crate::util::bytes_eq;

            /// **Completeness.** With a key generated from any seeds, the signature of any
            /// message verifies; signing fails only for a context longer than 255 bytes.
            pub fn complete(seeds: &[u8; SEED_BYTES], m: &[u8], ctx: &[u8], addrnd: &[u8; N]) -> bool {
                if m.len() > usize::MAX - 1024 || m.len() as u64 >= 0x1000_0000_0000_0000 {
                    return true;
                }
                let mut sk = [0u8; SK_BYTES];
                let mut pk = [0u8; PK_BYTES];
                keygen(seeds, &mut sk, &mut pk);
                match sign(m, ctx, &sk, addrnd) {
                    Some(sig) => ctx.len() <= 255 && verify(m, &sig, ctx, &pk),
                    None => ctx.len() > 255,
                }
            }

            /// **Checked signing.** Without a fault, `sign_checked` returns what `sign` returns.
            pub fn sign_checked_is_sign(m: &[u8], ctx: &[u8], sk: &[u8; SK_BYTES], addrnd: &[u8; N]) -> bool {
                if m.len() > usize::MAX - 1024 || m.len() as u64 >= 0x1000_0000_0000_0000 {
                    return true;
                }
                let plain = sign(m, ctx, sk, addrnd);
                match sign_checked(m, ctx, sk, addrnd) {
                    Some(a) => match plain {
                        Some(b) => bytes_eq(&a, &b),
                        None => false,
                    },
                    None => plain.is_none(),
                }
            }
        }
    )*};
}

set_claims!(sha2_128s, sha2_128f, sha2_192s, sha2_192f, sha2_256s, sha2_256f);
set_claims!(shake_128s, shake_128f, shake_192s, shake_192f, shake_256s, shake_256f);

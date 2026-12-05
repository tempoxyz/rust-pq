//! Runs the claims of `slhdsa::claims`, which Lean proves for the translated default build, on
//! the `parallel` build (platform SHA-2 kernels, segmented messages, worker threads), which is
//! not translated. A claim returning `false` is a bug in that build.
#![no_main]

use arbitrary::Arbitrary;
use libfuzzer_sys::fuzz_target;
use slhdsa::claims;

#[derive(Arbitrary, Debug)]
enum Input {
    /// A signer that returns `sig`, with `fault` flipping the bits `mask` of byte `at` in one run.
    ComputeTwice { sig: Vec<u8>, fault: Option<(bool, u16, u8)> },
    Complete { set: u8, seeds: [u8; 96], m: Vec<u8>, ctx: Vec<u8>, addrnd: [u8; 32] },
    SignChecked { set: u8, sk: [u8; 128], m: Vec<u8>, ctx: Vec<u8>, addrnd: [u8; 32] },
}

macro_rules! per_set {
    ($($name:ident),*) => {
        const SETS: usize = [$(stringify!($name)),*].len();

        fn complete(set: u8, seeds: &[u8; 96], m: &[u8], ctx: &[u8], addrnd: &[u8; 32]) -> bool {
            let mut i = 0;
            $(
                if set as usize % SETS == i {
                    use slhdsa::$name::params::{N, SEED_BYTES};
                    let seeds = seeds[..SEED_BYTES].try_into().unwrap();
                    return claims::$name::complete(seeds, m, ctx, addrnd[..N].try_into().unwrap());
                }
                i += 1;
            )*
            unreachable!()
        }

        fn sign_checked(set: u8, sk: &[u8; 128], m: &[u8], ctx: &[u8], addrnd: &[u8; 32]) -> bool {
            let mut i = 0;
            $(
                if set as usize % SETS == i {
                    use slhdsa::$name::params::{N, SK_BYTES};
                    let sk = sk[..SK_BYTES].try_into().unwrap();
                    return claims::$name::sign_checked_is_sign(m, ctx, sk, addrnd[..N].try_into().unwrap());
                }
                i += 1;
            )*
            unreachable!()
        }
    };
}

per_set!(
    sha2_128s, sha2_128f, sha2_192s, sha2_192f, sha2_256s, sha2_256f,
    shake_128s, shake_128f, shake_192s, shake_192f, shake_256s, shake_256f
);

fn check(input: Input) -> bool {
    match input {
        Input::ComputeTwice { sig, fault } => claims::compute_twice_releases_agreement(&|run: u8| {
            let mut out = sig.clone();
            if let Some((faulted, at, mask)) = fault {
                if run == faulted as u8 && !out.is_empty() {
                    let i = at as usize % out.len();
                    out[i] ^= mask;
                }
            }
            out
        }),
        Input::Complete { set, seeds, m, ctx, addrnd } => complete(set, &seeds, &m, &ctx, &addrnd),
        Input::SignChecked { set, sk, m, ctx, addrnd } => sign_checked(set, &sk, &m, &ctx, &addrnd),
    }
}

fuzz_target!(|input: Input| {
    assert!(check(input), "a claim returned false");
});

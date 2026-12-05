//! Compares the `parallel` build with RustCrypto's `slh-dsa` on all twelve parameter sets: the
//! same keys from the same seeds, the same hedged signatures, and the same verdict on a
//! signature the fuzzer alters. Not a claim: RustCrypto is not translated, so agreement with it
//! is tested, not proved. It checks the FIPS 205 transcription the proofs are stated against.
#![no_main]

use arbitrary::Arbitrary;
use libfuzzer_sys::fuzz_target;
use upstream::signature::Keypair;

#[derive(Arbitrary, Debug)]
struct Input {
    set: u8,
    seeds: [u8; 96],
    m: Vec<u8>,
    ctx: Vec<u8>,
    addrnd: [u8; 32],
    /// Changes to the honest signature before both crates verify it: `(position, xor mask)`.
    edits: Vec<(u16, u8)>,
    /// Bytes dropped from the end of the altered signature.
    cut: u8,
}

macro_rules! per_set {
    ($($name:ident, $up:ident;)*) => {
        const SETS: usize = [$(stringify!($name)),*].len();

        fn compare(x: &Input) {
            let mut i = 0;
            $(
                if x.set as usize % SETS == i {
                    use slhdsa::$name as s;
                    use s::params::N;
                    type P = upstream::$up;
                    let (sk, pk) = s::slh_keygen_internal(
                        x.seeds[..N].try_into().unwrap(),
                        x.seeds[N..2 * N].try_into().unwrap(),
                        x.seeds[2 * N..3 * N].try_into().unwrap(),
                    );
                    let theirs = upstream::SigningKey::<P>::slh_keygen_internal(
                        &x.seeds[..N], &x.seeds[N..2 * N], &x.seeds[2 * N..3 * N]);
                    let theirs_vk = theirs.verifying_key();
                    assert_eq!(&sk[..], &theirs.to_bytes()[..], "private key");
                    assert_eq!(&pk[..], &theirs_vk.to_bytes()[..], "public key");

                    let addrnd: [u8; N] = x.addrnd[..N].try_into().unwrap();
                    let ours = s::api::sign(&x.m, &x.ctx, &sk, &addrnd);
                    let up = theirs.try_sign_with_context(&x.m, &x.ctx, Some(&addrnd[..]));
                    assert_eq!(ours.is_some(), up.is_ok(), "context accepted");
                    let Some(sig) = ours else { return };
                    assert!(sig[..] == up.unwrap().to_bytes()[..], "signature");
                    assert!(s::api::verify(&x.m, &sig, &x.ctx, &pk), "own signature");

                    let mut alt = sig.clone();
                    for &(at, mask) in &x.edits {
                        let at = at as usize % alt.len();
                        alt[at] ^= mask;
                    }
                    alt.truncate(alt.len().saturating_sub(x.cut as usize));
                    let ours = s::api::verify(&x.m, &alt, &x.ctx, &pk);
                    let up = upstream::Signature::<P>::try_from(&alt[..])
                        .is_ok_and(|t| theirs_vk.try_verify_with_context(&x.m, &x.ctx, &t).is_ok());
                    assert_eq!(ours, up, "verdict on an altered signature");
                    return;
                }
                i += 1;
            )*
            unreachable!()
        }
    };
}

per_set! {
    sha2_128s, Sha2_128s; sha2_128f, Sha2_128f; sha2_192s, Sha2_192s;
    sha2_192f, Sha2_192f; sha2_256s, Sha2_256s; sha2_256f, Sha2_256f;
    shake_128s, Shake128s; shake_128f, Shake128f; shake_192s, Shake192s;
    shake_192f, Shake192f; shake_256s, Shake256s; shake_256f, Shake256f;
}

fuzz_target!(|x: Input| compare(&x));

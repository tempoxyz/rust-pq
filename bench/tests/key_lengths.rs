//! The safe wrappers around the C implementations take keys as slices, while the C code reads a
//! fixed number of bytes from each key pointer. A key of the wrong length is refused (the wrapper
//! panics) before any pointer reaches C, for every key argument of every wrapper. (Seeds are
//! `&[u8; N]` in the `Keygen` type, so their length is checked at compile time.)
use slhdsa_bench::{Impl, N, PK_BYTES, SK_BYTES};
use std::panic::{catch_unwind, AssertUnwindSafe};

/// Lengths around `want` and the other fixed sizes, without `want` itself.
fn wrong_lengths(want: usize) -> Vec<usize> {
    let mut v: Vec<usize> = [0, 1, want / 2, want.saturating_sub(1), want + 1, 2 * want, N, PK_BYTES, SK_BYTES]
        .into_iter()
        .filter(|&l| l != want)
        .collect();
    v.sort();
    v.dedup();
    v
}

fn refuses_wrong_lengths(imp: &Impl) {
    for len in wrong_lengths(PK_BYTES) {
        let pk = vec![0x5au8; len];
        let r = catch_unwind(AssertUnwindSafe(|| drop((imp.make_verifier)(&pk))));
        assert!(r.is_err(), "{}: make_verifier accepted a {len}-byte public key", imp.name);
    }
    for len in wrong_lengths(SK_BYTES) {
        let sk = vec![0x5au8; len];
        let r = catch_unwind(AssertUnwindSafe(|| drop((imp.make_signer)(&sk))));
        assert!(r.is_err(), "{}: make_signer accepted a {len}-byte secret key", imp.name);
    }
    // Full-length keys still work.
    let seed = [7u8; N];
    let (sk, pk) = (imp.keygen)(&seed, &seed, &seed);
    let sig = ((imp.make_signer)(&sk))(b"message");
    assert!(((imp.make_verifier)(&pk))(b"message", &sig), "{}: round trip", imp.name);
}

macro_rules! c_wrappers {
    ($($name:ident),*) => {$(
        #[test]
        fn $name() {
            refuses_wrong_lengths(&slhdsa_bench::$name());
        }
    )*};
}

// Every Impl whose make_signer or make_verifier hands a key pointer to C.
c_wrappers!(openssl, slhdsa_c, pqclean);

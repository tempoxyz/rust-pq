//! Armv8 SHA-256 WOTS+ keygen, signing, and sorted dynamic lane-refill recovery.
use super::*;
use crate::sha256::arm_wide;

/// Compute the `len = 2*N + 3` base-16 WOTS+ digits + checksum on the stack
/// without heap allocation.
#[inline]
pub(super) fn wots_digits_stack<const N: usize>(m: &[u8; N]) -> [u32; LEN_MAX] {
    let mut digits = [0u32; LEN_MAX];
    let mut csum: u32 = 0;
    let mut i = 0;
    while i < N {
        let byte = m[i];
        let hi = (byte >> 4) as u32;
        let lo = (byte & 0x0f) as u32;
        digits[2 * i] = hi;
        digits[2 * i + 1] = lo;
        csum += 30 - hi - lo;
        i += 1;
    }
    let len1 = 2 * N;
    digits[len1] = (csum >> 8) & 0x0f;
    digits[len1 + 1] = (csum >> 4) & 0x0f;
    digits[len1 + 2] = csum & 0x0f;
    digits
}

#[inline]
fn compress_tlen_1<const N: usize>(seed: &Seed<N>, adrs: Adrs, buf: &mut [u8], len: usize) -> [u8; N] {
    let pk_adrs = adrs.with_type(WOTS_PK).with_keypair(adrs.keypair);
    let size = 22 + len * N;
    buf[..22].copy_from_slice(&pk_adrs.compress());
    buf[size] = 0x80;
    if N == 16 {
        let total = 640;
        buf[total - 2..total].copy_from_slice(&(((64 + size) * 8) as u16).to_be_bytes());
        let d = arm_wide::compress_multi_1(&seed.state, &buf[..total]);
        let mut out = [0u8; N];
        out.copy_from_slice(&d);
        out
    } else {
        let total = if N == 24 { 1280 } else { 2304 };
        buf[total - 2..total].copy_from_slice(&(((128 + size) * 8) as u16).to_be_bytes());
        if let Some(out) = crate::sha512::paired::compress_multi_1::<N>(&seed.state512, &buf[..total]) {
            return out;
        }
        let mut st = seed.state512;
        let mut off = 0;
        while off < total {
            st = crate::sha512::compress(&st, buf, off);
            off += 128;
        }
        crate::hash::trunc512::<N>(&st)
    }
}

/// Fused Armv8 `wots_pkGen` for a single key (height 0).
pub(super) fn pk_gen<const N: usize>(sk_seed: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
    let len = 2 * N + LEN2;
    if N == 16 {
        let mut buf = [0u8; 640];
        arm_wide::wots_endpoints_1::<N>(&seed.state, sk_seed, adrs, &mut buf);
        compress_tlen_1::<N>(seed, adrs, &mut buf, len)
    } else if N == 24 {
        let mut buf = [0u8; 1280];
        arm_wide::wots_endpoints_1::<N>(&seed.state, sk_seed, adrs, &mut buf);
        compress_tlen_1::<N>(seed, adrs, &mut buf, len)
    } else {
        let mut buf = [0u8; 2304];
        arm_wide::wots_endpoints_1::<N>(&seed.state, sk_seed, adrs, &mut buf);
        compress_tlen_1::<N>(seed, adrs, &mut buf, len)
    }
}

/// Fused + sorted dynamic lane-refill Armv8 `wots_sign`.
pub(super) fn sign<const N: usize>(m: &[u8; N], sk_seed: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> Vec<u8> {
    let len = 2 * N + LEN2;
    let digits = wots_digits_stack::<N>(m);
    let mut sig = alloc::vec![0u8; len * N];
    arm_wide::wots_sign_fused::<N>(&seed.state, sk_seed, adrs, &digits[..len], &mut sig);
    sig
}

/// Sorted dynamic lane-refill Armv8 `wots_pkFromSig`.
pub(super) fn recover<const N: usize>(sig: &[u8], m: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
    let len = 2 * N + LEN2;
    let digits = wots_digits_stack::<N>(m);
    if N == 16 {
        let mut buf = [0u8; 640];
        arm_wide::wots_recover::<N>(&seed.state, adrs, sig, &digits[..len], &mut buf);
        compress_tlen_1::<N>(seed, adrs, &mut buf, len)
    } else if N == 24 {
        let mut buf = [0u8; 1280];
        arm_wide::wots_recover::<N>(&seed.state, adrs, sig, &digits[..len], &mut buf);
        compress_tlen_1::<N>(seed, adrs, &mut buf, len)
    } else {
        let mut buf = [0u8; 2304];
        arm_wide::wots_recover::<N>(&seed.state, adrs, sig, &digits[..len], &mut buf);
        compress_tlen_1::<N>(seed, adrs, &mut buf, len)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::address::{FORS_PRF, FORS_ROOTS, FORS_TREE, TREE, WOTS_HASH};
    use crate::hash::{chain_blocks_portable, seed_ctx};

    fn check_digits<const N: usize>() {
        for v in 0..32u8 {
            let m: [u8; N] = core::array::from_fn(|i| v.wrapping_mul(37).wrapping_add((i * 13) as u8));
            let expected = wots_digits::<N>(&m);
            let actual = wots_digits_stack::<N>(&m);
            assert_eq!(&actual[..expected.len()], expected.as_slice());
        }
    }

    fn check_recover<const N: usize>() {
        if !arm_wide::available() {
            return;
        }
        let seed = seed_ctx(&[0x6a; N]);
        let adrs = Adrs::new()
            .with_tree(0x0102030405060708)
            .with_keypair(0x11224455);
        let signature: [u8; 32 * LEN_MAX] = core::array::from_fn(|i| (i * 13 + i / 11) as u8);
        let len = 2 * N + LEN2;
        for variant in 0..20 {
            let digits: [u32; LEN_MAX] = core::array::from_fn(|i| match variant {
                0 => 0,
                1 => 15,
                2 if i < 16 => 15,
                2 => 0,
                n => ((i * 23 + i / 5 + n * 7) % 16) as u32,
            });
            let mut expected = [[0u8; 64]; LEN_MAX];
            for i in 0..len {
                expected[i] =
                    short_block(&adrs.with_word2(i as u32), &signature[i * N..(i + 1) * N]);
            }
            chain_blocks_portable::<N>(&seed.state, &mut expected[..len], &digits, &[15; LEN_MAX]);
            let mut buf = [0u8; 2304];
            arm_wide::wots_recover::<N>(&seed.state, adrs, &signature, &digits[..len], &mut buf);
            for i in 0..len {
                assert_eq!(&buf[22 + i * N..22 + (i + 1) * N], &expected[i][22..22 + N]);
            }
        }
    }

    #[test]
    fn arm_wots_digits_and_recover_match_portable() {
        check_digits::<16>();
        check_digits::<24>();
        check_digits::<32>();
        check_recover::<16>();
        check_recover::<24>();
        check_recover::<32>();
    }

    /// Stamps one `#[test]` per SHA2 hash size (`N` = 16, 24, 32, used by the
    /// 128-, 192- and 256-bit SHA2 sets) for each listed generic check, in a
    /// module named after the check. Checks are skipped on CPUs without the
    /// SHA-256 instructions, where the portable code runs instead.
    macro_rules! test_hash_sizes {
        ($($check:ident),+ $(,)?) => {$(
            mod $check {
                #[test]
                fn n16() {
                    super::run(super::$check::<16>)
                }
                #[test]
                fn n24() {
                    super::run(super::$check::<24>)
                }
                #[test]
                fn n32() {
                    super::run(super::$check::<32>)
                }
            }
        )+};
    }

    fn run(check: fn()) {
        if arm_wide::available() {
            check()
        }
    }

    test_hash_sizes!(
        recover_matches_portable_for_every_word2,
        sign_matches_portable_for_every_type,
        pk_gen_matches_portable_for_every_type,
        sign_then_recover_gives_pk,
    );

    /// Caller chain addresses (word2): each byte boundary of both 16-bit halves,
    /// including a high half of 1 (`0x0001_0000`) and all ones.
    const WORD2: [u32; 12] = [
        0, 1, 0x0000_ffff, 0x0001_0000, 0x0001_0001, 0x00ff_0000, 0x0100_0000, 0x7fff_0000, 0x8000_0000,
        0x8000_0003, 0xffff_0000, 0xffff_ffff,
    ];

    /// Address types: the seven FIPS 205 types and values outside them.
    const TYPES: [u32; 9] = [WOTS_HASH, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF, 7, 0xff];

    fn key<const N: usize>() -> (Seed<N>, [u8; N], [u8; N]) {
        let seed = seed_ctx(&core::array::from_fn(|i| (i * 19 + 0x27) as u8));
        let sk_seed: [u8; N] = core::array::from_fn(|i| (i * 31 + 5) as u8);
        // Digits 0 and 15 both occur, so chains of length 0 and 15 are covered.
        let m: [u8; N] = core::array::from_fn(|i| match i % 4 {
            0 => 0x0f,
            1 => 0xf0,
            _ => (i * 71 + 3) as u8,
        });
        (seed, sk_seed, m)
    }

    fn adrs(typ: u32, word2: u32) -> Adrs {
        Adrs::new()
            .with_layer(3)
            .with_tree(0x0102_0304_0506_0708)
            .with_type(typ)
            .with_keypair(0x1234)
            .with_word2(word2)
            .with_word3(word2)
    }

    /// Portable Algorithm 6 (`sk_blocks`, the chains and `T_len` of `wots_pk_gen`).
    fn portable_pk_gen<const N: usize>(sk_seed: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
        let len = 2 * N + LEN2;
        let mut blocks = portable_sk_blocks::<N>(sk_seed, seed, adrs);
        chain_blocks_portable::<N>(&seed.state, &mut blocks[..len], &[0u32; LEN_MAX], &[W - 1; LEN_MAX]);
        thash_values::<N>(seed, &adrs.with_type(WOTS_PK).with_keypair(adrs.keypair), &blocks[..len])
    }

    /// Portable Algorithm 7 (`sk_blocks` and the chains of `wots_sign`).
    fn portable_sign<const N: usize>(m: &[u8; N], sk_seed: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> Vec<u8> {
        let len = 2 * N + LEN2;
        let mut blocks = portable_sk_blocks::<N>(sk_seed, seed, adrs);
        chain_blocks_portable::<N>(&seed.state, &mut blocks[..len], &[0u32; LEN_MAX], &wots_digits::<N>(m));
        blocks[..len].iter().flat_map(|b| b[22..22 + N].iter().copied()).collect()
    }

    /// Portable Algorithm 8 (the code after the backend dispatch in `wots_pk_from_sig`).
    fn portable_recover<const N: usize>(sig: &[u8], m: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
        let len = 2 * N + LEN2;
        let mut blocks = [[0u8; 64]; LEN_MAX];
        for i in 0..len {
            blocks[i] = short_block(&adrs.with_word2(i as u32), &sig[i * N..(i + 1) * N]);
        }
        chain_blocks_portable::<N>(&seed.state, &mut blocks[..len], &wots_digits::<N>(m), &[W - 1; LEN_MAX]);
        thash_values::<N>(seed, &adrs.with_type(WOTS_PK).with_keypair(adrs.keypair), &blocks[..len])
    }

    /// The secret chain values: `PRF` at each chain address, then the caller's type.
    fn portable_sk_blocks<const N: usize>(sk_seed: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> [[u8; 64]; LEN_MAX] {
        let len = 2 * N + LEN2;
        let sk_adrs = adrs.with_type(WOTS_PRF).with_keypair(adrs.keypair);
        let mut blocks = [[0u8; 64]; LEN_MAX];
        for i in 0..len {
            blocks[i] = short_block(&sk_adrs.with_word2(i as u32), sk_seed);
        }
        chain_blocks_portable::<N>(&seed.state, &mut blocks[..len], &[0u32; LEN_MAX], &[1u32; LEN_MAX]);
        for block in &mut blocks[..len] {
            block[9] = adrs.typ as u8;
        }
        blocks
    }

    /// Algorithm 8 sets the chain address of every chain itself, so the
    /// caller's word2 (and word3) do not change the recovered key.
    fn recover_matches_portable_for_every_word2<const N: usize>() {
        let (seed, _, m) = key::<N>();
        let sig: [u8; 32 * LEN_MAX] = core::array::from_fn(|i| (i * 29 + 7) as u8);
        let sig = &sig[..(2 * N + LEN2) * N];
        for typ in TYPES {
            for word2 in WORD2 {
                let adrs = adrs(typ, word2);
                assert_eq!(
                    wots_pk_from_sig::<N>(sig, &m, &seed, adrs),
                    portable_recover::<N>(sig, &m, &seed, adrs),
                    "type = {typ}, word2 = {word2:#x}"
                );
            }
        }
    }

    /// Algorithm 7 chains under the caller's address type, for every value of
    /// the type byte, whatever the caller's word2 and word3.
    fn sign_matches_portable_for_every_type<const N: usize>() {
        let (seed, sk_seed, m) = key::<N>();
        for typ in 0..=0xff {
            let adrs = adrs(typ, 0);
            assert_eq!(wots_sign::<N>(&m, &sk_seed, &seed, adrs), portable_sign::<N>(&m, &sk_seed, &seed, adrs), "type = {typ}");
        }
        for typ in TYPES {
            for word2 in WORD2 {
                let adrs = adrs(typ, word2);
                assert_eq!(
                    wots_sign::<N>(&m, &sk_seed, &seed, adrs),
                    portable_sign::<N>(&m, &sk_seed, &seed, adrs),
                    "type = {typ}, word2 = {word2:#x}"
                );
            }
        }
    }

    /// Algorithm 6 chains under the caller's address type, for every value of
    /// the type byte, whatever the caller's word2 and word3.
    fn pk_gen_matches_portable_for_every_type<const N: usize>() {
        let (seed, sk_seed, _) = key::<N>();
        for typ in 0..=0xff {
            let adrs = adrs(typ, 0);
            assert_eq!(wots_pk_gen::<N>(&sk_seed, &seed, adrs), portable_pk_gen::<N>(&sk_seed, &seed, adrs), "type = {typ}");
        }
        for typ in TYPES {
            for word2 in WORD2 {
                let adrs = adrs(typ, word2);
                assert_eq!(
                    wots_pk_gen::<N>(&sk_seed, &seed, adrs),
                    portable_pk_gen::<N>(&sk_seed, &seed, adrs),
                    "type = {typ}, word2 = {word2:#x}"
                );
            }
        }
    }

    /// A signature made under an address recovers the public key generated
    /// under the same address.
    fn sign_then_recover_gives_pk<const N: usize>() {
        let (seed, sk_seed, m) = key::<N>();
        for typ in TYPES {
            for word2 in WORD2 {
                let adrs = adrs(typ, word2);
                let sig = wots_sign::<N>(&m, &sk_seed, &seed, adrs);
                assert_eq!(
                    wots_pk_from_sig::<N>(&sig, &m, &seed, adrs),
                    wots_pk_gen::<N>(&sk_seed, &seed, adrs),
                    "type = {typ}, word2 = {word2:#x}"
                );
            }
        }
    }


    /// Fill byte for the bytes a test places after a destination it hands to a wrapper.
    const GUARD: u8 = 0xa5;
    /// Guard bytes kept after every destination: one stored value is at most 32 bytes.
    const SLACK: usize = 64;

    /// Runs `f` and returns `Err` if it panicked.
    fn catch_panic(f: impl FnOnce()) -> std::thread::Result<()> {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(f))
    }

    fn untouched(bytes: &[u8]) -> bool {
        bytes.iter().all(|&b| b == GUARD)
    }

    /// `wots_endpoints_1` panics, leaving the bytes after the slice as they were, for every
    /// destination shorter than the address plus all chain values; the exact length succeeds.
    fn check_endpoints_1<const N: usize>() {
        if !arm_wide::available() {
            return;
        }
        let seed = seed_ctx(&[0x42; N]);
        let sk = [0x17u8; N];
        let required = 22 + (2 * N + LEN2) * N;
        for n in 0..required {
            let mut backing = alloc::vec![GUARD; required + SLACK];
            let r = catch_panic(|| arm_wide::wots_endpoints_1::<N>(&seed.state, &sk, Adrs::new(), &mut backing[..n]));
            assert!(r.is_err(), "length {n}");
            assert!(untouched(&backing[n..]), "length {n}");
        }
        let mut backing = alloc::vec![GUARD; required + SLACK];
        let r = catch_panic(|| arm_wide::wots_endpoints_1::<N>(&seed.state, &sk, Adrs::new(), &mut backing[..required]));
        assert!(r.is_ok());
        assert!(untouched(&backing[required..]));
    }

    /// Rows of `L` bytes followed by guard bytes, laid out contiguously.
    #[repr(C)]
    struct Rows<const K: usize, const L: usize> {
        rows: [[u8; L]; K],
        guard: [u8; SLACK],
    }

    impl<const K: usize, const L: usize> Rows<K, L> {
        fn new() -> Self {
            Rows { rows: [[GUARD; L]; K], guard: [GUARD; SLACK] }
        }
    }

    /// `wots_endpoints_2` and `wots_endpoints_4` panic, leaving the guard after the last row
    /// as it was, when a row of `L` bytes cannot hold the address and all chain values, and
    /// succeed when it can.
    fn check_endpoint_rows<const N: usize, const L: usize>() {
        if !arm_wide::available() {
            return;
        }
        let seed = seed_ctx(&[0x42; N]);
        let sk = [0x17u8; N];
        let fits = L >= 22 + (2 * N + LEN2) * N;
        let mut two = Rows::<2, L>::new();
        let r = catch_panic(|| arm_wide::wots_endpoints_2::<N, L>(&seed.state, &sk, Adrs::new(), 0, &mut two.rows));
        assert_eq!(r.is_ok(), fits, "wots_endpoints_2 with rows of {L} bytes");
        assert!(untouched(&two.guard), "wots_endpoints_2 with rows of {L} bytes");
        let mut four = Rows::<4, L>::new();
        let r = catch_panic(|| arm_wide::wots_endpoints_4::<N, L>(&seed.state, &sk, Adrs::new(), 0, &mut four.rows));
        assert_eq!(r.is_ok(), fits, "wots_endpoints_4 with rows of {L} bytes");
        assert!(untouched(&four.guard), "wots_endpoints_4 with rows of {L} bytes");
    }

    /// `wots_sign_fused` panics, leaving the bytes after the slice as they were, for every
    /// output shorter than all chain values; the exact length succeeds.
    fn check_sign_fused<const N: usize>() {
        if !arm_wide::available() {
            return;
        }
        let seed = seed_ctx(&[0x42; N]);
        let sk = [0x17u8; N];
        let len = 2 * N + LEN2;
        let digits: [u32; LEN_MAX] = core::array::from_fn(|i| (i * 7 % 16) as u32);
        let required = len * N;
        for n in 0..required {
            let mut backing = alloc::vec![GUARD; required + SLACK];
            let r = catch_panic(|| {
                arm_wide::wots_sign_fused::<N>(&seed.state, &sk, Adrs::new(), &digits[..len], &mut backing[..n])
            });
            assert!(r.is_err(), "length {n}");
            assert!(untouched(&backing[n..]), "length {n}");
        }
        let mut backing = alloc::vec![GUARD; required + SLACK];
        let r = catch_panic(|| {
            arm_wide::wots_sign_fused::<N>(&seed.state, &sk, Adrs::new(), &digits[..len], &mut backing[..required])
        });
        assert!(r.is_ok());
        assert!(untouched(&backing[required..]));
    }

    /// `wots_recover` panics, leaving the bytes after the slice as they were, for every
    /// destination shorter than the address plus all chain values; the exact length succeeds.
    fn check_recover_buffer<const N: usize>() {
        if !arm_wide::available() {
            return;
        }
        let seed = seed_ctx(&[0x6a; N]);
        let len = 2 * N + LEN2;
        let sig = alloc::vec![0x33u8; len * N];
        // Digits below 15 send every chain value through the vector store.
        let digits: [u32; LEN_MAX] = core::array::from_fn(|i| (i * 7 % 15) as u32);
        let required = 22 + len * N;
        for n in 0..required {
            let mut backing = alloc::vec![GUARD; required + SLACK];
            let r = catch_panic(|| arm_wide::wots_recover::<N>(&seed.state, Adrs::new(), &sig, &digits[..len], &mut backing[..n]));
            assert!(r.is_err(), "length {n}");
            assert!(untouched(&backing[n..]), "length {n}");
        }
        let mut backing = alloc::vec![GUARD; required + SLACK];
        let r = catch_panic(|| {
            arm_wide::wots_recover::<N>(&seed.state, Adrs::new(), &sig, &digits[..len], &mut backing[..required])
        });
        assert!(r.is_ok());
        assert!(untouched(&backing[required..]));
    }

    /// `wots_pk_from_sig` panics for every signature shorter than `len * N` bytes, as the
    /// portable path does, and accepts the exact length. The slice is cut from a longer buffer
    /// so that bytes past its end are readable.
    fn check_pk_from_sig_short_signature<const N: usize>() {
        if !arm_wide::available() {
            return;
        }
        let seed = seed_ctx(&[0x6a; N]);
        let adrs = Adrs::new().with_keypair(7);
        // All-zero message: every digit, the checksum digits included, is below 15, so every
        // chain value goes through the vector loader.
        let m = [0u8; N];
        let required = (2 * N + LEN2) * N;
        let backing = alloc::vec![0x33u8; required + SLACK];
        for n in 0..required {
            let r = catch_panic(|| {
                wots_pk_from_sig::<N>(&backing[..n], &m, &seed, adrs);
            });
            assert!(r.is_err(), "length {n}");
        }
        assert!(catch_panic(|| {
            wots_pk_from_sig::<N>(&backing[..required], &m, &seed, adrs);
        })
        .is_ok());
    }

    /// Stamps one module per hash size `N`, each with a test per Arm WOTS+ wrapper.
    macro_rules! test_buffer_hash_sizes {
        ($($module:ident => $n:literal),* $(,)?) => {$(
            mod $module {
                use super::*;

                #[test]
                fn wots_endpoints_1_rejects_short_destinations() {
                    check_endpoints_1::<$n>();
                }

                #[test]
                fn wots_endpoints_2_and_4_reject_short_rows() {
                    const REQUIRED: usize = 22 + (2 * $n + LEN2) * $n;
                    check_endpoint_rows::<$n, REQUIRED>();
                    check_endpoint_rows::<$n, { REQUIRED - 1 }>();
                    check_endpoint_rows::<$n, { REQUIRED - 2 }>();
                    check_endpoint_rows::<$n, { REQUIRED - 8 }>();
                    check_endpoint_rows::<$n, { REQUIRED - ($n - 1) }>();
                    check_endpoint_rows::<$n, { REQUIRED - $n }>();
                    check_endpoint_rows::<$n, { REQUIRED - ($n + 1) }>();
                    check_endpoint_rows::<$n, { REQUIRED - 2 * $n }>();
                    check_endpoint_rows::<$n, 22>();
                    check_endpoint_rows::<$n, 0>();
                }

                #[test]
                fn wots_sign_fused_rejects_short_outputs() {
                    check_sign_fused::<$n>();
                }

                #[test]
                fn wots_recover_rejects_short_destinations() {
                    check_recover_buffer::<$n>();
                }

                #[test]
                fn wots_pk_from_sig_rejects_short_signatures() {
                    check_pk_from_sig_short_signature::<$n>();
                }
            }
        )*};
    }

    test_buffer_hash_sizes!(n16 => 16, n24 => 24, n32 => 32);
}

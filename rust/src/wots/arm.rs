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
pub(crate) fn pk_gen<const N: usize>(sk_seed: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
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
pub(crate) fn sign<const N: usize>(m: &[u8; N], sk_seed: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> Vec<u8> {
    let len = 2 * N + LEN2;
    let digits = wots_digits_stack::<N>(m);
    let mut sig = alloc::vec![0u8; len * N];
    arm_wide::wots_sign_fused::<N>(&seed.state, sk_seed, adrs, &digits[..len], &mut sig);
    sig
}

/// Sorted dynamic lane-refill Armv8 `wots_pkFromSig`.
pub(crate) fn recover<const N: usize>(sig: &[u8], m: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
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
    use crate::backend::portable;
    use crate::hash::{chain_blocks_portable, seed_ctx};
    use proptest::prelude::*;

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

    /// Stamps one module per SHA-2 hash size (`N` = 16, 24, 32, used by the 128-, 192-
    /// and 256-bit SHA-2 sets) for each listed generic check. A check returns early on a
    /// CPU without the SHA-256 instructions, where the Arm path is not taken.
    macro_rules! test_hash_sizes {
        ($($check:ident),+ $(,)?) => {$(
            mod $check {
                #[test]
                fn n16() {
                    super::$check::<16>()
                }
                #[test]
                fn n24() {
                    super::$check::<24>()
                }
                #[test]
                fn n32() {
                    super::$check::<32>()
                }
            }
        )+};
    }

    test_hash_sizes!(
        pk_gen_matches_portable_for_every_type,
        sign_matches_portable_for_every_type,
        recover_matches_portable_for_every_word2,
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

    /// The addresses the regression checks use: every type byte with word2 = 0, then
    /// each listed type with each listed word2 (also set as word3).
    fn regression_addresses() -> impl Iterator<Item = Adrs> {
        (0..=0xff).map(|typ| adrs(typ, 0)).chain(TYPES.into_iter().flat_map(|typ| WORD2.map(|w| adrs(typ, w))))
    }

    /// Algorithm 6 chains under the caller's address, its type included.
    fn pk_gen_matches_portable_for_every_type<const N: usize>() {
        if !arm_wide::available() {
            return;
        }
        let (seed, sk_seed, _) = key::<N>();
        for a in regression_addresses() {
            assert_eq!(
                wots_pk_gen::<N>(&sk_seed, &seed, a),
                portable(|| wots_pk_gen::<N>(&sk_seed, &seed, a)),
                "{:?}", a.compress()
            );
        }
    }

    /// Algorithm 7 chains under the caller's address, its type included.
    fn sign_matches_portable_for_every_type<const N: usize>() {
        if !arm_wide::available() {
            return;
        }
        let (seed, sk_seed, m) = key::<N>();
        for a in regression_addresses() {
            assert_eq!(
                wots_sign::<N>(&m, &sk_seed, &seed, a),
                portable(|| wots_sign::<N>(&m, &sk_seed, &seed, a)),
                "{:?}", a.compress()
            );
        }
    }

    /// Algorithm 8 sets the chain address of every chain itself, so the caller's
    /// word2 (and word3) do not change the recovered key.
    fn recover_matches_portable_for_every_word2<const N: usize>() {
        if !arm_wide::available() {
            return;
        }
        let (seed, _, m) = key::<N>();
        let sig: [u8; 32 * LEN_MAX] = core::array::from_fn(|i| (i * 29 + 7) as u8);
        let sig = &sig[..(2 * N + LEN2) * N];
        for a in regression_addresses() {
            assert_eq!(
                wots_pk_from_sig::<N>(sig, &m, &seed, a),
                portable(|| wots_pk_from_sig::<N>(sig, &m, &seed, a)),
                "{:?}", a.compress()
            );
        }
    }

    /// The address fields in order: layer, tree, type, key pair, word2, word3.
    type AdrsFields = (u32, u64, u32, u32, u32, u32);

    fn to_adrs((layer, tree, typ, keypair, word2, word3): AdrsFields) -> Adrs {
        Adrs::new()
            .with_layer(layer)
            .with_tree(tree)
            .with_type(typ)
            .with_keypair(keypair)
            .with_word2(word2)
            .with_word3(word3)
    }

    /// For one hash size: the Arm WOTS+ key generation, signing and recovery equal the
    /// portable code at any address, seed and message, and a signature recovers the key.
    macro_rules! proptest_hash_size {
        ($($module:ident => $n:literal),+ $(,)?) => {$(
            mod $module {
                use super::*;

                proptest! {
                    #![proptest_config(ProptestConfig::with_cases(64))]
                    #[test]
                    fn wots_matches_portable(
                        fields in any::<AdrsFields>(),
                        pk_seed in any::<[u8; $n]>(),
                        sk_seed in any::<[u8; $n]>(),
                        m in any::<[u8; $n]>(),
                    ) {
                        if !arm_wide::available() {
                            return Ok(());
                        }
                        let a = to_adrs(fields);
                        let seed = seed_ctx(&pk_seed);
                        let pk = wots_pk_gen::<$n>(&sk_seed, &seed, a);
                        let sig = wots_sign::<$n>(&m, &sk_seed, &seed, a);
                        prop_assert_eq!(pk, portable(|| wots_pk_gen::<$n>(&sk_seed, &seed, a)));
                        prop_assert_eq!(&sig, &portable(|| wots_sign::<$n>(&m, &sk_seed, &seed, a)));
                        prop_assert_eq!(wots_pk_from_sig::<$n>(&sig, &m, &seed, a), pk);
                        prop_assert_eq!(portable(|| wots_pk_from_sig::<$n>(&sig, &m, &seed, a)), pk);
                    }
                }
            }
        )+};
    }

    proptest_hash_size!(arb16 => 16, arb24 => 24, arb32 => 32);

    /// For one hash size: each Arm WOTS+ wrapper that stores through a raw pointer
    /// refuses a destination one byte short (and an empty one) before writing, and
    /// accepts the exact length; `wots_recover` also refuses a short signature.
    macro_rules! buffer_hash_size {
        ($($module:ident => $n:literal),+ $(,)?) => {$(
            mod $module {
                use super::*;

                const N: usize = $n;
                const LEN: usize = 2 * N + LEN2;
                const ENDPOINTS: usize = 22 + LEN * N;

                fn digits() -> [u32; LEN_MAX] {
                    core::array::from_fn(|i| (i * 7 % 15) as u32)
                }

                fn endpoints_1(len: usize) {
                    let seed = seed_ctx(&[0x42; N]);
                    let mut buf = alloc::vec![0u8; len];
                    arm_wide::wots_endpoints_1::<N>(&seed.state, &[0x17; N], Adrs::new(), &mut buf);
                }

                fn sign_fused(len: usize) {
                    let seed = seed_ctx(&[0x42; N]);
                    let mut sig = alloc::vec![0u8; len];
                    arm_wide::wots_sign_fused::<N>(&seed.state, &[0x17; N], Adrs::new(), &digits()[..LEN], &mut sig);
                }

                fn recover(len: usize) {
                    let seed = seed_ctx(&[0x6a; N]);
                    let sig = alloc::vec![0x33u8; LEN * N];
                    let mut buf = alloc::vec![0u8; len];
                    arm_wide::wots_recover::<N>(&seed.state, Adrs::new(), &sig, &digits()[..LEN], &mut buf);
                }

                fn recover_sig(len: usize) {
                    let seed = seed_ctx(&[0x6a; N]);
                    // Cut from a longer buffer so that the bytes past the slice are readable.
                    let backing = alloc::vec![0x33u8; LEN * N + 64];
                    let mut buf = [0u8; ENDPOINTS];
                    arm_wide::wots_recover::<N>(&seed.state, Adrs::new(), &backing[..len], &digits()[..LEN], &mut buf);
                }

                fn on_arm(f: impl FnOnce()) {
                    if arm_wide::available() {
                        f()
                    } else {
                        panic!("the buffer holds the address and every chain value (no Arm SHA-256 on this CPU)");
                    }
                }

                #[test]
                fn wots_endpoints_1_accepts_the_exact_length() {
                    if arm_wide::available() {
                        endpoints_1(ENDPOINTS);
                    }
                }

                #[test]
                #[should_panic(expected = "the buffer holds the address and every chain value")]
                fn wots_endpoints_1_refuses_one_byte_short() {
                    on_arm(|| endpoints_1(ENDPOINTS - 1));
                }

                #[test]
                #[should_panic(expected = "the buffer holds the address and every chain value")]
                fn wots_endpoints_1_refuses_an_empty_buffer() {
                    on_arm(|| endpoints_1(0));
                }

                #[test]
                fn wots_endpoints_2_and_4_accept_the_exact_row() {
                    if arm_wide::available() {
                        let seed = seed_ctx(&[0x42; N]);
                        let mut two = [[0u8; ENDPOINTS]; 2];
                        arm_wide::wots_endpoints_2::<N, ENDPOINTS>(&seed.state, &[0x17; N], Adrs::new(), 0, &mut two);
                        let mut four = [[0u8; ENDPOINTS]; 4];
                        arm_wide::wots_endpoints_4::<N, ENDPOINTS>(&seed.state, &[0x17; N], Adrs::new(), 0, &mut four);
                        assert_eq!(&two[0][22..], &four[0][22..]);
                        assert_eq!(&two[1][22..], &four[1][22..]);
                    }
                }

                #[test]
                #[should_panic(expected = "a row holds the address and every chain value")]
                fn wots_endpoints_2_refuses_a_row_one_byte_short() {
                    on_arm_row(|| {
                        let seed = seed_ctx(&[0x42; N]);
                        let mut rows = [[0u8; ENDPOINTS - 1]; 2];
                        arm_wide::wots_endpoints_2::<N, { ENDPOINTS - 1 }>(&seed.state, &[0x17; N], Adrs::new(), 0, &mut rows);
                    });
                }

                #[test]
                #[should_panic(expected = "a row holds the address and every chain value")]
                fn wots_endpoints_4_refuses_a_row_one_byte_short() {
                    on_arm_row(|| {
                        let seed = seed_ctx(&[0x42; N]);
                        let mut rows = [[0u8; ENDPOINTS - 1]; 4];
                        arm_wide::wots_endpoints_4::<N, { ENDPOINTS - 1 }>(&seed.state, &[0x17; N], Adrs::new(), 0, &mut rows);
                    });
                }

                fn on_arm_row(f: impl FnOnce()) {
                    if arm_wide::available() {
                        f()
                    } else {
                        panic!("a row holds the address and every chain value (no Arm SHA-256 on this CPU)");
                    }
                }

                #[test]
                fn wots_sign_fused_accepts_the_exact_length() {
                    if arm_wide::available() {
                        sign_fused(LEN * N);
                    }
                }

                #[test]
                #[should_panic(expected = "the output holds every chain value")]
                fn wots_sign_fused_refuses_one_byte_short() {
                    if arm_wide::available() {
                        sign_fused(LEN * N - 1);
                    } else {
                        panic!("the output holds every chain value (no Arm SHA-256 on this CPU)");
                    }
                }

                #[test]
                fn wots_recover_accepts_the_exact_length() {
                    if arm_wide::available() {
                        recover(ENDPOINTS);
                    }
                }

                #[test]
                #[should_panic(expected = "the buffer holds the address and every chain value")]
                fn wots_recover_refuses_one_byte_short() {
                    on_arm(|| recover(ENDPOINTS - 1));
                }

                #[test]
                #[should_panic(expected = "the signature holds every chain value")]
                fn wots_recover_refuses_a_signature_one_byte_short() {
                    if arm_wide::available() {
                        recover_sig(LEN * N - 1);
                    } else {
                        panic!("the signature holds every chain value (no Arm SHA-256 on this CPU)");
                    }
                }
            }
        )+};
    }

    buffer_hash_size!(buf16 => 16, buf24 => 24, buf32 => 32);
}


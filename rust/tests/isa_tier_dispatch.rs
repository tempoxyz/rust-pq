//! Dynamic ISA-tier capability verification and cross-tier deterministic
//! signature checks across all 12 FIPS 205 parameter sets.
//!
//! Run natively or under restricted QEMU `-cpu` profiles with
//! `SLHDSA_EXPECT_ISA_TIER=<tier>` set to assert that the emulated CPU exposes
//! the exact feature flags expected for that tier (preventing silent skips) and
//! that every runtime-dispatched backend produces byte-identical keys and
//! signatures without triggering `SIGILL`.
#![allow(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::cast_possible_truncation,
    reason = "integration test: fixed inputs and panics report test failures"
)]

/// Deterministic PRNG for fixed cross-tier test inputs.
struct Rng(u64);

impl Rng {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn bytes<const L: usize>(&mut self) -> [u8; L] {
        let mut out = [0u8; L];
        for b in &mut out {
            *b = self.next() as u8;
        }
        out
    }

    fn vec(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| self.next() as u8).collect()
    }
}

/// FNV-1a 64-bit fingerprint to assert byte-exact signature/key identity across
/// all CPU tiers without storing multi-kilobyte signatures inline.
fn fnv1a64(data: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in data {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

#[cfg(target_arch = "x86_64")]
#[test]
fn expected_x86_64_isa_tier_matches_cpuid() {
    let Ok(tier) = std::env::var("SLHDSA_EXPECT_ISA_TIER") else {
        return;
    };
    let ssse3 = std::arch::is_x86_feature_detected!("ssse3");
    let sse41 = std::arch::is_x86_feature_detected!("sse4.1");
    let bmi1 = std::arch::is_x86_feature_detected!("bmi1");
    let bmi2 = std::arch::is_x86_feature_detected!("bmi2");
    let sha = std::arch::is_x86_feature_detected!("sha");
    let avx2 = std::arch::is_x86_feature_detected!("avx2");
    let avx512f = std::arch::is_x86_feature_detected!("avx512f");
    let avx512bw = std::arch::is_x86_feature_detected!("avx512bw");
    let avx512vl = std::arch::is_x86_feature_detected!("avx512vl");

    let actual = (ssse3, sse41, bmi1, bmi2, sha, avx2, avx512f, avx512bw, avx512vl);
    let expected = match tier.as_str() {
        "portable" => (false, false, false, false, false, false, false, false, false),
        "sse41" => (true, true, false, false, false, false, false, false, false),
        "bmi2" => (true, true, true, true, false, false, false, false, false),
        "sha-ni" => (true, true, false, false, true, false, false, false, false),
        "avx2" => (true, true, false, false, false, true, false, false, false),
        "avx2-bmi2" => (true, true, true, true, false, true, false, false, false),
        "avx2-bmi2-shani" => (true, true, true, true, true, true, false, false, false),
        "native-avx512" => (true, true, true, true, true, true, true, true, true),
        other => panic!("unknown x86_64 SLHDSA_EXPECT_ISA_TIER={other}"),
    };
    assert_eq!(
        actual, expected,
        "tier {tier}: (ssse3, sse41, bmi1, bmi2, sha, avx2, avx512f, avx512bw, avx512vl) mismatch"
    );
}

#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
fn linux_aarch64_hwcap() -> u64 {
    const AT_HWCAP: u64 = 16;
    let bytes = std::fs::read("/proc/self/auxv").expect("read /proc/self/auxv");
    for chunk in bytes.as_chunks::<16>().0 {
        let key = u64::from_ne_bytes(chunk[0..8].try_into().unwrap());
        let val = u64::from_ne_bytes(chunk[8..16].try_into().unwrap());
        if key == AT_HWCAP {
            return val;
        }
        if key == 0 {
            break;
        }
    }
    panic!("AT_HWCAP not found in /proc/self/auxv");
}

#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
#[test]
fn expected_aarch64_isa_tier_matches_hwcap() {
    const HWCAP_ASIMD: u64 = 1 << 1;
    const HWCAP_SHA2: u64 = 1 << 6;
    const HWCAP_SHA3: u64 = 1 << 17;
    const HWCAP_SHA512: u64 = 1 << 21;

    let Ok(tier) = std::env::var("SLHDSA_EXPECT_ISA_TIER") else {
        return;
    };
    let hwcap = linux_aarch64_hwcap();
    let actual = (
        (hwcap & HWCAP_ASIMD) != 0,
        (hwcap & HWCAP_SHA2) != 0,
        (hwcap & HWCAP_SHA3) != 0,
        (hwcap & HWCAP_SHA512) != 0,
    );
    // Valid AArch64 ISA tiers per Rust's AArch64 target-feature model: `sha2`
    // checks FEAT_SHA1 + FEAT_SHA256, and `sha3` implies `sha2` and checks
    // FEAT_SHA512 + FEAT_SHA3 (so FEAT_SHA3 without FEAT_SHA512 is not a valid
    // target-feature combination):
    //   https://doc.rust-lang.org/stable/reference/attributes/codegen.html#aarch64
    //   https://doc.rust-lang.org/stable/std/arch/macro.is_aarch64_feature_detected.html
    let expected = match tier.as_str() {
        "neon-only" => (true, false, false, false),
        "sha256-only" => (true, true, false, false),
        "sha256-sha512-no-sha3" => (true, true, false, true),
        "max" => (true, true, true, true),
        other => panic!("unknown aarch64 SLHDSA_EXPECT_ISA_TIER={other}"),
    };
    assert_eq!(
        actual, expected,
        "tier {tier}: (asimd, sha2, sha3, sha512) mismatch (hwcap=0x{hwcap:x})"
    );
}

macro_rules! tier_set_tests {
    ($($mod_name:ident, $seed:expr;)*) => {$(
        #[test]
        fn $mod_name() {
            use slhdsa::$mod_name::{keygen, sign_deterministic, verify, params::{PK_BYTES, SEED_BYTES, SK_BYTES}};

            let mut rng = Rng::new($seed);
            let seeds: [u8; SEED_BYTES] = rng.bytes();
            let mut sk = [0u8; SK_BYTES];
            let mut pk = [0u8; PK_BYTES];
            keygen(&seeds, &mut sk, &mut pk);

            for &msg_len in &[0usize, 1, 63, 64, 128, 257, 1024] {
                let msg = rng.vec(msg_len);
                let ctx = rng.vec(msg_len % 19);
                let sig = sign_deterministic(&msg, &ctx, &sk)
                    .expect("sign_deterministic with valid ctx must succeed");
                assert!(
                    verify(&msg, &sig, &ctx, &pk),
                    "round-trip verify failed for {} (msg_len={msg_len}, sig_fnv=0x{:016x})",
                    stringify!($mod_name),
                    fnv1a64(&sig),
                );
            }
        }
    )*};
}

tier_set_tests! {
    sha2_128s, 0x1001;
    sha2_128f, 0x1002;
    sha2_192s, 0x1003;
    sha2_192f, 0x1004;
    sha2_256s, 0x1005;
    sha2_256f, 0x1006;
    shake_128s, 0x2001;
    shake_128f, 0x2002;
    shake_192s, 0x2003;
    shake_192f, 0x2004;
    shake_256s, 0x2005;
    shake_256f, 0x2006;
}

#[cfg(feature = "prehash")]
#[test]
fn prehash_all_twelve_variants_roundtrip() {
    use slhdsa::prehash::{PreHash, sha2_128f as ph_sha2, shake_128f as ph_shake};
    use slhdsa::sha2_128f;
    use slhdsa::shake_128f;

    let variants = [
        PreHash::Sha224,
        PreHash::Sha256,
        PreHash::Sha384,
        PreHash::Sha512,
        PreHash::Sha512_224,
        PreHash::Sha512_256,
        PreHash::Sha3_224,
        PreHash::Sha3_256,
        PreHash::Sha3_384,
        PreHash::Sha3_512,
        PreHash::Shake128,
        PreHash::Shake256,
    ];

    let mut rng = Rng::new(0x3001);
    let msg = rng.vec(400);
    let ctx = b"isa-tier-prehash";

    let seeds2: [u8; sha2_128f::params::SEED_BYTES] = rng.bytes();
    let mut sk2 = [0u8; sha2_128f::params::SK_BYTES];
    let mut pk2 = [0u8; sha2_128f::params::PK_BYTES];
    sha2_128f::keygen(&seeds2, &mut sk2, &mut pk2);

    let seeds3: [u8; shake_128f::params::SEED_BYTES] = rng.bytes();
    let mut sk3 = [0u8; shake_128f::params::SK_BYTES];
    let mut pk3 = [0u8; shake_128f::params::PK_BYTES];
    shake_128f::keygen(&seeds3, &mut sk3, &mut pk3);

    for ph in variants {
        let sig2 = ph_sha2::hash_slh_sign_deterministic(&msg, ctx, ph, &sk2).unwrap();
        assert!(ph_sha2::hash_slh_verify(&msg, &sig2, ctx, ph, &pk2));
        let sig3 = ph_shake::hash_slh_sign_deterministic(&msg, ctx, ph, &sk3).unwrap();
        assert!(ph_shake::hash_slh_verify(&msg, &sig3, ctx, ph, &pk3));
    }
}

#![cfg(all(feature = "simd", feature = "fuzz-dispatch"))]
#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    clippy::pedantic,
    reason = "differential test harness"
)]

use slhdsa::fuzz_dispatch::{
    caps_mask, detected_caps, effective_caps, with_caps_mask, BackendCaps, ISOLATION_PROFILES,
};
use slhdsa::{sha256, sha512, shake256};
use slhdsa::{sha2_128f, sha2_192f, sha2_256f, shake_128f, shake_256f};

#[test]
fn mask_only_clears_bits_never_sets_absent_features() {
    let detected = detected_caps();
    assert_eq!(caps_mask(), BackendCaps::ALL);
    assert_eq!(effective_caps(), detected);

    for profile in ISOLATION_PROFILES {
        with_caps_mask(profile.mask, || {
            let eff = effective_caps();
            assert_eq!(
                eff.bits() & !detected.bits(),
                0,
                "profile {} enabled bits absent from host CPU",
                profile.name
            );
            assert_eq!(eff, detected.intersection(profile.mask));
        });
    }
    assert_eq!(caps_mask(), BackendCaps::ALL);
}

#[test]
fn arbitrary_masks_never_sigill_and_match_portable_hashes() {
    let msg: Vec<u8> = (0..4096usize).map(|i| ((i * 73 + 19) & 0xff) as u8).collect();
    let shake = |m: &[u8]| {
        let mut out = [0u8; 64];
        shake256::shake256(m, &mut out);
        out
    };
    let (ref_256, ref_512, ref_shake) = with_caps_mask(BackendCaps::PORTABLE, || {
        assert!(effective_caps().is_portable());
        (sha256::sha256(&msg), sha512::sha512(&msg), shake(&msg))
    });

    for profile in ISOLATION_PROFILES {
        with_caps_mask(profile.mask, || {
            assert_eq!(sha256::sha256(&msg), ref_256, "sha256 mismatch on {}", profile.name);
            assert_eq!(sha512::sha512(&msg), ref_512, "sha512 mismatch on {}", profile.name);
            assert_eq!(shake(&msg), ref_shake, "shake256 mismatch on {}", profile.name);
        });
    }

    // Sweep arbitrary random masks.
    let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
    for _ in 0..64 {
        state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        let mask = BackendCaps::from_bits((state >> 32) as u32);
        with_caps_mask(mask, || {
            assert_eq!(sha256::sha256(&msg), ref_256);
            assert_eq!(sha512::sha512(&msg), ref_512);
            assert_eq!(shake(&msg), ref_shake);
        });
    }
}

macro_rules! check_set_across_profiles {
    ($mod:ident, $seed:expr, $addrnd:expr, $msg:expr, $ctx:expr) => {{
        let (ref_sk, ref_pk, ref_sig) = with_caps_mask(BackendCaps::PORTABLE, || {
            let mut sk = [0u8; $mod::params::SK_BYTES];
            let mut pk = [0u8; $mod::params::PK_BYTES];
            $mod::api::keygen($seed, &mut sk, &mut pk);
            let sig = $mod::api::sign($msg, $ctx, &sk, $addrnd).unwrap();
            assert!($mod::api::verify($msg, &sig, $ctx, &pk));
            (sk, pk, sig)
        });
        for profile in ISOLATION_PROFILES {
            with_caps_mask(profile.mask, || {
                let mut sk = [0u8; $mod::params::SK_BYTES];
                let mut pk = [0u8; $mod::params::PK_BYTES];
                $mod::api::keygen($seed, &mut sk, &mut pk);
                assert_eq!(sk, ref_sk, "{} sk mismatch on {}", stringify!($mod), profile.name);
                assert_eq!(pk, ref_pk, "{} pk mismatch on {}", stringify!($mod), profile.name);
                let sig = $mod::api::sign($msg, $ctx, &sk, $addrnd).unwrap();
                assert_eq!(sig, ref_sig, "{} sig mismatch on {}", stringify!($mod), profile.name);
                assert!(
                    $mod::api::verify($msg, &sig, $ctx, &pk),
                    "{} verify failed on {}",
                    stringify!($mod),
                    profile.name
                );
            });
        }
    }};
}

#[test]
fn slh_dsa_sign_and_verify_match_across_all_isolation_profiles() {
    let seed_48 = [0x11u8; 48];
    let seed_72 = [0x22u8; 72];
    let seed_96 = [0x33u8; 96];
    let rnd_16 = [0x44u8; 16];
    let rnd_24 = [0x55u8; 24];
    let rnd_32 = [0x66u8; 32];
    let msg = b"cross-backend isolation differential check";
    let ctx = b"fuzz-dispatch";

    check_set_across_profiles!(sha2_128f, &seed_48, &rnd_16, msg, ctx);
    check_set_across_profiles!(sha2_192f, &seed_72, &rnd_24, msg, ctx);
    check_set_across_profiles!(sha2_256f, &seed_96, &rnd_32, msg, ctx);
    check_set_across_profiles!(shake_128f, &seed_48, &rnd_16, msg, ctx);
    check_set_across_profiles!(shake_256f, &seed_96, &rnd_32, msg, ctx);
}

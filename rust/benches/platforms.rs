//! One CSV sample per public API operation. Pass a round number to vary the
//! input reproducibly across paired baseline and optimized runs.
//!
//! Positional arguments (preserved for compatibility with `bench/platforms.py`):
//!   `<round> <message_bytes> [sha2|shake|all] [rustcrypto]`
//!
//! Optional flags:
//!   `--sets=sha2_128f,shake_128f,...`  restrict to a comma-separated list of sets
//!   `--cached`                         also measure `TopTreeCache` operations (requires `cache`)
//!   `--verify-peer`                    on round 0, verify signatures match RustCrypto `slh-dsa`
//!   `--info`                           print host ISA / feature metadata as JSON to stderr and exit
#![allow(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap,
    reason = "test and benchmark code: a panic is a failure report, and every input is fixed"
)]
use std::{hint::black_box, time::Instant};

fn measure<T>(set: &str, op: &str, round: u8, count: u32, mut f: impl FnMut() -> T) -> T {
    let begin = Instant::now();
    for _ in 1..count {
        black_box(f());
    }
    let result = black_box(f());
    println!(
        "{set},{op},{round},{}",
        begin.elapsed().as_nanos() / u128::from(count)
    );
    result
}

fn print_info() {
    let workers = if cfg!(feature = "threads") {
        std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get)
    } else {
        1
    };
    #[cfg(target_arch = "x86_64")]
    let (avx2, sha, avx512f, avx512bw) = (
        std::arch::is_x86_feature_detected!("avx2"),
        std::arch::is_x86_feature_detected!("sha"),
        std::arch::is_x86_feature_detected!("avx512f"),
        std::arch::is_x86_feature_detected!("avx512bw"),
    );
    #[cfg(not(target_arch = "x86_64"))]
    let (avx2, sha, avx512f, avx512bw) = (false, false, false, false);

    eprintln!(
        "{{\"arch\":\"{}\",\"hw_sha2\":{},\"simd\":{},\"cache\":{},\"threads\":{},\"platform_sha2\":{},\"parallel\":{},\"workers\":{},\"x86_avx2\":{},\"x86_sha_ni\":{},\"x86_avx512f\":{},\"x86_avx512bw\":{}}}",
        std::env::consts::ARCH,
        cfg!(feature = "hw-sha2"),
        cfg!(feature = "simd"),
        cfg!(feature = "cache"),
        cfg!(feature = "threads"),
        cfg!(feature = "platform-sha2"),
        cfg!(feature = "parallel"),
        workers,
        avx2,
        sha,
        avx512f,
        avx512bw,
    );
}

macro_rules! bench_set {
    ($set:ident, $peer:ident, $round:expr, $msg:expr, $upstream:expr, $cached:expr, $verify_peer:expr) => {{
        use slhdsa::$set::{api, params::*};
        let seeds = [42u8.wrapping_add($round); SEED_BYTES];
        let mut sk = [0; SK_BYTES];
        let mut pk = [0; PK_BYTES];
        let msg = $msg;
        let set = stringify!($set);
        if $upstream {
            use upstream::signature::Keypair;
            let key = measure(set, "keygen", $round, 1, || {
                let seeds = black_box(&seeds);
                upstream::SigningKey::<upstream::$peer>::slh_keygen_internal(
                    &seeds[..N],
                    &seeds[N..2 * N],
                    &seeds[2 * N..],
                )
            });
            let pk = key.verifying_key();
            let sig = measure(set, "sign", $round, 1, || {
                key.try_sign_with_context(black_box(msg), b"", None)
                    .unwrap()
            });
            measure(set, "verify", $round, 32, || {
                pk.try_verify_with_context(msg, b"", black_box(&sig))
                    .unwrap()
            });
        } else {
            measure(set, "keygen", $round, 1, || {
                api::keygen(black_box(&seeds), &mut sk, &mut pk)
            });
            let sig = measure(set, "sign", $round, 1, || {
                api::sign_deterministic(black_box(msg), b"", &sk).unwrap()
            });
            measure(set, "verify", $round, 32, || {
                assert!(api::verify(msg, black_box(&sig), b"", &pk));
            });

            if $verify_peer && $round == 0 {
                let peer_sk = upstream::SigningKey::<upstream::$peer>::slh_keygen_internal(
                    &seeds[..N],
                    &seeds[N..2 * N],
                    &seeds[2 * N..],
                );
                let peer_sig = peer_sk
                    .try_sign_with_context(msg, b"", None)
                    .unwrap()
                    .to_vec();
                assert_eq!(
                    sig, peer_sig,
                    "{set}: signature diverges from RustCrypto slh-dsa"
                );
            }

            #[cfg(feature = "cache")]
            if $cached {
                let mut sk_c = [0; SK_BYTES];
                let mut pk_c = [0; PK_BYTES];
                let mut cache = measure(set, "keygen_cached", $round, 1, || {
                    slhdsa::cache::$set::keygen_with_cache(
                        black_box(&seeds),
                        &mut sk_c,
                        &mut pk_c,
                    )
                    .unwrap()
                });
                let sig_c = measure(set, "sign_cached", $round, 1, || {
                    slhdsa::cache::$set::sign_deterministic_cached(
                        black_box(msg),
                        b"",
                        &sk_c,
                        &cache,
                    )
                    .unwrap()
                });
                assert_eq!(
                    sig_c, sig,
                    "{set}: cached signature diverges from uncached"
                );
                cache.set_layer_d2_capacity(4);
                let sig_pop = slhdsa::cache::$set::sign_deterministic_cached_mut(
                    msg,
                    b"",
                    &sk_c,
                    &mut cache,
                )
                .unwrap();
                assert_eq!(
                    sig_pop, sig,
                    "{set}: d-2 cached signature diverges from uncached"
                );
                let sig_d2 = measure(set, "sign_cached_d2", $round, 1, || {
                    slhdsa::cache::$set::sign_deterministic_cached(
                        black_box(msg),
                        b"",
                        &sk_c,
                        &cache,
                    )
                    .unwrap()
                });
                assert_eq!(
                    sig_d2, sig,
                    "{set}: d-2 hit signature diverges from uncached"
                );
            }
            #[cfg(not(feature = "cache"))]
            let _ = $cached;
        }
    }};
}

fn main() {
    let mut positional: Vec<String> = Vec::new();
    let mut sets_filter: Option<Vec<String>> = None;
    let mut cached = false;
    let mut verify_peer = false;
    let mut info_only = false;

    for arg in std::env::args().skip(1) {
        if arg == "--bench" {
            continue;
        }
        if arg == "--cached" {
            cached = true;
        } else if arg == "--verify-peer" {
            verify_peer = true;
        } else if arg == "--info" {
            info_only = true;
        } else if let Some(rest) = arg.strip_prefix("--sets=") {
            let list: Vec<String> = rest
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();
            assert!(!list.is_empty(), "--sets requires at least one parameter set");
            sets_filter = Some(list);
        } else {
            positional.push(arg);
        }
    }

    if info_only {
        print_info();
        return;
    }

    assert!(
        !cached || cfg!(feature = "cache"),
        "--cached requires compiling with --features cache (or platform-sha2 / parallel)"
    );

    let mut args = positional.into_iter();
    let round = args
        .next()
        .map_or(0, |a| a.parse::<u8>().expect("round must be 0..255"));
    let len = args
        .next()
        .map_or(32, |a| a.parse().expect("message length in bytes"));
    let msg = vec![0x11 ^ round; len];
    let mut peer = false;
    let mut family = String::from("sha2");
    for option in args {
        match option.as_str() {
            "rustcrypto" => peer = true,
            "sha2" | "shake" | "all" => family = option,
            other => panic!("expected a hash family or rustcrypto, got {other:?}"),
        }
    }

    let want = |name: &str, is_sha2: bool| -> bool {
        if let Some(only) = &sets_filter {
            return only.iter().any(|s| s == name);
        }
        if is_sha2 {
            family != "shake"
        } else {
            family != "sha2"
        }
    };

    if want("sha2_128s", true) {
        bench_set!(sha2_128s, Sha2_128s, round, msg.as_slice(), peer, cached, verify_peer);
    }
    if want("sha2_128f", true) {
        bench_set!(sha2_128f, Sha2_128f, round, msg.as_slice(), peer, cached, verify_peer);
    }
    if want("sha2_192s", true) {
        bench_set!(sha2_192s, Sha2_192s, round, msg.as_slice(), peer, cached, verify_peer);
    }
    if want("sha2_192f", true) {
        bench_set!(sha2_192f, Sha2_192f, round, msg.as_slice(), peer, cached, verify_peer);
    }
    if want("sha2_256s", true) {
        bench_set!(sha2_256s, Sha2_256s, round, msg.as_slice(), peer, cached, verify_peer);
    }
    if want("sha2_256f", true) {
        bench_set!(sha2_256f, Sha2_256f, round, msg.as_slice(), peer, cached, verify_peer);
    }
    if want("shake_128s", false) {
        bench_set!(shake_128s, Shake128s, round, msg.as_slice(), peer, cached, verify_peer);
    }
    if want("shake_128f", false) {
        bench_set!(shake_128f, Shake128f, round, msg.as_slice(), peer, cached, verify_peer);
    }
    if want("shake_192s", false) {
        bench_set!(shake_192s, Shake192s, round, msg.as_slice(), peer, cached, verify_peer);
    }
    if want("shake_192f", false) {
        bench_set!(shake_192f, Shake192f, round, msg.as_slice(), peer, cached, verify_peer);
    }
    if want("shake_256s", false) {
        bench_set!(shake_256s, Shake256s, round, msg.as_slice(), peer, cached, verify_peer);
    }
    if want("shake_256f", false) {
        bench_set!(shake_256f, Shake256f, round, msg.as_slice(), peer, cached, verify_peer);
    }
}

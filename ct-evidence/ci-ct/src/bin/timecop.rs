//! Dynamic secret-taint verification (Timecop methodology over Valgrind Memcheck).
//!
//! Marks secret inputs (SK.seed, SK.prf, addrnd, raw secret buffers) as
//! undefined via VALGRIND_MAKE_MEM_UNDEFINED so Memcheck aborts on any
//! secret-dependent conditional branch or memory-address calculation in the
//! compiled release binary.

#[cfg(not(feature = "valgrind"))]
fn main() {
    eprintln!("error: build timecop with --features valgrind");
    std::process::exit(2);
}

#[cfg(feature = "valgrind")]
mod runner {
    use core::hint::black_box;
    use pkcs8::EncodePrivateKey;
    use slhdsa::address::{Adrs, FORS_TREE, WOTS_HASH};
    #[cfg(feature = "platform-sha2")]
    use slhdsa::cache::{keygen_with_cache, HashFamily};

    extern "C" {
        fn tc_poison(addr: *const u8, len: usize);
        fn tc_unpoison(addr: *const u8, len: usize);
        fn tc_running_on_valgrind() -> i32;
    }

    #[inline(never)]
    fn poison(slice: &[u8]) {
        unsafe { tc_poison(slice.as_ptr(), slice.len()) };
    }

    #[inline(never)]
    fn unpoison(slice: &[u8]) {
        unsafe { tc_unpoison(slice.as_ptr(), slice.len()) };
    }

    #[inline(never)]
    fn leaky_side_effect(x: &mut u64) {
        *x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
    }

    #[inline(never)]
    fn positive_control_branch() {
        eprintln!("[CONTROL] positive_control_branch");
        let secret = black_box([0x5au8; 16]);
        poison(&secret);
        let secret = *black_box(&secret);
        let mut acc = 1u64;
        if black_box(secret[0]) & 1 == 0 {
            leaky_side_effect(&mut acc);
        }
        unpoison(&secret);
        black_box(acc);
    }

    #[inline(never)]
    fn positive_control_lookup() {
        eprintln!("[CONTROL] positive_control_lookup");
        let secret = black_box([0x5au8; 16]);
        let table: [u8; 256] =
            core::array::from_fn(|i| (i as u8).wrapping_mul(37).wrapping_add(11));
        let t = black_box(&table);
        poison(&secret);
        let secret = *black_box(&secret);
        // Bounds-check-free table index so Memcheck diagnoses the tainted
        // address calculation itself rather than a Rust bounds branch.
        let idx = black_box(secret[1]) as usize;
        let val = unsafe { core::ptr::read_volatile(t.as_ptr().add(idx)) };
        unpoison(&secret);
        black_box(val);
    }

    #[inline(never)]
    fn test_declassification_control() {
        eprintln!("[CONTROL] declassification_control (slh_sign_internal without unpoisoning R)");
        let sk_seed = [0x11u8; 16];
        let sk_prf = [0x22u8; 16];
        let pk_seed = [0x33u8; 16];
        let addrnd = black_box([0x44u8; 16]);
        let (sk, _pk) = slhdsa::sha2_128f::slh_keygen_internal(&sk_seed, &sk_prf, &pk_seed);
        let sk_p = black_box(sk);
        poison(&sk_p[16..32]);
        poison(&addrnd);
        let sig = slhdsa::sha2_128f::slh_sign_internal(b"declass check", &sk_p, &addrnd);
        unpoison(&sk_p);
        unpoison(&addrnd);
        unpoison(&sig);
        black_box(sig.len());
    }

    macro_rules! test_sha2_set {
        ($name:literal, $mod:ident, $N:literal, $compat_param:ty, $full_sign:expr) => {{
            let p = slhdsa::$mod::params::PARAMS;
            eprintln!("[TEST] {} (SHA-2 N={})", $name, $N);
            let sk_seed = black_box([0x11u8; $N]);
            let sk_prf = black_box([0x22u8; $N]);
            let pk_seed = [0x33u8; $N];
            let addrnd = black_box([0x44u8; $N]);
            let mut sk = [0u8; 4 * $N];
            let mut pk = [0u8; 2 * $N];

            poison(&sk_seed);
            poison(&sk_prf);
            slhdsa::slh::slh_keygen_internal::<$N>(&p, &sk_seed, &sk_prf, &pk_seed, &mut sk, &mut pk);
            unpoison(&sk);
            unpoison(&pk);

            poison(&sk_prf);
            poison(&addrnd);
            let r1 = slhdsa::hash::prf_msg::<$N>(&sk_prf, &addrnd, b"short test message");
            let long_msg = vec![0x77u8; 2048];
            let r2 = slhdsa::hash::prf_msg::<$N>(&sk_prf, &addrnd, &long_msg);
            unpoison(&r1);
            unpoison(&r2);
            black_box((r1, r2));

            let seed = slhdsa::hash::seed_ctx::<$N>(&pk_seed);
            let adrs = Adrs::new().with_layer(0).with_tree(0x1234).with_type(FORS_TREE).with_keypair(3);
            let md = [0x99u8; 64];
            let m_pub = [0xaau8; $N];

            poison(&sk_seed);
            let fsk = slhdsa::fors::fors_sk_gen::<$N>(&sk_seed, &seed, adrs, 7);
            let fnode = slhdsa::fors::fors_node::<$N>(&sk_seed, 1, 3, &seed, adrs);
            let fsig = slhdsa::fors::fors_sign::<$N>(&p, &md[..p.md_bytes()], &sk_seed, &seed, adrs);
            let wots_adrs = Adrs::new().with_layer(0).with_tree(0x1234).with_type(WOTS_HASH).with_keypair(3);
            let wpk = slhdsa::wots::wots_pk_gen::<$N>(&sk_seed, &seed, wots_adrs);
            let wsig = slhdsa::wots::wots_sign::<$N>(&m_pub, &sk_seed, &seed, wots_adrs);
            let xmss_adrs = Adrs::new().with_layer(0).with_tree(0x1234);
            let xnode = slhdsa::xmss::xmss_node::<$N>(&sk_seed, 0, 2, &seed, xmss_adrs);
            let xsig = slhdsa::xmss::xmss_sign::<$N>(&p, &m_pub, &sk_seed, 1, &seed, xmss_adrs);
            unpoison(&fsk);
            unpoison(&fnode);
            unpoison(&fsig);
            unpoison(&wpk);
            unpoison(&wsig);
            unpoison(&xnode);
            unpoison(&xsig);
            black_box((fsk, fnode, fsig.len(), wpk, wsig.len(), xnode, xsig.len()));

            // Must-pass full signing with SK.seed, SK.prf, and addrnd all
            // poisoned; the ct-declassify hook unpoisons only the public
            // signature outputs (R, PK.fors, intermediate XMSS roots).
            if $full_sign {
                let sk_sign = black_box(sk);
                let addrnd_sign = black_box([0x44u8; $N]);
                poison(&sk_sign[..2 * $N]);
                poison(&addrnd_sign);
                let sig = slhdsa::slh::slh_sign_internal::<$N>(&p, b"timecop full sha2 sign", &sk_sign, &addrnd_sign);
                unpoison(&sig);
                unpoison(&addrnd_sign);
                unpoison(&sk_sign);
                black_box(sig.len());
            }

            #[cfg(feature = "platform-sha2")]
            if p.hp() <= 4 {
                let mut seeds = [0u8; 3 * $N];
                seeds[..$N].copy_from_slice(&sk_seed);
                seeds[$N..2 * $N].copy_from_slice(&sk_prf);
                seeds[2 * $N..3 * $N].copy_from_slice(&pk_seed);
                poison(&seeds[..2 * $N]);
                let mut sk_c = [0u8; 4 * $N];
                let mut pk_c = [0u8; 2 * $N];
                let mut cache = keygen_with_cache::<$N>(HashFamily::Sha2, &p, &seeds, &mut sk_c, &mut pk_c).expect("keygen_with_cache");
                // PK.root is mathematically public and compared by matches_key;
                // all other cached XMSS nodes stay poisoned from SK.seed.
                unpoison(cache.pk_root());
                unpoison(&sk_c[2 * $N..]);
                unpoison(&pk_c);
                unpoison(&seeds);
                if $full_sign {
                    let sk_sign = black_box(sk_c);
                    let addrnd_sign = black_box([0x45u8; $N]);
                    poison(&sk_sign[..2 * $N]);
                    poison(&addrnd_sign);
                    // 1) Top-tree-only cached sign (layer d-2 empty -> uncached d-2 fallback);
                    let csig_top = cache.sign_internal(&p, b"timecop cached sha2 sign", &sk_sign, &addrnd_sign).expect("cached sign");
                    // 2) Populate layer d-2 from poisoned SK.seed;
                    cache.set_layer_d2_capacity(4);
                    let csig_pop = cache.sign_internal_mut(&p, b"timecop cached sha2 sign", &sk_sign, &addrnd_sign).expect("cached sign_mut");
                    assert!(cache.layer_d2_cached_trees() >= 1);
                    // 3) Repeat with identical inputs to exercise the warm layer d-2 hit branch.
                    let csig_hit = cache.sign_internal(&p, b"timecop cached sha2 sign", &sk_sign, &addrnd_sign).expect("cached sign");
                    unpoison(&csig_top);
                    unpoison(&csig_pop);
                    unpoison(&csig_hit);
                    assert_eq!(csig_top, csig_pop);
                    assert_eq!(csig_pop, csig_hit);
                    unpoison(&addrnd_sign);
                    unpoison(&sk_sign);
                    black_box(csig_hit.len());
                }
                unpoison(&sk_c);
                black_box(cache);
            }

            let sk_a = black_box(sk);
            let sk_b = black_box(sk);
            let mut sk_c = black_box(sk);
            sk_c[0] ^= 1;
            let mut sk_d = black_box(sk);
            sk_d[4 * $N - 1] ^= 1;
            poison(&sk_a);
            poison(&sk_b);
            poison(&sk_c);
            poison(&sk_d);
            let eq_arr = [
                slhdsa::encoding::secret_keys_equal(&sk_a, &sk_b) as u8,
                slhdsa::encoding::secret_keys_equal(&sk_a, &sk_c) as u8,
                slhdsa::encoding::secret_keys_equal(&sk_a, &sk_d) as u8,
                slhdsa::util::bytes_eq(&sk_a, &sk_c) as u8,
            ];
            unpoison(&eq_arr);
            black_box(eq_arr);

            let mut der_buf = [0u8; slhdsa::$mod::params::PKCS8_BYTES];
            slhdsa::$mod::encoding::pkcs8_encode(&sk_a, &mut der_buf);
            let pfx_len = der_buf.len() - 4 * $N;
            unpoison(&der_buf[..pfx_len]);
            let mut decoded = [0u8; 4 * $N];
            let ok = slhdsa::$mod::encoding::pkcs8_decode(&der_buf, &mut decoded);
            assert!(ok);
            unpoison(&decoded);
            unpoison(&der_buf);
            unpoison(&sk_a);
            unpoison(&sk_b);
            unpoison(&sk_c);
            unpoison(&sk_d);

            poison(&sk_seed);
            poison(&sk_prf);
            let csk1 = slh_dsa::SigningKey::<$compat_param>::slh_keygen_internal(&sk_seed, &sk_prf, &pk_seed);
            let csk2 = csk1.clone();
            let ceq = (csk1 == csk2) as u8;
            unpoison(core::slice::from_ref(&ceq));
            black_box(ceq);
            let doc = csk1.to_pkcs8_der().expect("to_pkcs8_der");
            // `try_from` recomputes PK.root and rejects a key whose PK.root differs: its
            // `Ok`/`Err` is public by contract, so the decoded key is declassified here. The
            // recomputation (key generation) and the comparison (`secret_keys_equal`) are each
            // checked above with the secrets poisoned.
            unpoison(doc.as_bytes());
            let pki = pkcs8::PrivateKeyInfoRef::try_from(doc.as_bytes()).expect("pki parse");
            let csk3 = slh_dsa::SigningKey::<$compat_param>::try_from(pki).expect("from pki");
            let ceq2 = (csk1 == csk3) as u8;
            unpoison(core::slice::from_ref(&ceq2));
            black_box(ceq2);
            unpoison(&sk_seed);
            unpoison(&sk_prf);
            unpoison(&addrnd);
        }};
    }

    macro_rules! test_shake_set {
        ($name:literal, $mod:ident, $N:literal, $compat_param:ty, $full_sign:expr) => {{
            let p = slhdsa::$mod::params::PARAMS;
            eprintln!("[TEST] {} (SHAKE N={})", $name, $N);
            let sk_seed = black_box([0x15u8; $N]);
            let sk_prf = black_box([0x25u8; $N]);
            let pk_seed = [0x35u8; $N];
            let mut sk = [0u8; 4 * $N];
            let mut pk = [0u8; 2 * $N];

            poison(&sk_seed);
            poison(&sk_prf);
            slhdsa::shake::slh::slh_keygen_internal::<$N>(&p, &sk_seed, &sk_prf, &pk_seed, &mut sk, &mut pk);
            unpoison(&sk);
            unpoison(&pk);

            // Must-pass full SHAKE signing with SK.seed, SK.prf, and addrnd
            // all poisoned: exercises SHAKE PRF_msg, SHAKE FORS signing
            // (batched and scalar paths), FORS-to-hypertree handoff, all d
            // SHAKE XMSS/WOTS layers, and parallel::sign.
            if $full_sign {
                let sk_sign = black_box(sk);
                let addrnd_sign = black_box([0x46u8; $N]);
                poison(&sk_sign[..2 * $N]);
                poison(&addrnd_sign);
                let sig = slhdsa::shake::slh::slh_sign_internal::<$N>(
                    &p,
                    b"timecop full shake sign",
                    &sk_sign,
                    &addrnd_sign,
                );
                unpoison(&sig);
                unpoison(&addrnd_sign);
                unpoison(&sk_sign);
                black_box(sig.len());
            }

            #[cfg(feature = "platform-sha2")]
            if p.hp() <= 4 {
                let mut seeds = [0u8; 3 * $N];
                seeds[..$N].copy_from_slice(&sk_seed);
                seeds[$N..2 * $N].copy_from_slice(&sk_prf);
                seeds[2 * $N..3 * $N].copy_from_slice(&pk_seed);
                poison(&seeds[..2 * $N]);
                let mut sk_c = [0u8; 4 * $N];
                let mut pk_c = [0u8; 2 * $N];
                let mut cache = keygen_with_cache::<$N>(HashFamily::Shake, &p, &seeds, &mut sk_c, &mut pk_c).expect("keygen_with_cache");
                // PK.root is mathematically public and compared by matches_key;
                // all other cached XMSS nodes stay poisoned from SK.seed.
                unpoison(cache.pk_root());
                unpoison(&sk_c[2 * $N..]);
                unpoison(&pk_c);
                unpoison(&seeds);
                if $full_sign {
                    let sk_sign = black_box(sk_c);
                    let addrnd_sign = black_box([0x47u8; $N]);
                    poison(&sk_sign[..2 * $N]);
                    poison(&addrnd_sign);
                    // 1) Top-tree-only cached sign (layer d-2 empty -> uncached d-2 fallback);
                    let csig_top = cache.sign_internal(&p, b"timecop cached shake sign", &sk_sign, &addrnd_sign).expect("cached sign");
                    // 2) Populate layer d-2 from poisoned SK.seed;
                    cache.set_layer_d2_capacity(4);
                    let csig_pop = cache.sign_internal_mut(&p, b"timecop cached shake sign", &sk_sign, &addrnd_sign).expect("cached sign_mut");
                    assert!(cache.layer_d2_cached_trees() >= 1);
                    // 3) Repeat with identical inputs to exercise the warm layer d-2 hit branch.
                    let csig_hit = cache.sign_internal(&p, b"timecop cached shake sign", &sk_sign, &addrnd_sign).expect("cached sign");
                    unpoison(&csig_top);
                    unpoison(&csig_pop);
                    unpoison(&csig_hit);
                    assert_eq!(csig_top, csig_pop);
                    assert_eq!(csig_pop, csig_hit);
                    unpoison(&addrnd_sign);
                    unpoison(&sk_sign);
                    black_box(csig_hit.len());
                }
                unpoison(&sk_c);
                black_box(cache);
            }

            let sk_a = black_box(sk);
            poison(&sk_a);
            let mut der_buf = [0u8; slhdsa::$mod::params::PKCS8_BYTES];
            slhdsa::$mod::encoding::pkcs8_encode(&sk_a, &mut der_buf);
            let pfx_len = der_buf.len() - 4 * $N;
            unpoison(&der_buf[..pfx_len]);
            let mut decoded = [0u8; 4 * $N];
            let ok = slhdsa::$mod::encoding::pkcs8_decode(&der_buf, &mut decoded);
            assert!(ok);
            unpoison(&decoded);
            unpoison(&der_buf);
            unpoison(&sk_a);

            poison(&sk_seed);
            poison(&sk_prf);
            let csk1 = slh_dsa::SigningKey::<$compat_param>::slh_keygen_internal(&sk_seed, &sk_prf, &pk_seed);
            let doc = csk1.to_pkcs8_der().expect("to_pkcs8_der");
            // `try_from` recomputes PK.root and rejects a key whose PK.root differs: its
            // `Ok`/`Err` is public by contract, so the decoded key is declassified here. The
            // recomputation (key generation) and the comparison (`secret_keys_equal`) are each
            // checked above with the secrets poisoned.
            unpoison(doc.as_bytes());
            let pki = pkcs8::PrivateKeyInfoRef::try_from(doc.as_bytes()).expect("pki parse");
            let csk3 = slh_dsa::SigningKey::<$compat_param>::try_from(pki).expect("from pki");
            let ceq = (csk1 == csk3) as u8;
            unpoison(core::slice::from_ref(&ceq));
            black_box(ceq);
            unpoison(&sk_seed);
            unpoison(&sk_prf);
        }};
    }

    fn log_runtime_features(on_vg: i32) {
        let feat_hw = cfg!(feature = "hw-sha2");
        let feat_platform = cfg!(feature = "platform-sha2");
        let feat_parallel = cfg!(feature = "parallel");
        let parallel_workers = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1);

        #[cfg(target_arch = "x86_64")]
        {
            let avx2 = std::arch::is_x86_feature_detected!("avx2");
            let sha = std::arch::is_x86_feature_detected!("sha");
            let avx512f = std::arch::is_x86_feature_detected!("avx512f");
            let avx512bw = std::arch::is_x86_feature_detected!("avx512bw");
            let x86_avx2 = feat_platform && avx2;
            let x86_sha_ni = feat_platform && sha;
            let x86_avx512 = feat_platform && avx512f && avx512bw;
            eprintln!(
                "timecop: hw-features arch=x86_64 avx2={avx2} sha={sha} avx512f={avx512f} avx512bw={avx512bw}"
            );
            eprintln!(
                "timecop: backend-check arch=x86_64 feat_hw={feat_hw} feat_platform={feat_platform} feat_parallel={feat_parallel} parallel_workers={parallel_workers} x86_avx2={x86_avx2} x86_sha_ni={x86_sha_ni} x86_avx512={x86_avx512}"
            );
            if on_vg != 0 && feat_platform && (!sha || !avx512f) {
                eprintln!(
                    "timecop: note: Valgrind masks unsupported x86_64 CPUID bits (sha={sha}, avx512f={avx512f}); native SIMD/SHA-NI kernels are additionally covered by ci_disasm_gate.py and dudect_ext"
                );
            }
        }
        #[cfg(target_arch = "aarch64")]
        {
            let neon = std::arch::is_aarch64_feature_detected!("neon");
            let sha2 = std::arch::is_aarch64_feature_detected!("sha2");
            let sha3 = std::arch::is_aarch64_feature_detected!("sha3");
            #[cfg(feature = "hw-sha2")]
            let arm_sha256_hw = slhdsa::sha256::hw_active();
            #[cfg(not(feature = "hw-sha2"))]
            let arm_sha256_hw = false;
            #[cfg(feature = "hw-sha2")]
            let arm_sha512_hw = slhdsa::sha512::hw_active();
            #[cfg(not(feature = "hw-sha2"))]
            let arm_sha512_hw = false;
            eprintln!("timecop: hw-features arch=aarch64 neon={neon} sha2={sha2} sha3={sha3}");
            eprintln!(
                "timecop: backend-check arch=aarch64 feat_hw={feat_hw} feat_platform={feat_platform} feat_parallel={feat_parallel} parallel_workers={parallel_workers} arm_sha256_hw={arm_sha256_hw} arm_sha512_hw={arm_sha512_hw}"
            );
            if on_vg != 0 && feat_hw && !sha3 {
                eprintln!(
                    "timecop: note: ARMv8.2 SHA-512/SHA-3 hardware dispatch masked under Valgrind; NEON + ARMv8.0 SHA-256 paths remain active and native kernels are covered by ci_disasm_gate.py"
                );
            }
        }
    }

    pub fn run() {
        let mode = std::env::args().nth(1).unwrap_or_else(|| "all".to_string());
        let on_vg = unsafe { tc_running_on_valgrind() };
        eprintln!("timecop: mode={mode} running_on_valgrind={on_vg}");
        log_runtime_features(on_vg);

        match mode.as_str() {
            "control-branch" => {
                positive_control_branch();
                return;
            }
            "control-lookup" => {
                positive_control_lookup();
                return;
            }
            "declass" => {
                test_declassification_control();
                return;
            }
            "all" | "sha2" | "shake" | "hashes" => {
                // Declassify only mathematically public signature outputs
                // (R, PK.fors, intermediate XMSS roots); control/declass modes
                // deliberately skip this hook.
                slhdsa::ct_declassify::set_hook(unpoison);
            }
            other => {
                eprintln!("unknown mode '{other}' (expected: all|sha2|shake|hashes|control-branch|control-lookup|declass)");
                std::process::exit(2);
            }
        }

        if mode == "all" || mode == "sha2" {
            test_sha2_set!("sha2_128f", sha2_128f, 16, slh_dsa::Sha2_128f, true);
            test_sha2_set!("sha2_192f", sha2_192f, 24, slh_dsa::Sha2_192f, true);
            test_sha2_set!("sha2_256f", sha2_256f, 32, slh_dsa::Sha2_256f, true);
            test_sha2_set!("sha2_128s", sha2_128s, 16, slh_dsa::Sha2_128s, false);
        }

        if mode == "all" || mode == "shake" {
            test_shake_set!("shake_128f", shake_128f, 16, slh_dsa::Shake128f, true);
            test_shake_set!("shake_192f", shake_192f, 24, slh_dsa::Shake192f, true);
            test_shake_set!("shake_256f", shake_256f, 32, slh_dsa::Shake256f, true);
            test_shake_set!("shake_128s", shake_128s, 16, slh_dsa::Shake128s, false);
        }

        if mode == "all" || mode == "hashes" {
            eprintln!("[TEST] sha256 + sha512 + shake256 + prehash direct primitives");
            let msg = black_box(vec![0x3cu8; 4096]);
            poison(&msg);
            let d256 = slhdsa::sha256::sha256(&msg);
            let d512 = slhdsa::sha512::sha512(&msg);
            let mut dshake = [0u8; 64];
            slhdsa::shake256::shake256(&msg, &mut dshake);
            unpoison(&d256);
            unpoison(&d512);
            unpoison(&dshake);
            #[cfg(feature = "platform-sha2")]
            {
                for ph in [
                    slhdsa::PreHash::Sha256,
                    slhdsa::PreHash::Sha512,
                    slhdsa::PreHash::Shake128,
                    slhdsa::PreHash::Shake256,
                ] {
                    let d = ph.hash(&msg);
                    unpoison(&d);
                    black_box(d);
                }
            }
            unpoison(&msg);
            black_box((d256, d512, dshake));
        }

        eprintln!("timecop: completed cleanly");
    }
}

#[cfg(feature = "valgrind")]
fn main() {
    runner::run();
}

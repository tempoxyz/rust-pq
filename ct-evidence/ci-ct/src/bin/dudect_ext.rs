//! Extended Welch's t-test (dudect) suite covering surfaces outside the
//! single-set SHA2-128s ct-evidence harness: SHA-512, SHAKE256, platform
//! SIMD kernels, secret_keys_equal, compat::SigningKey, TopTreeCache::new,
//! PreHash, and parallel keygen.

use core::hint::black_box;
use pkcs8::EncodePrivateKey;
use slhdsa::address::{Adrs, FORS_TREE, WOTS_HASH};
#[cfg(feature = "platform-sha2")]
use slhdsa::cache::{HashFamily, TopTreeCache};
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { Self(seed) }
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn fill(&mut self, buf: &mut [u8]) {
        let mut i = 0;
        while i < buf.len() {
            let v = self.next_u64().to_le_bytes();
            let n = (buf.len() - i).min(8);
            buf[i..i + n].copy_from_slice(&v[..n]);
            i += n;
        }
    }
}

#[derive(Clone, Default)]
struct Welford { n: f64, mean: f64, m2: f64 }
impl Welford {
    fn push(&mut self, x: f64) {
        self.n += 1.0;
        let d = x - self.mean;
        self.mean += d / self.n;
        let d2 = x - self.mean;
        self.m2 += d * d2;
    }
    fn var(&self) -> f64 { if self.n > 1.0 { self.m2 / (self.n - 1.0) } else { 0.0 } }
}

fn welch_t(a: &[f64], b: &[f64]) -> f64 {
    let mut wa = Welford::default();
    let mut wb = Welford::default();
    for &x in a { wa.push(x); }
    for &x in b { wb.push(x); }
    let se = (wa.var() / wa.n + wb.var() / wb.n).sqrt();
    let diff = wa.mean - wb.mean;
    if se > 0.0 {
        diff / se
    } else if diff == 0.0 {
        0.0
    } else if diff > 0.0 {
        f64::INFINITY
    } else {
        f64::NEG_INFINITY
    }
}

fn max_cropped_t(c0: &[f64], c1: &[f64]) -> (f64, f64, usize) {
    let mut all: Vec<f64> = Vec::with_capacity(c0.len() + c1.len());
    all.extend_from_slice(c0);
    all.extend_from_slice(c1);
    all.sort_by(|a, b| a.total_cmp(b));
    let t0 = welch_t(c0, c1);
    let mut best = t0.abs();
    let mut best_crop = 0usize;
    for k in 1..=100 {
        let p = 1.0 - 0.5f64.powf(10.0 * (k as f64) / 100.0);
        let idx = ((p * (all.len() as f64)) as usize).min(all.len().saturating_sub(1));
        let thresh = all[idx];
        let mut wa = Welford::default();
        let mut wb = Welford::default();
        for &x in c0 { if x <= thresh { wa.push(x); } }
        for &x in c1 { if x <= thresh { wb.push(x); } }
        if wa.n >= 20.0 && wb.n >= 20.0 {
            let se = (wa.var() / wa.n + wb.var() / wb.n).sqrt();
            let diff = (wa.mean - wb.mean).abs();
            if se > 0.0 {
                let t = diff / se;
                if t > best { best = t; best_crop = k; }
            } else if diff > 0.0 {
                best = f64::INFINITY;
                best_crop = k;
            }
        }
    }
    (t0, best, best_crop)
}

fn run_dudect<T, FPrep, FRun>(
    name: &str,
    secret_desc: &str,
    n_samples: usize,
    reps: usize,
    seed: u64,
    mut prep: FPrep,
    mut run: FRun,
) -> f64
where
    FPrep: FnMut(&mut Rng, bool) -> T,
    FRun: FnMut(&T),
{
    let mut rng = Rng::new(seed);
    let mut c0 = Vec::with_capacity(n_samples / 2 + 16);
    let mut c1 = Vec::with_capacity(n_samples / 2 + 16);
    for i in 0..64 {
        let inp = prep(&mut rng, i % 2 == 0);
        for _ in 0..reps { run(&inp); }
    }
    for _ in 0..n_samples {
        let cls = (rng.next_u64() & 1) == 0;
        let inp = prep(&mut rng, cls);
        let t0 = Instant::now();
        for _ in 0..reps {
            run(black_box(&inp));
        }
        let dt = t0.elapsed().as_nanos() as f64 / (reps as f64);
        if cls { c0.push(dt); } else { c1.push(dt); }
    }
    let (t_uncropped, max_t, crop) = max_cropped_t(&c0, &c1);
    let mut s0 = c0.clone(); s0.sort_by(|a, b| a.total_cmp(b));
    let mut s1 = c1.clone(); s1.sort_by(|a, b| a.total_cmp(b));
    let med0 = s0[s0.len() / 2];
    let med1 = s1[s1.len() / 2];
    let n1a: Vec<f64> = c1.iter().step_by(2).copied().collect();
    let n1b: Vec<f64> = c1.iter().skip(1).step_by(2).copied().collect();
    let (_, null_t, _) = max_cropped_t(&n1a, &n1b);
    let verdict = if max_t > 4.5 { "FLAGGED (>4.5)" } else { "PASS" };
    println!(
        "| {name} | {secret_desc} | {n_samples} | {reps} | {med0:.1} | {med1:.1} | {t_uncropped:+.2} | {max_t:.2} (c{crop}) | {null_t:.2} | {verdict} |"
    );
    max_t
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let fail_on_flag = args.iter().any(|a| a == "--strict");
    let variant = if cfg!(feature = "parallel") {
        "parallel"
    } else if cfg!(feature = "platform-sha2") {
        "platform-sha2"
    } else if cfg!(feature = "hw-sha2") {
        "hw-sha2"
    } else {
        "default"
    };

    println!("### Extended dudect suite (variant={variant})");
    println!("| target | secret varied | samples | reps | med0 (ns) | med1 (ns) | t | max \\|t\\| | null \\|t\\| | verdict |");
    println!("|---|---|---|---|---:|---:|---:|---|---:|---|");

    let fixed128 = [0x42u8; 128];
    let ctl_t = run_dudect(
        "CONTROL early_exit_cmp (128B)",
        "differ at byte 0 vs byte 127",
        20000,
        256,
        101,
        |rng, is_cls0| {
            let mut b = fixed128;
            let _ = rng.next_u64();
            if is_cls0 { b[0] ^= 1; } else { b[127] ^= 1; }
            b
        },
        |b| { black_box(fixed128[..] == b[..]); },
    );

    let mut flagged = 0usize;
    let mut check = |t: f64| {
        if t > 4.5 { flagged += 1; }
    };

    check(run_dudect(
        "NULL sha512/len=128 (rand vs rand)",
        "none (both random)",
        20000,
        128,
        102,
        |rng, _| { let mut b = [0u8; 128]; rng.fill(&mut b); b },
        |b| { black_box(slhdsa::sha512::sha512(b)); },
    ));

    check(run_dudect(
        "encoding::secret_keys_equal (128B)",
        "equal vs byte 0 diff",
        30000,
        512,
        103,
        |rng, is_cls0| {
            let mut a = [0u8; 128];
            rng.fill(&mut a);
            let mut b = a;
            if !is_cls0 { b[0] ^= 0xff; }
            (a, b)
        },
        |(a, b)| { black_box(slhdsa::encoding::secret_keys_equal(a, b)); },
    ));

    let compat_pool: Vec<slh_dsa::SigningKey<slh_dsa::Sha2_256f>> = (0u8..16)
        .map(|idx| {
            let mut sk_seed = [0u8; 32];
            let mut sk_prf = [0u8; 32];
            let mut pk_seed = [0u8; 32];
            sk_seed[0] = idx.wrapping_mul(3).wrapping_add(1);
            sk_prf[0] = idx.wrapping_mul(5).wrapping_add(2);
            pk_seed[0] = idx.wrapping_mul(7).wrapping_add(3);
            slh_dsa::SigningKey::<slh_dsa::Sha2_256f>::slh_keygen_internal(&sk_seed, &sk_prf, &pk_seed)
        })
        .collect();

    check(run_dudect(
        "compat::SigningKey<Sha2_256f>::eq (eq vs neq)",
        "equal vs distinct valid keys",
        30000,
        512,
        104,
        |rng, is_cls0| {
            let i = (rng.next_u64() as usize) % compat_pool.len();
            let j = if is_cls0 { i } else { (i + 1 + (rng.next_u64() as usize) % (compat_pool.len() - 1)) % compat_pool.len() };
            (compat_pool[i].clone(), compat_pool[j].clone())
        },
        |(ka, kb)| { black_box(ka == kb); },
    ));

    check(run_dudect(
        "adapter::bytes_equal<128> (diff[0] vs diff[127])",
        "byte 0 diff vs byte 127 diff",
        30000,
        512,
        105,
        |rng, is_cls0| {
            let mut a = [0u8; 128];
            rng.fill(&mut a);
            let mut b = a;
            b[if is_cls0 { 0 } else { 127 }] ^= 1;
            (a, b)
        },
        |(a, b)| { black_box(slhdsa::adapter::bytes_equal(a, b)); },
    ));

    let fixed_msg = [0x5au8; 256];
    check(run_dudect(
        "sha512/len=256",
        "all 256 message bytes",
        20000,
        128,
        106,
        |rng, is_cls0| {
            let mut b = [0u8; 256];
            rng.fill(&mut b);
            if is_cls0 { b = fixed_msg; }
            b
        },
        |b| { black_box(slhdsa::sha512::sha512(b)); },
    ));

    let long_msg = vec![0x77u8; 2048];
    let fixed_prf32 = [0xa5u8; 32];
    let fixed_rnd32 = [0x5au8; 32];
    check(run_dudect(
        "sha2_256 prf_msg/len=2048",
        "SK.prf + addrnd (64B)",
        10000,
        32,
        107,
        |rng, is_cls0| {
            let mut prf = [0u8; 32]; let mut rnd = [0u8; 32];
            rng.fill(&mut prf); rng.fill(&mut rnd);
            if is_cls0 { prf = fixed_prf32; rnd = fixed_rnd32; }
            (prf, rnd)
        },
        |(prf, rnd)| { black_box(slhdsa::hash::prf_msg::<32>(prf, rnd, &long_msg)); },
    ));

    check(run_dudect(
        "shake256/len=256",
        "all 256 input bytes",
        20000,
        128,
        108,
        |rng, is_cls0| {
            let mut b = [0u8; 256];
            rng.fill(&mut b);
            if is_cls0 { b = fixed_msg; }
            b
        },
        |b| {
            let mut out = [0u8; 64];
            slhdsa::shake256::shake256(b, &mut out);
            black_box(out);
        },
    ));

    let pk_seed32 = [0x33u8; 32];
    let fixed_seed32 = [0x19u8; 32];
    check(run_dudect(
        "sha2_256f keygen (fixed vs random)",
        "SK.seed + SK.prf",
        1500,
        1,
        109,
        |rng, is_cls0| {
            let mut s = [0u8; 32]; let mut p = [0u8; 32];
            rng.fill(&mut s); rng.fill(&mut p);
            if is_cls0 { s = fixed_seed32; p = fixed_prf32; }
            (s, p)
        },
        |(s, p)| { black_box(slhdsa::sha2_256f::slh_keygen_internal(s, p, &pk_seed32)); },
    ));

    let pk_seed16 = [0x33u8; 16];
    let fixed_seed16 = [0x19u8; 16];
    let fixed_prf16 = [0xa5u8; 16];
    check(run_dudect(
        "shake_128f keygen (fixed vs random)",
        "SK.seed + SK.prf",
        1500,
        1,
        110,
        |rng, is_cls0| {
            let mut s = [0u8; 16]; let mut p = [0u8; 16];
            rng.fill(&mut s); rng.fill(&mut p);
            if is_cls0 { s = fixed_seed16; p = fixed_prf16; }
            (s, p)
        },
        |(s, p)| { black_box(slhdsa::shake_128f::slh_keygen_internal(s, p, &pk_seed16)); },
    ));

    let seed32 = slhdsa::hash::seed_ctx::<32>(&pk_seed32);
    let fors_adrs = Adrs::new().with_layer(0).with_tree(0x1234).with_type(FORS_TREE).with_keypair(3);
    check(run_dudect(
        "sha2_256 fors_node/z=7",
        "SK.seed (fixed vs random)",
        3000,
        2,
        111,
        |rng, is_cls0| {
            let mut s = [0u8; 32]; rng.fill(&mut s);
            if is_cls0 { s = fixed_seed32; }
            s
        },
        |s| { black_box(slhdsa::fors::fors_node::<32>(s, 0, 7, &seed32, fors_adrs)); },
    ));

    let wots_adrs = Adrs::new().with_layer(0).with_tree(0x1234).with_type(WOTS_HASH).with_keypair(3);
    let m_pub32 = [0x6du8; 32];
    check(run_dudect(
        "sha2_256 wots_sign",
        "SK.seed (fixed vs random)",
        3000,
        4,
        112,
        |rng, is_cls0| {
            let mut s = [0u8; 32]; rng.fill(&mut s);
            if is_cls0 { s = fixed_seed32; }
            s
        },
        |s| { black_box(slhdsa::wots::wots_sign::<32>(&m_pub32, s, &seed32, wots_adrs)); },
    ));

    #[cfg(feature = "platform-sha2")]
    {
        let (fixed_sk_sha2, _) = slhdsa::sha2_128f::slh_keygen_internal(&fixed_seed16, &fixed_prf16, &pk_seed16);
        let (fixed_sk_shake, _) = slhdsa::shake_128f::slh_keygen_internal(&fixed_seed16, &fixed_prf16, &pk_seed16);
        let p_sha2 = slhdsa::sha2_128f::params::PARAMS;
        let p_shake = slhdsa::shake_128f::params::PARAMS;
        let mut rng_pre = Rng::new(999);
        let rand_sha2: Vec<[u8; 64]> = (0..64).map(|_| {
            let mut s = [0u8; 16]; let mut p = [0u8; 16];
            rng_pre.fill(&mut s); rng_pre.fill(&mut p);
            slhdsa::sha2_128f::slh_keygen_internal(&s, &p, &pk_seed16).0
        }).collect();
        let rand_shake: Vec<[u8; 64]> = (0..64).map(|_| {
            let mut s = [0u8; 16]; let mut p = [0u8; 16];
            rng_pre.fill(&mut s); rng_pre.fill(&mut p);
            slhdsa::shake_128f::slh_keygen_internal(&s, &p, &pk_seed16).0
        }).collect();

        check(run_dudect(
            "TopTreeCache::new (sha2_128f)",
            "SK.seed (fixed vs random valid SK)",
            1500,
            1,
            113,
            |rng, is_cls0| {
                let mut sk = rand_sha2[(rng.next_u64() as usize) % rand_sha2.len()];
                if is_cls0 { sk = fixed_sk_sha2; }
                sk
            },
            |sk| { black_box(TopTreeCache::<16>::new(HashFamily::Sha2, &p_sha2, sk)); },
        ));

        check(run_dudect(
            "TopTreeCache::new (shake_128f)",
            "SK.seed (fixed vs random valid SK)",
            1500,
            1,
            114,
            |rng, is_cls0| {
                let mut sk = rand_shake[(rng.next_u64() as usize) % rand_shake.len()];
                if is_cls0 { sk = fixed_sk_shake; }
                sk
            },
            |sk| { black_box(TopTreeCache::<16>::new(HashFamily::Shake, &p_shake, sk)); },
        ));

        let fixed512 = [0x5au8; 512];
        for (label, ph) in [("PreHash::Sha512/512B", slhdsa::PreHash::Sha512), ("PreHash::Shake256/512B", slhdsa::PreHash::Shake256)] {
            check(run_dudect(
                label,
                "all 512 input bytes",
                8000,
                64,
                115,
                |rng, is_cls0| {
                    let mut b = [0u8; 512]; rng.fill(&mut b);
                    if is_cls0 { b = fixed512; }
                    b
                },
                |b| { black_box(ph.hash(b)); },
            ));
        }
    }

    check(run_dudect(
        "compat::SigningKey<Sha2_256f> PKCS8 roundtrip",
        "SK bytes (fixed vs random valid key)",
        8000,
        32,
        116,
        |rng, is_cls0| {
            let idx = if is_cls0 { 0 } else { 1 + (rng.next_u64() as usize) % (compat_pool.len() - 1) };
            compat_pool[idx].clone()
        },
        |k| {
            let doc = k.to_pkcs8_der().unwrap();
            let pki = pkcs8::PrivateKeyInfoRef::try_from(doc.as_bytes()).unwrap();
            let k2 = slh_dsa::SigningKey::<slh_dsa::Sha2_256f>::try_from(pki).unwrap();
            black_box(k2);
        },
    ));

    #[cfg(feature = "parallel")]
    {
        check(run_dudect(
            "parallel sha2_128s keygen",
            "SK.seed + SK.prf (fixed vs random)",
            300,
            1,
            117,
            |rng, is_cls0| {
                let mut s = [0u8; 16]; let mut p = [0u8; 16];
                rng.fill(&mut s); rng.fill(&mut p);
                if is_cls0 { s = fixed_seed16; p = fixed_prf16; }
                (s, p)
            },
            |(s, p)| { black_box(slhdsa::sha2_128s::slh_keygen_internal(s, p, &pk_seed16)); },
        ));
        check(run_dudect(
            "parallel shake_128s keygen",
            "SK.seed + SK.prf (fixed vs random)",
            300,
            1,
            118,
            |rng, is_cls0| {
                let mut s = [0u8; 16]; let mut p = [0u8; 16];
                rng.fill(&mut s); rng.fill(&mut p);
                if is_cls0 { s = fixed_seed16; p = fixed_prf16; }
                (s, p)
            },
            |(s, p)| { black_box(slhdsa::shake_128s::slh_keygen_internal(s, p, &pk_seed16)); },
        ));
    }

    if ctl_t <= 4.5 {
        eprintln!("FAIL: positive control did not exceed 4.5 (got {ctl_t:.2})");
        std::process::exit(1);
    }
    if fail_on_flag && flagged > 0 {
        eprintln!("FAIL: {flagged} non-control target(s) exceeded |t| = 4.5");
        std::process::exit(1);
    }
}

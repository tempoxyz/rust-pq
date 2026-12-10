//! SHAKE256 micro-benchmark, 32-byte output. Inputs of at most 135 bytes take
//! exactly one Keccak-f[1600] permutation, so the 64 B, 96 B and 135 B groups
//! measure the single-state permutation (plus padding and squeeze): 64 B and
//! 96 B are the `F` inputs of SLH-DSA-SHAKE at n = 16 and n = 32
//! (PK.seed ‖ ADRS ‖ M). The 1 KiB and 16 KiB groups measure streaming absorption.
//!
//! Build with `--features platform` to bench the crate's runtime-dispatched
//! kernels (entry `verified+platform-sha2`); the default build benches the
//! portable permutation (entry `verified`).
//! `keccak-asm` (x86-64 and AArch64 only) is the CRYPTOGAMS assembly used by reth; its kernel is chosen
//! at compile time (`keccak1600-avx512vl` with `-Ctarget-cpu=native` on AVX-512
//! hosts other than Zen 5, `keccak1600-x86_64` otherwise; override with
//! `SHA3_ASM_SCRIPT`).
use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion, Throughput};
use std::hint::black_box;
use std::time::Duration;

const RATE: usize = 136;

/// SHAKE256 over the CRYPTOGAMS absorb/squeeze entry points.
#[cfg(any(all(target_arch = "x86_64", any(unix, windows)), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos", target_os = "ios", target_os = "windows"))))]
fn keccak_asm_shake256(input: &[u8], out: &mut [u8; 32]) {
    let mut state = [0u64; 25];
    let rem = sha3_asm::sha3_absorb(&mut state, input, RATE);
    let mut block = [0u8; RATE];
    block[..rem].copy_from_slice(&input[input.len() - rem..]);
    block[rem] ^= 0x1f;
    block[RATE - 1] ^= 0x80;
    sha3_asm::sha3_absorb(&mut state, &block, RATE);
    sha3_asm::sha3_squeeze(&mut state, out, RATE);
}

fn benches(c: &mut Criterion) {
    #[cfg(any(all(target_arch = "x86_64", any(unix, windows)), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos", target_os = "ios", target_os = "windows"))))]
    eprintln!("keccak-asm kernel: {}", sha3_asm::IMPL);
    for len in [64usize, 96, 135, 1024, 16384] {
        let m = slhdsa_bench::message(len);
        let mut expected = [0u8; 32];
        slhdsa::shake256::shake256(&m, &mut expected);
        #[cfg(any(all(target_arch = "x86_64", any(unix, windows)), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos", target_os = "ios", target_os = "windows"))))]
        {
            let mut asm = [0u8; 32];
            keccak_asm_shake256(&m, &mut asm);
            assert_eq!(
                asm, expected,
                "keccak-asm SHAKE256 wrapper disagrees at {len} B"
            );
        }

        let mut g = c.benchmark_group(format!("shake256_{len}B"));
        g.throughput(Throughput::Bytes(len as u64))
            .sample_size(50)
            .warm_up_time(Duration::from_millis(500))
            .measurement_time(Duration::from_secs(2));
        g.bench_with_input(BenchmarkId::from_parameter(if cfg!(feature = "platform") { "verified+platform-sha2" } else { "verified" }), &m, |b, m| {
            let mut out = [0u8; 32];
            b.iter(|| {
                slhdsa::shake256::shake256(black_box(m), &mut out);
                black_box(out)
            })
        });
        g.bench_with_input(BenchmarkId::from_parameter("sha3-0.10"), &m, |b, m| {
            use sha3_010::digest::{ExtendableOutput, Update};
            let mut out = [0u8; 32];
            b.iter(|| {
                sha3_010::Shake256::default()
                    .chain(black_box(m))
                    .finalize_xof_into(&mut out);
                black_box(out)
            })
        });
        #[cfg(any(all(target_arch = "x86_64", any(unix, windows)), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos", target_os = "ios", target_os = "windows"))))]
        g.bench_with_input(BenchmarkId::from_parameter("keccak-asm"), &m, |b, m| {
            let mut out = [0u8; 32];
            b.iter(|| {
                keccak_asm_shake256(black_box(m), &mut out);
                black_box(out)
            })
        });
        g.finish();
    }
}

criterion_group!(shake, benches);
criterion_main!(shake);

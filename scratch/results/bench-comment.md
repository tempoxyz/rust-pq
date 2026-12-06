Paired benchmark of this branch at `a365d0f` (the later commit only regenerates translation comments) against #48 (`bddd3d5`), produced by `scripts/ci-bench-x86.py --profile full --base-ref bddd3d5` on a dedicated 6-core Zen 4 box. Every statistically significant change is faster; nothing regressed outside the ±2% band.

## x86_64 Benchmarks (`a365d0f`, profile `full`, 9 paired rounds, 32B msg)

- **Host:** `AMD EPYC 4244P 6-Core Processor` (12 vCPUs, `x86_64`, ISA: `sse2, sse4_1, avx2, sha_ni, avx512f, avx512bw, avx512vl`, `taskset -c 0`: `True`)
- **Toolchain:** `rustc 1.100.1 (20ddd0171 2026-11-25)`
- **Runtime dispatch:** `portable` (features=portable, workers=12); `platform-sha2` (features=hw_sha2+platform_sha2, workers=12); `parallel` (features=hw_sha2+platform_sha2+parallel, workers=12)
- **Comparison:** paired interleaved `head (a365d0f)` vs `base (bddd3d5)` (+-2% noise band, 95% paired bootstrap CI)

### Statistically Significant Changes (95% CI outside +-2%)

| Mode | Set | Op | Base median | Head median | Paired delta (95% CI) |
| --- | --- | --- | ---: | ---: | --- |
| `parallel` | `shake_128f` | `sign_cached_d2` | 2.06 ms | 722.0 us | -65.0% [-65.1%, -64.8%] (FASTER) |
| `parallel` | `shake_192f` | `sign_cached_d2` | 3.05 ms | 1.14 ms | -62.7% [-63.2%, -62.1%] (FASTER) |
| `parallel` | `shake_192f` | `sign_cached` | 3.33 ms | 1.40 ms | -57.6% [-58.7%, -55.6%] (FASTER) |
| `parallel` | `shake_128f` | `sign_cached` | 2.23 ms | 981.7 us | -56.6% [-60.7%, -54.8%] (FASTER) |
| `platform-sha2` | `shake_128f` | `sign_cached` | 9.55 ms | 4.56 ms | -51.7% [-52.5%, -50.8%] (FASTER) |
| `platform-sha2` | `shake_128f` | `sign_cached_d2` | 9.14 ms | 4.38 ms | -51.5% [-52.4%, -50.3%] (FASTER) |
| `platform-sha2` | `shake_192f` | `sign_cached` | 14.81 ms | 7.53 ms | -49.2% [-49.4%, -47.8%] (FASTER) |
| `platform-sha2` | `shake_192f` | `sign_cached_d2` | 14.21 ms | 7.27 ms | -48.8% [-48.9%, -47.1%] (FASTER) |
| `parallel` | `shake_256f` | `sign_cached_d2` | 3.91 ms | 2.14 ms | -45.5% [-45.9%, -43.6%] (FASTER) |
| `parallel` | `shake_256f` | `sign_cached` | 4.20 ms | 2.34 ms | -44.3% [-46.7%, -43.9%] (FASTER) |
| `parallel` | `sha2_128f` | `sign_cached_d2` | 454.9 us | 260.7 us | -41.7% [-44.3%, -30.4%] (FASTER) |
| `parallel` | `sha2_192f` | `sign_cached_d2` | 787.8 us | 485.8 us | -38.5% [-39.4%, -37.1%] (FASTER) |
| `platform-sha2` | `shake_256f` | `sign_cached` | 22.11 ms | 14.85 ms | -32.7% [-33.1%, -32.1%] (FASTER) |
| `platform-sha2` | `shake_256f` | `sign_cached_d2` | 20.96 ms | 14.16 ms | -32.3% [-32.7%, -31.7%] (FASTER) |
| `parallel` | `sha2_192f` | `sign_cached` | 936.1 us | 647.3 us | -30.2% [-33.1%, -23.8%] (FASTER) |
| `parallel` | `sha2_128f` | `sign_cached` | 534.5 us | 377.7 us | -29.6% [-32.1%, -28.6%] (FASTER) |
| `parallel` | `shake_192f` | `keygen` | 116.9 us | 79.6 us | -26.3% [-38.5%, -13.9%] (FASTER) |
| `parallel` | `sha2_256f` | `sign_cached` | 1.44 ms | 1.06 ms | -23.6% [-35.9%, -21.2%] (FASTER) |
| `parallel` | `sha2_256f` | `sign_cached_d2` | 1.15 ms | 881.5 us | -23.5% [-24.0%, -23.0%] (FASTER) |
| `parallel` | `shake_192s` | `sign_cached_d2` | 22.11 ms | 17.94 ms | -18.7% [-19.2%, -17.3%] (FASTER) |
| `parallel` | `shake_192s` | `sign_cached` | 25.14 ms | 20.47 ms | -18.6% [-21.4%, -17.9%] (FASTER) |
| `parallel` | `shake_256s` | `sign_cached_d2` | 19.67 ms | 16.92 ms | -13.9% [-15.5%, -11.7%] (FASTER) |
| `parallel` | `shake_128s` | `sign_cached` | 12.87 ms | 11.57 ms | -10.1% [-11.8%, -7.3%] (FASTER) |
| `platform-sha2` | `sha2_192f` | `sign_cached_d2` | 2.71 ms | 2.45 ms | -9.6% [-10.1%, -9.2%] (FASTER) |
| `platform-sha2` | `sha2_192f` | `sign_cached` | 2.79 ms | 2.53 ms | -9.5% [-10.0%, -9.1%] (FASTER) |
| `platform-sha2` | `sha2_192f` | `sign` | 2.88 ms | 2.61 ms | -9.3% [-9.5%, -9.2%] (FASTER) |
| `parallel` | `shake_256s` | `sign_cached` | 20.54 ms | 18.60 ms | -8.4% [-10.1%, -8.0%] (FASTER) |
| `platform-sha2` | `sha2_256f` | `sign_cached_d2` | 5.06 ms | 4.71 ms | -6.9% [-7.2%, -6.7%] (FASTER) |
| `parallel` | `shake_128s` | `sign_cached_d2` | 10.56 ms | 9.84 ms | -6.8% [-7.1%, -6.5%] (FASTER) |
| `platform-sha2` | `sha2_256f` | `sign` | 5.50 ms | 5.13 ms | -6.7% [-7.0%, -6.1%] (FASTER) |
| `platform-sha2` | `sha2_256f` | `sign_cached` | 5.26 ms | 4.93 ms | -6.3% [-6.6%, -6.1%] (FASTER) |
| `platform-sha2` | `sha2_256s` | `sign_cached_d2` | 46.53 ms | 43.61 ms | -6.3% [-6.8%, -6.0%] (FASTER) |
| `platform-sha2` | `sha2_256s` | `sign` | 53.49 ms | 50.41 ms | -5.9% [-6.2%, -5.4%] (FASTER) |
| `platform-sha2` | `sha2_256s` | `sign_cached` | 49.93 ms | 47.04 ms | -5.8% [-6.3%, -5.6%] (FASTER) |
| `platform-sha2` | `sha2_192s` | `sign_cached_d2` | 45.62 ms | 43.30 ms | -5.1% [-5.5%, -4.3%] (FASTER) |
| `platform-sha2` | `sha2_192s` | `sign_cached` | 50.74 ms | 48.45 ms | -4.4% [-5.0%, -3.9%] (FASTER) |
| `platform-sha2` | `sha2_192s` | `sign` | 55.83 ms | 53.55 ms | -4.0% [-4.2%, -3.7%] (FASTER) |
| `platform-sha2` | `sha2_128f` | `sign_cached_d2` | 1.46 ms | 1.41 ms | -3.0% [-3.1%, -2.5%] (FASTER) |
| `platform-sha2` | `sha2_128f` | `sign_cached` | 1.51 ms | 1.47 ms | -2.6% [-3.0%, -2.5%] (FASTER) |

### Feature-Flag Matrix (median time, MAD%)

| Set | Op | `portable` | `platform-sha2` | `parallel` | `rustcrypto` | `platform` vs `rc` |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `sha2_128s` | `keygen` | 46.76 ms (0.3%) | 3.31 ms (0.9%) | 1.00 ms (3.1%) | 23.20 ms | 7.00x |
| `sha2_128s` | `sign` | 355.10 ms (0.2%) | 25.78 ms (0.0%) | 4.22 ms (0.3%) | 174.67 ms | 6.77x |
| `sha2_128s` | `verify` | 349.7 us (3.8%) | 37.1 us (2.7%) | 37.4 us (2.4%) | 172.2 us | 4.65x |
| `sha2_128f` | `keygen` | 730.3 us (0.5%) | 54.1 us (0.3%) | 23.2 us (10.9%) | 357.9 us | 6.62x |
| `sha2_128f` | `sign` | 17.12 ms (0.3%) | 1.53 ms (0.1%) | 281.3 us (2.3%) | 8.41 ms | 5.50x |
| `sha2_128f` | `verify` | 1.04 ms (1.2%) | 102.0 us (0.8%) | 102.2 us (1.3%) | 508.8 us | 4.99x |
| `sha2_192s` | `keygen` | 72.15 ms (0.1%) | 5.13 ms (0.1%) | 913.6 us (0.7%) | 31.34 ms | 6.11x |
| `sha2_192s` | `sign` | 670.98 ms (0.1%) | 53.55 ms (0.1%) **-4.0%** | 8.64 ms (0.2%) | 323.44 ms | 6.04x |
| `sha2_192s` | `verify` | 561.0 us (1.7%) | 76.1 us (1.0%) | 76.6 us (0.9%) | 277.2 us | 3.64x |
| `sha2_192f` | `keygen` | 1.13 ms (0.1%) | 80.1 us (0.3%) | 35.4 us (10.6%) | 489.3 us | 6.11x |
| `sha2_192f` | `sign` | 29.83 ms (0.0%) | 2.61 ms (0.1%) **-9.3%** | 502.3 us (1.1%) | 13.91 ms | 5.33x |
| `sha2_192f` | `verify` | 1.61 ms (1.1%) | 187.3 us (0.5%) | 188.2 us (0.4%) | 736.4 us | 3.93x |
| `sha2_256s` | `keygen` | 47.66 ms (0.3%) | 3.43 ms (0.2%) | 614.0 us (0.2%) | 21.70 ms | 6.33x |
| `sha2_256s` | `sign` | 596.39 ms (0.2%) | 50.41 ms (0.2%) **-5.9%** | 8.17 ms (0.2%) | 305.74 ms | 6.07x |
| `sha2_256s` | `verify` | 824.7 us (1.8%) | 119.3 us (0.7%) | 119.5 us (1.1%) | 415.8 us | 3.48x |
| `sha2_256f` | `keygen` | 2.97 ms (0.1%) | 213.7 us (0.5%) | 72.2 us (2.2%) | 1.36 ms | 6.39x |
| `sha2_256f` | `sign` | 61.36 ms (0.3%) | 5.13 ms (0.2%) **-6.7%** | 929.9 us (0.2%) | 29.78 ms | 5.80x |
| `sha2_256f` | `verify` | 1.64 ms (1.1%) | 204.2 us (0.4%) | 203.4 us (0.7%) | 792.0 us | 3.88x |
| `shake_128s` | `keygen` | 93.51 ms (0.2%) | 11.75 ms (0.9%) | 1.84 ms (1.3%) | 157.73 ms | 13.42x |
| `shake_128s` | `sign` | 710.79 ms (0.0%) | 89.26 ms (0.1%) | 13.31 ms (0.1%) | 1207.96 ms | 13.53x |
| `shake_128s` | `verify` | 669.8 us (1.9%) | 114.4 us (1.9%) | 115.9 us (1.9%) | 1.13 ms | 9.91x |
| `shake_128f` | `keygen` | 1.46 ms (0.2%) | 185.0 us (1.5%) | 62.4 us (3.7%) | 2.46 ms | 13.31x |
| `shake_128f` | `sign` | 34.16 ms (0.0%) | 4.68 ms (0.7%) | 781.0 us (0.2%) | 57.76 ms | 12.35x |
| `shake_128f` | `verify` | 2.06 ms (1.8%) | 320.9 us (1.3%) | 320.4 us (1.3%) | 3.42 ms | 10.66x |
| `shake_192s` | `keygen` | 139.93 ms (0.6%) | 17.02 ms (0.4%) | 2.84 ms (0.3%) | 231.55 ms | 13.60x |
| `shake_192s` | `sign` | 1265.03 ms (0.1%) | 158.45 ms (0.6%) | 23.00 ms (0.1%) | 2088.37 ms | 13.18x |
| `shake_192s` | `verify` | 1.03 ms (1.2%) | 173.9 us (1.3%) | 175.3 us (1.0%) | 1.69 ms | 9.74x |
| `shake_192f` | `keygen` | 2.19 ms (0.5%) | 267.9 us (0.8%) | 79.6 us (2.9%) **-26.3%** | 3.63 ms | 13.54x |
| `shake_192f` | `sign` | 56.71 ms (0.3%) | 7.67 ms (1.5%) | 1.24 ms (1.9%) | 94.27 ms | 12.29x |
| `shake_192f` | `verify` | 3.02 ms (1.4%) | 470.6 us (1.1%) | 479.9 us (1.2%) | 5.03 ms | 10.68x |
| `shake_256s` | `keygen` | 105.37 ms (0.3%) | 11.45 ms (1.5%) | 1.87 ms (0.1%) | 151.38 ms | 13.23x |
| `shake_256s` | `sign` | 1247.74 ms (0.1%) | 139.63 ms (0.4%) | 20.27 ms (0.2%) | 1810.95 ms | 12.97x |
| `shake_256s` | `verify` | 1.75 ms (0.9%) | 245.1 us (2.0%) | 249.1 us (1.3%) | 2.48 ms | 10.10x |
| `shake_256f` | `keygen` | 6.55 ms (0.5%) | 717.2 us (1.4%) | 183.9 us (1.2%) | 9.48 ms | 13.22x |
| `shake_256f` | `sign` | 132.12 ms (0.2%) | 15.13 ms (0.2%) | 2.34 ms (0.4%) | 191.42 ms | 12.65x |
| `shake_256f` | `verify` | 3.56 ms (0.9%) | 485.0 us (0.8%) | 490.9 us (0.5%) | 5.05 ms | 10.41x |

### Cached Signing (`TopTreeCache`)

| Set | Op | `platform-sha2` | `parallel` |
| --- | --- | ---: | ---: |
| `sha2_128s` | `keygen_cached` | 3.99 ms (0.1%) | 684.2 us (1.3%) |
| `sha2_128s` | `sign_cached` | 22.44 ms (0.0%) | 3.66 ms (0.2%) |
| `sha2_128s` | `sign_cached_d2` | 19.13 ms (0.0%) | 3.12 ms (0.1%) |
| `sha2_128f` | `keygen_cached` | 62.2 us (0.2%) | 62.5 us (0.2%) |
| `sha2_128f` | `sign_cached` | 1.47 ms (0.1%) **-2.6%** | 377.7 us (0.9%) **-29.6%** |
| `sha2_128f` | `sign_cached_d2` | 1.41 ms (0.2%) **-3.0%** | 260.7 us (1.8%) **-41.7%** |
| `sha2_192s` | `keygen_cached` | 6.46 ms (0.1%) | 1.36 ms (0.6%) |
| `sha2_192s` | `sign_cached` | 48.45 ms (0.3%) **-4.4%** | 7.85 ms (0.2%) |
| `sha2_192s` | `sign_cached_d2` | 43.30 ms (0.3%) **-5.1%** | 7.02 ms (0.2%) |
| `sha2_192f` | `keygen_cached` | 101.2 us (0.1%) | 101.2 us (0.1%) |
| `sha2_192f` | `sign_cached` | 2.53 ms (0.1%) **-9.5%** | 647.3 us (4.6%) **-30.2%** |
| `sha2_192f` | `sign_cached_d2` | 2.45 ms (0.1%) **-9.6%** | 485.8 us (1.0%) **-38.5%** |
| `sha2_256s` | `keygen_cached` | 4.42 ms (0.1%) | 983.3 us (4.6%) |
| `sha2_256s` | `sign_cached` | 47.04 ms (0.0%) **-5.8%** | 7.68 ms (0.4%) |
| `sha2_256s` | `sign_cached_d2` | 43.61 ms (0.1%) **-6.3%** | 7.12 ms (0.1%) |
| `sha2_256f` | `keygen_cached` | 276.6 us (0.3%) | 139.4 us (7.5%) |
| `sha2_256f` | `sign_cached` | 4.93 ms (0.1%) **-6.3%** | 1.06 ms (9.0%) **-23.6%** |
| `sha2_256f` | `sign_cached_d2` | 4.71 ms (0.1%) **-6.9%** | 881.5 us (0.4%) **-23.5%** |
| `shake_128s` | `keygen_cached` | 11.73 ms (0.7%) | 3.28 ms (2.1%) |
| `shake_128s` | `sign_cached` | 79.17 ms (0.5%) | 11.57 ms (0.0%) **-10.1%** |
| `shake_128s` | `sign_cached_d2` | 67.41 ms (0.4%) | 9.84 ms (0.1%) **-6.8%** |
| `shake_128f` | `keygen_cached` | 185.2 us (1.1%) | 188.0 us (1.3%) |
| `shake_128f` | `sign_cached` | 4.56 ms (0.6%) **-51.7%** | 981.7 us (1.8%) **-56.6%** |
| `shake_128f` | `sign_cached_d2` | 4.38 ms (0.5%) **-51.5%** | 722.0 us (0.2%) **-65.0%** |
| `shake_192s` | `keygen_cached` | 17.42 ms (1.8%) | 4.74 ms (1.2%) |
| `shake_192s` | `sign_cached` | 157.18 ms (0.3%) | 20.47 ms (0.0%) **-18.6%** |
| `shake_192s` | `sign_cached_d2` | 140.38 ms (0.4%) | 17.94 ms (0.1%) **-18.7%** |
| `shake_192f` | `keygen_cached` | 273.0 us (1.9%) | 272.7 us (1.2%) |
| `shake_192f` | `sign_cached` | 7.53 ms (0.1%) **-49.2%** | 1.40 ms (1.5%) **-57.6%** |
| `shake_192f` | `sign_cached_d2` | 7.27 ms (0.1%) **-48.8%** | 1.14 ms (0.5%) **-62.7%** |
| `shake_256s` | `keygen_cached` | 11.51 ms (1.8%) | 3.23 ms (3.4%) |
| `shake_256s` | `sign_cached` | 135.68 ms (0.9%) | 18.60 ms (0.1%) **-8.4%** |
| `shake_256s` | `sign_cached_d2` | 124.21 ms (0.8%) | 16.92 ms (0.2%) **-13.9%** |
| `shake_256f` | `keygen_cached` | 720.1 us (1.5%) | 559.2 us (1.2%) |
| `shake_256f` | `sign_cached` | 14.85 ms (0.6%) **-32.7%** | 2.34 ms (1.2%) **-44.3%** |
| `shake_256f` | `sign_cached_d2` | 14.16 ms (0.6%) **-32.3%** | 2.14 ms (0.6%) **-45.5%** |


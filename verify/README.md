# slhdsa-verify

SLH-DSA (FIPS 205) signature verification — pure Algorithm 24 (`verify`) on all
targets, plus HashSLH-DSA Algorithm 25 (`hash_slh_verify`,
`hash_slh_verify_prehashed`) on `x86_64` (enabled by `platform-sha2`) — for
all twelve parameter sets (six SHA-2 and six SHAKE), and nothing else.

`#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation on the
verification path.

## Architecture builds

`Cargo.toml` selects the audited `slhdsa` feature set per architecture:

- `x86_64`: `platform-sha2` (SHA-NI, AVX2, AVX-512 kernels + pinned `sha2 = "=0.11.1"` fallback)
- `aarch64`: `hw-sha2` (Armv8 SHA-256 and Armv8.2 SHA-512 instructions)
- other architectures: portable build

## Verification gate

Run `./scripts/check-verify.sh` from the repository root to:

1. Build all Lean proof modules required by `verify/` (SHA-2, SHAKE, and `Prehash.Digest`).
2. Re-translate every reached Rust function and kernel from the current source for
   both `x86_64-unknown-linux-gnu` and `aarch64-unknown-linux-gnu`, and verify
   all theorems depend only on `[propext, Classical.choice, Quot.sound]`.
3. Verify the frozen dependency and trust ledgers in `proof/<target>.txt`.
4. Replay the 3,025 Arm wrapper hardware vectors against `lean-hw/Arm.lean`.
5. Run NIST ACVP `sigVer` vectors and HashSLH-DSA prehash tests across all twelve sets.

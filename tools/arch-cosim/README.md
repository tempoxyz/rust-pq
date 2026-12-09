# Cross-ISA Hardware Intrinsic Cosimulation & Equivalence Proofs (`tools/arch-cosim`)

Validates the Lean 4 formal semantics in `Aeneas.Std.CoreArch` (introduced by
`aeneas-patches/0017`–`0020`) against real compiled Rust code across both
AArch64 and x86-64, and provides machine-checked equivalence theorems.

## Coverage (104 Pure Register Intrinsics)

| Architecture | Extensions | Intrinsics | Lean Module |
| --- | --- | ---: | --- |
| AArch64 | NEON | 34 | `Aeneas.Std.CoreArch.AArch64.Neon` |
| AArch64 | ARMv8 SHA-256 + ARMv8.2 SHA-512 | 8 | `Aeneas.Std.CoreArch.AArch64.Sha2` |
| AArch64 | ARMv8.2 SHA-3 (`EOR3`, `BCAX`, `RAX1`, `XAR`) | 4 | `Aeneas.Std.CoreArch.AArch64.Sha3` |
| x86-64 | SSE2, SSSE3, SSE4.1 | 6 | `Aeneas.Std.CoreArch.X86.Sse` |
| x86-64 | SHA-NI (`SHA256RNDS2`, `SHA256MSG1/2`) | 3 | `Aeneas.Std.CoreArch.X86.ShaNi` |
| x86-64 | AVX, AVX2, AVX-512VL 256-bit | 15 | `Aeneas.Std.CoreArch.X86.Avx2` |
| x86-64 | AVX-512F, AVX-512BW 512-bit (incl. masked ops) | 34 | `Aeneas.Std.CoreArch.X86.Avx512` |

Memory load/store/gather intrinsics remain wrapped behind safe-slice helpers in
the crate so raw pointer aliasing stays outside the core functional proofs.

## Running Cosimulation Locally

```bash
# 1. Fetch Aeneas with patches 0001..0020 (no OCaml build required)
./scripts/setup-aeneas-lean.sh

# 2. Build the Lean 4 oracle and machine-checked equivalence proofs
(cd tools/arch-cosim/lean && lake build Proofs arch_cosim)

# 3. Build the Rust harnesses at both -O0 and -O3
(cd tools/arch-cosim/rust-x86 && cargo build && cargo build --release)
(cd tools/arch-cosim/rust-arm && cargo build --target aarch64-unknown-linux-gnu && cargo build --release --target aarch64-unknown-linux-gnu)

# 4. Run differential cosimulation
python3 tools/arch-cosim/cosim.py \
  --arch both --per-op 512 \
  --lean-bin tools/arch-cosim/lean/.lake/build/bin/arch_cosim \
  --x86-debug tools/arch-cosim/rust-x86/target/debug/arch-cosim-x86 \
  --x86-release tools/arch-cosim/rust-x86/target/release/arch-cosim-x86 \
  --arm-debug tools/arch-cosim/rust-arm/target/aarch64-unknown-linux-gnu/debug/arch-cosim-arm \
  --arm-release tools/arch-cosim/rust-arm/target/aarch64-unknown-linux-gnu/release/arch-cosim-arm \
  --arm-runner "qemu-aarch64 -L /usr/aarch64-linux-gnu -cpu max"
```

## Machine-Checked Equivalence Proofs (`lean/Proofs.lean`)

`tools/arch-cosim/lean/Proofs.lean` proves (with standard Lean kernel axioms
only — `propext`, `Classical.choice`, `Quot.sound` — checked in CI):
- **ARMv8 / ARMv8.2 standalone algebraic identities**: lane-level identities for
  `Aeneas.Std.CoreArch.Raw.AArch64` SHA-512, SHA-256, NEON `vaddq`, and
  `vextq` against the ARM ARM / FIPS 180-4 equations. Direct equivalence against
  the imported `lean-hw/Arm.lean` declarations and all hand-written SIMD
  `FunsExternal.lean` models lives in `lean-hw/CoreArchBridge/`.
- **ARMv8.2 SHA-3 ↔ scalar Keccak-f[1600]**: lane-level specs for `veor3q_u64`,
  `vbcaxq_u64`, `vrax1q_u64`, `vxarq_u64`.
- **AVX-512 `VPTERNLOG` identities**: `0x96` (XOR3), `0xca` (SHA Ch),
  `0xe8` (SHA Maj), `0xd2` (Keccak Chi).
- **x86-64 SHA-NI ↔ FIPS 180-4 & cross-ISA ARM ↔ x86 equivalence**:
  `mm_sha256rnds2_epu32` matches 2 scalar FIPS 180-4 rounds,
  `mm_sha256msg1_epu32 = vsha256su0q_u32`, and 2 × `mm_sha256rnds2_epu32`
  matches `vsha256hq_u32` / `vsha256h2q_u32`.

## Proofs Against the Official Arm Sail Model (`sail/`)

`sail/` proves all 46 `Raw.AArch64` intrinsics (SHA-256, SHA-512, SHA-3, the NEON
logical/add, shift, permute and lane-move instructions, and the register views) equal to the
Lean translation of the official Arm Sail Armv9.4-A model. Run `./scripts/check-arm-sail.sh`; see `sail/README.md` for the
per-instruction status and trust base.

## Formal ISA Model Grounding Boundary

- **AArch64 (`google-deepmind/code-verification`, `arm64-semantics`)**:
  Models AArch64 NEON, SHA-256, SHA-512, and SHA-3 instructions and validates
  against Sail Armv9.4-A and Unicorn (used for post-`rustc` ELF verification in
  PR #18). Our `Aeneas.Std.CoreArch.Raw.AArch64` definitions mirror the same
  little-endian `BitVec 128` register semantics so each intrinsic can be
  discharged against `Arm64.execInst`.
- **x86-64 (`intrinsic-technologies/lean-x86`, `v0.0.4`)**:
  Targets Lean `v4.36.0` with Intel SDM/XED translation and EVEX/VEX prefix
  decoders, currently covering `x86-64-v1` (scalar + SSE/SSE2). SSE2
  intrinsics (`_mm_set_epi32`, `_mm_add_epi32`, `_mm_shuffle_epi32`) align
  with `lean-x86`, while SSSE3/SSE4.1/SHA-NI/AVX2/AVX-512 instructions are
  validated by `tools/arch-cosim` until upstream Intel SDM instruction pages
  land.

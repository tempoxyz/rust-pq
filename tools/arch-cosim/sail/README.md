# AArch64 instruction models vs. the official Arm Sail model (`tools/arch-cosim/sail`)

Proves the hand-written AArch64 instruction models in
`Aeneas.Std.CoreArch.Raw.AArch64` equal to the official Arm architecture semantics: the
Sail Armv9.4-A model (`rems-project/sail-arm` @ `329d5009`), translated to Lean 4 by the Sail Lean
backend (`sail` @ `e9e7eb31`, Sail 0.20.3) and run against `lean-sail` v10. The proofs are
kernel-checked Lean, with no `sorry` and no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.

Each theorem states that, for all register numbers, the Sail `execute` function of the instruction
equals: check Advanced SIMD is enabled, read the source registers with `V_read`, apply the Aeneas
model, write the result with `V_set`.

## Status

| Intrinsic | Instruction | Theorem (`ArmSailProofs.`) | Status |
| --- | --- | --- | --- |
| `vsha512hq_u64` | `SHA512H` | `sha512h_eq` | proved |
| `vsha512h2q_u64` | `SHA512H2` | `sha512h2_eq` | proved |
| `vsha512su0q_u64` | `SHA512SU0` | `sha512su0_eq` | proved |
| `vsha512su1q_u64` | `SHA512SU1` | `sha512su1_eq` | proved |
| `vsha256hq_u32` | `SHA256H` | `sha256h_eq` | proved |
| `vsha256h2q_u32` | `SHA256H2` | `sha256h2_eq` | proved |
| `vsha256su0q_u32` | `SHA256SU0` | `sched0_eq` | proved |
| `vsha256su1q_u32` | `SHA256SU1` | `sched1_eq` | proved |
| `veor3q_u64` | `EOR3` | `eor3_eq` | proved |
| `vbcaxq_u64` | `BCAX` | `bcax_eq` | proved |
| `vrax1q_u64` | `RAX1` | `rax1_eq` | proved |
| `vxarq_u64` | `XAR` | `xar_eq` | proved |
| `vandq_u32` | `AND` (vector) | `and_eq` | proved |
| `vorrq_u32` | `ORR` (vector) | `orr_eq` | proved |
| `vbicq_u64` | `BIC` (vector) | `bic_eq` | proved |
| `veorq_u64` | `EOR` (vector) | `eor_eq` | proved |
| `vaddq_u32` | `ADD` (vector, 4S) | `add4s_eq` | proved |
| `vaddq_u64` | `ADD` (vector, 2D) | `add2d_eq` | proved |
| `vextq_u16/u32/u64` | `EXT` | — | open; cosim-tested |
| `vrev32q_u8/u16`, `vrev64q_u8` | `REV32`, `REV64` | — | open; cosim-tested |
| `vshlq_n_u32/u64`, `vshrq_n_u32`, `vsriq_n_u64` | `SHL`, `USHR`, `SRI` | — | open; cosim-tested |
| `vdup_n_u8/u64`, `vdupq_n_u32/u64` | `DUP` (general) | — | open; cosim-tested |
| `vsetq_lane_u16/u32`, `vgetq_lane_u64` | `INS`, `UMOV` | — | open; cosim-tested |
| `vcreate_u64`, `vcombine_u8/u64`, `vget_low_u8`, 7 × `vreinterpretq_*` | register moves / no instruction | — | open; cosim-tested |

18 of the 46 `Raw.AArch64` intrinsics are proved against Sail; the other 28 are covered only by
the differential cosimulation in `../README.md` (QEMU `-cpu max`). Their Sail `execute`
functions are already in the generated model, so they can be added the same way.

x86-64 is testing only. There is no official Sail (or other machine-readable vendor) x86 model
with SHA-NI or AVX-512: ACL2 `x86isa` covers none of the 7 SHA instructions and none of the
AVX-512 instructions, and `lean-x86` covers `x86-64-v1` (SSE2) only. The 79 x86 intrinsics are
checked by `../cosim.py` on real hardware (Xeon Platinum 8488C, `-O0` and `-O3`: seeds 12345, 1, 2
and 3 at `--per-op 20000`, about 1.18M vectors, 0 mismatches), plus exhaustive SHA-NI
corner-value products.

## Trust base and limits

- The Sail model is sliced to the instructions above with Sail's `:slice` (`gen/slice.isail`) and
  `gen/fixslice.py` makes small mechanical edits so the slice type-checks in Lean
  (`gen/ArmExtras.lean` supplies the few primitives the slice leaves undefined). These steps and
  the Sail Lean backend are trusted.
- `lean-sail` v10 is built with Lean v4.36.0 (the toolchain of the Aeneas library) instead of its
  pinned v4.34.1.
- `V_read`, `V_set`, `CheckFPAdvSIMDEnabled` and `CheckFPAdvSIMDEnabled64` are kept as the Sail definitions on both sides
  of each theorem; exception-level, trap and FP-enable behaviour is not modelled beyond them.
- Decoding is not covered: each theorem fixes the decoded operands (`datasize`, `esize`,
  `part1`, `invert`, `op`) to the form rust-pq emits. Instruction encoding and the compiler's
  instruction selection are covered only by the cosimulation.

## Running

```bash
./scripts/setup-aeneas-lean.sh    # once
./scripts/check-arm-sail.sh
```

The gate checks the generated model against `gen/SHA256SUMS`, rejects `sorry`/`admit`/
`native_decide`/`bv_decide`/`axiom`/`opaque`/`extern` in the proofs, builds them, checks
`#print axioms` for every theorem above, and runs `scripts/axiom-sweep.sh` over all of
`ArmSailProofs`.

To regenerate the model (needs an `opam` build of Sail at `e9e7eb31` and a checkout of
`sail-arm` at `329d5009`; see the header of `gen/gen.sh`):

```bash
SAIL_ARM=/path/to/sail-arm SAIL=/path/to/sail tools/arch-cosim/sail/gen/gen.sh
```

The output is byte-identical to the committed `ArmSailSimd/` files.

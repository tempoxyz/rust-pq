# One-step agreement with the Sail Arm model

[Bridge.all_sites](bridge/Bridge/Proofs.lean) supplies a Lean theorem for
every row of [the pinned instruction inventory](bridge/Bridge/Words.lean).
It covers all **235 sites / 202 distinct words** from entry through RET of
`rpq_compress_portable` and `schedule`. The inventory is taken from the
file-backed RX segment, not filtered by whether the hand decoder recognizes
the word. [Agreement.lean](../../Harness/Sha2/Portable/Agreement.lean)
checks that the hand proof fetches precisely those words and that the
primary proof's arrays and K table match.

## What changed

| Inventory | Proved against Sail | Differential only | Not decoded |
| --- | --- | --- | --- |
| Previous standalone disassembly (268 sites, 233 distinct) | 117 integer/EXTR/ADRP + 25 branches = 142 | 81 memory, 3 REV, 1 MOVI | 2 MOVZ, 1 SBFM/SXTW, 3 tail branches |
| Shared harness success paths (235 sites, 202 distinct) | 99 integer/EXTR/ADRP + 22 branches + 2 REV + 1 MOVI + 78 memory = 202 | None of these instructions | None |

This is a change of binary and scope, **not** 60 new proofs over an
unchanged disassembly. The old helpers, cold panic paths, six previously
unsupported words and the rest of the harness aren't claimed by these
per-word theorems. The length precondition excludes both taken panic
branches. Hardware behavior and the negative SP-fault cases remain empirical.

| Relation | Distinct words in the new image | What it relates |
| --- | --- | --- |
| [`StepSim`](bridge/Bridge/Rel.lean) | ADD/SUB immediate 30, register 25, logical register 39, EXTR 4, ADRP 1, REV32 2 | X0–X30, SP_EL0, PC and NZCV at EL0. Both memories and the hand Q file are unchanged. [Reverse](bridge/Bridge/Reverse.lean) proves the Sail byte-insertion result. |
| [`StepSimC`](bridge/Bridge/Branch.lean) | B.cond 20, BL 1, RET X30 1 | Also assumes and preserves `Cfg`: feature vector, SCR_EL3, TCR_EL1, PSTATE.nRW. Checks all flag combinations, both branch directions, link register and targets. |
| [`StepSimV`](bridge/Bridge/Movi.lean) | MOVI 2D 1 | Also assumes and preserves [`FPEnv`](bridge/Bridge/FP.lean) and [`QRel`](bridge/Bridge/Vector.lean), relating the low 128 bits of all 32 Z registers. No assumption about higher SVE lanes. |
| [`Mem.StepSimM`](bridge/Bridge/Memory/Simulation.lean) | LDP 17, STP 22, LDR immediate 17, STR immediate 18, LDR register 4 | Also relates all Q registers, the data-access configuration and the entire finite byte map. The hand model must actually decode the given opcode. |

Each theorem runs the Sail `bridge_step` **from the raw word**: the top-level
`__DecodeA64`, its group decoder, the selected `decode_*` and the actual
`execute_*`. For memory, [certify](bridge/Bridge/Memory/Simulation.lean)
combines those decoder facts with the [immediate/register](bridge/Bridge/Memory/Immediate.lean),
[GPR pair](bridge/Bridge/Memory/Pair.lean) and [SIMD pair](bridge/Bridge/Memory/PairV.lean)
executors. The proof follows the enabled-feature checks and flat translation
through [physical memory](bridge/Bridge/Memory/Physical.lean) to
[lean-sail's byte map](bridge/Bridge/Memory/Bytes.lean).

[Window](bridge/Bridge/Memory/Ram.lean) requires the accessed span to be
present, below `2^56`, and outside the GIC and UART pages. SP must be
16-aligned when it is the addressing base. Word loads/stores and Q stores
include unaligned data; every doubleword and Q load in this inventory is
SP-relative with an aligned offset. `Coherent` relates each mapped byte to
the total hand memory, preserves the original domain and keeps out-of-range
entries intact. The per-class hypotheses differ. `all_sites` is **not**
a theorem that the whole program runs in Sail, nor a direct refinement
proof between Sail and arm64-semantics.

## Trusted boundary

- Arm's [Sail v9.4-A sources](https://github.com/rems-project/sail-arm/tree/329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8/arm-v9.4-a),
  the Sail 0.20.3 Lean backend and the checked-in [translation](gen/lean/Armv9Bridge)
  are part of the trust base. This is a slice, not an unmodified full system.
  [filter_decode.py](sail/filter_decode.py) keeps [27 decoder clauses](sail/keep_decode.txt);
  unrelated leaves become unallocated. The [21 cuts](sail/cuts.txt) throw
  rather than returning invented results. No successful proof step reaches a cut.
- [bridge_step](sail/bridge.sail) resets SEE and the branch flag, decodes and
  executes the supplied opcode, and advances PC on fall-through. It omits
  fetch, interrupts, debug/PMU events, exception delivery and BTYPE/BTI
  bookkeeping. [Flat translation](sail/flat_translate.sail) maps VA[55:0]
  to untagged Normal, write-back, inner-shareable, non-secure RAM. No claim
  about page tables, tags, caches, exclusive monitors or concurrency.
- [Sim.lean](bridge/Bridge/Sim.lean) configures AArch64 EL0/SP_EL0, little
  endian, SCTLR_EL1.A off and SA0 on, TBI off, FP/AdvSIMD enabled, and the
  AA64EL0–3/EL0–3 features. [ConfigCheck](bridge/Bridge/ConfigCheck.lean)
  checks the system fields used by the proof relations before testing.
- [lean-sail](https://github.com/rems-project/lean-sail/tree/e4745c82fe329f162700020dcd31da6b342473b9)
  provides sequential state and byte memory with its deterministic choice
  source. The sole local runtime edit rejects a missing default arm in
  `match_bv` instead of invoking a bit-vector decision tactic. No translated
  instruction uses that fallback. [BridgeExtras](sail/BridgeExtras.lean)
  implements the extra emulator hooks on this byte map; tag access throws.
  The bridge reads [the same hand model](../RpqBinary/Model.lean) directly,
  compiled here by Lean 4.34.1.

## Rebuild and test

From the repository root run `scripts/check-binary-sail.sh`. It checks the
pinned inventory, runs [DumpDecode](bridge/DumpDecode.lean), regenerates and
compares all [proofs](bridge/Bridge/Proofs) and [headline checks](bridge/Axioms.lean),
then builds, scans and checks every declaration and all 202 per-word theorems
plus `all_sites`. The default command uses the committed Sail translation;
it does not need an installed Sail compiler.

The differential suite runs 200 states/word by default (40,400 runs). It
checks registers, flags, vectors, PC and touched memory; missing bytes are
filled lazily and the instruction is retried. A hand fault is accepted only
for a misaligned SP base with the matching Sail SP-alignment exception cut.
The low-bit mutation test catches all 195 still-decodable mutants; seven
other mutations are rejected by the decoder. `STATES`, `SEED` and `MUTANTS`
control these tests. For example:

```sh
STATES=2000 SEED=12345 scripts/check-binary-sail.sh
python3 -I -B lean-bin/Cosim/run.py  # also run the actual words on Linux arm64
```

The native suite prepopulates the entire RAM arena, rejects out-of-arena
accesses and checks all sites, including repeated words. See the
[primary README](../../README.md) for the runner calibration, negative
controls and loader assumptions.

### Reproduce the translation itself

Use the exact [Sail source commit](https://github.com/rems-project/sail/commit/e9e7eb3180b84176272905fc5afa00f7efdd901d)
with its Lean backend, bundled Sail library and Z3 on PATH. The version
string `0.20.3` alone is insufficient: the prebuilt release uses a
different commit and library. Check out [sail-arm](https://github.com/rems-project/sail-arm/commit/329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8)
at the pinned commit and run from the repository root:

```sh
SAIL_ARM=/path/to/sail-arm REGEN=1 scripts/check-binary-sail.sh
```

[gen.sh](sail/gen.sh) uses `sail` on PATH (or the `sail` opam switch)
and runs the slice and Lean translation in a temporary directory.
[compare_model.py](sail/compare_model.py) compares the complete generated
file inventory and contents, rebasing only the two checkout-dependent
prefixes in Sail include locations and assertion messages. It does not
overwrite the model being checked. Sail uses Z3 when type-checking its
source; the Lean proofs do not use an SMT solver or a bit-blasting tactic.

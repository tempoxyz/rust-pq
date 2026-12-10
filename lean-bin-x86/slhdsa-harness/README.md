# x86-64 binary proofs: freestanding SLH-DSA harness

A reproducibly built, freestanding static x86-64 ELF around the repository's `slhdsa` crate
(no libc or std: `_start`, three syscalls, a bump allocator and byte-loop
`memcpy`/`memset`/`memcmp`), tested live against NIST ACVP vectors, with Lean proofs over the
Janus x86-64 semantics that its SHAKE256 core (the Keccak permutation and the sponge's
pad/permute/squeeze `finish`) and its comparison routines compute their specifications.

## Fixture

- `fixture/` links `../../../rust` (the `slhdsa` crate, default features), built by `build.sh` with
  rustc 1.99.0 (pinned in `compiler.txt`), `-C target-cpu=x86-64 -C target-feature=-avx,-avx2`,
  static non-PIE, fat LTO, no build id, remapped paths.
- Load-image sha256 (allocated sections) `28c8f617ebac568aa9efa4ab201d49077952801d2eeff28323c04befad97032a`; per-function hashes and
  addresses in `fixture.json`:

| function | address | bytes | instructions |
|---|---|---|---|
| `slhdsa::shake256::permute` | 0x21a3c0 | 1382 | 348 |
| `slhdsa::shake256::Sponge::finish` | 0x21a930 | 162 | 50 |
| `bcmp` | 0x205960 | 45 | 16 |
| `memcmp` (tail jump to `bcmp`) | 0x226d98 | 5 | 1 |

`memcpy` and `memset` are loaded into the Lean `program` (generated from the ELF) but have no
proofs here.

## Lean development (`HarnessX86/`)

- `Code.lean`: generated from the ELF by `gen/emit_lean.py` (code of every function above and
  `.rodata`'s round-constant table).
- `Spec.lean`: verbatim copies of `lean/Spec/Shake256.lean` (Keccak-f[1600], `feed`,
  `finalize`, `squeeze`, `Spec.shake256`) and the lines needed from `lean/Spec/Sha256.lean`.
- `Expr.lean`, `Machine.lean`, `Segments.lean`, `Sound.lean`: a symbolic executor over a 64-bit
  expression language, kernel-checked segment by segment (`decide +kernel`), and its soundness
  against Janus `Program.run`.
- `Main.lean`: **`permute_correct`** — from `rip = permute`, a 248-byte frame and a disjoint
  200-byte buffer at RDI, the program returns to its return address with the buffer equal to
  `Spec.Keccak.permute` of its old contents, RSP + 8, callee-saved registers preserved and no
  memory outside the frame and buffer changed. `Example.lean`: **`permute_nonvacuous`**.
- `Memcmp.lean`: **`bcmp_correct`**, **`memcmp_correct`** — the 32-bit result has the sign of the
  lexicographic comparison of the n bytes at RDI and RSI, memory untouched.
  `MemcmpExample.lean`: **`memcmp_nonvacuous`** ("abc" < "abd").
- `Finish.lean`: **`permute_summary`**, `permute_correct` restated as a Janus `Summary` callee contract
  (`PermPre`/`PermPost`), and `FinPre`, the precondition of `finish`.
- `FinishProof.lean`: **`sponge_finish_correct`** — from `rip = finish`, the sponge (25 lanes plus
  absorb position < 200) at RDI, an n-byte output buffer at RSI/RDX and a 296-byte stack window,
  all disjoint, the code returns with the n output bytes equal to
  `Spec.Keccak.squeeze (Spec.Keccak.finalize (lanes, pos)) 0 n`, RSP + 8, callee-saved registers
  preserved and only the frame, sponge and buffer changed. Both `call permute` sites (after
  padding, and at every 136-byte block boundary in the squeeze loop) are discharged with
  `ReachesRet.call permute_summary`; the permutation is not re-executed.
  **`sponge_finish_shake256`**: if the sponge holds `msg.foldl feed initial`, the output is
  `Spec.shake256 msg n`.
- `FinishExample.lean`: **`sponge_finish_nonvacuous`** (a concrete state meeting every hypothesis,
  writing SHAKE256("", 32)), **`shake256_empty_kat`** (the spec equals the FIPS 202 known answer
  `46b9dd2b…6ed5762f`) and **`sponge_finish_kat`** (so the compiled code writes it).

Axioms of every headline theorem: `propext`, `Quot.sound`, `Classical.choice` (the last from core
`simp` lemmas). No `sorry`, `admit`, `native_decide`, `bv_decide`, `axiom`, `implemented_by` or
`extern`.

## Checking

    python3 -I check.py [--skip-build] [--skip-negative]

Fail-closed; exit 0 only if every step passes: builds the ELF twice in separate target
directories and requires identical bytes matching `fixture.json`; regenerates `Code.lean` and
requires it unchanged; checks the `Spec.lean` copies against the repository files; runs the ELF
live (`gen/live_test.py`: ACVP keyGen/sigGen/sigVer for SLH-DSA-SHAKE-128s/f and SHA2-128s/f, plus a
keygen → sign → verify round trip with tampered signature/message/context rejected); builds the
Lean project (every `HarnessX86/*.lean` imported) and audits the headline theorems' axioms; scans
for forbidden constructs; and runs negative controls (flipped `permute`, `bcmp` and `finish` code
bytes, a flipped `.rodata` byte and a changed spec rotation must each break the build).

## Trust base

Lean 4 v4.34.1 kernel; the Janus x86-64 instruction semantics and memory model (`.lake/packages/janus`);
`gen/elfinfo.py`/`gen/emit_lean.py` extracting bytes from the ELF (cross-checked by hashes); the
Lean specification in `lean/Spec/Shake256.lean` (cross-checked by the FIPS 202 known answer and the
live ACVP run); and the modelling assumptions in the preconditions (mapped, disjoint regions; a
return address below 2^47).

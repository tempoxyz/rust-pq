# Independent AArch64 SHA-256 proof

[RpqBinary.compress_portable_correct](RpqBinary/Compress.lean) starts at
`0x234638` in the [same harness](../bin/slhdsa-harness.elf) as the
[arm64-semantics proof](../Harness/Sha2/Portable/Compress.lean). It executes
3,176 instructions, including the 951-step [schedule call](RpqBinary/Sched.lean)
and the return to the original X30. It uses [the repository's SHA-256
specification](../../lean/Spec/Sha256.lean) directly.

The caller provides the state at X0, the 64-byte block at X1 + X3 with
`X3 + 64 ≤ X2` (natural arithmetic), the little-endian bytes of K at
`0x234ab8`, SP aligned to 16 and a 592-byte non-wrapping stack below SP
disjoint from those regions and the 32-byte result at X8. The postcondition
gives the exact eight output words, the return PC, SP and X19–X30,
and unchanged memory outside the result and scratch stack. No vector
preservation assertion is made here; the [primary ABI contract](../README.md)
also covers D8–D15.

## What is independent

- [Model.lean](RpqBinary/Model.lean) defines its own raw decoder, register
  and byte semantics and execution. Unsupported encodings stop. Fetch is
  separate from flat, little-endian data memory. SP alignment is enforced;
  ordinary data accesses need not be aligned.
- [Program.lean](RpqBinary/Program.lean) contains the link-time instruction
  arrays, constants and 235 kernel-checked fetch/decode facts. The
  [generator](../../scripts/binary-compress/gen.py) takes the shared ELF
  manifest, never a second executable. Neither proof assumes a disassembler
  decodes correctly. The loader is assumed to map these bytes with bias zero.
- [Exec.lean](RpqBinary/Exec.lean), [Schedule.lean](RpqBinary/Schedule.lean),
  [Round.lean](RpqBinary/Round.lean) and [CompressParts.lean](RpqBinary/CompressParts.lean)
  prove the instruction trace. `kRead` proves that loading bytes from the
  pinned table gives `Spec.SHA256.K`. [Agreement.lean](../Harness/Sha2/Portable/Agreement.lean)
  checks equality of all code and data inventories with the primary proof.
- [Sail](sail/README.md) compares this decoder and executor to an independent
  Sail ARM slice on all 202 distinct opcodes. The hardware check additionally
  replays every site in arm64-semantics. None of these tests is assumed by
  the hand-model theorem.

This is a separate Lake package because the existing proof uses Lean 4.36.0,
the primary library 4.35.0 and Sail 4.34.1. The bridge compiles the same
`Model.lean` via a source path; it has no second decoder copy. Run
`scripts/check-binary-compress.sh` from the repository root to regenerate
and compare the program, compile every module, scan sources and verify all
declarations and the [three named results](Audit.lean).

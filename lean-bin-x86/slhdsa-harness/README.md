# x86-64 binary proofs: freestanding SLH-DSA harness

For **each of the six SHAKE parameter sets**, two operations of the pinned
x86-64 program are proved from the ELF entry through exit 0:

- [Key generation](HarnessX86/Keygen.lean) writes exactly the FIPS 205
  secret key followed by the public key for every correctly sized seed triple.
- [Verification](HarnessX86/Verify.lean) writes exactly one byte: 1 if
  `Spec.slhVerify` accepts, 0 otherwise. This holds for arbitrary public
  keys and signatures of the specified lengths, contexts of 0–255 bytes
  and messages fitting the input bound. No assumption says a signature
  is valid or was produced by this implementation.

The twelve statements instantiate `KeygenCorrect` and
[`VerifyCorrect`](HarnessX86/VElf.lean) with selectors 6–11. They conclude
`Process.ElfCorrect`: for every valid initial register/stack state and input,
there is a finite execution in the Janus + Linux model with that entire
output and status. No contract about a cryptographic callee is left as a
hypothesis. A request, including framing, must be strictly under 1 MiB.

| Whole process: successful requests | Keygen | Sign | Verify |
| --- | --- | --- | --- |
| SHAKE-128s/f, 192s/f, 256s/f | 6/6 | 0/6 | 6/6 |
| SHA2-128s/f, 192s/f, 256s/f | 0/6 | 0/6 | 0/6 |

Other successful operations are not claimed proved. Empty and one-byte inputs,
full input buffers, and unknown selectors have separate rejection proofs. Primitive
proofs and native tests do not increase the table counts.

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
| `bcmp` | 0x205960 | 45 | 15 |
| `memcmp` (tail jump to `bcmp`) | 0x226d98 | 5 | 1 |

The [memcpy proof](HarnessX86/Memcpy.lean) covers arbitrary disjoint
mapped slices, including zero and the unrolled loop's one- to three-byte
tails. The [allocator](HarnessX86/ArenaRun.lean) and [vector](HarnessX86/VectorRun.lean)
proofs cover initial allocation and relocation inside the 16 MiB arena,
including four-byte alignment, the actual indirect copy through the GOT,
and the new capacity and pointer. They require the old allocation to fit
and sufficient space for the new one. They do not assume anything about
the new buffer's prior contents.

[Context.correct](HarnessX86/WithContext.lean) proves the common context
wrapper's two prefix bytes and both concatenations. Either slice can be
empty. The proof follows the capacity tests, reallocation and final header
move, and bounds the consumed arena space. The [H_msg proof](HarnessX86/HMsg.lean)
covers SHAKE-128, -192 and -256 with any nonempty, mapped message and space
for a positive-length output. It follows every rate crossing, the indirect
[zero fill](HarnessX86/Memset.lean) and copy, and the call to the linked
squeeze routine. The context wrapper always produces at least two bytes.

The [WOTS+ digit proof](HarnessX86/Digits.lean) covers each of the three
linked routines shared by the SHA-2 and SHAKE families. The returned vector
contains exactly the FIPS 205 message digits and three checksum digits. This
includes 32-bit word-vector growth, the paired checksum loop, and both
branches of the final reservation.

The [XMSS recovery proof](HarnessX86/RProof.lean) covers the three linked
SHAKE implementations of Algorithm 11. It starts at the function entry with
an arbitrary signature of the right length, proves the inline WOTS+ recovery
and both branches of every authentication-path step, and ends after return
with exactly `Spec.xmssPkFromSig` in the destination. The [three instances](HarnessX86/RLatch.lean)
include the allocator calls and the instructions that store the result.
This theorem does not assume a valid signature or a successful comparison.

The [base conversion proof](HarnessX86/BLoop.lean) covers the twelve
[inline instances](HarnessX86/BaseB.lean) of Algorithm 4 used to extract
FORS indices in both hash families, for signing and recovery. It proves
the exact digits and accounts for vector growth. The [FORS recovery
proof](HarnessX86/FRecover.lean) covers the three SHAKE implementations
of Algorithm 17 through return: it hashes each revealed secret, follows
the index bits to order siblings, and streams the roots into the final
hash. The digest and signature bytes are arbitrary within the size bounds.
The [verifier](HarnessX86/VProof.lean) composes these with context
framing, digest extraction, the [hypertree loop](HarnessX86/VHypertree.lean)
and both compiled root comparisons. The [process proof](HarnessX86/VElf.lean)
connects those results to the actual jump table, parameter records, input
slices, one-byte write and exit.

The [FORS signer](HarnessX86/SignForest.lean) proves the inlined
Algorithm 16 for all three SHAKE widths, starting at the digit conversion.
For each index it derives the selected secret, computes every sibling with
the [recursive node routine](HarnessX86/Nodes.lean), and appends the exact
bytes to a [growable buffer](HarnessX86/AComplete.lean). It then proves
Algorithm 17 runs on that same buffer, leaving both the signature bytes
and the recovered key available to the hypertree signer.

The [WOTS+ signer](HarnessX86/SignWots.lean) follows the digit computation
and all variable-length chains, including the zero-step branch. The
[XMSS signer](HarnessX86/SignXmss.lean) proves Algorithm 10 by transferring
that vector header, computing the sibling at each height, and appending
the nodes in order. Its frame preserves the inputs the next layer needs.

The [hypertree loop](HarnessX86/SignHt.lean) proves Algorithm 12,
including each change of tree and leaf and the last layer, which does
not reconstruct a new root. The [signature assembly](HarnessX86/Serialize.lean)
covers all six linked copies of the code that concatenates the randomizer,
FORS and hypertree signatures, including reallocations. The [SHAKE signer
body](HarnessX86/SignBody.lean) composes the steps from the digest's
FORS indices through the return of the signature vector. This alone does
not establish signing from process entry.

## Lean development (`HarnessX86/`)

- `Code.lean`: generated from the ELF by `gen/emit_lean.py` (code of every function above and
  `.rodata`'s round-constant table).
- `Spec.lean`: imports `Spec.Keys` from the existing `lean/Spec/` library through
  Lake's `srcDir`. In particular, the statement uses the repository definition of
  `Spec.slhKeygenInternal` (Algorithm 18) and its actual hash functions.
- `Image.lean`, `Process.lean`, `Start.lean`, `Dispatch.lean`, `Tables.lean` and `Input.lean`:
  the entry point, four validated PT_LOADs, complete linked text, Linux transitions,
  read/EOF loop, indirect jump table, loader-derived memory, initial stack and constants.
- `SeedProof.lean`, `HashProof.lean`, `RateProof.lean`, `Wots.lean` and `Xmss.lean`:
  SHAKE address encoding and absorption, WOTS+ chains, including rate crossings,
  plus induction on the subtree height for both recursive calls of Algorithm 9.
- `KRoot.lean`, `KPack.lean`, `Keygen.lean`, `Write.lean` and `Stdout.lean`:
  the set-specific wrappers, construction of both keys, linked write loop and exit.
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
directories and requires identical bytes matching `fixture.json`; regenerates `Code.lean`
and `Image.lean` and requires them unchanged; and checks the shared spec import.
[The image test](gen/check_image.lean) compares the load bytes and uses Janus
to decode the complete 141,485-byte RX partition (29,713 instructions). This
is a regression check on the representation, not a proof of every path.

[The live test](gen/live_test.py) exercises all twelve sets. It runs every
keyGen vector and every encodable pure external sigGen and sigVer vector,
then checks round trips, tampering and framing errors. The fixed-width wire
format cannot express a signature with a different length while preserving
the following context and message. Those vectors are reported separately;
a parser error never counts as a signature rejection.

The Lean check imports every module, reports the named results, sweeps all
harness declarations and scans for forbidden constructs. Each negative
control first builds its unchanged target in the same scratch directory,
then requires a diagnostic in the intended proof module after a changed
`permute`, `bcmp` or `finish` byte, round constant or spec rotation.

## Trust base

The Lean 4 v4.34.1 kernel, pinned Janus instruction and memory semantics, and
the repository specifications are trusted. The Python extraction (`gen/elfinfo.py`,
`gen/emit_lean.py`, `gen/emit_image.py`) binds the formal program to the linked bytes.
The loader checks the ELF header and program headers and supplies the memory mapping,
including zero-fill, read-only GOT after RELRO, and a writable 256 KiB stack window.
The section-directory offset is a parameter, not part of instruction dispatch.
The initial stack pointer is 16-byte aligned, above the image and below 2^47;
`boot_valid` provides a witness.

`Runs` models a static, single-threaded process with the ABI direction flag clear.
Ordinary intervals are Janus `Program.Steps`; only decoded syscalls may transfer to
the Linux rules. They assume a finite blocking input stream, full available reads,
successful full writes and exit, allowing arbitrary RCX/R11/flags clobbers on return.
This is not a proof about short writes, asynchronous interference, the Linux kernel,
compiler correctness, constant time, unforgeability, or other builds.

# AArch64 machine-code verification

**[One theorem](Harness/Main/All.lean) covers all 36 SLH-DSA operations:**
key generation, signing and verification for each of the twelve FIPS 205
parameter sets. It starts at the ELF loader and ends at exact stdout and
normal exit 0. This is a proof for the pinned AArch64 binary and the
[specified inputs](#slh-dsa-and-keccak-coverage), not a comparison on test vectors.

**One SHA-256 block, two independent proofs, one executable.** Given a valid
entry state, the outlined compression routine in [slhdsa-harness.elf](bin/slhdsa-harness.elf)
calls its linked schedule routine, computes [`Spec.SHA256.compress`](../lean/Spec/Sha256.lean)
on the selected 64 bytes, writes eight result words and returns. Both proofs
cover the same 235 instruction sites (202 distinct opcodes). The Sail bridge
proves one-step correspondence for every opcode. It does not compose those
steps into a third end-to-end SHA-256 theorem.

## Claims and trusted base

| Check | What is established | Boundary and assumptions |
| --- | --- | --- |
| [Primary](Harness/Sha2/Portable/Compress.lean), Lean 4.35.0 | `Harness.Sha2.Portable.compress_portable_ok` and [`schedule_ok`](Harness/Sha2/Portable/Schedule.lean) are framed, total `subroutine_ok` contracts on the shared `Harness.Text.textProg`. The caller uses the callee theorem at the actual BL. | Lean kernel, the reference spec, the pinned [arm64-semantics](https://github.com/google-deepmind/code-verification/tree/8c8d371f1962ac73435c8eb148678991f5c3470d/arm64-semantics) ISA/ABI and process model, and pin-to-file binding. Assumes the mapped code, aligned SP and separated regions below. |
| [Independent](cross-check/RpqBinary/Compress.lean), Lean 4.36.0 | `RpqBinary.compress_portable_correct` runs 3,176 instructions including the schedule call and RET. It proves the same result, return PC, SP, X19–X30 and the byte frame outside the stack and output. | Separate fail-closed A64 decoder, flat little-endian memory and execution semantics. Assumes the loader maps the code and K; the theorem does not claim a vector-register frame. See [the hand model](cross-check/README.md). |
| [Sail bridge](cross-check/sail/README.md), Lean 4.34.1 | `Bridge.all_sites` supplies a per-word simulation theorem at every addressed site. **No instruction class in these two success paths is tested only.** | Trusts the selected Arm v9.4-A Sail sources, slice, flat translation, Sail-to-Lean translation and sequential runtime. EL0, enabled FP/SIMD, untagged non-device RAM. This is not fetch, exception delivery, concurrency or an MMU proof. |
| [Native co-simulation](Cosim/run.py) | Each site runs on Linux AArch64 and is replayed independently by the hand model, Sail and `ProofLib.stepState`. Compares PC, SP, X0–X30, NZCV, Q0–Q31 and all 1,024 arena bytes. | Empirical only: trusts the CPU, Linux signal context, runner and trace comparison. Hardware agreement, SP-fault behavior in the differential suite and the linked digest tests are **tested**, not theorems. |

All three Lean builds check declarations against the same allowlist:
`propext`, `Classical.choice`, `Quot.sound`. The two SHA-256 proofs compile
the **same** [spec source](../lean/Spec/Sha256.lean) via Lake source paths.
Separate packages under this directory keep the three upstream Lean versions
and their compiled artifacts independent. No generated proof or Python result
stands in for a theorem. In particular, [Agreement.lean](Harness/Sha2/Portable/Agreement.lean)
recompiles the independent program and bridge word data in the primary
workspace; `same_words` checks both word arrays, every PC/opcode and every hand
fetch, and `same_constants` checks the K table against the ELF.

## Which bytes

The stripped, static harness has SHA-256
`7a63c67234cd4781e44d2bc0aebc9d7823054b21e90abf4aa2091143b019810c`.
The loader uses the linked addresses (no ASLR bias). [Harness/Text.lean](Harness/Text.lean)
ties the whole 34,578-word text segment at `0x212de0` to the pinned file.
[Code.lean](Harness/Sha2/Portable/Code.lean) proves membership of both slices.

| Item | Link address | Extent |
| --- | --- | --- |
| `rpq_compress_portable` | `0x234638` | 83 instructions through RET at `0x234780`; BL at `0x234674` |
| `sha256::schedule` | `0x2347b0` | 152 instructions through RET at `0x234a0c` |
| K | `0x234ab8` | 256 bytes in the RX segment after text; [`constants_loaded`](Harness/Sha2/Portable/Constants.lean) derives the read-only assertion from a successful harness load |

[build.rs](elf-harness/build.rs) compiles [the library source](../rust/src/sha256.rs)
with the [`#[inline(never)]` wrapper](elf-harness/sha256_compress/wrap.rs) as a
non-LTO object in the same freestanding harness build. The object uses
`aarch64-unknown-none`, `-C target-feature=-strict-align`; the linker keeps
the K reference as ADRP/ADD. The object and its read-only data are appended
without moving the previous 34,326 words or the BSS. There is no second
SHA-256 target ELF. The existing SLH-DSA dispatch **does not call this new
entry**. The claim is about these machine-code slices, not every inline copy,
rustc correctness or other builds. The two panic
tails are outside the traces: the proofs establish that the bounds branches
are not taken under the contract's length hypothesis.

## Calling convention and frame

- Compression: X0 points to eight little-endian 32-bit state words, X1/X2
  describe the input slice, X3 is a byte offset, and X8 points to 32 writable
  result bytes. The block is `(bs.drop off).take 64`; require
  `off + 64 ≤ bs.length < 2^64`. SP is 16-byte aligned, with 592 bytes
  available below it (320 local + 272 for the callee).
- Schedule: X0/X1 are the input pointer/length, X2 the offset, and X8
  the 256-byte destination for 64 words. It needs 272 bytes below SP.
- The primary separation assertions own the state, input, result and stack,
  and permit reading K. They preserve the state, input and unrelated memory.
  Both contracts restore SP, preserve X19–X28, FP and D8–D15, and return to
  the incoming LR. Stack contents and caller-saved registers are not preserved.
  [Enter.lean](Harness/Sha2/Portable/Enter.lean) demonstrates
  `SepWP.call_subroutine_frame` on the shared program.
- The hand theorem has its own, weaker separation hypotheses: only the
  592-byte scratch stack must be disjoint from the state, selected block,
  K and output. The loader and ABI are hypotheses, not verified properties
  of an arbitrary host process.

## Reproduce from the repository root

Install elan and rustup on Linux. The package toolchain files select Lean.
The arm64 musl component supplies the pinned libc objects even though the
harness itself targets bare-metal AArch64.

```sh
rustup toolchain install 1.97.1 --profile minimal --target aarch64-unknown-linux-musl
rustup toolchain install 1.98.1 --profile minimal --target aarch64-unknown-none --target aarch64-unknown-linux-musl
lean-bin/build-elf.sh
lean-bin/build-harness.sh
git diff --exit-code -- lean-bin/bin

lean-bin/check.sh
scripts/check-binary-compress.sh
scripts/check-binary-sail.sh
python3 -I -B lean-bin/Cosim/run.py        # Linux AArch64, GCC
```

The [workflow](../.github/workflows/lean-bin.yml) runs these as separate
`binary`, `proofs`, `cross-check`, `sail` and `cosim` jobs. The build scripts
remap source paths and strip path-dependent symbol tables before comparing
both whole-file hashes. [check-proof.sh](check-proof.sh) applies one source
ban, the all-declaration [sweep](../scripts/axiom-sweep.sh) (using Lean's `collectAxioms`)
and explicit headline checks to each proof workspace. Set `LEAN_NUM_THREADS=2` on a
memory-constrained host.

[gen/portable.py](gen/portable.py) checks the ELF pin, file-backed RX ranges,
BL target, K address and both return boundaries. The checks regenerate and
compare [the text program](gen/text_lean.py), the success-path tables,
[hand fetch lemmas](../scripts/binary-compress/gen.py) and per-word Sail
proofs. See [Sail's README](cross-check/sail/README.md) for the model
regeneration boundary and full class counts.

The native test runs 64 states/site by default: carry and sign boundaries,
all 16 NZCV combinations, aligned and unaligned RAM, wrapping register sums
and deterministic random inputs. It also checks 16 SHA-256 digests against
Python's `hashlib` by calling a contiguous copy of the linked code and K,
retaining all relative addresses and page offsets. Each of the three trace
readers must detect a changed X0, SP, PC, NZCV, Q0 or byte. The ELF contains
no shift-by-63 or pre/post-index writeback word; separate runner calibration
probes exercise shifts 0/63, carry and writeback **without** counting them
in the production inventory. On x86 Linux, `--qemu` uses
`aarch64-linux-gnu-gcc` and `qemu-aarch64` for development; CI rejects it.

## SLH-DSA and Keccak coverage

The freestanding harness reads an operation, parameter-set selector and
payload from stdin. [Harness/Main](Harness/Main) contains whole-ELF
`ElfCorrect` theorems (from entry to specified stdout and exit 0, under
the model's loader, input and resource conditions). The
[combined theorem](Harness/Main/All.lean), `Harness.Main.slh_dsa_correct`,
quantifies over both hash families, six forms and every well-sized request.
It relates the actual input bytes to a single output computed by the
reference algorithm. No internal routine, valid signature or prior
key generation is a hypothesis. The 36 cases are exhaustive:

| FIPS 205 family | Keygen | Sign | Verify |
| --- | --- | --- | --- |
| SHAKE | All six | All six | All six |
| SHA-2 | All six | All six | All six |

The precondition is a valid modeled Linux process with at least 1 GiB of
available initial physical memory (the `ElfCorrect` default) and stdin equal
to the encoded request. The first two bytes are the operation (0, 1, 2)
and set selector (0–5 SHA-2, 6–11 SHAKE). Each family uses the order 128s,
128f, 192s, 192f, 256s, 256f. These are functional correctness and
termination results. They do not assert constant-time execution, correctness
of other builds or a universal result for malformed inputs.

Key generation accepts three arbitrary n-byte seeds. It writes the exact
secret key followed by the public key from `Spec.slhKeygenInternal`. The
[SHA2-192](Harness/Sha2/Kg24Top.lean) and [SHA2-256](Harness/Sha2/Kg32Top.lean)
proofs use the actual dual SHA-256/SHA-512 seed context, the chain loops,
the strided array of WOTS+ endpoints and both recursive XMSS calls. Their
[dispatch and constants](Harness/Main/StepsSha2Wide.lean) come from the same
ELF. This path does not substitute the outlined compression entry above.

**SHA-2 message randomization** ([128](Harness/Sha2/PrfMsg16Ok.lean),
[192](Harness/Sha2/PrfMsg24Ok.lean), [256](Harness/Sha2/PrfMsg32Ok.lean))
uses the linked `SK.prf` and additional randomness bytes, with the caller's
nonempty encoded message. Each contract returns exactly `Spec.PRFmsg` for
the corresponding family and width. The 128-bit path includes the SIMD
shuffle and all three inlined schedules and round loops; the wider paths
use HMAC-SHA-512. The caller provides the specified stack and at least
the message length plus 2,304 free arena bytes. The increase is bounded
by the message length plus 1,152. The signer discharges these bounds after encoding the context.

Verification covers all twelve parameter sets, including both accepting and
rejecting signatures. Given a 2n-byte public key, a signature of the selected
length, at most 255 context bytes and any message for which the request is
shorter than 1 MiB, stdout is exactly one byte: 1 if `Spec.slhVerify` accepts,
0 otherwise. No key-generation, signing or validity premise is needed.
The SHA-2 paths check the [parameter dispatch](Harness/Main/VerifyStepsSha2.lean)
and [read-only data](Harness/Main/VerifySha2Init.lean), encode the context, hash
the message, recover the FORS key and every XMSS layer, and compare the
resulting root. The [128](Harness/Sha2/Vfy16Ok.lean),
[192](Harness/Sha2/Vfy24Ok.lean) and [256](Harness/Sha2/Vfy32Ok.lean) contracts
return the register-save area that the final output call reuses.

**SHA-2 message hashing** ([128](Harness/Sha2/HMsg16Ok.lean),
[192](Harness/Sha2/HMsg24Ok.lean), [256](Harness/Sha2/HMsg32Ok.lean)) is proved
against `Spec.Hmsg` for arbitrary n-byte R, public seed and root and nonempty
encoded messages shorter than 4 GiB. This includes both sides of the
first-block length check. The 128-bit routine runs its own SHA-256 schedule,
rounds and MGF1 loop; 192 and 256 tail-call the linked SHA-512 MGF1. The
contracts cover output lengths 8 through 64, require 10,000 arena bytes
free, and bound the bump by 5,000 bytes. They preserve the inputs and
return the digest in the actual capacity/pointer/length vector. Discarded
scratch is not asserted to be zero. The linked
[128](Harness/Sha2/Thash16Ok.lean), [192](Harness/Sha2/Thash24Ok.lean) and
[256](Harness/Sha2/Thash32Ok.lean) tweakable hash contracts also cover
`Spec.T` on the concatenated FORS roots. Both signing and verification use these results.

**SHA-2 FORS subtree generation (Algorithm 15)** is proved for
[128](Harness/Sha2/Fors16Ok.lean), [192](Harness/Sha2/Fors24Ok.lean) and
[256](Harness/Sha2/Fors32Ok.lean). At heights zero through seven, the
actual tail branch enters a batched implementation. It derives the secret
values, computes the leaves, then reduces pairs in place. Higher nodes
call the same routine recursively on the two children. The proof follows
both calls and the final pair hash, including the linked SHA-512 code at
the two larger widths. The contracts require the specified seed context,
stack and FORS tree address at layer zero, height below 32 and a one-past
leaf counter below 2^32. The `FBatch` reference lemmas identify the result
with `Spec.forsNode`. The signing proof uses these results for the authentication paths.

**SHA-2 FORS public-key recovery (Algorithm 17)** is proved for
[128](Harness/Sha2/Fpk16Ok.lean), [192](Harness/Sha2/Fpk24Ok.lean) and
[256](Harness/Sha2/Fpk32Ok.lean). The input signature need not be valid.
The proofs cover digit decoding, all the leaf hashes, each authentication
level and the final hash of the roots. At 128 bits the code processes up
to 35 trees in a batch, gathering the parent hashes with an unrolled
sequence of copies. The other widths use SHA-512 on each path. The
`reference` lemmas identify the output with `Spec.forsPkFromSig`. The
contracts require 9,500 bytes of arena headroom and bound the increase
by 9,000 bytes. Both signing and verification connect this result to their hypertree computations.

**SHA-2 XMSS recovery (Algorithm 11)** is also proved as a subroutine for
[128](Harness/Sha2/Xpk16Ok.lean), [192](Harness/Sha2/Xpk24Ok.lean) and
[256](Harness/Sha2/Xpk32Ok.lean). For arbitrary signature bytes of sufficient
length, these contracts reconstruct the WOTS+ public key using the actual
digit buffer and fold in the authentication path. The accompanying
`root_eq` theorems identify the result with `Spec.xmssPkFromSig`. The
128-bit build calls the linked pair hash. The other two build each
SHA-512 block inline and call the linked compression routine. These contracts apply to arbitrary signature bytes, not just signatures produced by this executable.

**Signing** covers [SHAKE](Harness/Main/Sign.lean) and
[SHA-2](Harness/Main/SignSha2.lean). Given any 4n-byte private key, n bytes
of additional randomness, a context of at most 255 bytes and a message such
that the entire request is shorter than 1 MiB, stdout is exactly the
signature from `Spec.slhSign` (Algorithm 22). Here n is 16, 24 or 32. The
[shared process proof](Harness/Main/SignProcess.lean) follows the request
through [dispatch](Harness/Main/SignSteps.lean), the public call, the
returned vector, `write_all` and exit. The [context builder](Harness/Main/SignApi.lean)
prefixes the message even when it or the context is empty.

The [SHAKE caller](Harness/Main/SignShake.lean) and
[SHA-2 caller](Harness/Main/SignSha2.lean) establish their own parameter,
table and frame requirements. For SHA-2 the
[128](Harness/Sha2/Sign16Ok.lean), [192](Harness/Sha2/Sign24Ok.lean) and
[256](Harness/Sha2/Sign32Ok.lean) proofs follow stack probes, key loading,
randomization, digest decoding, FORS signing and recovery, all hypertree
layers and assembly of the final signature. They return the spill slot
reused by the output routine. The [named checks](Audit.lean) include the
combined theorem and all 36 individual results. Linked musl contracts are
discharged in [MemOpsProof.lean](Harness/MemOpsProof.lean).

The separate [Keccak driver](driver) remains a stand-alone proof target
for the 244-instruction permutation (`rustc 1.97.1`, release, musl,
SHA-256 `5fcbb99970a9da565ebd9ef8e0ef29541b1618af9822af093777f43c8569cb65`).
It is not a source of SHA-256 instructions.

### Guide to harness proofs

| Modules | Role |
| --- | --- |
| [Elf](Harness/Elf.lean), [Text](Harness/Text.lean), [Slice](Harness/Slice.lean) | Bind the pin, whole-program words, slice lemmas and fetch tree. The subroutine program traps on syscalls. [Steps](Harness/Main/Steps.lean) relates it to the program with Linux syscall semantics. |
| [Permute](Harness/Permute), [Sponge](Harness/Sponge) | Keccak-f[1600], the link to the Keccak spec, and `finish_ok` using `permute_ok` at both calls. |
| [MemOps](Harness/MemOps.lean), [MemOpsProof](Harness/MemOpsProof.lean), [Alloc](Harness/Alloc) | Call-site contracts for the linked musl memory operations and the bump allocator. |
| [Shake](Harness/Shake) | `Adrs`, `Start`, `Thash`, `ThashPair`, `HMsg`, `WDig` and `Wots` feed the XMSS and FORS tree proofs. `Kg` is keygen, `Sign16/24/32` signing, and `Fpk`, `Xpk`, `Ht`, `Vfy` reconstruct and compare the signature root. Sizes 16, 24 and 32 refer to the hash output in bytes. |
| [Sha2](Harness/Sha2) | The SHA-2 paths in SLH-DSA include SHA-256, SHA-512, MGF1, key generation, signing and verification for all six SHA-2 sets. [Portable](Harness/Sha2/Portable) is the separate callable SHA-256 interface inside this same image. |
| [Main](Harness/Main) | Program entry, mapped segments and process state, I/O and parameter-set-specific whole-program statements. |

For an executable comparison of the SLH-DSA stdin/stdout protocol, build
`harness-oracle/` with `cargo build --release --locked` and run
`python3 test-harness.py` from this directory with arm64 Linux Docker support.
The test covers all 12 parameter sets and malformed requests. The malformed-request tests are not
`ElfCorrect` proofs.

## Keccak driver proof

| File | What the kernel checks |
|---|---|
| `KeccakBin/Ref.lean` | FIPS 202 Keccak-f[1600] (θ ρ π χ ι), plus a known-answer test on the zero state. Also has `round_getD_i`: each lane of one round written out, proved by unfolding. |
| `KeccakBin/Code.lean` | The ELF is pinned by SHA-256 (`file_bytes%`). `permuteCode_eq_elf`: the 244 words proved about are the ELF's bytes at file offset `0x14fac`. All 244 words decode (`gen_concrete_fetches`), and `permuteProg_hasCode` holds. |
| `KeccakBin/Concrete.lean` | Runs the ISA model on those words from three input states and compares with `keccakF`. These are test runs, not part of the proof. |
| `KeccakBin/Rot.lean` | Rotation normal form: `rotl` through `^^^`, `&&&`, `~~~` and nested rotations, plus the stepper's `setWidth 64 ((x ++ x) >>> r)` |
| `KeccakBin/Round.lean` | `round_step`: the 152-instruction loop body takes lanes `L`, held in the header layout, to `Ref.round L rc[k]` in the same layout, and advances the counter |
| `KeccakBin/Loop.lean` | `loop`: induction over the rounds left; the read-only RC table is focused at cell `k` each round |
| `KeccakBin/Prologue.lean` | `prologue`: 46 instructions from entry to the loop header. Opens the frame, spills `x19..x28` and `lr`, and loads and rotates the 25 lanes. |
| `KeccakBin/Epilogue.lean` | `epilogue`: 46 instructions from loop exit through `ret`. Rotates back, stores the lanes, and restores registers and `sp`. |
| `KeccakBin/Contract.lean` | The statement `PermuteOk` (below), kept apart from the proof |
| `KeccakBin/Proof.lean` | `permute_ok`: composes the pieces above. Converts the list and `stackFrameAt` assertions to cells and back, shows `keccakF = 24 rounds`, and discharges the AAPCS64 obligations. |

### Permutation contract

```lean
def permuteSpec : Spec (BitVec 64 × List (BitVec 64)) where
  pre := fun (p, L) s0 =>
    ⌜s0.readReg64 .x0 = p ∧ L.length = 25⌝ ∗
    (p ↦₆₄* L) ∗ (rcBase ↦₆₄ᵣ* Ref.rc) ∗ stackFrameAt s0.sp 0x90
  post := fun (p, L) s0 _ =>
    (p ↦₆₄* Ref.keccakF L) ∗ (rcBase ↦₆₄ᵣ* Ref.rc) ∗ stackFrameAt s0.sp 0x90

def PermuteOk : Prop := subroutine_ok permuteProg permuteBase permuteSpec
theorem permute_ok : PermuteOk
```

`subroutine_ok` is arm64-semantics' total-correctness, framed AAPCS64 triple. The theorem gives
all of the following:

- The function returns to `lr` with `sp` restored.
- `x19..x28`, `fp` and `d8..d15` are preserved.
- Memory outside the assertions is unchanged.
- The 25 lanes at `x0` become `keccakF L`.

### How the permutation proof works

At the loop header `+0xb8`, lane `i` is held as `rotl lane (64 - OFF[i])`, with `OFF` the
offsets in `rust/src/shake256/oriented.rs`. The lane sits in one of 24 registers, or in
`[sp+56]` for lane 9. The frame also holds:

- `[sp]`: the state pointer
- `[sp+40]`: the counter `8k`
- `[sp+48]`: the saved `lr`
- `[sp+64..0x90)`: the callee-saved spills

The layout was recovered by running the model. Each entry is `lane:location`:

```
0:x5   1:x6   2:x18  3:x12  4:x21  5:x1   6:x17  7:x16  8:x22  9:[sp+56]
10:x10 11:x14 12:x4  13:x2  14:x9  15:x24 16:x23 17:x20 18:x7  19:x3
20:x27 21:x26 22:x25 23:x28 24:x19
```

Each piece is stepped with ProofLib's `wp_sym_steps`. The per-lane equalities are closed by
pushing rotations to the leaves (`Rot.lean`), then `ac_rfl` over `^^^`/`&&&`. No SMT or
bit-blasting is involved.

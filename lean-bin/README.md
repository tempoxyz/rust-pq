# lean-bin: machine-code proofs on the pinned Linux AArch64 binary

Phase 1 of the binary-verification proposal. The first target is the Keccak-f[1600]
permutation, `slhdsa::shake256::permute`, as compiled into a static
`aarch64-unknown-linux-musl` release binary.

The model is DeepMind's `arm64-semantics` (Apache-2.0), pinned by commit in
`lakefile.toml`. It replaces the angr/VEX lifter and z3 for this function: there is no
Python, SMT solver or lifter in the trust base here.

## What is checked today

| File | What the kernel checks |
|---|---|
| `KeccakBin/Ref.lean` | FIPS 202 Keccak-f[1600] (θ ρ π χ ι), plus a known-answer test on the zero state |
| `KeccakBin/Code.lean` | The ELF is pinned by SHA-256 (`file_bytes%`). `permuteCode_eq_elf`: the 244 words proved about are the ELF's bytes at file offset `0x1e624`. All 244 words decode (`gen_concrete_fetches`), and `permuteProg_hasCode` holds. |
| `KeccakBin/Concrete.lean` | Runs the ISA model on those words from three input states. It returns to `lr` and matches `keccakF` each time. These are test runs, not a proof. |
| `KeccakBin/Rot.lean` | Rotation normal form (`rotl` through `^^^`, `&&&`, `~~~`, nested rotations, the stepper's `setWidth 64 ((x ++ x) >>> r)`) |
| `KeccakBin/Contract.lean` | **States** `PermuteOk : Prop`, the top-level contract |

`PermuteOk` is a definition, not a theorem. It is the open contract this branch exists to
discharge. Nothing in the repo uses it as a hypothesis.

## Top-level statement

```lean
def permuteSpec : Spec (BitVec 64 × List (BitVec 64)) where
  pre := fun (p, L) s0 =>
    ⌜s0.readReg64 .x0 = p ∧ L.length = 25⌝ ∗
    (p ↦₆₄* L) ∗ (rcBase ↦₆₄ᵣ* Ref.rc) ∗ stackFrameAt s0.sp 0x90
  post := fun (p, L) s0 _ =>
    (p ↦₆₄* Ref.keccakF L) ∗ (rcBase ↦₆₄ᵣ* Ref.rc) ∗ stackFrameAt s0.sp 0x90

def PermuteOk : Prop := subroutine_ok permuteProg permuteBase permuteSpec
```

`subroutine_ok` is arm64-semantics' total-correctness, framed AAPCS64 triple. Proving it
gives all of the following:

- The function returns to `lr` with `sp` restored and callee-saved registers preserved.
- Memory outside the assertions is unchanged.
- The 25 lanes at `x0` become `keccakF L`.

## Remaining work to prove `PermuteOk`

1. **Loop invariant (recovered, not yet stated in Lean).** At the loop header `+0xb8`, lane
   `i` of the state after `k` rounds is held rotated right by `OFF[i]` (the offsets in
   `rust/src/shake256/oriented.rs`). It sits in one of 24 registers, or in `[sp+56]` for
   lane 9. The frame also holds:
   - `[sp]`: the state pointer
   - `[sp+40]`: `8k`
   - `[sp+48]`: the saved `lr`
   - `[sp+64..0x90)`: the callee-saved spills

   The mapping was recovered by running the model. Each entry is
   `lane: location`; the location holds `rotl lane (64 - OFF)`:

   ```
   0:x5   1:x6   2:x18  3:x12  4:x21  5:x1   6:x17  7:x16  8:x22  9:[sp+56]
   10:x10 11:x14 12:x4  13:x2  14:x9  15:x24 16:x23 17:x20 18:x7  19:x3
   20:x27 21:x26 22:x25 23:x28 24:x19
   ```
2. **One round.** Symbolic execution of the 150-instruction body already
   goes through (`wp_sym_steps 150`, about 3 s). What's left is the per-lane identity
   between the stepped expressions and `rotl (round L rc[k])[i] (64 - OFF[i])`, proved with
   `Rot.lean` plus XOR/AND normalization by commutativity and associativity.
3. **Loop.** Induction over 24 rounds, splitting the RC table at cell `k`.
4. **Prologue and epilogue.** These are 46 + 46 straight-line instructions: spill the
   callee-saved registers, load and rotate the 25 lanes, then rotate them back and store.
5. **Audit.** Check that `#print axioms` on the final theorem shows only `propext`,
   `Classical.choice` and `Quot.sound`. Some arm64-semantics library lemmas are proved
   with `bv_decide` (for example `ProofLib/Lemmas.lean`'s `bitvec_zero_sub_64`) and must
   not be reachable.

## Rebuilding

```sh
./build-elf.sh   # rebuilds bin/keccak-driver.elf and checks the pinned hash
lake build       # fetches arm64-semantics at the pinned commit, then checks everything
```

The binary rebuilds byte-identically from a different checkout path with rustc 1.97.1.
Toolchain: `driver/rust-toolchain.toml`.

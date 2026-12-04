/-
Top-level contract for the compiled Keccak-f[1600] permutation in the pinned Linux AArch64
release binary.

`PermuteOk` is stated here and not yet proved: it is the open contract this branch exists to
discharge. It is a definition, not a theorem, so nothing downstream can use it as a fact.
-/
import KeccakBin.Ref
import KeccakBin.Code

namespace KeccakBin.Contract
open Arm64 KeccakBin.Code

/-- Contract for `slhdsa::shake256::permute(state: &mut [u64; 25])`, ghost `(p, L)`:

  * pre: `x0 = p`; `p` owns the 25 lanes `L` (little-endian `u64`, lane `x + 5y` at
    `p + 8(x + 5y)`); the round-constant table at `rcBase` holds FIPS 202 `RC[0..23]`,
    read-only; the caller provides a writable 0x90-byte stack frame below `sp`.
  * post: `p` holds `keccakF L`; the table and the stack frame are returned.

`subroutine_ok` adds the rest: total correctness (the call returns), return to `lr` with
`sp` restored, AAPCS64 callee-saved registers preserved, and every memory byte outside
these assertions unchanged (the frame `R` in `subroutine_ok` is universally quantified). -/
def permuteSpec : Spec (BitVec 64 × List (BitVec 64)) where
  pre := fun (p, L) s0 =>
    ⌜s0.readReg64 .x0 = p ∧ L.length = 25⌝ ∗
    (p ↦₆₄* L) ∗ (rcBase ↦₆₄ᵣ* Ref.rc) ∗ stackFrameAt s0.sp 0x90
  post := fun (p, L) s0 _ =>
    (p ↦₆₄* Ref.keccakF L) ∗ (rcBase ↦₆₄ᵣ* Ref.rc) ∗ stackFrameAt s0.sp 0x90

/-- The top-level statement: the 244 words of `permute`, placed at their link address
    `0x22e624` (`permuteProg`, equal to the pinned ELF's bytes by `permuteCode_eq_elf`),
    implement Keccak-f[1600]. Open: see `lean-bin/README.md`. -/
def PermuteOk : Prop := subroutine_ok permuteProg permuteBase permuteSpec

end KeccakBin.Contract

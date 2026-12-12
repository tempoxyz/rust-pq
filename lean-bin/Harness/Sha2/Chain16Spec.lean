/-
The contract of `chain_blocks_portable::<16>` (`0x2185f0`): for each of the `n` 64-byte blocks at
`bp`, run chain steps `start[i] … end[i] - 1` (`Kg16.citer`) from the eight state words at `stp`.
-/
import Harness.Sha2.Chain16Code
import Harness.Sha2.Kg16Base
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Chain16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

/-- Start and end counters can be immutable tables or writable digit vectors. -/
def counter (ro : Bool) (p : BitVec 64) (w : BitVec 32) : SepProp :=
  if ro then p ↦₃₂ᵣ w else p ↦₃₂ w

def array (ro : Bool) (p : BitVec 64) (ws : List (BitVec 32)) : SepProp :=
  if ro then p ↦ᵣ enc32 ws else p ↦ₛ enc32 ws

/-- `chain_blocks_portable::<16>(state, blocks, n, start, start_len, end, end_len)`: x0 = state
(8 words), x1 = blocks (64·n bytes, updated in place), x2 = n, x3/x4 = `start: &[u32]`,
x5/x6 = `end: &[u32]`. Frame: 816 bytes below sp. -/
def chainWith (rs re : Bool) : Spec (BitVec 64 × List (BitVec 32) × BitVec 64 × List (BitVec 8) × Nat ×
    BitVec 64 × List (BitVec 32) × BitVec 64 × List (BitVec 32)) where
  pre := fun (stp, st, bp, bs, n, sp, startL, ep, endL) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = stp ∧ s0.readReg64 (.gpr 1#5) = bp ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 n ∧ s0.readReg64 (.gpr 3#5) = sp ∧
      s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 startL.length ∧ s0.readReg64 (.gpr 5#5) = ep ∧
      s0.readReg64 (.gpr 6#5) = BitVec.ofNat 64 endL.length ∧ st.length = 8 ∧
      bs.length = 64 * n ∧ n ≤ startL.length ∧ n ≤ endL.length ∧ n < 2 ^ 32 ∧
      startL.length < 2 ^ 61 ∧ endL.length < 2 ^ 61⌝ ∗
    (stp ↦ₛ enc32 st) ∗ (bp ↦ₛ bs) ∗ array rs sp startL ∗ array re ep endL ∗ KTab ∗
    stackFrameAt s0.sp 816
  post := fun (stp, st, bp, bs, n, sp, startL, ep, endL) s0 _ =>
    (stp ↦ₛ enc32 st) ∗ (bp ↦ₛ chainOut st bs startL endL n) ∗ array rs sp startL ∗
    array re ep endL ∗ KTab ∗ stackFrameAt s0.sp 816

def chainSpec := chainWith true true

/-- The theorem this file family proves: `chain_ok`. -/
def ChainOk : Prop :=
  MemsetOk → MemcpyOk → subroutine_ok Harness.Text.textProg 0x2185f0#64 chainSpec

end Harness.Sha2.Chain16

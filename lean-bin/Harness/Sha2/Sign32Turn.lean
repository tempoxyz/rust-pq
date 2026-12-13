import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32AuthLoop
import Harness.Sha2.Sign32Emit
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem beginPath (s : State) (i dig a : Nat) (k : Nat) (aux cur : BitVec 64)
    (h0 : 0 < a) (hA : a ≤ 14) (hD : dig < 2^a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223d0c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (next : ∀ t : State, t.pc = 0x223d24#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 i →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 dig →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 0 →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (a-0) →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 29#5) = cur → KeepRegsV [20#5, 21#5, 22#5, 23#5, 25#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 56#64) ↦₆₄ aux) ∗
       ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((s.sp + 144#64) ↦₆₄ cur) ∗
       ((s.sp + 172#64) ↦₃₂ BitVec.ofNat 32 dig) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.ofNat 64 i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 56#64) ↦₆₄ aux) ∗
       ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((s.sp + 144#64) ↦₆₄ cur) ∗
       ((s.sp + 172#64) ↦₃₂ BitVec.ofNat 32 dig) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.ofNat 64 i) ∗ F) post := by
  have hcode := sign32_hasCode
  have ne : BitVec.setWidth 32 (BitVec.ofNat 64 a) ≠ 0#32 := by
    intro eq;have := congrArg BitVec.toNat eq;simp at this;omega
  have eq := swN a (by omega)
  wp_sym_steps 1
  simp only [beq_iff_eq]
  wp_sym_steps 5
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm];exact Signing.extend (Nat.lt_of_lt_of_le hD (Nat.pow_le_pow_right (by decide) (by omega)))
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem nextTree (s : State) (i a len : Nat) (k : Nat) (aux cur : BitVec 64)
    (hi : i < k) (hk : k ≤ 35)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223d88#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 i)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (x29 : s.readReg64 (.gpr 29#5) = cur)
    (next : ∀ t : State, t.pc = (if i+1=k then 0x223e04#64 else 0x2239d4#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (i+1) →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 28#5) = aux →
      t.readReg64 (.gpr 29#5) = cur →
      t.readReg64 (.gpr 17#5) = (s.sp + 616#64) → KeepRegsV [20#5, 21#5, 25#5, 23#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 56#64) ↦₆₄ aux) ∗
       ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((s.sp + 144#64) ↦₆₄ cur) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 56#64) ↦₆₄ aux) ∗
       ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((s.sp + 144#64) ↦₆₄ cur) ∗ F) post := by
  have hcode := sign32_hasCode
  have bump : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i+1) := (BitVec.ofNat_add ..).symm
  have check : (BitVec.ofNat 64 (i+1) == BitVec.ofNat 64 k) = decide (i+1=k) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat];omega
  wp_sym_steps 6
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Sign32

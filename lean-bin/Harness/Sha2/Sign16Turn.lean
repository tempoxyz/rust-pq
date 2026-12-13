import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16AuthLoop
import Harness.Sha2.Sign16Emit
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors16Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem beginPath (s : State) (i dig a : Nat) (k : Nat)
    (h0 : 0 < a) (hA : a ≤ 14) (_hD : dig < 2^a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2153c8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 i)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 dig)
    (next : ∀ t : State, t.pc = 0x2153d4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 i →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 dig →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0 →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (a-0) →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a → KeepRegsV [19#5, 20#5, 21#5, 24#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 k) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 k) ∗ F) post := by
  have hcode := sign16_hasCode
  have ne : BitVec.setWidth 32 (BitVec.ofNat 64 a) ≠ 0#32 := by
    intro eq;have := congrArg BitVec.toNat eq;simp at this;omega
  have eq := swN a (by omega)
  wp_sym_steps 1
  simp only [beq_iff_eq]
  wp_sym_steps 2
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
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
theorem nextTree (s : State) (i a len : Nat) (k : Nat)  (old : BitVec 64)
    (hi : i < k) (hk : k ≤ 35)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215440#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 i)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 len)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (next : ∀ t : State, t.pc = (if i+1=k then 0x21549c#64 else 0x21516c#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (i+1) →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k → KeepRegsV [19#5, 21#5, 28#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((s.sp + 80#64) ↦₆₄ old) ∗ F) post := by
  have hcode := sign16_hasCode
  have bump : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i+1) := (BitVec.ofNat_add ..).symm
  have check : (BitVec.ofNat 64 (i+1) == BitVec.ofNat 64 k) = decide (i+1=k) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat];omega
  wp_sym_steps 6
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Sign16

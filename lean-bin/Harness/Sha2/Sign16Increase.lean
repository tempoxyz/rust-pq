import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Capacity
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
theorem advanceRow (s : State) (i len : Nat) (hi : i < 35)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214c90#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (64*i+22))
    (x22 : s.readReg64 (.gpr 22#5) = (s.sp + 560#64))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 len)
    (next : ∀ t : State, t.pc = (if i+1=35 then 0x214cd0#64 else 0x214c70#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (64*(i+1)+22) →
      t.readReg64 (.gpr 22#5) = (s.sp + 560#64) →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (len+16) →
      KeepRegsV [19#5, 21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4864#64) ↦₆₄ BitVec.ofNat 64 (len+16)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4864#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F) post := by
  have hcode := sign16_hasCode
  have inc : BitVec.ofNat 64 len + 16#64 = BitVec.ofNat 64 (len+16) := (BitVec.ofNat_add ..).symm
  wp_sym_steps 5
  rw [inc]
  have bump : BitVec.ofNat 64 (64*i+22)+64#64 = BitVec.ofNat 64 (64*(i+1)+22) := by
    rw [← BitVec.ofNat_add];congr 1
  rw [bump]

  by_cases last : i+1=35
  · have cmp : BitVec.ofNat 64 (64*(i+1)+22) = 2262#64 := by
      apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_ofNat];omega
    simp only [cmp,bne_self_eq_false,Bool.false_eq_true,ite_false]
    wp_sym_steps 1
    rw [ite_eq_left last] at next
    refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try (simp [wp_norm,last,hrun] <;> done)
    all_goals try (unfold State.spAligned at *;simpa [wp_norm] using hal)
    all_goals try (refine ⟨fun r h => ?_,trivial,?_⟩;simp only [List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm])
    all_goals try (simp [wp_norm,last] <;> assumption)
  · have cmp : BitVec.ofNat 64 (64*(i+1)+22) ≠ 2262#64 := by
      intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
    refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [ite_eq_right last];simp [wp_norm,cmp]
    · simp [wp_norm,hrun]
    · unfold State.spAligned at *;simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm] <;> assumption
    · simp [wp_norm] <;> assumption
    · simp [wp_norm]
    · refine ⟨fun j hj => ?_, trivial, ?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
      · simp [wp_norm]

end Harness.Sha2.Sign16

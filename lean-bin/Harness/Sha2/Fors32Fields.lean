import Harness.Sha2.Fors32Code
import Harness.Sha2.FBatch32Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors32Lanes
import Harness.Sha2.ThashVals16NeonA
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.FTreeReverse
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors32
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32 Harness.Sha2.FBatch32 Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxRecDepth 35000 in
set_option maxHeartbeats 20000000 in
theorem fields (s : State) (d : Info) (out : BitVec 64) (h : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224c30#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 160#64))
    (x1 : s.readReg64 (.gpr 1#5) = d.seed)
    (x2 : s.readReg64 (.gpr 2#5) = (s.sp + 32#64))
    (x3 : s.readReg64 (.gpr 3#5) = 128#64)
    (x4 : s.readReg64 (.gpr 4#5) = 0#64)
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (x10 : s.readReg64 (.gpr 10#5) = (s.sp + 41#64))
    (v0 : s.readVReg128 0#5 = 0#64 ++ (((h).extractLsb' 8 8) ++ ((h).extractLsb' 16 8) ++ ((h).extractLsb' 24 8) ++ ((d.kp).extractLsb' 0 8) ++ ((d.kp).extractLsb' 8 8) ++ ((d.kp).extractLsb' 16 8) ++ ((d.kp).extractLsb' 24 8) ++ (3#8)))
    (next : ∀ (t : State) (b41 b42 b43 b44 b45 b46 b47 b48 : BitVec 8) (b158 : BitVec 16), t.pc = 0x220dcc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = (s.sp + 160#64) →
      t.readReg64 (.gpr 1#5) = d.seed →
      t.readReg64 (.gpr 2#5) = (s.sp + 32#64) →
      t.readReg64 (.gpr 3#5) = 128#64 →
      t.readReg64 (.gpr 4#5) = 0#64 →
      t.readReg64 (.gpr 22#5) = out →
      t.readReg64 (.gpr 30#5) = 0x224c7c#64 →

      KeepRegs [27#5, 28#5] s t →
      b41 = 3#8 →
      b42 = (d.kp).extractLsb' 24 8 →
      b43 = (d.kp).extractLsb' 16 8 →
      b44 = (d.kp).extractLsb' 8 8 →
      b45 = (d.kp).extractLsb' 0 8 →
      b46 = (h).extractLsb' 24 8 →
      b47 = (h).extractLsb' 16 8 →
      b48 = (h).extractLsb' 8 8 →
      b158 = 0xb006#16 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 41#64) ↦₈ b41) ∗
       ((s.sp + 42#64) ↦₈ b42) ∗
       ((s.sp + 43#64) ↦₈ b43) ∗
       ((s.sp + 44#64) ↦₈ b44) ∗
       ((s.sp + 45#64) ↦₈ b45) ∗
       ((s.sp + 46#64) ↦₈ b46) ∗
       ((s.sp + 47#64) ↦₈ b47) ∗
       ((s.sp + 48#64) ↦₈ b48) ∗
       ((s.sp + 158#64) ↦₁₆ b158) ∗
       Tables ∗
       Tab2 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 41#64) 1 ∗
       memRegion (s.sp + 42#64) 1 ∗
       memRegion (s.sp + 43#64) 1 ∗
       memRegion (s.sp + 44#64) 1 ∗
       memRegion (s.sp + 45#64) 1 ∗
       memRegion (s.sp + 46#64) 1 ∗
       memRegion (s.sp + 47#64) 1 ∗
       memRegion (s.sp + 48#64) 1 ∗
       memRegion (s.sp + 158#64) 2 ∗
       Tables ∗
       Tab2 ∗ F) post := by
  have hcode := fors32_hasCode
  simp only [Tables,Tab2,sepConj_assoc] at next ⊢
  simp only [memRegion_two, memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z158 => ?_
  refine SepWP.exists_elim fun z48 => ?_
  refine SepWP.exists_elim fun z47 => ?_
  refine SepWP.exists_elim fun z46 => ?_
  refine SepWP.exists_elim fun z45 => ?_
  refine SepWP.exists_elim fun z44 => ?_
  refine SepWP.exists_elim fun z43 => ?_
  refine SepWP.exists_elim fun z42 => ?_
  refine SepWP.exists_elim fun z41 => ?_
  wp_sym_steps 19
  refine next _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · refine ⟨fun j hj => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
  all_goals try rfl
  all_goals
    clear next hcode hal hpc hrun x0 x1 x2 x3 x4 x22 x10 v0 z41 z42 z43 z44 z45 z46 z47 z48 z158
    bv_slice

end Harness.Sha2.Fors32

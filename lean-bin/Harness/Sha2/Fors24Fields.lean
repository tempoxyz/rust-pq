import Harness.Sha2.Fors24Code
import Harness.Sha2.FBatch24Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors24Lanes
import Harness.Sha2.ThashVals16NeonA
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.FTreeReverse
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors24
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24 Harness.Sha2.FBatch24 Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxRecDepth 35000 in
set_option maxHeartbeats 20000000 in
theorem fields (s : State) (d : Info) (out : BitVec 64) (h : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21dec8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 144#64))
    (x1 : s.readReg64 (.gpr 1#5) = d.seed)
    (x2 : s.readReg64 (.gpr 2#5) = (s.sp + 16#64))
    (x3 : s.readReg64 (.gpr 3#5) = 128#64)
    (x4 : s.readReg64 (.gpr 4#5) = 0#64)
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (x10 : s.readReg64 (.gpr 10#5) = (s.sp + 25#64))
    (v0 : s.readVReg128 0#5 = 0#64 ++ (((h).extractLsb' 8 8) ++ ((h).extractLsb' 16 8) ++ ((h).extractLsb' 24 8) ++ ((d.kp).extractLsb' 0 8) ++ ((d.kp).extractLsb' 8 8) ++ ((d.kp).extractLsb' 16 8) ++ ((d.kp).extractLsb' 24 8) ++ (3#8)))
    (next : ∀ (t : State) (b25 b26 b27 b28 b29 b30 b31 b32 : BitVec 8) (b142 : BitVec 16), t.pc = 0x220dcc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = (s.sp + 144#64) →
      t.readReg64 (.gpr 1#5) = d.seed →
      t.readReg64 (.gpr 2#5) = (s.sp + 16#64) →
      t.readReg64 (.gpr 3#5) = 128#64 →
      t.readReg64 (.gpr 4#5) = 0#64 →
      t.readReg64 (.gpr 22#5) = out →
      t.readReg64 (.gpr 30#5) = 0x21df14#64 →

      KeepRegs [27#5, 28#5] s t →
      b25 = 3#8 →
      b26 = (d.kp).extractLsb' 24 8 →
      b27 = (d.kp).extractLsb' 16 8 →
      b28 = (d.kp).extractLsb' 8 8 →
      b29 = (d.kp).extractLsb' 0 8 →
      b30 = (h).extractLsb' 24 8 →
      b31 = (h).extractLsb' 16 8 →
      b32 = (h).extractLsb' 8 8 →
      b142 = 0x3006#16 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 25#64) ↦₈ b25) ∗
       ((s.sp + 26#64) ↦₈ b26) ∗
       ((s.sp + 27#64) ↦₈ b27) ∗
       ((s.sp + 28#64) ↦₈ b28) ∗
       ((s.sp + 29#64) ↦₈ b29) ∗
       ((s.sp + 30#64) ↦₈ b30) ∗
       ((s.sp + 31#64) ↦₈ b31) ∗
       ((s.sp + 32#64) ↦₈ b32) ∗
       ((s.sp + 142#64) ↦₁₆ b142) ∗
       Tables ∗
       Tab2 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 25#64) 1 ∗
       memRegion (s.sp + 26#64) 1 ∗
       memRegion (s.sp + 27#64) 1 ∗
       memRegion (s.sp + 28#64) 1 ∗
       memRegion (s.sp + 29#64) 1 ∗
       memRegion (s.sp + 30#64) 1 ∗
       memRegion (s.sp + 31#64) 1 ∗
       memRegion (s.sp + 32#64) 1 ∗
       memRegion (s.sp + 142#64) 2 ∗
       Tables ∗
       Tab2 ∗ F) post := by
  have hcode := fors24_hasCode
  simp only [Tables,Tab2,sepConj_assoc] at next ⊢
  simp only [memRegion_two, memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z142 => ?_
  refine SepWP.exists_elim fun z32 => ?_
  refine SepWP.exists_elim fun z31 => ?_
  refine SepWP.exists_elim fun z30 => ?_
  refine SepWP.exists_elim fun z29 => ?_
  refine SepWP.exists_elim fun z28 => ?_
  refine SepWP.exists_elim fun z27 => ?_
  refine SepWP.exists_elim fun z26 => ?_
  refine SepWP.exists_elim fun z25 => ?_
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
    clear next hcode hal hpc hrun x0 x1 x2 x3 x4 x22 x10 v0 z25 z26 z27 z28 z29 z30 z31 z32 z142
    bv_slice

end Harness.Sha2.Fors24

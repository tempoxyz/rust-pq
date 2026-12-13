import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32WordRegisters
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 40000000 in
theorem step4 (s : State) (d : Info) (p : BitVec 64) (j h ti : Nat) (l r : Parts)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229b98#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (rk : R4 s d j r)
    (next : ∀ (t : State) (v14264 v14272 v14280 v14288 v14296 v14304 v14312 v14320 v14328 : BitVec 64),
      t.pc = 0x229bcc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Work t d j → t.readReg64 (.gpr 8#5) = 0#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      v14264 = rev64 r.m0 →
      v14272 = rev64 r.m1 →
      v14280 = rev64 r.m2 →
      v14288 = lastWord r →
      v14296 = 0#64 →
      v14304 = 0#64 →
      v14312 = 0#64 →
      v14320 = 0#64 →
      v14328 = 1712#64 →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 r.hi) ∗
       ((s.sp + 184#64) ↦₆₄ r.m2) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 r.m0) ∗
       ((s.sp + 248#64) ↦₆₄ rev64 r.m1) ∗
       ((s.sp + 14264#64) ↦₆₄ v14264) ∗
       ((s.sp + 14272#64) ↦₆₄ v14272) ∗
       ((s.sp + 14280#64) ↦₆₄ v14280) ∗
       ((s.sp + 14288#64) ↦₆₄ v14288) ∗
       ((s.sp + 14296#64) ↦₆₄ v14296) ∗
       ((s.sp + 14304#64) ↦₆₄ v14304) ∗
       ((s.sp + 14312#64) ↦₆₄ v14312) ∗
       ((s.sp + 14320#64) ↦₆₄ v14320) ∗
       ((s.sp + 14328#64) ↦₆₄ v14328) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 r.hi) ∗
       ((s.sp + 184#64) ↦₆₄ r.m2) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 r.m0) ∗
       ((s.sp + 248#64) ↦₆₄ rev64 r.m1) ∗
       memRegion (s.sp + 14264#64) 8 ∗
       memRegion (s.sp + 14272#64) 8 ∗
       memRegion (s.sp + 14280#64) 8 ∗
       memRegion (s.sp + 14288#64) 8 ∗
       memRegion (s.sp + 14296#64) 8 ∗
       memRegion (s.sp + 14304#64) 8 ∗
       memRegion (s.sp + 14312#64) 8 ∗
       memRegion (s.sp + 14320#64) 8 ∗
       memRegion (s.sp + 14328#64) 8 ∗ F) post := by
  have hcode := fBatch32_hasCode
  obtain ⟨x29, x20, x24, x22, x8⟩ := rk
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z14328 => ?_
  refine SepWP.exists_elim fun z14320 => ?_
  refine SepWP.exists_elim fun z14312 => ?_
  refine SepWP.exists_elim fun z14304 => ?_
  refine SepWP.exists_elim fun z14296 => ?_
  refine SepWP.exists_elim fun z14288 => ?_
  refine SepWP.exists_elim fun z14280 => ?_
  refine SepWP.exists_elim fun z14272 => ?_
  refine SepWP.exists_elim fun z14264 => ?_

  wp_sym_steps 13
  refine next _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm,x8]
  · simp [wp_norm]
  all_goals try rfl
  all_goals
    try simp only [wp_norm]
    clear next hpc hrun hal hcode x29 x20 x24 x22 x8
    try unfold thirdWord
    try unfold middleWord
    try unfold lastWord
    try unfold rev64
    bv_slice

end Reduce

end Harness.Sha2.FBatch32

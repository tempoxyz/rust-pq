import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch24WordRegisters
import Harness.Sha2.Fpk24View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk24 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 40000000 in
theorem step4 (s : State) (d : Info) (p : BitVec 64) (j h ti : Nat) (l r : Parts)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222cb8#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (rk : R4 s d j r)
    (next : ∀ (t : State) (v13200 v13208 v13216 v13224 v13232 v13240 v13248 v13256 v13264 v13272 : BitVec 64),
      t.pc = 0x222ce4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Work t d j → t.readReg64 (.gpr 8#5) = 0#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      v13200 = rev64 r.m0 →
      v13208 = rev64 r.m1 →
      v13216 = lastWord r →
      v13224 = 0#64 →
      v13232 = 0#64 →
      v13240 = 0#64 →
      v13248 = 0#64 →
      v13256 = 0#64 →
      v13264 = 0#64 →
      v13272 = 1584#64 →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       ((s.sp + 208#64) ↦₆₄ rev64 r.m0) ∗
       ((s.sp + 216#64) ↦₆₄ rev64 r.m1) ∗
       ((s.sp + 13200#64) ↦₆₄ v13200) ∗
       ((s.sp + 13208#64) ↦₆₄ v13208) ∗
       ((s.sp + 13216#64) ↦₆₄ v13216) ∗
       ((s.sp + 13224#64) ↦₆₄ v13224) ∗
       ((s.sp + 13232#64) ↦₆₄ v13232) ∗
       ((s.sp + 13240#64) ↦₆₄ v13240) ∗
       ((s.sp + 13248#64) ↦₆₄ v13248) ∗
       ((s.sp + 13256#64) ↦₆₄ v13256) ∗
       ((s.sp + 13264#64) ↦₆₄ v13264) ∗
       ((s.sp + 13272#64) ↦₆₄ v13272) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       ((s.sp + 208#64) ↦₆₄ rev64 r.m0) ∗
       ((s.sp + 216#64) ↦₆₄ rev64 r.m1) ∗
       memRegion (s.sp + 13200#64) 8 ∗
       memRegion (s.sp + 13208#64) 8 ∗
       memRegion (s.sp + 13216#64) 8 ∗
       memRegion (s.sp + 13224#64) 8 ∗
       memRegion (s.sp + 13232#64) 8 ∗
       memRegion (s.sp + 13240#64) 8 ∗
       memRegion (s.sp + 13248#64) 8 ∗
       memRegion (s.sp + 13256#64) 8 ∗
       memRegion (s.sp + 13264#64) 8 ∗
       memRegion (s.sp + 13272#64) 8 ∗ F) post := by
  have hcode := fBatch24_hasCode
  obtain ⟨x29, x25, x23, x27, x19, x8, x21⟩ := rk
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z13272 => ?_
  refine SepWP.exists_elim fun z13264 => ?_
  refine SepWP.exists_elim fun z13256 => ?_
  refine SepWP.exists_elim fun z13248 => ?_
  refine SepWP.exists_elim fun z13240 => ?_
  refine SepWP.exists_elim fun z13232 => ?_
  refine SepWP.exists_elim fun z13224 => ?_
  refine SepWP.exists_elim fun z13216 => ?_
  refine SepWP.exists_elim fun z13208 => ?_
  refine SepWP.exists_elim fun z13200 => ?_

  wp_sym_steps 11
  refine next _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm,x8]
  · simp [wp_norm]
  all_goals try rfl
  all_goals
    try simp only [wp_norm]
    clear next hpc hrun hal hcode x29 x25 x23 x27 x19 x8 x21
    try unfold thirdWord
    try unfold middleWord
    try unfold lastWord
    try unfold rev64
    bv_slice

end Reduce

end Harness.Sha2.FBatch24

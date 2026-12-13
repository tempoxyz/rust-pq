import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentHeight
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude


namespace Path

set_option maxHeartbeats 24000000 in
theorem spreadHeight (s : State) (d : Args) (j : Nat) (z448 z456 z464 z472 z480 z488 z496 z504 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216db4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (v0 : s.readVReg128 0#5 = 0#64 ++ (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 24 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 16 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 8 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 0 16))) (r : Lane s d j 0)
    (next : ∀ t : State, t.pc = 0x216dc8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Lane t d j 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      ∀ (c448 c456 c464 c472 c480 c488 c496 c504 : BitVec 64),
      c448 = BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 8 16)) →
      c456 = 0#64 →
      c464 = BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 16 16)) →
      c472 = 0#64 →
      c480 = BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 24 16)) →
      c488 = 0#64 →
      c496 = (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 24 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 16 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 8 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 0 16)) →
      c504 = 0#64 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 448#64) ↦₆₄ c448) ∗
       ((s.sp + 456#64) ↦₆₄ c456) ∗
       ((s.sp + 464#64) ↦₆₄ c464) ∗
       ((s.sp + 472#64) ↦₆₄ c472) ∗
       ((s.sp + 480#64) ↦₆₄ c480) ∗
       ((s.sp + 488#64) ↦₆₄ c488) ∗
       ((s.sp + 496#64) ↦₆₄ c496) ∗
       ((s.sp + 504#64) ↦₆₄ c504) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 448#64) ↦₆₄ z448) ∗
       ((s.sp + 456#64) ↦₆₄ z456) ∗
       ((s.sp + 464#64) ↦₆₄ z464) ∗
       ((s.sp + 472#64) ↦₆₄ z472) ∗
       ((s.sp + 480#64) ↦₆₄ z480) ∗
       ((s.sp + 488#64) ↦₆₄ z488) ∗
       ((s.sp + 496#64) ↦₆₄ z496) ∗
       ((s.sp + 504#64) ↦₆₄ z504) ∗ F) post := by
  have hcode := fpk16_hasCode
  wp_sym_steps 5
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · obtain ⟨x19,x20,x21,x23,x24,x25,x27,x29⟩ := r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> assumption
  · simp [wp_norm]
  all_goals try rfl
  all_goals
    try simp only [wp_norm]
    try simp (config := {decide := true}) only [evalSimdDupScalar,getSimdLane,ite_true,ite_false,BitVec.toNat_ofNat,Nat.reduceMod,Nat.reducePow,Nat.reduceShiftRight,Nat.reduceMul,
      show 1#128 <<< (16 : Nat) - 1#128 = 65535#128 from rfl]
    clear hpc hrun hal hcode next r v0
    bv_slice
set_option maxHeartbeats 16000000 in
theorem openLevel (s : State) (d : Args) (j : Nat)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216d84#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Header s d j)
    (next : ∀ t : State, t.pc = 0x216dc8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Lane t d j 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 512#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 520#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + 448#64) ↦₆₄ BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 8 16))) ∗
       ((s.sp + 456#64) ↦₆₄ 0#64) ∗
       ((s.sp + 464#64) ↦₆₄ BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 16 16))) ∗
       ((s.sp + 472#64) ↦₆₄ 0#64) ∗
       ((s.sp + 480#64) ↦₆₄ BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 24 16))) ∗
       ((s.sp + 488#64) ↦₆₄ 0#64) ∗
       ((s.sp + 496#64) ↦₆₄ (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 24 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 16 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 8 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 0 16))) ∗
       ((s.sp + 504#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 512#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 520#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       memRegion (s.sp + 448#64) 8 ∗
       memRegion (s.sp + 456#64) 8 ∗
       memRegion (s.sp + 464#64) 8 ∗
       memRegion (s.sp + 472#64) 8 ∗
       memRegion (s.sp + 480#64) 8 ∗
       memRegion (s.sp + 488#64) 8 ∗
       memRegion (s.sp + 496#64) 8 ∗
       memRegion (s.sp + 504#64) 8 ∗ F) post := by
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z504 => ?_
  refine SepWP.exists_elim fun z496 => ?_
  refine SepWP.exists_elim fun z488 => ?_
  refine SepWP.exists_elim fun z480 => ?_
  refine SepWP.exists_elim fun z472 => ?_
  refine SepWP.exists_elim fun z464 => ?_
  refine SepWP.exists_elim fun z456 => ?_
  refine SepWP.exists_elim fun z448 => ?_
  refine SepWP.exists_elim fun z360 => ?_
  refine SepWP.exists_elim fun z352 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (levelShift s d j z352 z360 g
    (((s.sp + 448#64) ↦₆₄ z448) ∗
       ((s.sp + 456#64) ↦₆₄ z456) ∗
       ((s.sp + 464#64) ↦₆₄ z464) ∗
       ((s.sp + 472#64) ↦₆₄ z472) ∗
       ((s.sp + 480#64) ↦₆₄ z480) ∗
       ((s.sp + 488#64) ↦₆₄ z488) ∗
       ((s.sp + 496#64) ↦₆₄ z496) ∗
       ((s.sp + 504#64) ↦₆₄ z504) ∗
       F) target post hpc hrun hal r ?_)
  · try frame_perm
  intro u up ur ua us ru cu v0
  refine Harness.Sha2.Sched.pre_eq ?_ (spreadHeight u d j z448 z456 z464 z472 z480 z488 z496 z504
    (((s.sp + 512#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 520#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       F) target post up ur ua v0 ru ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts rt ct c448 c456 c464 c472 c480 c488 c496 c504 h448 h456 h464 h472 h480 h488 h496 h504
  rw [us] at ts ⊢
  subst c448 c456 c464 c472 c480 c488 c496 c504
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts rt (ct.trans cu))
  frame_perm

end Path

end Harness.Sha2.Fpk16

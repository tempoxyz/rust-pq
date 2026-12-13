import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Secret
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Sha2.SignRev
import Harness.Sha2.ThashVals16NeonA
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16
arm64_proof_prelude

set_option maxRecDepth 40000 in
set_option maxHeartbeats 58000000 in
theorem cache (s : State) (d : Info) (dp : BitVec 64) (a k : Nat) (aux par : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215048#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k)
    (x29 : s.readReg64 (.gpr 29#5) = aux)
    (x25 : s.readReg64 (.gpr 25#5) = par)
    (next : ∀ (t : State) (y16 : BitVec 64) (y24 : BitVec 64) (y56 : BitVec 64) (y68 : BitVec 32) (y72 : BitVec 32) (y80 : BitVec 64) (y88 : BitVec 32) (y96 : BitVec 32) (y112 : BitVec 32) (y128 : BitVec 32) (y144 : BitVec 32) (y160 : BitVec 32) (y176 : BitVec 32) (y200 : BitVec 32) (y216 : BitVec 32) (y224 : BitVec 32) (y240 : BitVec 32) (y256 : BitVec 32) (y272 : BitVec 32) (y536 : BitVec 64) (y544 : BitVec 64) (y552 : BitVec 64) (y9144 : BitVec 64),
      t.pc = 0x21516c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 4848#64) →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 0 →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 24#5) = 1#64 →
      (∀ r ∈ [21#5, 28#5], t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧ (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      BitVec.truncate 64 (t.readVReg128 8#5) = (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8))) →
      y16 = aux →
      y24 = par →
      y56 = BitVec.ofNat 64 k →
      y68 = (iv d).2.2.2.2.2.2.2 →
      y72 = (iv d).2.2.2.2.2.2.1 →
      y80 = 0#64 →
      y88 = (iv d).2.2.2.2.2.1 →
      y96 = (iv d).2.2.2.2.1 →
      y112 = ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ 128#8 ++ 0#8) →
      y128 = ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)) →
      y144 = ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8) →
      y160 = ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8) →
      y176 = ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8) →
      y200 = (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8) →
      y216 = (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8))) →
      y224 = (iv d).2.2.2.1 →
      y240 = (iv d).2.2.1 →
      y256 = (iv d).2.1 →
      y272 = (iv d).1 →
      y536 = 0#64 →
      y544 = 1#64 →
      y552 = 0#64 →
      y9144 = dp →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ y16) ∗
       ((s.sp + 24#64) ↦₆₄ y24) ∗
       ((s.sp + 56#64) ↦₆₄ y56) ∗
       ((s.sp + 68#64) ↦₃₂ y68) ∗
       ((s.sp + 72#64) ↦₃₂ y72) ∗
       ((s.sp + 80#64) ↦₆₄ y80) ∗
       ((s.sp + 88#64) ↦₃₂ y88) ∗
       ((s.sp + 96#64) ↦₃₂ y96) ∗
       ((s.sp + 112#64) ↦₃₂ y112) ∗
       ((s.sp + 128#64) ↦₃₂ y128) ∗
       ((s.sp + 144#64) ↦₃₂ y144) ∗
       ((s.sp + 160#64) ↦₃₂ y160) ∗
       ((s.sp + 176#64) ↦₃₂ y176) ∗
       ((s.sp + 200#64) ↦₃₂ y200) ∗
       ((s.sp + 216#64) ↦₃₂ y216) ∗
       ((s.sp + 224#64) ↦₃₂ y224) ∗
       ((s.sp + 240#64) ↦₃₂ y240) ∗
       ((s.sp + 256#64) ↦₃₂ y256) ∗
       ((s.sp + 272#64) ↦₃₂ y272) ∗
       ((s.sp + 536#64) ↦₆₄ y536) ∗
       ((s.sp + 544#64) ↦₆₄ y544) ∗
       ((s.sp + 552#64) ↦₆₄ y552) ∗
       ((s.sp + 9144#64) ↦₆₄ y9144) ∗
       ((s.sp + 296#64) ↦₁₆ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8))) ∗
       ((s.sp + 298#64) ↦₁₆ ((d.sk.getD 3 0#8) ++ (d.sk.getD 2 0#8))) ∗
       ((s.sp + 300#64) ↦₁₆ ((d.sk.getD 5 0#8) ++ (d.sk.getD 4 0#8))) ∗
       ((s.sp + 302#64) ↦₁₆ ((d.sk.getD 7 0#8) ++ (d.sk.getD 6 0#8))) ∗
       ((s.sp + 304#64) ↦₁₆ ((d.sk.getD 9 0#8) ++ (d.sk.getD 8 0#8))) ∗
       ((s.sp + 306#64) ↦₁₆ ((d.sk.getD 11 0#8) ++ (d.sk.getD 10 0#8))) ∗
       ((s.sp + 308#64) ↦₁₆ ((d.sk.getD 13 0#8) ++ (d.sk.getD 12 0#8))) ∗
       ((s.sp + 310#64) ↦₁₆ ((d.sk.getD 15 0#8) ++ (d.sk.getD 14 0#8))) ∗
       ((s.sp + 448#64) ↦₃₂ (iv d).1) ∗
       ((s.sp + 452#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 456#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 460#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 464#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 468#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 472#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 476#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 560#64) ↦₆₄ d.tree) ∗
       ((s.sp + 568#64) ↦₈ 0#8) ∗
       ((s.sp + 576#64) ↦₃₂ d.kp) ∗
       ((s.sp + 4856#64) ↦₆₄ dp) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 68#64) 4 ∗
       memRegion (s.sp + 72#64) 4 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 96#64) 4 ∗
       memRegion (s.sp + 112#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 144#64) 4 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 176#64) 4 ∗
       memRegion (s.sp + 200#64) 4 ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 224#64) 4 ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 256#64) 4 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 536#64) 8 ∗
       memRegion (s.sp + 544#64) 8 ∗
       memRegion (s.sp + 552#64) 8 ∗
       memRegion (s.sp + 9144#64) 8 ∗
       ((s.sp + 296#64) ↦₁₆ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8))) ∗
       ((s.sp + 298#64) ↦₁₆ ((d.sk.getD 3 0#8) ++ (d.sk.getD 2 0#8))) ∗
       ((s.sp + 300#64) ↦₁₆ ((d.sk.getD 5 0#8) ++ (d.sk.getD 4 0#8))) ∗
       ((s.sp + 302#64) ↦₁₆ ((d.sk.getD 7 0#8) ++ (d.sk.getD 6 0#8))) ∗
       ((s.sp + 304#64) ↦₁₆ ((d.sk.getD 9 0#8) ++ (d.sk.getD 8 0#8))) ∗
       ((s.sp + 306#64) ↦₁₆ ((d.sk.getD 11 0#8) ++ (d.sk.getD 10 0#8))) ∗
       ((s.sp + 308#64) ↦₁₆ ((d.sk.getD 13 0#8) ++ (d.sk.getD 12 0#8))) ∗
       ((s.sp + 310#64) ↦₁₆ ((d.sk.getD 15 0#8) ++ (d.sk.getD 14 0#8))) ∗
       ((s.sp + 448#64) ↦₃₂ (iv d).1) ∗
       ((s.sp + 452#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 456#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 460#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 464#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 468#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 472#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 476#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 560#64) ↦₆₄ d.tree) ∗
       ((s.sp + 568#64) ↦₈ 0#8) ∗
       ((s.sp + 576#64) ↦₃₂ d.kp) ∗
       ((s.sp + 4856#64) ↦₆₄ dp) ∗ F) post := by
  have hcode := sign16_hasCode

  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z9144 => ?_
  refine SepWP.exists_elim fun z552 => ?_
  refine SepWP.exists_elim fun z544 => ?_
  refine SepWP.exists_elim fun z536 => ?_
  refine SepWP.exists_elim fun z272 => ?_
  refine SepWP.exists_elim fun z256 => ?_
  refine SepWP.exists_elim fun z240 => ?_
  refine SepWP.exists_elim fun z224 => ?_
  refine SepWP.exists_elim fun z216 => ?_
  refine SepWP.exists_elim fun z200 => ?_
  refine SepWP.exists_elim fun z176 => ?_
  refine SepWP.exists_elim fun z160 => ?_
  refine SepWP.exists_elim fun z144 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  refine SepWP.exists_elim fun z112 => ?_
  refine SepWP.exists_elim fun z96 => ?_
  refine SepWP.exists_elim fun z88 => ?_
  refine SepWP.exists_elim fun z80 => ?_
  refine SepWP.exists_elim fun z72 => ?_
  refine SepWP.exists_elim fun z68 => ?_
  refine SepWP.exists_elim fun z56 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  refine SepWP.exists_elim fun z16 => ?_
  wp_sym_steps 68
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · refine ⟨fun r h => ?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
  all_goals try rfl
  all_goals try exact True.intro
  all_goals clear next hcode hpc hrun hal x26 x27 x29 x25
  all_goals try simp (config := {decide := true}) only [ThashVals16.rv_w, ThashVals16.rv_r64, ThashVals16.rv_pc, ThashVals16.rv_mem, ite_true, ite_false]
  all_goals repeat rw [Signing.reverseLane]
  all_goals try simp only [rev32_64, rev64]
  all_goals bv_slice

end Harness.Sha2.Sign16

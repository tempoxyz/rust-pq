import Harness.Sha2.Xpk24Loop
import Harness.Sha2.Chain24Ok
import Harness.Sha2.Wots24Frame
import Harness.Sha2.ThashVals24Ok
import Harness.Sha2.SchedOk
import Harness.Keep
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Chunks KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.Wots24

theorem run_chains (h : subroutine_ok Harness.Text.textProg 0x21fa00#64 (Chain24.chainWith false true))
    (s : State) (stp bp dp : BitVec 64) (ds : List Nat) (hd : ds.length = 51) (st : List (BitVec 32)) (bs : List (BitVec 8))
    (hst : st.length = 8) (hbs : bs.length = 3264)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21fa00#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = stp)
    (hx1 : s.readReg64 (.gpr 1#5) = bp) (hx2 : s.readReg64 (.gpr 2#5) = 51#64)
    (hx3 : s.readReg64 (.gpr 3#5) = dp) (hx4 : s.readReg64 (.gpr 4#5) = 51#64)
    (hx5 : s.readReg64 (.gpr 5#5) = 0x2003fc#64) (hx6 : s.readReg64 (.gpr 6#5) = 67#64)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((stp ↦ₛ enc32 st) ∗ (bp ↦ₛ chainOut st bs (words ds) fifteensL 51) ∗ (dp ↦ₛ Harness.Shake.WDig.enc ds) ∗ Fifteens ∗ KTab ∗
          stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((stp ↦ₛ enc32 st) ∗ (bp ↦ₛ bs) ∗ (dp ↦ₛ Harness.Shake.WDig.enc ds) ∗ Fifteens ∗ KTab ∗ stackFrameAt s.sp skbFrame ∗ F)
      post := by
  have hdw : (words ds).length = 51 := by simp only [words,List.length_map,hd]
  rw [skb_split800, sepConj_assoc]
  refine SepWP.call_subroutine_frame h
    (x := (stp, st, bp, bs, 51, dp, (words ds), 0x2003fc#64, fifteensL))
    (F := stackFrameAt (s.sp - BitVec.ofNat 64 800) 4496 ∗ F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Chain24.chainWith, Chain24.bounds, Bool.false_eq_true, ↓reduceIte, enc32_words]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    refine ⟨⟨hx0, hx1, hx2, hx3, by rw [hx4, hdw], hx5,
      by rw [hx6, fifteensL_length], hst, by rw [hbs], by rw [hdw] <;> omega,
      by rw [fifteensL_length] <;> omega, by omega, by rw [hdw] <;> omega,
      by rw [fifteensL_length] <;> omega⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [Chain24.chainWith, Chain24.bounds, ↓reduceIte, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Chain24.chainWith, Chain24.bounds, ↓reduceIte, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [Chain24.chainWith, Chain24.bounds, Bool.false_eq_true, ↓reduceIte, enc32_words, skb_split800, sepConj_assoc]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem to_chain (s : State) (seed dp : BitVec 64)
    (tree : BitVec 64) (kp : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220538#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 kp)
    (x22 : s.readReg64 (.gpr 22#5) = tree)
    (next : ∀ t : State, t.pc = 0x21fa00#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x22055c#64 →
      t.readReg64 (.gpr 0#5) = (seed + 64#64) →
      t.readReg64 (.gpr 1#5) = (s.sp + 304#64) →
      t.readReg64 (.gpr 2#5) = 51#64 →
      t.readReg64 (.gpr 3#5) = dp →
      t.readReg64 (.gpr 4#5) = 51#64 →
      t.readReg64 (.gpr 5#5) = 0x2003fc#64 →
      t.readReg64 (.gpr 6#5) = 67#64 →
      t.readReg64 (.gpr 19#5) = seed →
      t.readReg64 (.gpr 29#5) = BitVec.setWidth 64 kp →
      t.readReg64 (.gpr 22#5) = tree →
      SepWP Harness.Text.textProg target t
      (((s.sp + 288#64) ↦₆₄ dp) ∗
       ((s.sp + 296#64) ↦₆₄ 51#64) ∗
       ((s.sp + 32#64) ↦₆₄ seed) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 288#64) ↦₆₄ dp) ∗
       ((s.sp + 296#64) ↦₆₄ 51#64) ∗
       ((s.sp + 32#64) ↦₆₄ seed) ∗ F) post := by
  have hcode := xpk24_hasCode
  wp_sym_steps 9
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simpa only [wp_norm] using x29
  · simpa only [wp_norm] using x22

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem to_hash (s : State) (seed : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (z0 : BitVec 32) (z1 : BitVec 64) (z2 z3 z4 z5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22055c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = seed)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 kp)
    (x22 : s.readReg64 (.gpr 22#5) = tree)
    (next : ∀ t : State, t.pc = 0x22096c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x220594#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 256#64) →
      t.readReg64 (.gpr 1#5) = seed →
      t.readReg64 (.gpr 2#5) = (s.sp + 4592#64) →
      t.readReg64 (.gpr 3#5) = (s.sp + 304#64) →
      t.readReg64 (.gpr 29#5) = BitVec.setWidth 64 kp →
      SepWP Harness.Text.textProg target t
      (((s.sp + 252#64) ↦₃₂ layer) ∗
       Ad (s.sp + 4592#64) layer tree 1#32 kp 0#32 0#32 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 252#64) ↦₃₂ layer) ∗
       Ad (s.sp + 4592#64) z0 z1 z2 z3 z4 z5 ∗ F) post := by
  have hcode := xpk24_hasCode
  simp only [Ad,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 14
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm,x29]

end Harness.Sha2.Xpk24

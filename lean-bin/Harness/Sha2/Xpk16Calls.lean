import Harness.Sha2.Xpk16Loop
import Harness.Sha2.Chain16Ok
import Harness.Sha2.Wots16Frame
import Harness.Sha2.ThashVals16Ok
import Harness.Sha2.SchedOk
import Harness.Keep
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Chunks KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.Wots16

theorem run_chains (h : subroutine_ok Harness.Text.textProg 0x2185f0#64 (Chain16.chainWith false true))
    (s : State) (stp bp dp : BitVec 64) (ds : List Nat) (hd : ds.length = 35) (st : List (BitVec 32)) (bs : List (BitVec 8))
    (hst : st.length = 8) (hbs : bs.length = 2240)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2185f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = stp)
    (hx1 : s.readReg64 (.gpr 1#5) = bp) (hx2 : s.readReg64 (.gpr 2#5) = 35#64)
    (hx3 : s.readReg64 (.gpr 3#5) = dp) (hx4 : s.readReg64 (.gpr 4#5) = 35#64)
    (hx5 : s.readReg64 (.gpr 5#5) = 0x2003fc#64) (hx6 : s.readReg64 (.gpr 6#5) = 67#64)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((stp ↦ₛ enc32 st) ∗ (bp ↦ₛ chainOut st bs (words ds) fifteensL 35) ∗ (dp ↦ₛ Harness.Shake.WDig.enc ds) ∗ Fifteens ∗ KTab ∗
          stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((stp ↦ₛ enc32 st) ∗ (bp ↦ₛ bs) ∗ (dp ↦ₛ Harness.Shake.WDig.enc ds) ∗ Fifteens ∗ KTab ∗ stackFrameAt s.sp skbFrame ∗ F)
      post := by
  have hdw : (words ds).length = 35 := by simp only [words,List.length_map,hd]
  rw [skb_split816, sepConj_assoc]
  refine SepWP.call_subroutine_frame h
    (x := (stp, st, bp, bs, 35, dp, (words ds), 0x2003fc#64, fifteensL))
    (F := stackFrameAt (s.sp - BitVec.ofNat 64 816) 4496 ∗ F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Chain16.chainWith, Chain16.array, Bool.false_eq_true, ↓reduceIte, enc32_words]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    refine ⟨⟨hx0, hx1, hx2, hx3, by rw [hx4, hdw], hx5,
      by rw [hx6, fifteensL_length], hst, by rw [hbs], by rw [hdw] <;> omega,
      by rw [fifteensL_length] <;> omega, by omega, by rw [hdw] <;> omega,
      by rw [fifteensL_length] <;> omega⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [Chain16.chainWith, Chain16.array, ↓reduceIte, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Chain16.chainWith, Chain16.array, ↓reduceIte, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [Chain16.chainWith, Chain16.array, Bool.false_eq_true, ↓reduceIte, enc32_words, skb_split816, sepConj_assoc]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem to_chain (s : State) (seed dp : BitVec 64)
    (kp : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218ee0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp)
    (next : ∀ t : State, t.pc = 0x2185f0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x218f04#64 →
      t.readReg64 (.gpr 0#5) = (seed + 64#64) →
      t.readReg64 (.gpr 1#5) = (s.sp + 208#64) →
      t.readReg64 (.gpr 2#5) = 35#64 →
      t.readReg64 (.gpr 3#5) = dp →
      t.readReg64 (.gpr 4#5) = 35#64 →
      t.readReg64 (.gpr 5#5) = 0x2003fc#64 →
      t.readReg64 (.gpr 6#5) = 67#64 →
      t.readReg64 (.gpr 27#5) = seed →
      t.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp →
      SepWP Harness.Text.textProg target t
      (((s.sp + 192#64) ↦₆₄ dp) ∗
       ((s.sp + 200#64) ↦₆₄ 35#64) ∗
       ((s.sp + 48#64) ↦₆₄ seed) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 192#64) ↦₆₄ dp) ∗
       ((s.sp + 200#64) ↦₆₄ 35#64) ∗
       ((s.sp + 48#64) ↦₆₄ seed) ∗ F) post := by
  have hcode := xpk16_hasCode
  wp_sym_steps 9
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · simpa only [wp_norm] using x22

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem to_hash (s : State) (seed : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (z0 : BitVec 32) (z1 : BitVec 64) (z2 z3 z4 z5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218f04#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = seed)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp)
    (next : ∀ t : State, t.pc = 0x2190c0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x218f40#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 168#64) →
      t.readReg64 (.gpr 1#5) = seed →
      t.readReg64 (.gpr 2#5) = (s.sp + 4496#64) →
      t.readReg64 (.gpr 3#5) = (s.sp + 208#64) →
      t.readReg64 (.gpr 21#5) = tree →
      t.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp →
      t.readReg64 (.gpr 27#5) = seed →
      SepWP Harness.Text.textProg target t
      (((s.sp + 56#64) ↦₆₄ tree) ∗
       ((s.sp + 164#64) ↦₃₂ layer) ∗
       Ad (s.sp + 4496#64) layer tree 1#32 kp 0#32 0#32 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 56#64) ↦₆₄ tree) ∗
       ((s.sp + 164#64) ↦₃₂ layer) ∗
       Ad (s.sp + 4496#64) z0 z1 z2 z3 z4 z5 ∗ F) post := by
  have hcode := xpk16_hasCode
  simp only [Ad,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 15
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · simp [wp_norm,x22]
  · simp [wp_norm,x27]

end Harness.Sha2.Xpk16

import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32WotsMath
import Harness.Sha2.Kg32Specs
import Harness.Sha2.Xpk32Spec
import Harness.Sha2.SignRegs
import Harness.Sha2.Chain32Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32 Harness.Sha2.Chunks
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 13000000 in
theorem signingChains (hms : MemsetOk) (hmc : MemcpyOk)
    (s : State) (stp bp dp : BitVec 64) (ds : List Nat) (hd : ds.length = 67)
    (st : List (BitVec 32)) (bs : List (BitVec 8)) (hst : st.length = 8) (hbs : bs.length = 4288)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x226968#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (lr : s.readReg64 .lr = ret)
    (x0 : s.readReg64 (.gpr 0#5) = stp)
    (x1 : s.readReg64 (.gpr 1#5) = bp)
    (x2 : s.readReg64 (.gpr 2#5) = 67#64)
    (x3 : s.readReg64 (.gpr 3#5) = 0x2002f0#64)
    (x4 : s.readReg64 (.gpr 4#5) = 67#64)
    (x5 : s.readReg64 (.gpr 5#5) = dp)
    (x6 : s.readReg64 (.gpr 6#5) = 67#64)
    (next : ∀ t : State, t.pc = ret → t.status = .Running → t.spAligned = true →
      t.sp = s.sp → CalleeSavedPreserved s t →
      SepWP Harness.Text.textProg target t
      ((stp ↦ₛ enc32 st) ∗
       (bp ↦ₛ chainOut st bs zerosL (words ds) 67) ∗
       Zeros ∗
       (dp ↦ₛ Shake.WDig.enc ds) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((stp ↦ₛ enc32 st) ∗
       (bp ↦ₛ bs) ∗
       Zeros ∗
       (dp ↦ₛ Shake.WDig.enc ds) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post := by
  have hdw : (words ds).length = 67 := by simp only [words,List.length_map,hd]
  have hz : zerosL.length = 67 := by simp [zerosL]
  refine SepWP.call_subroutine_frame (Chain32.chain_with true false hms hmc)
    (x := (stp,st,bp,bs,67,0x2002f0#64,zerosL,dp,words ds)) (F := F) hpc hrun hal lr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Chain32.chainWith,Chain32.bounds,Bool.false_eq_true,↓reduceIte,enc32_words]
    rw [sepConj_assoc,satisfies_pure_sepConj]
    refine ⟨⟨x0,x1,x2,x3,by rw [x4,hz],x5,by rw [x6,hdw],hst,by rw [hbs],
      by omega, by omega, by decide, by omega, by omega⟩,by simpa only [sepConj_assoc] using hm⟩
  · intro R sf _ h
    simp only [Chain32.chainWith,Chain32.bounds,↓reduceIte,satisfies_pure_sepConj] at h
    exact h.1
  · intro R code sf _ h
    simp only [Chain32.chainWith,Chain32.bounds,↓reduceIte,satisfies_pure_sepConj] at h
    exact h.1
  · intro t tp tr ts ct
    have ta : t.spAligned = true := by unfold State.spAligned at *;rw [ts];exact hal
    refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ct)
    simp only [Chain32.chainWith,Chain32.bounds,Bool.false_eq_true,↓reduceIte,enc32_words,sepConj_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 22000000 in
theorem chainToDigit (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (dp : BitVec 64) (hmsg : msg.length = 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2233b0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)

    (next : ∀ t : State, t.pc = 0x2233d8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [20#5, 21#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 616#64) ↦ₛ (chainSign pk sk msg layer tree kp)) ∗
       ((s.sp + 4904#64) ↦ₛ List.replicate 0 0#8) ∗
       ((s.sp + 472#64) ↦ₛ enc32 (seedSt pk)) ∗
       Zeros ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (dp ↦ₛ Shake.WDig.enc (Shake.WDig32.wdig msg)) ∗
       ((s.sp + 600#64) ↦₆₄ dp) ∗
       ((s.sp + 608#64) ↦₆₄ 67#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 616#64) ↦ₛ (skRes (seedSt pk) layer tree 0#32 kp sk ++ List.replicate 0 0#8)) ∗
       ((s.sp + 472#64) ↦ₛ enc32 (seedSt pk)) ∗
       Zeros ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (dp ↦ₛ Shake.WDig.enc (Shake.WDig32.wdig msg)) ∗
       ((s.sp + 600#64) ↦₆₄ dp) ∗
       ((s.sp + 608#64) ↦₆₄ 67#64) ∗ F) post := by
  have hcode := sign32_hasCode
  rw [pointsToBytes_append,skRes_length]
  simp only [BitVec.add_assoc,BitVec.reduceAdd]
  wp_sym_steps 10
  refine Harness.Sha2.Sched.pre_eq ?_ (signingChains hms hmc _
    (s.sp + 472#64) (s.sp + 616#64) dp (Shake.WDig32.wdig msg) (Shake.Xpk32.wdig_length _ hmsg)
    (seedSt pk) (skRes (seedSt pk) layer tree 0#32 kp sk) (seedSt_length _) (skRes_length ..)
    (((s.sp + 4904#64) ↦ₛ List.replicate 0 0#8) ∗ ((s.sp + 600#64) ↦₆₄ dp) ∗
       ((s.sp + 608#64) ↦₆₄ 67#64) ∗ F) 0x2233d8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [State.sp_setPC,State.sp_writeReg64,reduceCtorEq,ite_false];frame_perm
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
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by rw [ts];try simp only [wp_norm]) ?_)
  · simp only [chainSign,State.sp_setPC,State.sp_writeReg64,reduceCtorEq,ite_false];frame_perm
  have h := KeepRegsV.mono (rs' := [20#5, 21#5, 23#5, 24#5, 27#5, 28#5, 29#5]) (by decide) (Signing.saved ct)
  refine ⟨fun r m => ?_,trivial,?_⟩
  · rw [h.1 r m]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · rw [h.2.2];simp [wp_norm]

end Harness.Sha2.Sign32

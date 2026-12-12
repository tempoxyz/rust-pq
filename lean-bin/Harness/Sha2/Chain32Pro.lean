import Harness.Sha2.Chain32Outer
import Harness.Sha2.Sha256FromOk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain32
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem cpro (s : State) (S stp bp c3 c5 : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32)
    (len lS lE : Nat) (hn : len < 2 ^ 32) (hnS : len ≤ lS) (hnE : len ≤ lE) (hlS : lS < 2 ^ 61)
    (hlE : lE < 2 ^ 61) (u16 u24 u32 u56 u688 u704 u712 u720 u728 u736 u744 u752 u760 u768 u776 u784 u792 : BitVec 64) (u72 u76 u80 u84 u88 u92 u96 u100 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x226968#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hS : S = s.sp - 800#64)
    (hx0 : s.readReg64 (.gpr 0#5) = stp)
    (hx1 : s.readReg64 (.gpr 1#5) = bp)
    (hx2 : s.readReg64 (.gpr 2#5) = (BitVec.ofNat 64 len))
    (hx3 : s.readReg64 (.gpr 3#5) = c3)
    (hx4 : s.readReg64 (.gpr 4#5) = (BitVec.ofNat 64 lS))
    (hx5 : s.readReg64 (.gpr 5#5) = c5)
    (hx6 : s.readReg64 (.gpr 6#5) = (BitVec.ofNat 64 lE))
    (hz : len = 0 → ∀ sf : State, sf.pc = 0x2270a8#64 →
      sf.status = .Running → sf.spAligned = true → sf.sp = S →
      calleeSavedVRegs sf = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target sf
        (((S + 688#64) ↦₆₄ BitVec.truncate 64 (s.readVReg128 8#5)) ∗
       ((S + 704#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
       ((S + 712#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
       ((S + 720#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗
       ((S + 728#64) ↦₆₄ s.readReg64 (.gpr 27#5)) ∗
       ((S + 736#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
       ((S + 744#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
       ((S + 752#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
       ((S + 760#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
       ((S + 768#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
       ((S + 776#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
       ((S + 784#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
       ((S + 792#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗
       ((S + 16#64) ↦₆₄ u16) ∗
       ((S + 24#64) ↦₆₄ u24) ∗
       ((S + 32#64) ↦₆₄ u32) ∗
       ((S + 56#64) ↦₆₄ u56) ∗
       ((S + 96#64) ↦₃₂ u96) ∗
       ((S + 72#64) ↦₃₂ u72) ∗
       ((S + 76#64) ↦₃₂ u76) ∗
       ((S + 80#64) ↦₃₂ u80) ∗
       ((S + 100#64) ↦₃₂ u100) ∗
       ((S + 84#64) ↦₃₂ u84) ∗
       ((S + 88#64) ↦₃₂ u88) ∗
       ((S + 92#64) ↦₃₂ u92) ∗
       (stp ↦₃₂ w0) ∗
       ((stp + 4#64) ↦₃₂ w1) ∗
       ((stp + 8#64) ↦₃₂ w2) ∗
       ((stp + 12#64) ↦₃₂ w3) ∗
       ((stp + 16#64) ↦₃₂ w4) ∗
       ((stp + 20#64) ↦₃₂ w5) ∗
       ((stp + 24#64) ↦₃₂ w6) ∗
       ((stp + 28#64) ↦₃₂ w7) ∗
       F) post)
    (hnz : len ≠ 0 → ∀ sf : State, sf.pc = 0x226b3c#64 →
      sf.status = .Running → sf.spAligned = true → sf.sp = S →
      sf.readReg64 (.gpr 12#5) = bp →
      sf.readReg64 (.gpr 1#5) = 0#64 →
      sf.readReg64 (.gpr 3#5) = c3 →
      sf.readReg64 (.gpr 5#5) = c5 →
      sf.readReg64 (.gpr 23#5) = 0x200708#64 →
      sf.readReg64 (.gpr 24#5) = (S + 432#64) →
      calleeSavedVRegs sf = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target sf
        (((S + 688#64) ↦₆₄ BitVec.truncate 64 (s.readVReg128 8#5)) ∗
       ((S + 704#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
       ((S + 712#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
       ((S + 720#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗
       ((S + 728#64) ↦₆₄ s.readReg64 (.gpr 27#5)) ∗
       ((S + 736#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
       ((S + 744#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
       ((S + 752#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
       ((S + 760#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
       ((S + 768#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
       ((S + 776#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
       ((S + 784#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
       ((S + 792#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗
       ((S + 16#64) ↦₆₄ bp) ∗
       ((S + 24#64) ↦₆₄ c3) ∗
       ((S + 32#64) ↦₆₄ c5) ∗
       ((S + 56#64) ↦₆₄ (BitVec.ofNat 64 len)) ∗
       ((S + 96#64) ↦₃₂ w0) ∗
       ((S + 72#64) ↦₃₂ w1) ∗
       ((S + 76#64) ↦₃₂ w2) ∗
       ((S + 80#64) ↦₃₂ w3) ∗
       ((S + 100#64) ↦₃₂ w4) ∗
       ((S + 84#64) ↦₃₂ w5) ∗
       ((S + 88#64) ↦₃₂ w6) ∗
       ((S + 92#64) ↦₃₂ w7) ∗
       (stp ↦₃₂ w0) ∗
       ((stp + 4#64) ↦₃₂ w1) ∗
       ((stp + 8#64) ↦₃₂ w2) ∗
       ((stp + 12#64) ↦₃₂ w3) ∗
       ((stp + 16#64) ↦₃₂ w4) ∗
       ((stp + 20#64) ↦₃₂ w5) ∗
       ((stp + 24#64) ↦₃₂ w6) ∗
       ((stp + 28#64) ↦₃₂ w7) ∗
       F) post) :
    SepWP Harness.Text.textProg target s
      (((S + 688#64) ↦₆₄ u688) ∗
       ((S + 704#64) ↦₆₄ u704) ∗
       ((S + 712#64) ↦₆₄ u712) ∗
       ((S + 720#64) ↦₆₄ u720) ∗
       ((S + 728#64) ↦₆₄ u728) ∗
       ((S + 736#64) ↦₆₄ u736) ∗
       ((S + 744#64) ↦₆₄ u744) ∗
       ((S + 752#64) ↦₆₄ u752) ∗
       ((S + 760#64) ↦₆₄ u760) ∗
       ((S + 768#64) ↦₆₄ u768) ∗
       ((S + 776#64) ↦₆₄ u776) ∗
       ((S + 784#64) ↦₆₄ u784) ∗
       ((S + 792#64) ↦₆₄ u792) ∗
       ((S + 16#64) ↦₆₄ u16) ∗
       ((S + 24#64) ↦₆₄ u24) ∗
       ((S + 32#64) ↦₆₄ u32) ∗
       ((S + 56#64) ↦₆₄ u56) ∗
       ((S + 96#64) ↦₃₂ u96) ∗
       ((S + 72#64) ↦₃₂ u72) ∗
       ((S + 76#64) ↦₃₂ u76) ∗
       ((S + 80#64) ↦₃₂ u80) ∗
       ((S + 100#64) ↦₃₂ u100) ∗
       ((S + 84#64) ↦₃₂ u84) ∗
       ((S + 88#64) ↦₃₂ u88) ∗
       ((S + 92#64) ↦₃₂ u92) ∗
       (stp ↦₃₂ w0) ∗
       ((stp + 4#64) ↦₃₂ w1) ∗
       ((stp + 8#64) ↦₃₂ w2) ∗
       ((stp + 12#64) ↦₃₂ w3) ∗
       ((stp + 16#64) ↦₃₂ w4) ∗
       ((stp + 20#64) ↦₃₂ w5) ∗
       ((stp + 24#64) ↦₃₂ w6) ∗
       ((stp + 28#64) ↦₃₂ w7) ∗
       F) post := by
  have hcode := chain_hasCode
  have h1 := ult_iff lS len (by omega) (by omega)
  have h2 := ult_iff lE len (by omega) (by omega)
  have h3 : decide (lS < len) = false := by simp; omega
  have h4 : decide (lE < len) = false := by simp; omega
  subst hS hx0 hx1 hx3 hx5
  by_cases h : len = 0
  · subst h
    wp_sym_steps 13
    refine hz rfl _ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm]
    · simp [wp_norm,hrun]
    · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
    · simp [wp_norm]
    · simp [wp_norm]
  · have h5 : BitVec.ofNat 64 len ≠ 0#64 := by bv_omega
    have h6 : (BitVec.ofNat 64 len == 0#64) = false := by simpa using h5
    wp_sym_steps 30
    refine hnz h _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
      | (simp [wp_norm,hrun] <;> assumption)

set_option maxHeartbeats 16000000 in
theorem cepi (s : State) (S vD v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x2270a8#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hsp : s.sp = S)
    (next : ∀ sf : State, sf.pc = v30 → sf.status = .Running → sf.sp = S + 800#64 →
      sf.readReg64 (.gpr 19#5) = v19 →
      sf.readReg64 (.gpr 20#5) = v20 →
      sf.readReg64 (.gpr 21#5) = v21 →
      sf.readReg64 (.gpr 22#5) = v22 →
      sf.readReg64 (.gpr 23#5) = v23 →
      sf.readReg64 (.gpr 24#5) = v24 →
      sf.readReg64 (.gpr 25#5) = v25 →
      sf.readReg64 (.gpr 26#5) = v26 →
      sf.readReg64 (.gpr 27#5) = v27 →
      sf.readReg64 (.gpr 28#5) = v28 →
      sf.readReg64 (.gpr 29#5) = v29 →
      (calleeSavedVRegs sf).1 = vD → (calleeSavedVRegs sf).2 = (calleeSavedVRegs s).2 →
      SepWP Harness.Text.textProg target sf (((S + 688#64) ↦₆₄ vD) ∗
       ((S + 704#64) ↦₆₄ v29) ∗
       ((S + 712#64) ↦₆₄ v30) ∗
       ((S + 720#64) ↦₆₄ v28) ∗
       ((S + 728#64) ↦₆₄ v27) ∗
       ((S + 736#64) ↦₆₄ v26) ∗
       ((S + 744#64) ↦₆₄ v25) ∗
       ((S + 752#64) ↦₆₄ v24) ∗
       ((S + 760#64) ↦₆₄ v23) ∗
       ((S + 768#64) ↦₆₄ v22) ∗
       ((S + 776#64) ↦₆₄ v21) ∗
       ((S + 784#64) ↦₆₄ v20) ∗
       ((S + 792#64) ↦₆₄ v19) ∗ F) post) :
    SepWP Harness.Text.textProg target s (((S + 688#64) ↦₆₄ vD) ∗
       ((S + 704#64) ↦₆₄ v29) ∗
       ((S + 712#64) ↦₆₄ v30) ∗
       ((S + 720#64) ↦₆₄ v28) ∗
       ((S + 728#64) ↦₆₄ v27) ∗
       ((S + 736#64) ↦₆₄ v26) ∗
       ((S + 744#64) ↦₆₄ v25) ∗
       ((S + 752#64) ↦₆₄ v24) ∗
       ((S + 760#64) ↦₆₄ v23) ∗
       ((S + 768#64) ↦₆₄ v22) ∗
       ((S + 776#64) ↦₆₄ v21) ∗
       ((S + 784#64) ↦₆₄ v20) ∗
       ((S + 792#64) ↦₆₄ v19) ∗ F) post := by
  have hcode := chain_hasCode
  subst hsp
  wp_sym_steps 9
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (solve | simp [wp_norm,hrun])
    | simp [wp_norm,calleeSavedVRegs,VRegFile.calleeSaved]

end Harness.Sha2.Chain32

import Harness.Sha2.Xmss32Leaf
import Harness.Sha2.Xmss32Pair
import Harness.Sha2.Xmss16Rec
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xmss32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched KeccakBin.Round
arm64_proof_prelude

theorem frame_split (sp : BitVec 64) (z : Nat) (hz : z < 32) :
    stackFrameAt sp (xFrame z) = stackFrameAt sp 1376 ∗ stackFrameAt (sp - BitVec.ofNat 64 1376) (xFrame z - 1376) := by
  have e : xFrame z = 1376 + (xFrame z - 1376) := by simp only [xFrame, wotsFrame, skbFrame]; omega
  conv => lhs; rw [e]
  exact stackFrameAt_split sp 1376 _ (by simp only [xFrame, wotsFrame, skbFrame]; omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem recurse (hms : MemsetOk) (hmc : MemcpyOk) (k : Nat) (hk : k+1 < 32)
    (ih : subroutine_ok Harness.Text.textProg 0x2270d0#64 (xmssSpec k)) :
    Node (k+1) := by
  intro s sk pk hsk F target post hpc hrun hal hout hx3 next
  change s.pc = 0x2270f0#64 at hpc
  have hcode := xmss_hasCode
  rw [below,memRegion_split' (b := s.sp) (N := 224) (n := 32) (k := 192) (b' := s.sp + 32#64) rfl rfl (by decide),
    memRegion_split' (b := s.sp + 32#64) (N := 192) (n := 22) (k := 170) (b' := s.sp + 54#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 54#64) (N := 170) (n := 32) (k := 138) (b' := s.sp + 86#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 86#64) (N := 138) (n := 32) (k := 106) (b' := s.sp + 118#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 118#64) (N := 106) (n := 42) (k := 64) (b' := s.sp + 160#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  wp_sym_steps 12
  refine sepWP_of_pre_eq ?_ (call_xmss k ih _ (s.sp + 54#64) (s.readReg64 (.gpr 1#5)) (s.readReg64 (.gpr 4#5)) sk pk
    ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) (((s.readReg64 (.gpr 2#5)).truncate 32) <<< 1) hsk (by omega)
    (memRegion (s.readReg64 (.gpr 0#5)) 32 ∗ memRegion s.sp 32 ∗ memRegion (s.sp + 32#64) 22 ∗
        memRegion (s.sp + 118#64) 42 ∗ memRegion (s.sp + 160#64) 64 ∗ memRegion (s.sp + 86#64) 32 ∗ F) 0x227120#64 target post ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_)
  · simp only [wp_norm]; frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
    all_goals omega
  · simp only [wp_norm]
    have h3 := congrArg BitVec.toNat hx3
    apply BitVec.eq_of_toNat_eq
    simp at h3 ⊢
    omega
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro s1 p1 r1 a1 sd1 cs1
  have hk1 : KeepRegs [27#5,28#5] s s1 := by
    refine KeepRegs.trans ⟨by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [wp_norm], by simp [wp_norm], by simp [wp_norm]⟩ (KeepRegs.of_calleeSaved (by decide) cs1)
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := cs1
  simp only [wp_norm] at sd1 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv

  simp only [wp_norm]
  wp_sym_steps 9
  refine sepWP_of_pre_eq ?_ (call_xmss k ih _ (s.sp + 86#64) (s.readReg64 (.gpr 1#5)) (s.readReg64 (.gpr 4#5)) sk pk
    ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) ((((s.readReg64 (.gpr 2#5)).truncate 32) <<< 1) ||| 1#32) hsk (by omega)
    (memRegion (s.readReg64 (.gpr 0#5)) 32 ∗ memRegion s.sp 32 ∗ memRegion (s.sp + 32#64) 22 ∗
        memRegion (s.sp + 118#64) 42 ∗ memRegion (s.sp + 160#64) 64 ∗ ((s.sp + 54#64) ↦ₛ xmssS pk sk ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) k (((s.readReg64 (.gpr 2#5)).truncate 32) <<< 1)) ∗ F) 0x227144#64 target post ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_)
  · simp only [wp_norm,sd1]; frame_perm
  · simp [wp_norm]
  · simp [wp_norm,r1]
  · unfold State.spAligned at *; simpa [wp_norm] using a1
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; exact Xmss16.bfi_eq _
  · simp only [wp_norm]
    have h3 := congrArg BitVec.toNat hx3
    apply BitVec.eq_of_toNat_eq
    simp at h3 ⊢
    omega
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro s2 p2 r2 a2 sd2 cs2
  have hk2 : KeepRegs [27#5,28#5] s1 s2 := by
    refine KeepRegs.trans ⟨by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [wp_norm], by simp [wp_norm], by simp [wp_norm]⟩ (KeepRegs.of_calleeSaved (by decide) cs2)
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := cs2
  simp only [wp_norm] at sd2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv

  have sp2 := sd2.trans sd1
  simp only [wp_norm,sd1,RoX,RoW]
  rw [frame_split s.sp k (by omega)]
  refine sepWP_of_pre_eq ?_ (pair hms hmc s2 (s.readReg64 (.gpr 0#5)) (s.readReg64 (.gpr 4#5))
    ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) (BitVec.ofNat 32 (k+1)) ((s.readReg64 (.gpr 2#5)).truncate 32)
    (seedSt512 pk) (xmssS pk sk ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) k (((s.readReg64 (.gpr 2#5)).truncate 32) <<< 1)) (xmssS pk sk ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) k ((((s.readReg64 (.gpr 2#5)).truncate 32) <<< 1) ||| 1#32))
    (seedSt512_length _) (xmssS_length ..) (xmssS_length ..)
    (((s.readReg64 (.gpr 1#5)) ↦ₛ sk) ∗ (((s.readReg64 (.gpr 4#5)) + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
      SF256.KTab ∗ ThashVals16.Tab2 ∗ Zeros ∗ Fifteens ∗ Ones ∗
      stackFrameAt (s.sp - BitVec.ofNat 64 1376) (xFrame k - 1376) ∗ F) target post p2 r2 a2 ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_)
  · rw [sp2]; frame_perm
  · rw [d19,c19,hout]
  · rw [d20,c20]
  · rw [d21,c21]
  · rw [d23,c23]
  · rw [d24,c24,sp2]
  · rw [d25,c25]
  · rw [d26,c26,← hx3]
  intro t pt rt at' st' ht
  refine sepWP_of_pre_eq ?_ (next t pt rt at' (st'.trans sp2) (hk1.trans (hk2.trans ht)))
  rw [sp2,below,xmssS,memRegion_split' (b := s.sp) (N := 224) (n := 32) (k := 192) (b' := s.sp + 32#64) rfl rfl (by decide),
    memRegion_split' (b := s.sp + 32#64) (N := 192) (n := 128) (k := 64) (b' := s.sp + 160#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [RoX,RoW]
  rw [frame_split s.sp k (by omega)]
  frame_perm

end Harness.Sha2.Xmss32

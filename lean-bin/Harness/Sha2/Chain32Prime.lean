import Harness.Sha2.Chain32Pack
import Harness.Sha2.Chain32Middle
import Harness.Sha2.Chain16Step
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain32
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

theorem words (p : BitVec 64) (W0 W1 W2 W3 W4 W5 W6 W7 W8 W9 W10 W11 W12 W13 W14 W15 : BitVec 32) :
    (p ↦ₛ enc32 [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15]) =
      ((p ↦₆₄ (W1 ++ W0)) ∗
       ((p + 8#64) ↦₆₄ (W3 ++ W2)) ∗
       ((p + 16#64) ↦₃₂ W4) ∗
       ((p + 20#64) ↦₃₂ W5) ∗
       ((p + 24#64) ↦₃₂ W6) ∗
       ((p + 28#64) ↦₃₂ W7) ∗
       ((p + 32#64) ↦₃₂ W8) ∗
       ((p + 36#64) ↦₃₂ W9) ∗
       ((p + 40#64) ↦₃₂ W10) ∗
       ((p + 44#64) ↦₃₂ W11) ∗
       ((p + 48#64) ↦₃₂ W12) ∗
       ((p + 52#64) ↦₃₂ W13) ∗
       ((p + 56#64) ↦₆₄ (W15 ++ W14))) := by
  rw [words16]
  simp only [pointsTo64_split32, Chain16.ex_lo, Chain16.ex_hi,
    BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

set_option maxHeartbeats 16000000 in
/-- Insert the address counter into the next block, then put its big-endian
words into the message schedule. -/
theorem prime (hms : MemsetOk) (s : State) (W0 W1 W2 W3 W14 W15 : BitVec 32)
    (c16 c17 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47 c48 c49 c50 c51 c52 c53 c54 c55 t0 t1 t2 t3 : BitVec 8) (h16 : BitVec 16) (u104 u140 u148 u152 u700 : BitVec 32)
    (B : List (BitVec 8)) (hB : Spec.SHA256.blockWords B = [W0, W1, W2, W3, (c16 ++ c17 ++ t3 ++ t2), (t1 ++ t0 ++ c22 ++ c23), (c24 ++ c25 ++ c26 ++ c27), (c28 ++ c29 ++ c30 ++ c31), (c32 ++ c33 ++ c34 ++ c35), (c36 ++ c37 ++ c38 ++ c39), (c40 ++ c41 ++ c42 ++ c43), (c44 ++ c45 ++ c46 ++ c47), (c48 ++ c49 ++ c50 ++ c51), (c52 ++ c53 ++ c54 ++ c55), W14, W15])
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x226de8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hw : s.readReg64 (.gpr 24#5) = (s.sp + 432#64))
    (hd8 : BitVec.truncate 64 (s.readVReg128 8#5) = (W15 ++ W14))
    (h11 : s.readReg64 (.gpr 11#5) = BitVec.setWidth 64 (t3 ++ t2 ++ t1 ++ t0))
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (h16 ++ c23 ++ c22))
    (h19 : s.readReg64 (.gpr 19#5) = BitVec.setWidth 64 (c27 ++ c26 ++ c25 ++ c24))
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (c31 ++ c30 ++ c29 ++ c28))
    (h26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (c35 ++ c34 ++ c33 ++ c32))
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (c39 ++ c38 ++ c37 ++ c36))
    (h20 : s.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (c43 ++ c42 ++ c41 ++ c40))
    (h6 : s.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (c55 ++ c54 ++ c53 ++ c52))
    (next : ∀ sf : State, sf.pc = 0x226e94#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 (.gpr 8#5) = 0#64 →
      KeepRegsV [23#5, 24#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 432#64) ↦ₛ enc32 (Spec.SHA256.blockWords B)) ∗ ((s.sp + 496#64) ↦ₛ List.replicate 192 0#8) ∗
         ((s.sp + 108#64) ↦₃₂ (0#16 ++ c17 ++ c16)) ∗
       ((s.sp + 112#64) ↦₆₄ (W1 ++ W0)) ∗
       ((s.sp + 120#64) ↦₆₄ (W3 ++ W2)) ∗ ((s.sp + 696#64) ↦₃₂ (c47 ++ c46 ++ c45 ++ c44)) ∗
       ((s.sp + 156#64) ↦₃₂ (c51 ++ c50 ++ c49 ++ c48)) ∗
       ((s.sp + 104#64) ↦₃₂ BitVec.setWidth 32 t1) ∗
       ((s.sp + 148#64) ↦₃₂ (t2 ++ t3 ++ c17 ++ c16)) ∗
       ((s.sp + 700#64) ↦₃₂ (t3 ++ t2 ++ t1 ++ t0)) ∗
       ((s.sp + 152#64) ↦₃₂ (c55 ++ c54 ++ c53 ++ c52)) ∗
       ((s.sp + 140#64) ↦₃₂ (0#16 ++ t0 ++ 0#8)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 432#64) 256 ∗ ((s.sp + 108#64) ↦₃₂ (0#16 ++ c17 ++ c16)) ∗
       ((s.sp + 112#64) ↦₆₄ (W1 ++ W0)) ∗
       ((s.sp + 120#64) ↦₆₄ (W3 ++ W2)) ∗ ((s.sp + 696#64) ↦₃₂ (c47 ++ c46 ++ c45 ++ c44)) ∗
       ((s.sp + 156#64) ↦₃₂ (c51 ++ c50 ++ c49 ++ c48)) ∗
       ((s.sp + 104#64) ↦₃₂ u104) ∗
       ((s.sp + 140#64) ↦₃₂ u140) ∗
       ((s.sp + 148#64) ↦₃₂ u148) ∗
       ((s.sp + 152#64) ↦₃₂ u152) ∗
       ((s.sp + 700#64) ↦₃₂ u700) ∗ F) post := by
  have hcode := chain_hasCode
  rw [memRegion_split' (b := s.sp + 432#64) (N := 256) (n := 8) (k := 248) (b' := s.sp + 440#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 440#64) (N := 248) (n := 8) (k := 240) (b' := s.sp + 448#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 448#64) (N := 240) (n := 4) (k := 236) (b' := s.sp + 452#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 452#64) (N := 236) (n := 4) (k := 232) (b' := s.sp + 456#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 456#64) (N := 232) (n := 4) (k := 228) (b' := s.sp + 460#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 460#64) (N := 228) (n := 4) (k := 224) (b' := s.sp + 464#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 464#64) (N := 224) (n := 4) (k := 220) (b' := s.sp + 468#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 468#64) (N := 220) (n := 4) (k := 216) (b' := s.sp + 472#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 472#64) (N := 216) (n := 4) (k := 212) (b' := s.sp + 476#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 476#64) (N := 212) (n := 4) (k := 208) (b' := s.sp + 480#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 480#64) (N := 208) (n := 4) (k := 204) (b' := s.sp + 484#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 484#64) (N := 204) (n := 4) (k := 200) (b' := s.sp + 488#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 488#64) (N := 200) (n := 8) (k := 192) (b' := s.sp + 496#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun u488 => ?_
  refine SepWP.exists_elim fun u484 => ?_
  refine SepWP.exists_elim fun u480 => ?_
  refine SepWP.exists_elim fun u476 => ?_
  refine SepWP.exists_elim fun u472 => ?_
  refine SepWP.exists_elim fun u468 => ?_
  refine SepWP.exists_elim fun u464 => ?_
  refine SepWP.exists_elim fun u460 => ?_
  refine SepWP.exists_elim fun u456 => ?_
  refine SepWP.exists_elim fun u452 => ?_
  refine SepWP.exists_elim fun u448 => ?_
  refine SepWP.exists_elim fun u440 => ?_
  refine SepWP.exists_elim fun u432 => ?_
  wp_sym_steps 8
  wp_reframe [memRegion (s.sp + 496#64) 192]
  refine call_memset hms _ (s.sp + 496#64) 0#8 192 (by decide) _ 0x226e08#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t p r al sp k _
  obtain ⟨y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29,cv⟩ := k
  simp only [wp_norm] at sp y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 cv
  refine Sched.pre_eq ?_ (pack t c16 c17 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47 c48 c49 c50 c51 c52 c53 c54 c55 t0 t1 t2 t3 h16
    (W1 ++ W0) (W3 ++ W2) u432 u440 u488
    u448 u452 u456 u460 u464 u468 u472 u476 u480 u484 u104 u140 u148 u152
    (((s.sp + 496#64) ↦ₛ List.replicate 192 0#8) ∗ F) _ _ p r al ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [sp]; frame_perm
  · rw [y21,Chain16.rev4]
  · rw [y22,Chain16.rev4,Chain16.p1_x19a]
  · rw [y28]; exact h28
  · rw [y19]; exact h19
  · rw [y25]; exact h25
  · rw [y26]; exact h26
  · rw [y29]; exact h29
  · rw [y20]; exact h20
  · rw [y27]
  intro sf pc run af spf h8 kp
  refine Sched.pre_eq ?_ (next sf pc run af (spf.trans sp) h8 ?_)
  · rw [hB,words,sp]
    have hd : BitVec.truncate 64 (t.readVReg128 8#5) = W15 ++ W14 := by
      refine Eq.trans ?_ hd8
      simpa [calleeSavedVRegs, VRegFile.calleeSaved, State.readVReg128] using congrArg Prod.fst cv
    rw [hd]
    simp only [BitVec.add_assoc,BitVec.reduceAdd]; ac_rfl
  · refine KeepRegsV.trans ?_ kp
    exact ⟨by
      intro i hi
      simp at hi
      rcases hi with rfl | rfl <;> assumption, trivial,cv⟩

end Harness.Sha2.Chain32

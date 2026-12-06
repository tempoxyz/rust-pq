/-
`fors_pk_from_sig::<16>`'s frame: the prologue (`0x2289d0`: saves, the 560-byte frame, the
arguments, the empty digit vector, `K ≠ 0`) and the epilogue (`0x228e94`: restores and `ret`).
-/
import Harness.Shake.Fpk16Mid
import Harness.Shake.Xmss16Frame
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Xmss16

namespace Harness.Shake.Fpk16

arm64_proof_prelude

theorem sw32 (x : Nat) (h : x < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x)) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- `mvn (lsl -1, a)`: the digit mask `2^a - 1`. -/
theorem mask_val : ∀ (a : Nat), a < 24 →
    BitVec.setWidth 64 (BitVec.setWidth 32 (~~~BitVec.setWidth 64
      (4294967295#32 <<< ((BitVec.setWidth 32 (BitVec.ofNat 64 a)).toNat % 32)))) =
      BitVec.ofNat 64 (2 ^ a - 1)
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | 5, _ => by decide
  | 6, _ => by decide
  | 7, _ => by decide
  | 8, _ => by decide
  | 9, _ => by decide
  | 10, _ => by decide
  | 11, _ => by decide
  | 12, _ => by decide
  | 13, _ => by decide
  | 14, _ => by decide
  | 15, _ => by decide
  | 16, _ => by decide
  | 17, _ => by decide
  | 18, _ => by decide
  | 19, _ => by decide
  | 20, _ => by decide
  | 21, _ => by decide
  | 22, _ => by decide
  | 23, _ => by decide
  | _ + 24, h => absurd h (by omega)

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- The prologue: save, open the 560-byte frame, store the arguments, empty digit vector, and
(for `K ≠ 0`) the `base_2b` registers; ends at the loop header `0x228a78`. -/
theorem fpro (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 c40 c64 c72 c80 c88 c320 c328 c336 : BitVec 64)
    (a K : Nat) (ha : a < 24) (hK0 : 0 < K) (hK32 : K < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2289d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 K)
    (hnext : ∀ s' : State, s'.pc = 0x228a78#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp - 656#64 →
      s'.readReg64 (.gpr 8#5) = 4#64 → s'.readReg64 (.gpr 19#5) = 4#64 →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 0 → s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 0 → s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 K →
      s'.readReg64 (.gpr 25#5) = s.readReg64 (.gpr 6#5) →
      s'.readReg64 (.gpr 26#5) = s.readReg64 (.gpr 5#5) →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (0 % 2 ^ 32) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (2 ^ a - 1) →
      s'.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 0#5) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
          (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 656#64 + 40#64) ↦₆₄ 4#64) ∗ ((s.sp - 656#64 + 64#64) ↦₆₄ BitVec.ofNat 64 K) ∗
         ((s.sp - 656#64 + 72#64) ↦₆₄ s.readReg64 (.gpr 3#5)) ∗
         ((s.sp - 656#64 + 80#64) ↦₆₄ s.readReg64 (.gpr 4#5)) ∗
         ((s.sp - 656#64 + 88#64) ↦₆₄ s.readReg64 (.gpr 7#5)) ∗
         ((s.sp - 656#64 + 320#64) ↦₆₄ BitVec.ofNat 64 0) ∗ ((s.sp - 656#64 + 328#64) ↦₆₄ 4#64) ∗
         ((s.sp - 656#64 + 336#64) ↦₆₄ BitVec.ofNat 64 0) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 96#64) ↦₆₄ w0) ∗ ((s.sp - 88#64) ↦₆₄ w1) ∗ ((s.sp - 80#64) ↦₆₄ w2) ∗
       ((s.sp - 72#64) ↦₆₄ w3) ∗ ((s.sp - 64#64) ↦₆₄ w4) ∗ ((s.sp - 56#64) ↦₆₄ w5) ∗
       ((s.sp - 48#64) ↦₆₄ w6) ∗ ((s.sp - 40#64) ↦₆₄ w7) ∗ ((s.sp - 32#64) ↦₆₄ w8) ∗
       ((s.sp - 24#64) ↦₆₄ w9) ∗ ((s.sp - 16#64) ↦₆₄ w10) ∗ ((s.sp - 8#64) ↦₆₄ w11) ∗
       ((s.sp - 616#64) ↦₆₄ c40) ∗ ((s.sp - 592#64) ↦₆₄ c64) ∗ ((s.sp - 584#64) ↦₆₄ c72) ∗
       ((s.sp - 576#64) ↦₆₄ c80) ∗ ((s.sp - 568#64) ↦₆₄ c88) ∗ ((s.sp - 336#64) ↦₆₄ c320) ∗
       ((s.sp - 328#64) ↦₆₄ c328) ∗ ((s.sp - 320#64) ↦₆₄ c336) ∗ F) post := by
  have hcode := fpk16_hasCode
  have hK2 : BitVec.truncate 32 (s.readReg64 (.gpr 2#5)) ≠ 0#32 := by
    rw [hx2]; intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  wp_sym_steps 30
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [show s.sp - 656#64 + 40#64 = s.sp - 616#64 from by bv_omega, show s.sp - 656#64 + 64#64 = s.sp - 592#64 from by bv_omega, show s.sp - 656#64 + 72#64 = s.sp - 584#64 from by bv_omega, show s.sp - 656#64 + 80#64 = s.sp - 576#64 from by bv_omega, show s.sp - 656#64 + 88#64 = s.sp - 568#64 from by bv_omega, show s.sp - 656#64 + 320#64 = s.sp - 336#64 from by bv_omega, show s.sp - 656#64 + 328#64 = s.sp - 328#64 from by bv_omega, show s.sp - 656#64 + 336#64 = s.sp - 320#64 from by bv_omega]
    simp only [Saved, sepConj_assoc, sw32 K hK32]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  all_goals simp only [wp_norm, hx1, hx2, sw32 a (by omega), sw32 K hK32, mask_val a ha,
    Nat.zero_mod]
  all_goals try rfl

/-- The epilogue: close the frame, restore, return. -/
theorem fepi (s : State) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228e94#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 656#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 656#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved (s.sp + 656#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := fpk16_hasCode
  have hS : Saved (s.sp + 656#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 =
      (((s.sp + 560#64) ↦₆₄ x29) ∗ ((s.sp + 568#64) ↦₆₄ x30) ∗ ((s.sp + 576#64) ↦₆₄ x28) ∗ ((s.sp + 584#64) ↦₆₄ x27) ∗ ((s.sp + 592#64) ↦₆₄ x26) ∗ ((s.sp + 600#64) ↦₆₄ x25) ∗ ((s.sp + 608#64) ↦₆₄ x24) ∗ ((s.sp + 616#64) ↦₆₄ x23) ∗ ((s.sp + 624#64) ↦₆₄ x22) ∗ ((s.sp + 632#64) ↦₆₄ x21) ∗ ((s.sp + 640#64) ↦₆₄ x20) ∗ ((s.sp + 648#64) ↦₆₄ x19)) := by
    simp only [Saved]
    rw [show s.sp + 656#64 - 8#64 = s.sp + 648#64 from by bv_omega, show s.sp + 656#64 - 16#64 = s.sp + 640#64 from by bv_omega, show s.sp + 656#64 - 24#64 = s.sp + 632#64 from by bv_omega, show s.sp + 656#64 - 32#64 = s.sp + 624#64 from by bv_omega, show s.sp + 656#64 - 40#64 = s.sp + 616#64 from by bv_omega, show s.sp + 656#64 - 48#64 = s.sp + 608#64 from by bv_omega, show s.sp + 656#64 - 56#64 = s.sp + 600#64 from by bv_omega, show s.sp + 656#64 - 64#64 = s.sp + 592#64 from by bv_omega, show s.sp + 656#64 - 72#64 = s.sp + 584#64 from by bv_omega, show s.sp + 656#64 - 80#64 = s.sp + 576#64 from by bv_omega, show s.sp + 656#64 - 88#64 = s.sp + 568#64 from by bv_omega, show s.sp + 656#64 - 96#64 = s.sp + 560#64 from by bv_omega]
  rw [hS]
  wp_sym_steps 8
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hS]; try ac_rfl
  all_goals simp [wp_norm, hrun]

end Harness.Shake.Fpk16

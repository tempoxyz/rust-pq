/-
`xmss_pk_from_sig::<24>`'s prologue: the frame, the call to `wots_digits::<24>`, the setup up to
the outer loop (`0x22af60`).
-/
import Harness.Shake.Xpk24Frame
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start24

namespace Harness.Shake.Xpk24

arm64_proof_prelude

set_option maxHeartbeats 8000000 in
/-- The prologue: save, open the 928-byte frame, store the arguments, call `wots_digits`. The
layer is the stack argument at the entry `sp`. -/
theorem ppro (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 a0 a1 a2 : BitVec 64) (a3 : BitVec 32)
    (layer : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ae88#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x21e330#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp - 928#64 → s'.readReg64 .lr = 0x22aed0#64 →
      s'.readReg64 (.gpr 0#5) = s.sp - 848#64 →
      s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 5#5) →
      s'.readReg64 (.gpr 19#5) = BitVec.setWidth 64 layer →
      s'.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 7#5) →
      s'.readReg64 (.gpr 22#5) = s.readReg64 (.gpr 6#5) →
      s'.readReg64 (.gpr 24#5) = BitVec.setWidth 64 ((s.readReg64 (.gpr 2#5)).truncate 32) →
      s'.readReg64 (.gpr 26#5) = s.readReg64 (.gpr 3#5) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (Xmss16.Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
          (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 928#64 + 16#64) ↦₆₄ s.readReg64 (.gpr 0#5)) ∗
         ((s.sp - 928#64 + 64#64) ↦₆₄ s.readReg64 (.gpr 4#5)) ∗
         ((s.sp - 928#64 + 28#64) ↦₃₂ (s.readReg64 (.gpr 1#5)).truncate 32) ∗ (s.sp ↦₃₂ layer) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 96#64) ↦₆₄ w0) ∗ ((s.sp - 88#64) ↦₆₄ w1) ∗ ((s.sp - 80#64) ↦₆₄ w2) ∗
       ((s.sp - 72#64) ↦₆₄ w3) ∗ ((s.sp - 64#64) ↦₆₄ w4) ∗ ((s.sp - 56#64) ↦₆₄ w5) ∗
       ((s.sp - 48#64) ↦₆₄ w6) ∗ ((s.sp - 40#64) ↦₆₄ w7) ∗ ((s.sp - 32#64) ↦₆₄ w8) ∗
       ((s.sp - 24#64) ↦₆₄ w9) ∗ ((s.sp - 16#64) ↦₆₄ w10) ∗ ((s.sp - 8#64) ↦₆₄ w11) ∗
       ((s.sp - 928#64 + 16#64) ↦₆₄ a0) ∗ ((s.sp - 928#64 + 64#64) ↦₆₄ a1) ∗
       ((s.sp - 928#64 + 28#64) ↦₃₂ a3) ∗
       (s.sp ↦₃₂ layer) ∗ F) post := by
  have hcode := xpk24_hasCode
  wp_sym_steps 18
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, Xmss16.Saved, sepConj_assoc]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  all_goals simp [wp_norm]

theorem div24_nat (x : Nat) (h : x < 2 ^ 32) :
    x * 12297829382473034411 / 2 ^ 64 / 16 = x / 24 := by
  rw [Nat.div_div_eq_div_mul]
  omega

/-- The `umulh` by `0xaaaaaaaaaaaaaaab` and shift by 4: division by 24. -/
theorem udiv24 (x : Nat) (h : x < 2 ^ 32) :
    BitVec.setWidth 64 ((BitVec.setWidth 128 (BitVec.ofNat 64 x) * 12297829382473034411#128) >>> 64) >>> 4 =
      BitVec.ofNat 64 (x / 24) := by
  apply BitVec.eq_of_toNat_eq
  have hx : (BitVec.setWidth 128 (BitVec.ofNat 64 x)).toNat = x := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hm : (12297829382473034411#128).toNat = 12297829382473034411 := rfl
  have hp : (BitVec.setWidth 128 (BitVec.ofNat 64 x) * 12297829382473034411#128).toNat =
      x * 12297829382473034411 := by
    rw [BitVec.toNat_mul, hx, hm, Nat.mod_eq_of_lt (by omega)]
  have hq : (BitVec.setWidth 64 ((BitVec.setWidth 128 (BitVec.ofNat 64 x) * 12297829382473034411#128) >>> 64)).toNat =
      x * 12297829382473034411 / 2 ^ 64 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hp, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_ushiftRight, hq, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), show (2 : Nat) ^ 4 = 16 from rfl, div24_nat x h]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- After `wots_digits`: `start::<24>` of the public-key sponge at `sp + 104` with
`ADRS = (layer, tree, WOTS_PK, kp, 0, 0)` at `sp + 600`, the loop's slots, the loop's registers. -/
theorem pset (hs24 : subroutine_ok Harness.Text.textProg 0x22650c#64 start24Spec)
    (s : State) (seedp sigp tree cap ptr : BitVec 64) (siglen : Nat) (hsl : siglen < 2 ^ 32)
    (seed : List (BitVec 8)) (hseed : seed.length = 24) (layer kp : BitVec 32)
    (u0 u1 u2 u3 u4 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22aed0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = BitVec.setWidth 64 layer) (h20 : s.readReg64 (.gpr 20#5) = tree)
    (h22 : s.readReg64 (.gpr 22#5) = seedp)
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 kp)
    (h26 : s.readReg64 (.gpr 26#5) = sigp)
    (hnext : ∀ s' : State, s'.pc = 0x22af60#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → RegsP s' seedp layer kp → s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 26#5) = sigp → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 104#64) ↦₆₄* (result seed layer tree 1#32 kp 0#32 0#32).1) ∗
         ((s.sp + 104#64 + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed layer tree 1#32 kp 0#32 0#32).2) ∗
         At (s.sp + 600#64) layer tree 1#32 kp 0#32 0#32 ∗ ((s.sp + 72#64) ↦₆₄ tree) ∗
         ((s.sp + 80#64) ↦₆₄ cap) ∗ ((s.sp + 88#64) ↦₆₄ ptr) ∗ ((s.sp + 96#64) ↦₆₄ 51#64) ∗
         ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗ ((s.sp + 32#64) ↦₆₄ sigp) ∗
         ((s.sp + 40#64) ↦₆₄ ptr) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 (siglen / 24)) ∗
         ((s.sp + 56#64) ↦₆₄ 51#64) ∗
         (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 104#64) 208 ∗ memRegion (s.sp + 600#64) 28 ∗
       ((s.sp + 72#64) ↦₆₄ u0) ∗ ((s.sp + 80#64) ↦₆₄ cap) ∗ ((s.sp + 88#64) ↦₆₄ ptr) ∗
       ((s.sp + 96#64) ↦₆₄ 51#64) ∗ ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
       ((s.sp + 32#64) ↦₆₄ u1) ∗ ((s.sp + 40#64) ↦₆₄ u2) ∗ ((s.sp + 48#64) ↦₆₄ u3) ∗
       ((s.sp + 56#64) ↦₆₄ u4) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := xpk24_hasCode
  rw [sepConj_left_comm]
  refine Xmss16.sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  rw [sepConj_left_comm]
  simp only [Xmss16.Cells]
  have a8 : s.sp + 600#64 + 8#64 = s.sp + 608#64 := by bv_omega
  have a16 : s.sp + 600#64 + 16#64 = s.sp + 616#64 := by bv_omega
  have a20 : s.sp + 600#64 + 20#64 = s.sp + 620#64 := by bv_omega
  have a24 : s.sp + 600#64 + 24#64 = s.sp + 624#64 := by bv_omega
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 16
  have e12 : s.sp + 612#64 = s.sp + 608#64 + 4#64 := by bv_omega
  rw [e12, Xmss16.merge32R]
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash24.call_start hs24 _ (s.sp + 104#64)
    seedp (s.sp + 600#64) seed hseed layer tree 1#32 kp 0#32 0#32
    (((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 80#64) ↦₆₄ cap) ∗ ((s.sp + 88#64) ↦₆₄ ptr) ∗
     ((s.sp + 96#64) ↦₆₄ 51#64) ∗ ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
     ((s.sp + 32#64) ↦₆₄ u1) ∗ ((s.sp + 40#64) ↦₆₄ u2) ∗ ((s.sp + 48#64) ↦₆₄ u3) ∗
     ((s.sp + 56#64) ↦₆₄ u4) ∗ F)
    0x22af10#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At, a8, a16, a20, a24]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← hspf]
  wp_sym_steps 16
  rw [udiv24 siglen hsl]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hspf, h26, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  · constructor <;> simp [wp_norm, hspf, *]
  · simp [wp_norm]
  · simp [wp_norm, c26, h26]
  · simp [wp_norm, cv]

end Harness.Shake.Xpk24

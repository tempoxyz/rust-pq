/-
`xmss_pk_from_sig::<32>`'s prologue: the frame and the call to `wots_digits::<32>` (`ppro`), then
the setup up to the outer loop (`pset`, `0x22cfec` to `0x22d06c`).
-/
import Harness.Shake.Xpk32Frame
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32
open Harness.Shake.Xmss16 (Saved Cells merge32R sepWP_mem28)

namespace Harness.Shake.Xpk32

arm64_proof_prelude

set_option maxHeartbeats 8000000 in
/-- The prologue: save, open the 960-byte frame, store the arguments, call `wots_digits::<32>`.
The layer is the stack argument at the entry `sp`. -/
theorem ppro (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 a0 a1 a2 a3 : BitVec 64)
    (layer : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cfa4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x222b40#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp - 960#64 → s'.readReg64 .lr = 0x22cfec#64 →
      s'.readReg64 (.gpr 0#5) = s.sp - 872#64 →
      s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 5#5) →
      s'.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 7#5) →
      s'.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 6#5) →
      s'.readReg64 (.gpr 21#5) = BitVec.setWidth 64 layer →
      s'.readReg64 (.gpr 23#5) = BitVec.setWidth 64 ((s.readReg64 (.gpr 2#5)).truncate 32) →
      s'.readReg64 (.gpr 27#5) = s.sp - 640#64 →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
          (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 960#64 + 16#64) ↦₆₄ s.readReg64 (.gpr 0#5)) ∗
         ((s.sp - 960#64 + 24#64) ↦₆₄ s.readReg64 (.gpr 1#5)) ∗
         ((s.sp - 960#64 + 32#64) ↦₆₄ s.readReg64 (.gpr 4#5)) ∗
         ((s.sp - 960#64 + 64#64) ↦₆₄ s.readReg64 (.gpr 3#5)) ∗ (s.sp ↦₃₂ layer) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 96#64) ↦₆₄ w0) ∗ ((s.sp - 88#64) ↦₆₄ w1) ∗ ((s.sp - 80#64) ↦₆₄ w2) ∗
       ((s.sp - 72#64) ↦₆₄ w3) ∗ ((s.sp - 64#64) ↦₆₄ w4) ∗ ((s.sp - 56#64) ↦₆₄ w5) ∗
       ((s.sp - 48#64) ↦₆₄ w6) ∗ ((s.sp - 40#64) ↦₆₄ w7) ∗ ((s.sp - 32#64) ↦₆₄ w8) ∗
       ((s.sp - 24#64) ↦₆₄ w9) ∗ ((s.sp - 16#64) ↦₆₄ w10) ∗ ((s.sp - 8#64) ↦₆₄ w11) ∗
       ((s.sp - 960#64 + 16#64) ↦₆₄ a0) ∗ ((s.sp - 960#64 + 24#64) ↦₆₄ a1) ∗
       ((s.sp - 960#64 + 32#64) ↦₆₄ a2) ∗ ((s.sp - 960#64 + 64#64) ↦₆₄ a3) ∗
       (s.sp ↦₃₂ layer) ∗ F) post := by
  have hcode := xpk32_hasCode
  wp_sym_steps 18
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, Saved, sepConj_assoc]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  all_goals simp [wp_norm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- After `wots_digits`: `start::<32>` of the public-key sponge at `sp + 112` with
`ADRS = (layer, tree, WOTS_PK, kp, 0, 0)` at `sp + 624`, the loop's slots (the digit pointer, the
block bound `siglen >> 5`, the count), the loop's registers. -/
theorem pset (hs32 : subroutine_ok Harness.Text.textProg 0x227268#64 start32Spec)
    (s : State) (seedp tree cap ptr siglen : BitVec 64) (seed : List (BitVec 8))
    (hseed : seed.length = 32) (layer kp : BitVec 32) (u0 u1 u2 u3 : BitVec 64) (l0 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cfec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = tree) (h20 : s.readReg64 (.gpr 20#5) = seedp)
    (h21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 layer)
    (h23 : s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 kp)
    (h27 : s.readReg64 (.gpr 27#5) = s.sp + 320#64)
    (hnext : ∀ s' : State, s'.pc = 0x22d06c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → RegsP s' seedp kp → s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 0 →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 112#64) ↦₆₄* (result seed layer tree 1#32 kp 0#32 0#32).1) ∗
         ((s.sp + 112#64 + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed layer tree 1#32 kp 0#32 0#32).2) ∗
         At (s.sp + 624#64) layer tree 1#32 kp 0#32 0#32 ∗ ((s.sp + 80#64) ↦₆₄ tree) ∗
         ((s.sp + 76#64) ↦₃₂ layer) ∗
         ((s.sp + 88#64) ↦₆₄ cap) ∗ ((s.sp + 96#64) ↦₆₄ ptr) ∗ ((s.sp + 104#64) ↦₆₄ 67#64) ∗
         ((s.sp + 32#64) ↦₆₄ siglen) ∗ ((s.sp + 40#64) ↦₆₄ ptr) ∗
         ((s.sp + 48#64) ↦₆₄ (siglen >>> 5)) ∗ ((s.sp + 56#64) ↦₆₄ 67#64) ∗
         (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 112#64) 208 ∗ memRegion (s.sp + 624#64) 28 ∗
       ((s.sp + 80#64) ↦₆₄ u0) ∗ ((s.sp + 76#64) ↦₃₂ l0) ∗
       ((s.sp + 88#64) ↦₆₄ cap) ∗ ((s.sp + 96#64) ↦₆₄ ptr) ∗ ((s.sp + 104#64) ↦₆₄ 67#64) ∗
       ((s.sp + 32#64) ↦₆₄ siglen) ∗ ((s.sp + 40#64) ↦₆₄ u1) ∗
       ((s.sp + 48#64) ↦₆₄ u2) ∗ ((s.sp + 56#64) ↦₆₄ u3) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := xpk32_hasCode
  rw [sepConj_left_comm]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  rw [sepConj_left_comm]
  simp only [Cells]
  wp_sym_steps 16
  rw [show s.sp + 624#64 + 12#64 = s.sp + 624#64 + 8#64 + 4#64 from by bv_omega, merge32R]
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash32.call_start hs32 _ (s.sp + 112#64)
    seedp (s.sp + 624#64) seed hseed layer tree 1#32 kp 0#32 0#32
    (((s.sp + 80#64) ↦₆₄ tree) ∗ ((s.sp + 76#64) ↦₃₂ layer) ∗
     ((s.sp + 88#64) ↦₆₄ cap) ∗ ((s.sp + 96#64) ↦₆₄ ptr) ∗ ((s.sp + 104#64) ↦₆₄ 67#64) ∗
     ((s.sp + 32#64) ↦₆₄ siglen) ∗ ((s.sp + 40#64) ↦₆₄ u1) ∗
     ((s.sp + 48#64) ↦₆₄ u2) ∗ ((s.sp + 56#64) ↦₆₄ u3) ∗ F)
    0x22d02c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, h20]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← hspf]
  wp_sym_steps 12
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hspf, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  · constructor <;> simp [wp_norm, hspf, *]
  · simp [wp_norm]
  · simp [wp_norm, cv]

end Harness.Shake.Xpk32

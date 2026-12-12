import Harness.Sha2.Xpk24Code
import Harness.Sha2.Xpk24Math
import Harness.Sha2.Kg24Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk24Space
import Harness.Sha2.Sha512FromFin
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Sha512FromBase
import Harness.Sha2.Sha512CompressOk
import Harness.Shake.Xmss24Chain
import Harness.Sha2.Xpk24Bytes
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32000 in
theorem rightHalf_raw (s : State) (q : BitVec 64) (j r extra : Nat)
    (h i : BitVec 32) (w0 w1 w2 : BitVec 64)
    (z350 z352 z354 z356 z358 z360 z362 z364 z366 z368 z370 z372 : BitVec 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22064c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (curr : Carry s q j r extra h i w0)
    (next : ∀ (t : State) (d350 d352 d354 d356 d358 d360 d362 d364 d366 d368 d370 d372 : BitVec 16),
      d350 = w0.extractLsb' 0 16 →
      d352 = w0.extractLsb' 16 16 →
      d354 = w0.extractLsb' 32 16 →
      d356 = w0.extractLsb' 48 16 →
      d358 = w1.extractLsb' 0 16 →
      d360 = w1.extractLsb' 16 16 →
      d362 = w1.extractLsb' 32 16 →
      d364 = w1.extractLsb' 48 16 →
      d366 = w2.extractLsb' 0 16 →
      d368 = w2.extractLsb' 16 16 →
      d370 = w2.extractLsb' 32 16 →
      d372 = w2.extractLsb' 48 16 →
      t.pc = 0x2206a8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Carry t q j r extra h i w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 40#64) ↦₃₂ (be32 i >>> 16)) ∗
       ((s.sp + 44#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 96#64) ↦₆₄ w1) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 128#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ w2) ∗
       ((s.sp + 160#64) ↦₃₂ i) ∗
       ((s.sp + 350#64) ↦₁₆ d350) ∗
       ((s.sp + 352#64) ↦₁₆ d352) ∗
       ((s.sp + 354#64) ↦₁₆ d354) ∗
       ((s.sp + 356#64) ↦₁₆ d356) ∗
       ((s.sp + 358#64) ↦₁₆ d358) ∗
       ((s.sp + 360#64) ↦₁₆ d360) ∗
       ((s.sp + 362#64) ↦₁₆ d362) ∗
       ((s.sp + 364#64) ↦₁₆ d364) ∗
       ((s.sp + 366#64) ↦₁₆ d366) ∗
       ((s.sp + 368#64) ↦₁₆ d368) ∗
       ((s.sp + 370#64) ↦₁₆ d370) ∗
       ((s.sp + 372#64) ↦₁₆ d372) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₃₂ (be32 i >>> 16)) ∗
       ((s.sp + 44#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 96#64) ↦₆₄ w1) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 128#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ w2) ∗
       ((s.sp + 160#64) ↦₃₂ i) ∗
       ((s.sp + 350#64) ↦₁₆ z350) ∗
       ((s.sp + 352#64) ↦₁₆ z352) ∗
       ((s.sp + 354#64) ↦₁₆ z354) ∗
       ((s.sp + 356#64) ↦₁₆ z356) ∗
       ((s.sp + 358#64) ↦₁₆ z358) ∗
       ((s.sp + 360#64) ↦₁₆ z360) ∗
       ((s.sp + 362#64) ↦₁₆ z362) ∗
       ((s.sp + 364#64) ↦₁₆ z364) ∗
       ((s.sp + 366#64) ↦₁₆ z366) ∗
       ((s.sp + 368#64) ↦₁₆ z368) ∗
       ((s.sp + 370#64) ↦₁₆ z370) ∗
       ((s.sp + 372#64) ↦₁₆ z372) ∗ F) post := by
  have hcode := xpk24_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := curr
  wp_sym_steps 23
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact half0 w0
  · exact half1 w0
  · exact half2 w0
  · exact half3 w0
  · exact half0 w1
  · exact half1 w1
  · exact half2 w1
  · exact half3 w1
  · exact half0 w2
  · exact half1 w2
  · exact half2 w2
  · exact half3 w2
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]

  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> assumption

end Harness.Sha2.Xpk24

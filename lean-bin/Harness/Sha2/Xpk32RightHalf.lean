import Harness.Sha2.Xpk32Code
import Harness.Sha2.Xpk32Math
import Harness.Sha2.Kg32Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk32Space
import Harness.Sha2.Sha512FromFin
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Sha512FromBase
import Harness.Sha2.Sha512CompressOk
import Harness.Shake.Xmss24Chain
import Harness.Sha2.Xpk32Bytes
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32000 in
theorem rightHalf_raw (s : State) (q : BitVec 64) (j r extra : Nat)
    (h i : BitVec 32) (w0 w1 w2 w3 : BitVec 64)
    (z390 z392 z394 z396 z398 z400 z402 z404 z406 z408 z410 z412 z414 z416 z418 z420 : BitVec 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2276e8#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (curr : Carry s q j r extra h i w0)
    (next : ∀ (t : State) (d390 d392 d394 d396 d398 d400 d402 d404 d406 d408 d410 d412 d414 d416 d418 d420 : BitVec 16),
      d390 = w0.extractLsb' 0 16 →
      d392 = w0.extractLsb' 16 16 →
      d394 = w0.extractLsb' 32 16 →
      d396 = w0.extractLsb' 48 16 →
      d398 = w1.extractLsb' 0 16 →
      d400 = w1.extractLsb' 16 16 →
      d402 = w1.extractLsb' 32 16 →
      d404 = w1.extractLsb' 48 16 →
      d406 = w2.extractLsb' 0 16 →
      d408 = w2.extractLsb' 16 16 →
      d410 = w2.extractLsb' 32 16 →
      d412 = w2.extractLsb' 48 16 →
      d414 = w3.extractLsb' 0 16 →
      d416 = w3.extractLsb' 16 16 →
      d418 = w3.extractLsb' 32 16 →
      d420 = w3.extractLsb' 48 16 →
      t.pc = 0x227768#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Carry t q j r extra h i w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 36#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 40#64) ↦₆₄ w0) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ w1) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 96#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 120#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 128#64) ↦₆₄ w2) ∗
       ((s.sp + 136#64) ↦₆₄ (w3 >>> 48)) ∗
       ((s.sp + 144#64) ↦₆₄ (w3 >>> 32)) ∗
       ((s.sp + 160#64) ↦₆₄ (w3 >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ w3) ∗
       ((s.sp + 192#64) ↦₃₂ i) ∗
       ((s.sp + 390#64) ↦₁₆ d390) ∗
       ((s.sp + 392#64) ↦₁₆ d392) ∗
       ((s.sp + 394#64) ↦₁₆ d394) ∗
       ((s.sp + 396#64) ↦₁₆ d396) ∗
       ((s.sp + 398#64) ↦₁₆ d398) ∗
       ((s.sp + 400#64) ↦₁₆ d400) ∗
       ((s.sp + 402#64) ↦₁₆ d402) ∗
       ((s.sp + 404#64) ↦₁₆ d404) ∗
       ((s.sp + 406#64) ↦₁₆ d406) ∗
       ((s.sp + 408#64) ↦₁₆ d408) ∗
       ((s.sp + 410#64) ↦₁₆ d410) ∗
       ((s.sp + 412#64) ↦₁₆ d412) ∗
       ((s.sp + 414#64) ↦₁₆ d414) ∗
       ((s.sp + 416#64) ↦₁₆ d416) ∗
       ((s.sp + 418#64) ↦₁₆ d418) ∗
       ((s.sp + 420#64) ↦₁₆ d420) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 36#64) ↦₃₂ (be32 i >>> 24)) ∗
       ((s.sp + 40#64) ↦₆₄ w0) ∗
       ((s.sp + 48#64) ↦₆₄ (w0 >>> 48)) ∗
       ((s.sp + 56#64) ↦₆₄ (w0 >>> 32)) ∗
       ((s.sp + 64#64) ↦₆₄ (w1 >>> 48)) ∗
       ((s.sp + 72#64) ↦₆₄ (w0 >>> 16)) ∗
       ((s.sp + 80#64) ↦₆₄ w1) ∗
       ((s.sp + 88#64) ↦₆₄ (w1 >>> 32)) ∗
       ((s.sp + 96#64) ↦₆₄ (w1 >>> 16)) ∗
       ((s.sp + 104#64) ↦₆₄ (w2 >>> 48)) ∗
       ((s.sp + 112#64) ↦₆₄ (w2 >>> 32)) ∗
       ((s.sp + 120#64) ↦₆₄ (w2 >>> 16)) ∗
       ((s.sp + 128#64) ↦₆₄ w2) ∗
       ((s.sp + 136#64) ↦₆₄ (w3 >>> 48)) ∗
       ((s.sp + 144#64) ↦₆₄ (w3 >>> 32)) ∗
       ((s.sp + 160#64) ↦₆₄ (w3 >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ w3) ∗
       ((s.sp + 192#64) ↦₃₂ i) ∗
       ((s.sp + 390#64) ↦₁₆ z390) ∗
       ((s.sp + 392#64) ↦₁₆ z392) ∗
       ((s.sp + 394#64) ↦₁₆ z394) ∗
       ((s.sp + 396#64) ↦₁₆ z396) ∗
       ((s.sp + 398#64) ↦₁₆ z398) ∗
       ((s.sp + 400#64) ↦₁₆ z400) ∗
       ((s.sp + 402#64) ↦₁₆ z402) ∗
       ((s.sp + 404#64) ↦₁₆ z404) ∗
       ((s.sp + 406#64) ↦₁₆ z406) ∗
       ((s.sp + 408#64) ↦₁₆ z408) ∗
       ((s.sp + 410#64) ↦₁₆ z410) ∗
       ((s.sp + 412#64) ↦₁₆ z412) ∗
       ((s.sp + 414#64) ↦₁₆ z414) ∗
       ((s.sp + 416#64) ↦₁₆ z416) ∗
       ((s.sp + 418#64) ↦₁₆ z418) ∗
       ((s.sp + 420#64) ↦₁₆ z420) ∗ F) post := by
  have hcode := xpk32_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := curr
  wp_sym_steps 32
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · exact half0 w3
  · exact half1 w3
  · exact half2 w3
  · exact half3 w3
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]

  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> assumption

end Harness.Sha2.Xpk32

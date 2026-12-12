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
theorem addressEven_raw (s : State) (q : BitVec 64) (j r extra : Nat) (layer : BitVec 32)
    (tree : BitVec 64) (h i : BitVec 32) (w0 w1 w2 : BitVec 64)
    (z314 z316 z326 z328 z330 z332 z334 z336 z338 z340 z342 z344 z346 z348 : BitVec 16) (z304 z305 z306 z307 z308 z309 z310 z311 z312 z313 z318 z319 z320 z321 z322 z323 z324 z325 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220794#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (curr : Carry s q j r extra h i w0)
    (next : ∀ (t : State) (d314 d316 d326 d328 d330 d332 d334 d336 d338 d340 d342 d344 d346 d348 : BitVec 16) (d304 d305 d306 d307 d308 d309 d310 d311 d312 d313 d318 d319 d320 d321 d322 d323 d324 d325 : BitVec 8),
      d304 = layer.extractLsb' 0 8 →
      d305 = tree.extractLsb' 56 8 →
      d306 = tree.extractLsb' 48 8 →
      d307 = tree.extractLsb' 40 8 →
      d308 = tree.extractLsb' 32 8 →
      d309 = tree.extractLsb' 24 8 →
      d310 = tree.extractLsb' 16 8 →
      d311 = tree.extractLsb' 8 8 →
      d312 = tree.extractLsb' 0 8 →
      d313 = 2#8 →
      d314 = 0#16 →
      d316 = 0#16 →
      d318 = h.extractLsb' 24 8 →
      d319 = h.extractLsb' 16 8 →
      d320 = h.extractLsb' 8 8 →
      d321 = h.extractLsb' 0 8 →
      d322 = i.extractLsb' 24 8 →
      d323 = i.extractLsb' 16 8 →
      d324 = i.extractLsb' 8 8 →
      d325 = i.extractLsb' 0 8 →
      d326 = w0.extractLsb' 0 16 →
      d328 = w0.extractLsb' 16 16 →
      d330 = w0.extractLsb' 32 16 →
      d332 = w0.extractLsb' 48 16 →
      d334 = w1.extractLsb' 0 16 →
      d336 = w1.extractLsb' 16 16 →
      d338 = w1.extractLsb' 32 16 →
      d340 = w1.extractLsb' 48 16 →
      d342 = w2.extractLsb' 0 16 →
      d344 = w2.extractLsb' 16 16 →
      d346 = w2.extractLsb' 32 16 →
      d348 = w2.extractLsb' 48 16 →
      t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x220878#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 350#64) →
      t.readReg64 (.gpr 1#5) = q →
      t.readReg64 (.gpr 2#5) = 24#64 →
      Carry t q j r extra h i w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 252#64) ↦₃₂ layer) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 200#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 40#64) ↦₃₂ (be32 i >>> 16)) ∗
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
       ((s.sp + 304#64) ↦₈ d304) ∗
       ((s.sp + 305#64) ↦₈ d305) ∗
       ((s.sp + 306#64) ↦₈ d306) ∗
       ((s.sp + 307#64) ↦₈ d307) ∗
       ((s.sp + 308#64) ↦₈ d308) ∗
       ((s.sp + 309#64) ↦₈ d309) ∗
       ((s.sp + 310#64) ↦₈ d310) ∗
       ((s.sp + 311#64) ↦₈ d311) ∗
       ((s.sp + 312#64) ↦₈ d312) ∗
       ((s.sp + 313#64) ↦₈ d313) ∗
       ((s.sp + 314#64) ↦₁₆ d314) ∗
       ((s.sp + 316#64) ↦₁₆ d316) ∗
       ((s.sp + 318#64) ↦₈ d318) ∗
       ((s.sp + 319#64) ↦₈ d319) ∗
       ((s.sp + 320#64) ↦₈ d320) ∗
       ((s.sp + 321#64) ↦₈ d321) ∗
       ((s.sp + 322#64) ↦₈ d322) ∗
       ((s.sp + 323#64) ↦₈ d323) ∗
       ((s.sp + 324#64) ↦₈ d324) ∗
       ((s.sp + 325#64) ↦₈ d325) ∗
       ((s.sp + 326#64) ↦₁₆ d326) ∗
       ((s.sp + 328#64) ↦₁₆ d328) ∗
       ((s.sp + 330#64) ↦₁₆ d330) ∗
       ((s.sp + 332#64) ↦₁₆ d332) ∗
       ((s.sp + 334#64) ↦₁₆ d334) ∗
       ((s.sp + 336#64) ↦₁₆ d336) ∗
       ((s.sp + 338#64) ↦₁₆ d338) ∗
       ((s.sp + 340#64) ↦₁₆ d340) ∗
       ((s.sp + 342#64) ↦₁₆ d342) ∗
       ((s.sp + 344#64) ↦₁₆ d344) ∗
       ((s.sp + 346#64) ↦₁₆ d346) ∗
       ((s.sp + 348#64) ↦₁₆ d348) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 252#64) ↦₃₂ layer) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 200#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 240#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 40#64) ↦₃₂ (be32 i >>> 16)) ∗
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
       ((s.sp + 304#64) ↦₈ z304) ∗
       ((s.sp + 305#64) ↦₈ z305) ∗
       ((s.sp + 306#64) ↦₈ z306) ∗
       ((s.sp + 307#64) ↦₈ z307) ∗
       ((s.sp + 308#64) ↦₈ z308) ∗
       ((s.sp + 309#64) ↦₈ z309) ∗
       ((s.sp + 310#64) ↦₈ z310) ∗
       ((s.sp + 311#64) ↦₈ z311) ∗
       ((s.sp + 312#64) ↦₈ z312) ∗
       ((s.sp + 313#64) ↦₈ z313) ∗
       ((s.sp + 314#64) ↦₁₆ z314) ∗
       ((s.sp + 316#64) ↦₁₆ z316) ∗
       ((s.sp + 318#64) ↦₈ z318) ∗
       ((s.sp + 319#64) ↦₈ z319) ∗
       ((s.sp + 320#64) ↦₈ z320) ∗
       ((s.sp + 321#64) ↦₈ z321) ∗
       ((s.sp + 322#64) ↦₈ z322) ∗
       ((s.sp + 323#64) ↦₈ z323) ∗
       ((s.sp + 324#64) ↦₈ z324) ∗
       ((s.sp + 325#64) ↦₈ z325) ∗
       ((s.sp + 326#64) ↦₁₆ z326) ∗
       ((s.sp + 328#64) ↦₁₆ z328) ∗
       ((s.sp + 330#64) ↦₁₆ z330) ∗
       ((s.sp + 332#64) ↦₁₆ z332) ∗
       ((s.sp + 334#64) ↦₁₆ z334) ∗
       ((s.sp + 336#64) ↦₁₆ z336) ∗
       ((s.sp + 338#64) ↦₁₆ z338) ∗
       ((s.sp + 340#64) ↦₁₆ z340) ∗
       ((s.sp + 342#64) ↦₁₆ z342) ∗
       ((s.sp + 344#64) ↦₁₆ z344) ∗
       ((s.sp + 346#64) ↦₁₆ z346) ∗
       ((s.sp + 348#64) ↦₁₆ z348) ∗ F) post := by
  have hcode := xpk24_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := curr
  wp_sym_steps 57
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Vec.tr8 layer
  · exact Vec.rb0 tree
  · exact Vec.rb1 tree
  · exact Vec.rb2 tree
  · exact Vec.rb3 tree
  · exact Vec.rb4 tree
  · exact Vec.rb5 tree
  · exact Vec.rb6 tree
  · exact Vec.rb7 tree
  · rfl
  · rfl
  · rfl
  · first | exact val0 h | exact v320 h
  · first | exact val1 h | exact v321 h
  · first | exact val2 h | exact v322 h
  · first | exact val3 h | exact v323 h
  · first | exact val0 i | exact v320 i
  · first | exact val1 i | exact v321 i
  · first | exact val2 i | exact v322 i
  · first | exact val3 i | exact v323 i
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
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> assumption

end Harness.Sha2.Xpk24

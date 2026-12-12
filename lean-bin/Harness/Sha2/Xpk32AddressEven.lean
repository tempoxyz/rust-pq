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
theorem addressEven_raw (s : State) (q : BitVec 64) (j r extra : Nat) (layer : BitVec 32)
    (tree : BitVec 64) (h i : BitVec 32) (w0 w1 w2 w3 : BitVec 64)
    (z346 z348 z358 z360 z362 z364 z366 z368 z370 z372 z374 z376 z378 z380 z382 z384 z386 z388 : BitVec 16) (z336 z337 z338 z339 z340 z341 z342 z343 z344 z345 z350 z351 z352 z353 z354 z355 z356 z357 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22786c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (curr : Carry s q j r extra h i w0)
    (next : ∀ (t : State) (d346 d348 d358 d360 d362 d364 d366 d368 d370 d372 d374 d376 d378 d380 d382 d384 d386 d388 : BitVec 16) (d336 d337 d338 d339 d340 d341 d342 d343 d344 d345 d350 d351 d352 d353 d354 d355 d356 d357 : BitVec 8),
      d336 = layer.extractLsb' 0 8 →
      d337 = tree.extractLsb' 56 8 →
      d338 = tree.extractLsb' 48 8 →
      d339 = tree.extractLsb' 40 8 →
      d340 = tree.extractLsb' 32 8 →
      d341 = tree.extractLsb' 24 8 →
      d342 = tree.extractLsb' 16 8 →
      d343 = tree.extractLsb' 8 8 →
      d344 = tree.extractLsb' 0 8 →
      d345 = 2#8 →
      d346 = 0#16 →
      d348 = 0#16 →
      d350 = h.extractLsb' 24 8 →
      d351 = h.extractLsb' 16 8 →
      d352 = h.extractLsb' 8 8 →
      d353 = h.extractLsb' 0 8 →
      d354 = i.extractLsb' 24 8 →
      d355 = i.extractLsb' 16 8 →
      d356 = i.extractLsb' 8 8 →
      d357 = i.extractLsb' 0 8 →
      d358 = w0.extractLsb' 0 16 →
      d360 = w0.extractLsb' 16 16 →
      d362 = w0.extractLsb' 32 16 →
      d364 = w0.extractLsb' 48 16 →
      d366 = w1.extractLsb' 0 16 →
      d368 = w1.extractLsb' 16 16 →
      d370 = w1.extractLsb' 32 16 →
      d372 = w1.extractLsb' 48 16 →
      d374 = w2.extractLsb' 0 16 →
      d376 = w2.extractLsb' 16 16 →
      d378 = w2.extractLsb' 32 16 →
      d380 = w2.extractLsb' 48 16 →
      d382 = w3.extractLsb' 0 16 →
      d384 = w3.extractLsb' 16 16 →
      d386 = w3.extractLsb' 32 16 →
      d388 = w3.extractLsb' 48 16 →
      t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x227970#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 390#64) →
      t.readReg64 (.gpr 1#5) = q →
      t.readReg64 (.gpr 2#5) = 32#64 →
      Carry t q j r extra h i w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 36#64) ↦₃₂ (be32 i >>> 24)) ∗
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
       ((s.sp + 336#64) ↦₈ d336) ∗
       ((s.sp + 337#64) ↦₈ d337) ∗
       ((s.sp + 338#64) ↦₈ d338) ∗
       ((s.sp + 339#64) ↦₈ d339) ∗
       ((s.sp + 340#64) ↦₈ d340) ∗
       ((s.sp + 341#64) ↦₈ d341) ∗
       ((s.sp + 342#64) ↦₈ d342) ∗
       ((s.sp + 343#64) ↦₈ d343) ∗
       ((s.sp + 344#64) ↦₈ d344) ∗
       ((s.sp + 345#64) ↦₈ d345) ∗
       ((s.sp + 346#64) ↦₁₆ d346) ∗
       ((s.sp + 348#64) ↦₁₆ d348) ∗
       ((s.sp + 350#64) ↦₈ d350) ∗
       ((s.sp + 351#64) ↦₈ d351) ∗
       ((s.sp + 352#64) ↦₈ d352) ∗
       ((s.sp + 353#64) ↦₈ d353) ∗
       ((s.sp + 354#64) ↦₈ d354) ∗
       ((s.sp + 355#64) ↦₈ d355) ∗
       ((s.sp + 356#64) ↦₈ d356) ∗
       ((s.sp + 357#64) ↦₈ d357) ∗
       ((s.sp + 358#64) ↦₁₆ d358) ∗
       ((s.sp + 360#64) ↦₁₆ d360) ∗
       ((s.sp + 362#64) ↦₁₆ d362) ∗
       ((s.sp + 364#64) ↦₁₆ d364) ∗
       ((s.sp + 366#64) ↦₁₆ d366) ∗
       ((s.sp + 368#64) ↦₁₆ d368) ∗
       ((s.sp + 370#64) ↦₁₆ d370) ∗
       ((s.sp + 372#64) ↦₁₆ d372) ∗
       ((s.sp + 374#64) ↦₁₆ d374) ∗
       ((s.sp + 376#64) ↦₁₆ d376) ∗
       ((s.sp + 378#64) ↦₁₆ d378) ∗
       ((s.sp + 380#64) ↦₁₆ d380) ∗
       ((s.sp + 382#64) ↦₁₆ d382) ∗
       ((s.sp + 384#64) ↦₁₆ d384) ∗
       ((s.sp + 386#64) ↦₁₆ d386) ∗
       ((s.sp + 388#64) ↦₁₆ d388) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 36#64) ↦₃₂ (be32 i >>> 24)) ∗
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
       ((s.sp + 336#64) ↦₈ z336) ∗
       ((s.sp + 337#64) ↦₈ z337) ∗
       ((s.sp + 338#64) ↦₈ z338) ∗
       ((s.sp + 339#64) ↦₈ z339) ∗
       ((s.sp + 340#64) ↦₈ z340) ∗
       ((s.sp + 341#64) ↦₈ z341) ∗
       ((s.sp + 342#64) ↦₈ z342) ∗
       ((s.sp + 343#64) ↦₈ z343) ∗
       ((s.sp + 344#64) ↦₈ z344) ∗
       ((s.sp + 345#64) ↦₈ z345) ∗
       ((s.sp + 346#64) ↦₁₆ z346) ∗
       ((s.sp + 348#64) ↦₁₆ z348) ∗
       ((s.sp + 350#64) ↦₈ z350) ∗
       ((s.sp + 351#64) ↦₈ z351) ∗
       ((s.sp + 352#64) ↦₈ z352) ∗
       ((s.sp + 353#64) ↦₈ z353) ∗
       ((s.sp + 354#64) ↦₈ z354) ∗
       ((s.sp + 355#64) ↦₈ z355) ∗
       ((s.sp + 356#64) ↦₈ z356) ∗
       ((s.sp + 357#64) ↦₈ z357) ∗
       ((s.sp + 358#64) ↦₁₆ z358) ∗
       ((s.sp + 360#64) ↦₁₆ z360) ∗
       ((s.sp + 362#64) ↦₁₆ z362) ∗
       ((s.sp + 364#64) ↦₁₆ z364) ∗
       ((s.sp + 366#64) ↦₁₆ z366) ∗
       ((s.sp + 368#64) ↦₁₆ z368) ∗
       ((s.sp + 370#64) ↦₁₆ z370) ∗
       ((s.sp + 372#64) ↦₁₆ z372) ∗
       ((s.sp + 374#64) ↦₁₆ z374) ∗
       ((s.sp + 376#64) ↦₁₆ z376) ∗
       ((s.sp + 378#64) ↦₁₆ z378) ∗
       ((s.sp + 380#64) ↦₁₆ z380) ∗
       ((s.sp + 382#64) ↦₁₆ z382) ∗
       ((s.sp + 384#64) ↦₁₆ z384) ∗
       ((s.sp + 386#64) ↦₁₆ z386) ∗
       ((s.sp + 388#64) ↦₁₆ z388) ∗ F) post := by
  have hcode := xpk32_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := curr
  wp_sym_steps 65
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · exact half0 w3
  · exact half1 w3
  · exact half2 w3
  · exact half3 w3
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

end Harness.Sha2.Xpk32

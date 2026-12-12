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
import Harness.Sha2.Xpk24Wide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

private theorem sh8 (v : BitVec 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 8)) = BitVec.setWidth 64 v >>> 8 := by bv_slice

private theorem sh16 (v : BitVec 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 16)) = BitVec.setWidth 64 v >>> 16 := by bv_slice

private theorem lo16 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 16) = v >>> 16 := by bv_slice

private theorem sh24 (v : BitVec 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 24)) = BitVec.setWidth 64 v >>> 24 := by bv_slice

private theorem lo24 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 24) = v >>> 24 := by bv_slice

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32000 in
theorem split_index (s : State) (q : BitVec 64) (ti j r extra : Nat) (w0 w1 w2 : BitVec 64) (len : Nat)
    (ht : ti < 2^32) (hj : j+1 < 2^32) (he : extra ≤ len) (hl : len < 2^32)
    (z48 z56 z64 z72 z80 z88 z96 z104 z112 z128 z144 : BitVec 64) (z40 z44 z160 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220704#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (reg : Header s q ti j r extra w0 w1 w2)
    (next : ∀ (t : State) (d48 d56 d64 d72 d80 d88 d96 d104 d112 d128 d144 : BitVec 64) (d40 d44 d160 : BitVec 32),
      t.pc = (if ti % 2 = 1 then 0x2205c0#64 else 0x220790#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 (.gpr 0#5) = (s.sp + 375#64) →
      t.readReg64 (.gpr 1#5) = 0#64 →
      t.readReg64 (.gpr 2#5) = 55#64 →
      Carry t q j r extra (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2)) w0 →
      d40 = (be32 (BitVec.ofNat 32 (ti/2)) >>> 16) →
      d44 = (be32 (BitVec.ofNat 32 (ti/2)) >>> 24) →
      d48 = (w0 >>> 48) →
      d56 = (w0 >>> 32) →
      d64 = (w1 >>> 48) →
      d72 = (w0 >>> 16) →
      d80 = (w1 >>> 32) →
      d88 = (w1 >>> 16) →
      d96 = w1 →
      d104 = (w2 >>> 48) →
      d112 = (w2 >>> 32) →
      d128 = (w2 >>> 16) →
      d144 = w2 →
      d160 = (BitVec.ofNat 32 (ti/2)) →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 40#64) ↦₃₂ d40) ∗
       ((s.sp + 44#64) ↦₃₂ d44) ∗
       ((s.sp + 48#64) ↦₆₄ d48) ∗
       ((s.sp + 56#64) ↦₆₄ d56) ∗
       ((s.sp + 64#64) ↦₆₄ d64) ∗
       ((s.sp + 72#64) ↦₆₄ d72) ∗
       ((s.sp + 80#64) ↦₆₄ d80) ∗
       ((s.sp + 88#64) ↦₆₄ d88) ∗
       ((s.sp + 96#64) ↦₆₄ d96) ∗
       ((s.sp + 104#64) ↦₆₄ d104) ∗
       ((s.sp + 112#64) ↦₆₄ d112) ∗
       ((s.sp + 128#64) ↦₆₄ d128) ∗
       ((s.sp + 144#64) ↦₆₄ d144) ∗
       ((s.sp + 160#64) ↦₃₂ d160) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 40#64) ↦₃₂ z40) ∗
       ((s.sp + 44#64) ↦₃₂ z44) ∗
       ((s.sp + 48#64) ↦₆₄ z48) ∗
       ((s.sp + 56#64) ↦₆₄ z56) ∗
       ((s.sp + 64#64) ↦₆₄ z64) ∗
       ((s.sp + 72#64) ↦₆₄ z72) ∗
       ((s.sp + 80#64) ↦₆₄ z80) ∗
       ((s.sp + 88#64) ↦₆₄ z88) ∗
       ((s.sp + 96#64) ↦₆₄ z96) ∗
       ((s.sp + 104#64) ↦₆₄ z104) ∗
       ((s.sp + 112#64) ↦₆₄ z112) ∗
       ((s.sp + 128#64) ↦₆₄ z128) ∗
       ((s.sp + 144#64) ↦₆₄ z144) ∗
       ((s.sp + 160#64) ↦₃₂ z160) ∗ F) post := by
  have hcode := xpk24_hasCode
  obtain ⟨x9, x12, x13, x19, x21, x22, x24, x25⟩ := reg
  have hno : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 extra) = false := by
    unfold BitVec.ult; simp only [decide_eq_false_iff_not,BitVec.toNat_ofNat]; omega
  have bit := Harness.Shake.Climb16.lsb0 ti
  have l32 := Harness.Shake.Climb16.lsr1_32 ti ht
  have l64 := Harness.Shake.Climb16.lsr1_64 ti ht
  have trunc := Harness.Shake.Climb16.trunc_ofNat (j+1) hj
  wp_sym_steps 35
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · by_cases b : ti%2 = 1 <;> simp [wp_norm,b]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm,Vec.rvbe,sh8,sh16,sh24] <;> assumption
  all_goals try rfl
  all_goals simp [wp_norm,Vec.rvbe,lo16,lo24]

end Harness.Sha2.Xpk24

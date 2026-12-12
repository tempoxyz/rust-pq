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
import Harness.Sha2.Xpk32Marshal
import Harness.Sha2.Xpk32Ascend
import Harness.Sha2.Xpk32Path
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

theorem setup_path (s : State) (sigp : BitVec 64) (kp : BitVec 32) (sig : List (BitVec 8))
    (leaf : List (BitVec 8)) (hn : leaf.length = 32) (hp : Nat) (hs : 2144+32*hp ≤ sig.length) (hl : sig.length < 2^32) (hp0 : 0 < hp) (hp20 : hp < 2^20)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227610#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x2277cc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      LoopInv t sigp sig 0 kp.toNat hp (leaf) →
      SepWP Harness.Text.textProg target t
      (((s.sp + 112#64) ↦₆₄ sigp) ∗
       ((s.sp + 128#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
       ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       ((s.sp + 136#64) ↦₃₂ kp) ∗
       ((s.sp + 280#64) ↦ₛ leaf) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 112#64) ↦₆₄ sigp) ∗
       ((s.sp + 128#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
       ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       ((s.sp + 136#64) ↦₃₂ kp) ∗
       ((s.sp + 280#64) ↦ₛ leaf) ∗ F) post := by
  have hcode := xpk32_hasCode
  obtain ⟨w0, w1, w2, w3, hw, hpw⟩ := exists_unpack64_of_length_32 hn
  have nz : (BitVec.ofNat 32 hp == 0#32) = false := by
    simp only [beq_eq_false_iff_ne,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat];omega
  have hwide : BitVec.setWidth 64 (BitVec.ofNat 32 hp) = BitVec.ofNat 64 hp := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  have hl0 : (2175#64).ult (BitVec.ofNat 64 sig.length) = true := by
    unfold BitVec.ult; simp only [decide_eq_true_eq,BitVec.toNat_ofNat];omega
  have shr : (BitVec.ofNat 64 sig.length - 2144#64) >>> 5 = BitVec.ofNat 64 ((sig.length-2144)/32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
    omega
  rw [hpw] at next ⊢
  simp only [BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc] at next ⊢
  wp_sym_steps 16
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨w0, w1, w2, w3,hw,?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> first | rfl | assumption

end Harness.Sha2.Xpk32

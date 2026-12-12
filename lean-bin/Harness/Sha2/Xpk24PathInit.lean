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
import Harness.Sha2.Xpk24Marshal
import Harness.Sha2.Xpk24Ascend
import Harness.Sha2.Xpk24Path
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

theorem setup_path (s : State) (sigp : BitVec 64) (kp : BitVec 32) (sig : List (BitVec 8))
    (leaf : List (BitVec 8)) (hn : leaf.length = 24) (hp : Nat) (_hs : 1224+24*hp ≤ sig.length) (_hl : sig.length < 2^32) (hp0 : 0 < hp) (hp20 : hp < 2^20)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220594#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 kp)
    (next : ∀ t : State, t.pc = 0x220704#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      LoopInv t sigp sig 0 kp.toNat hp (leaf) →
      SepWP Harness.Text.textProg target t
      (((s.sp + 96#64) ↦₆₄ sigp) ∗
       ((s.sp + 104#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
       ((s.sp + 256#64) ↦ₛ leaf) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 96#64) ↦₆₄ sigp) ∗
       ((s.sp + 104#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
       ((s.sp + 256#64) ↦ₛ leaf) ∗ F) post := by
  have hcode := xpk24_hasCode
  obtain ⟨w0, w1, w2, hw, hpw⟩ := Harness.Shake.Xmss24.exists_unpack64_of_length_24 hn
  have nz : (BitVec.ofNat 32 hp == 0#32) = false := by
    simp only [beq_eq_false_iff_ne,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat];omega
  have hwide : BitVec.setWidth 64 (BitVec.ofNat 32 hp) = BitVec.ofNat 64 hp := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  rw [hpw] at next ⊢
  simp only [BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc] at next ⊢
  wp_sym_steps 11
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨w0, w1, w2,hw,?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> first | rfl | assumption

end Harness.Sha2.Xpk24

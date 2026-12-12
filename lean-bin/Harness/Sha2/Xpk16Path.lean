import Harness.Sha2.Xpk16Code
import Harness.Sha2.Xpk16Math
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xmss16Calls
import Harness.Sha2.ThashPair16Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

def AtLevel (s : State) (seed tree q : BitVec 64) (j ti r extra : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = 0#64 ∧
     s.readReg64 (.gpr 21#5) = tree ∧
     s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti) ∧
     s.readReg64 (.gpr 23#5) = q ∧
     s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (r) ∧
     s.readReg64 (.gpr 25#5) = 2#64 ∧
     s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (j+1) ∧
     s.readReg64 (.gpr 27#5) = seed ∧
     s.readReg64 (.gpr 28#5) = (s.sp + 4496#64) ∧
     s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (extra)
def Paired (s : State) (seed tree q : BitVec 64) (j ti r extra : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = 0#64 ∧
     s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (ti/2) ∧
     s.readReg64 (.gpr 21#5) = tree ∧
     s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti) ∧
     s.readReg64 (.gpr 23#5) = q ∧
     s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (r) ∧
     s.readReg64 (.gpr 25#5) = 2#64 ∧
     s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (j+1) ∧
     s.readReg64 (.gpr 27#5) = seed ∧
     s.readReg64 (.gpr 28#5) = (s.sp + 4496#64) ∧
     s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (extra)

theorem Paired.after_call {s t : State} {seed tree q : BitVec 64} {j ti r extra : Nat}
    (before : Paired s seed tree q j ti r extra) (cs : CalleeSavedPreserved s t) (sp : t.sp = s.sp) :
    Paired t seed tree q j ti r extra := by
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, cv⟩ := cs
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := before
  unfold Paired
  rw [sp]
  exact ⟨c19.trans x19, c20.trans x20, c21.trans x21, c22.trans x22, c23.trans x23, c24.trans x24, c25.trans x25, c26.trans x26, c27.trans x27, c28.trans x28, c29.trans x29⟩

private theorem ext (hp : Nat) (hh : hp < 2^32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 hp) = BitVec.ofNat 64 hp := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega

theorem setup_path (s : State) (seed sigp tree : BitVec 64) (kp : BitVec 32)
    (len hp : Nat) (hp0 : 0 < hp) (hp20 : hp < 2^20)
    (hs : 560 + 16*hp ≤ len) (hl : len < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218f40#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp)
    (x27 : s.readReg64 (.gpr 27#5) = seed)
    (next : ∀ t : State, t.pc = 0x219048#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      AtLevel t seed tree (sigp + 560#64) 0 kp.toNat hp ((len-560)/16) →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 24#64) ↦₆₄ sigp) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
       TreeTyp ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 24#64) ↦₆₄ sigp) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
       TreeTyp ∗ F) post := by
  have hcode := xpk16_hasCode
  have nz : (BitVec.ofNat 32 hp == 0#32) = false := by
    simp only [beq_eq_false_iff_ne,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat]; omega
  have u := Harness.Shake.Xpk16.ult575 len (by omega) hl
  have b := Harness.Shake.Xpk16.bnd_calc len (by omega) hl
  have hh := ext hp (by omega)
  simp only [TreeTyp] at next ⊢
  wp_sym_steps 18
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> first | assumption | rfl

end Harness.Sha2.Xpk16

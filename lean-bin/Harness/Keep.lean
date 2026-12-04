/-
Callee-saved state a function never writes: the registers in `rs` (those it does not save and
reuse), `fp` and `d8..d15`. Composes with `CalleeSavedPreserved` across calls.
-/
import ProofLib

namespace Harness
open Arm64

def KeepRegs (rs : List (BitVec 5)) (s0 s : State) : Prop :=
  (∀ r ∈ rs, s.readReg64 (.gpr r) = s0.readReg64 (.gpr r)) ∧
  s.readReg64 Reg.fp = s0.readReg64 Reg.fp ∧ calleeSavedVRegs s = calleeSavedVRegs s0

theorem KeepRegs.trans {rs : List (BitVec 5)} {a b c : State} (h1 : KeepRegs rs a b)
    (h2 : KeepRegs rs b c) : KeepRegs rs a c :=
  ⟨fun r hr => (h2.1 r hr).trans (h1.1 r hr), h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- Across a call: `CalleeSavedPreserved` covers `x19..x28`. -/
theorem KeepRegs.of_calleeSaved {rs : List (BitVec 5)} {a b : State}
    (hrs : ∀ r ∈ rs, 19 ≤ r.toNat ∧ r.toNat ≤ 28) (h : CalleeSavedPreserved a b) :
    KeepRegs rs a b := by
  obtain ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, hfp, hv⟩ := h
  refine ⟨fun r hr => ?_, hfp, hv⟩
  have ⟨lo, hi⟩ := hrs r hr
  have : r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨
      r = 26#5 ∨ r = 27#5 ∨ r = 28#5 := by
    have hlt := r.isLt
    simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Keeping more registers keeps fewer. -/
theorem KeepRegs.mono {rs rs' : List (BitVec 5)} {a b : State} (hsub : ∀ r ∈ rs', r ∈ rs)
    (h : KeepRegs rs a b) : KeepRegs rs' a b :=
  ⟨fun r hr => h.1 r (hsub r hr), h.2.1, h.2.2⟩

end Harness

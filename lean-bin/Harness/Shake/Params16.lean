import Harness.Text
open Arm64 ProofLib

namespace Harness.Shake.Vfy16

/-- The parameter structure the verifier reads through `x0`. -/
abbrev PrmR (P : BitVec 64) (n m h d hp a k : Nat) : SepProp :=
  (P ↦₆₄ᵣ BitVec.ofNat 64 n) ∗ ((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 m) ∗
  ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗ ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 d) ∗
  ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 hp) ∗ ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 a) ∗
  ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 k)

end Harness.Shake.Vfy16

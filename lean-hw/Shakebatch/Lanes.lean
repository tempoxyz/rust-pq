import Shakebatch.Seed
open Aeneas Aeneas.Std Result
namespace slhdsa.ShakeBatch
set_option linter.concreteInstances false
variable [machine : Machine]

/-- State words are stored by Keccak coordinate, and then by independent input. -/
def lane (s : Matrix machine.width) (j : Nat) : Spec.Keccak.State :=
  _root_.Array.ofFn fun i : Fin 25 => cell s i.val j

/-- The one hardware-facing contract used by all batched short-input tree hashes. -/
def PermutationCorrect : Prop := ∀ s : Matrix machine.width,
  machine.permute s ⦃ out => ∀ j < machine.width.val, lane out j=Spec.Keccak.permute (lane s j) ⦄

omit machine in
theorem le_byte (w : U64) (b : Nat) (bound : b < 8) :
    (core.num.U64.to_le_bytes w).val[b]!.bv = (w.bv >>> (8*b)).truncate 8 :=
  Keccak.le_byte w b bound

end slhdsa.ShakeBatch

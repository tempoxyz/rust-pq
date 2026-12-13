import Harness.Sha2.FTree
open Arm64 ProofLib

namespace Harness.Sha2.FTree
arm64_proof_prelude

/-- REV64 over the two 64-bit lanes of a .16b vector uses this
byte-gather loop in each lane. Normalize one lane before substituting. -/
theorem reverseBytes (x : BitVec 64) :
    (Id.run do
      let mut acc : BitVec 64 := 0#64
      for i in [:8] do
        acc := acc ||| ((x >>> (i*8) &&& 255#64) <<< ((7-i)*8))
      return acc) = rev64 x := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
    List.forIn_cons, List.forIn_nil, Id.run_pure, bind_pure,pure_bind,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.zero_add]
  unfold rev64
  bv_slice

end Harness.Sha2.FTree

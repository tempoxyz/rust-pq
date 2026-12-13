import Harness.Sha2.FTree
open Arm64 ProofLib
namespace Harness.Sha2.Signing
arm64_proof_prelude

/-- REV32 across a vector applies this gather to each 32-bit lane. -/
theorem reverseLane (x : BitVec 32) :
    (Id.run do
      let mut acc : BitVec 32 := 0#32
      for i in [:4] do
        acc := acc ||| ((x >>> (i*8) &&& 255#32) <<< ((3-i)*8))
      return acc) = x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8 := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
    List.forIn_cons, List.forIn_nil, Id.run_pure, bind_pure, pure_bind, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceSub, Nat.zero_add]
  bv_slice

end Harness.Sha2.Signing

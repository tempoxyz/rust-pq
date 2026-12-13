import Harness.Sha2.FTree
import Harness.Sha2.SchedOk

open Arm64 ProofLib

namespace Harness.Sha2.FTree
open Harness.Sha2.Sched
arm64_proof_prelude

/-- The two fixed-size counter arrays are filled in lockstep with the block array. -/
def countersAt (p : BitVec 64) (a : Nat) (j i : Nat) : SepProp :=
  (p ↦ₛ enc32 (counters a j i)) ∗
  ((p + BitVec.ofNat 64 (4*i)) ↦ₛ List.replicate (4*(128-i)) 0#8)

def aside (p : BitVec 64) (a : Nat) (j i : Nat) : SepProp :=
  (p ↦ₛ enc32 (counters a j i)) ∗
  ((p + BitVec.ofNat 64 (4*(i+1))) ↦ₛ List.replicate (4*(128-(i+1))) 0#8)

theorem begin_counts (p : BitVec 64) (a : Nat) (j : Nat) :
    countersAt p a j 0 = (p ↦ₛ List.replicate 512 0#8) := by
  rw [countersAt,show enc32 (counters a j 0) = [] from rfl,pointsToBytes_nil,
    emp_sepConj,Nat.mul_zero,BitVec.add_zero]

theorem end_counts (p : BitVec 64) (a : Nat) (j i : Nat) :
    countersAt p a j i = (p ↦ₛ enc32 (lanes a j i)) := by
  rw [countersAt,lanes,enc32_append,pointsToBytes_append,enc32_length,lenC,enc32_replicate_zero]

theorem next_count (p : BitVec 64) (a : Nat) (j i : Nat) (h : i < 128) :
    countersAt p a j i =
      ((p + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗ aside p a j i := by
  rw [countersAt,show 4*(128-i) = 4+4*(128-(i+1)) by omega,pointsToBytes_replicate_split,aside,
    pointsTo32_eq_pointsToBytes, BitVec.add_assoc p, ← BitVec.ofNat_add,
    show 4*i+4 = 4*(i+1) by omega, sepConj_left_comm]
  rfl

theorem wrote_count (p : BitVec 64) (a : Nat) (j i : Nat) :
    countersAt p a j (i+1) =
      ((p + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (a+i+j)) ∗ aside p a j i := by
  have e : counters a j (i+1) = counters a j i ++ [BitVec.ofNat 32 (a+i+j)] := by
    exact snocC a j i
  rw [countersAt,e,enc32_append,pointsToBytes_append,enc32_length,lenC,
    pointsTo32_eq_pointsToBytes,aside,sepConj_assoc,sepConj_left_comm (p ↦ₛ enc32 (counters a j i))]
  simp only [enc32,List.flatMap_cons,List.flatMap_nil,List.append_nil]

end Harness.Sha2.FTree

import Harness.Sha2.Forest
import Harness.Sha2.SchedOk

open Arm64 ProofLib

namespace Harness.Sha2.Forest
open Harness.Sha2.Sched
arm64_proof_prelude

/-- The two fixed-size counter arrays are filled in lockstep with the block array. -/
def countersAt (p : BitVec 64) (d : Args) (j i : Nat) : SepProp :=
  (p ↦ₛ enc32 (d.counters j i)) ∗
  ((p + BitVec.ofNat 64 (4*i)) ↦ₛ List.replicate (4*(35-i)) 0#8)

def aside (p : BitVec 64) (d : Args) (j i : Nat) : SepProp :=
  (p ↦ₛ enc32 (d.counters j i)) ∗
  ((p + BitVec.ofNat 64 (4*(i+1))) ↦ₛ List.replicate (4*(35-(i+1))) 0#8)

theorem begin_counts (p : BitVec 64) (d : Args) (j : Nat) :
    countersAt p d j 0 = (p ↦ₛ List.replicate 140 0#8) := by
  simp [countersAt, Args.counters, enc32, pointsToBytes_nil,emp_sepConj]

theorem end_counts (p : BitVec 64) (d : Args) (j : Nat) :
    countersAt p d j d.k = (p ↦ₛ enc32 (d.padded j)) := by
  rw [countersAt,Args.padded,enc32_append,pointsToBytes_append,enc32_length,d.count_len,enc32_replicate_zero]

theorem next_count (p : BitVec 64) (d : Args) (j i : Nat) (h : i < 35) :
    countersAt p d j i =
      ((p + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗ aside p d j i := by
  rw [countersAt,show 4*(35-i) = 4+4*(35-(i+1)) by omega,pointsToBytes_replicate_split,aside,
    pointsTo32_eq_pointsToBytes, BitVec.add_assoc p, ← BitVec.ofNat_add,
    show 4*i+4 = 4*(i+1) by omega, sepConj_left_comm]
  rfl

theorem wrote_count (p : BitVec 64) (d : Args) (j i : Nat) :
    countersAt p d j (i+1) =
      ((p + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (d.index i+j)) ∗ aside p d j i := by
  have e : d.counters j (i+1) = d.counters j i ++ [BitVec.ofNat 32 (d.index i+j)] := by
    simp [Args.counters,List.range_succ]
  rw [countersAt,e,enc32_append,pointsToBytes_append,enc32_length,d.count_len,
    pointsTo32_eq_pointsToBytes,aside,sepConj_assoc,sepConj_left_comm (p ↦ₛ enc32 (d.counters j i))]
  simp only [enc32,List.flatMap_cons,List.flatMap_nil,List.append_nil]

end Harness.Sha2.Forest

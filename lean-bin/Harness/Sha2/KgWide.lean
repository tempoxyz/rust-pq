import Harness.Sha2.Sha512FromBase
import Harness.Sha2.Kg16Math
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.KgWide
open Harness.Sha2.SF
open Harness.Sha2.Kg16 (drop_len_append)
arm64_proof_prelude

/-- Padding a message after one 128-byte block already hashed. -/
theorem pad_seed (A m : List (BitVec 8)) (hA : A.length = 128) :
    Spec.SHA512.pad (A ++ m) = A ++ padFrom 128 m := by
  simp only [Spec.SHA512.pad, padFrom, List.length_append, hA, List.append_assoc]
  rw [show (128 + m.length) % 128 = m.length % 128 by omega]

theorem blockAt_cons (A P : List (BitVec 8)) (hA : A.length = 128) (k : Nat) :
    Spec.SHA512.blockAt (A ++ P) (k + 1) = Spec.SHA512.blockAt P k := by
  simp only [Spec.SHA512.blockAt]
  rw [show 128 * (k + 1) = 128 + 128 * k by omega, drop_len_append _ _ _ _ hA]

theorem blockAt_zero (A P : List (BitVec 8)) (hA : A.length = 128) :
    Spec.SHA512.blockAt (A ++ P) 0 = A := by
  simp only [Spec.SHA512.blockAt, Nat.mul_zero, List.drop_zero]
  exact List.take_left' hA

/-- SHA-512 of a message whose first block is `A`: the rest hashed from `compress H0 A`. -/
theorem sha512_seed (A m : List (BitVec 8)) (hA : A.length = 128) :
    Spec.sha512 (A ++ m) = sha512From (Spec.SHA512.compress Spec.SHA512.H0 A) 128 m := by
  simp only [Spec.sha512, Spec.SHA512.sha512, sha512From, foldB, digest]
  rw [pad_seed A m hA, List.length_append, hA,
    show (128 + (padFrom 128 m).length) / 128 = (padFrom 128 m).length / 128 + 1 by omega,
    List.range_succ_eq_map, List.foldl_cons, List.foldl_map, blockAt_zero _ _ hA]
  simp only [blockAt_cons _ _ hA]

/-- A message that pads to one block. -/
theorem sha512From_one (st : List (BitVec 64)) (pre : Nat) (m : List (BitVec 8))
    (h : (padFrom pre m).length = 128) :
    sha512From st pre m = digest (Spec.SHA512.compress st (padFrom pre m)) := by
  simp only [sha512From, foldB, h, Nat.reduceDiv, List.range_one, List.foldl_cons, List.foldl_nil,
    Spec.SHA512.blockAt, Nat.mul_zero, List.drop_zero]
  rw [List.take_of_length_le (by omega)]


end Harness.Sha2.KgWide

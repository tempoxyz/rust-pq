import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Math
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.ForestCounts
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

/-- One column of the forest, advanced through j authentication levels. -/
def atHeight (d : Args) (i j : Nat) :=
  Xpk24.climbR d.pk d.layer d.tree d.typ d.kp d.sig
    (d.start 24 i + 24) 0 j (leaf d i) (d.index i)

def auth (d : Args) (i j : Nat) :=
  ProofLib.ByteSlice.slice d.sig (d.start 24 i + 24 + 24*j) 24

def atIndex (d : Args) (i j : Nat) := (atHeight d i j).2
def atNode (d : Args) (i j : Nat) := (atHeight d i j).1

theorem advance (d : Args) (i j : Nat) :
    atHeight d i (j+1) = (Xpk24.up d.pk d.layer d.tree d.typ d.kp j (atIndex d i j)
      (atNode d i j) (auth d i j), atIndex d i j / 2) := by
  rw [atHeight,Xpk24.climbR,← List.range'_append_1]
  rw [List.foldl_append,Nat.zero_add,List.range'_one,List.foldl_cons,List.foldl_nil]
  rfl

theorem nextIndex (d : Args) (i j : Nat) :
    atIndex d i (j+1) = atIndex d i j / 2 := by rw [atIndex,advance]

theorem nextNode (d : Args) (i j : Nat) :
    atNode d i (j+1) = Xpk24.up d.pk d.layer d.tree d.typ d.kp j (atIndex d i j)
        (atNode d i j) (auth d i j) := by rw [atNode,advance]

theorem atNode_len (d : Args) (i j : Nat) : (atNode d i j).length = 24 :=
  Xpk24.climbF_length _ _ _ _ _ _ _ _ _ (leaf_length d i)

theorem atIndex_bound (d : Args) (i j : Nat) (g : Good d 24) (hi : i < d.k) :
    atIndex d i j + 1 < 2^32 := by
  induction j with
  | zero => exact g.index_bound hi
  | succ j ih => rw [nextIndex];omega

theorem auth_range {left : Nat} (d : Args) (i j : Nat) (g : Good d 24) (hi : i < d.k) (hj : j < d.a)
    (hb : left ≤ 24) : d.start 24 i + 24 + 24*j + left ≤ d.sig.length := by
  have := g.range hi
  omega

def indexes (d : Args) (j m : Nat) :=
  (List.range m).map fun i => BitVec.ofNat 32 (atIndex d i j)

def tier (d : Args) (j m : Nat) := (List.range m).flatMap fun i => atNode d i j

theorem tier_length (d : Args) (j m : Nat) : (tier d j m).length = 24*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tier,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
      atNode_len,← tier,ih];omega

theorem indexes_length (d : Args) (j m : Nat) : (indexes d j m).length = m := by
  simp [indexes]

def laneAt (sp : BitVec 64) (d : Args) (j i : Nat) : SepProp :=
  ((sp + 2760#64 + BitVec.ofNat 64 (24*i)) ↦ₛ atNode d i j) ∗
  ((sp + 2480#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i j))

def row (sp : BitVec 64) (d : Args) (j i : Nat) : Nat → SepProp
  | 0 => emp
  | m+1 => laneAt sp d j i ∗ row sp d j (i+1) m

theorem row_snoc (sp : BitVec 64) (d : Args) (j i m : Nat) :
    row sp d j i (m+1) = row sp d j i m ∗ laneAt sp d j (i+m) := by
  induction m generalizing i with
  | zero => simp only [row,emp_sepConj,Nat.add_zero,sepConj_emp]
  | succ m ih =>
    rw [row,ih (i+1),show i+1+m = i+(m+1) by omega,← sepConj_assoc,← row]

theorem row_at (sp : BitVec 64) (d : Args) (j m : Nat) :
    row sp d j 0 m =
      ((sp + 2760#64) ↦ₛ tier d j m) ∗ ((sp + 2480#64) ↦ₛ enc32 (indexes d j m)) := by
  induction m with
  | zero =>
    simp [row,tier,indexes,enc32,pointsToBytes_nil]
  | succ m ih =>
    have a : tier d j (m+1) = tier d j m ++ atNode d m j := by
      simp [tier,List.range_succ]
    have b : indexes d j (m+1) = indexes d j m ++ [BitVec.ofNat 32 (atIndex d m j)] := by
      simp [indexes,List.range_succ]
    rw [row_snoc,ih,a,b,enc32_append,pointsToBytes_append,pointsToBytes_append,enc32_length,
      indexes_length,tier_length,laneAt,pointsTo32_eq_pointsToBytes,Nat.zero_add]
    simp only [enc32,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    ac_rfl

theorem startRow (sp : BitVec 64) (d : Args) :
    row sp d 0 0 d.k =
      ((sp + 2760#64) ↦ₛ leaves d d.k) ∗ ((sp + 2480#64) ↦ₛ enc32 (d.counters 0 d.k)) := by
  rw [row_at]
  rfl

theorem endRow (sp : BitVec 64) (d : Args) :
    row sp d d.a 0 d.k =
      ((sp + 2760#64) ↦ₛ roots d d.k) ∗ ((sp + 2480#64) ↦ₛ enc32 (indexes d d.a d.k)) := by
  rw [row_at]
  rfl

end Harness.Sha2.Fpk24

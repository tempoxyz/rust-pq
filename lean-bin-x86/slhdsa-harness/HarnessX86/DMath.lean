import HarnessX86.DWords
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}

theorem repeat_step {α : Type} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f (n+1) x = f (Nat.repeat f n x) := by
  rw [Nat.repeat]

namespace W32
open Spec.SHA256

theorem sch_len (xs : List Word) (n : Nat) :
    (Nat.repeat scheduleStep n xs).length = xs.length+n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeat_step,scheduleStep,List.length_append,ih];rfl

theorem sch_size (b : Bytes) : (schedule b).length = 64 := by
  rw [schedule,sch_len,blockWords,List.length_map,List.length_range]

theorem ch_eq (x y z : Word) :
    ((y ^^^ z) &&& x) ^^^ z = ch x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ch,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> decide

theorem maj_eq (x y z : Word) :
    (y &&& z) ^^^ ((y ^^^ z) &&& x) = maj x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [maj,BitVec.getLsbD_xor,BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> decide

theorem rol25 (x : Word) : x.rotateLeft 25 = x.rotateRight 7 := BitVec.or_comm _ _
theorem rol14 (x : Word) : x.rotateLeft 14 = x.rotateRight 18 := BitVec.or_comm _ _
theorem rol15 (x : Word) : x.rotateLeft 15 = x.rotateRight 17 := BitVec.or_comm _ _
theorem rol13 (x : Word) : x.rotateLeft 13 = x.rotateRight 19 := BitVec.or_comm _ _
theorem rol30 (x : Word) : x.rotateLeft 30 = x.rotateRight 2 := BitVec.or_comm _ _
theorem rol19 (x : Word) : x.rotateLeft 19 = x.rotateRight 13 := BitVec.or_comm _ _
theorem rol10 (x : Word) : x.rotateLeft 10 = x.rotateRight 22 := BitVec.or_comm _ _
theorem rol26 (x : Word) : x.rotateLeft 26 = x.rotateRight 6 := BitVec.or_comm _ _
theorem rol21 (x : Word) : x.rotateLeft 21 = x.rotateRight 11 := BitVec.or_comm _ _
theorem rol7 (x : Word) : x.rotateLeft 7 = x.rotateRight 25 := BitVec.or_comm _ _

def rounds (words : List Word) (st : Spec.SHA256.State) (i : Nat) :=
  (List.range i).foldl (round words) st

theorem next (words : List Word) (st : Spec.SHA256.State) (i : Nat) :
    rounds words st (i+1) = round words (rounds words st i) i := by
  simp [rounds,List.range_succ,List.foldl_append]

end W32


namespace W64
open Spec.SHA512

theorem sch_len (xs : List Word) (n : Nat) :
    (Nat.repeat scheduleStep n xs).length = xs.length+n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeat_step,scheduleStep,List.length_append,ih];rfl

theorem sch_size (b : Bytes) : (schedule b).length = 80 := by
  rw [schedule,sch_len,blockWords,List.length_map,List.length_range]

theorem ch_eq (x y z : Word) :
    ((y ^^^ z) &&& x) ^^^ z = ch x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ch,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> decide

theorem maj_eq (x y z : Word) :
    (y &&& z) ^^^ ((y ^^^ z) &&& x) = maj x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [maj,BitVec.getLsbD_xor,BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> decide

theorem rol63 (x : Word) : x.rotateLeft 63 = x.rotateRight 1 := BitVec.or_comm _ _
theorem rol56 (x : Word) : x.rotateLeft 56 = x.rotateRight 8 := BitVec.or_comm _ _
theorem rol45 (x : Word) : x.rotateLeft 45 = x.rotateRight 19 := BitVec.or_comm _ _
theorem rol3 (x : Word) : x.rotateLeft 3 = x.rotateRight 61 := BitVec.or_comm _ _
theorem rol36 (x : Word) : x.rotateLeft 36 = x.rotateRight 28 := BitVec.or_comm _ _
theorem rol30 (x : Word) : x.rotateLeft 30 = x.rotateRight 34 := BitVec.or_comm _ _
theorem rol25 (x : Word) : x.rotateLeft 25 = x.rotateRight 39 := BitVec.or_comm _ _
theorem rol50 (x : Word) : x.rotateLeft 50 = x.rotateRight 14 := BitVec.or_comm _ _
theorem rol46 (x : Word) : x.rotateLeft 46 = x.rotateRight 18 := BitVec.or_comm _ _
theorem rol23 (x : Word) : x.rotateLeft 23 = x.rotateRight 41 := BitVec.or_comm _ _

def rounds (words : List Word) (st : Spec.SHA512.State) (i : Nat) :=
  (List.range i).foldl (round words) st

theorem next (words : List Word) (st : Spec.SHA512.State) (i : Nat) :
    rounds words st (i+1) = round words (rounds words st i) i := by
  simp [rounds,List.range_succ,List.foldl_append]

end W64

end Sha
end HarnessX86.Process

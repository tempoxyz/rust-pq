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

/-- Big-endian input to host order: the unrolled loads may be split at
any word boundary. Both the read interval and the write frame are exact. -/
structure Flips (m t : Memory) (a d k lo hi : Nat) : Prop where
  frame : MemFrame m t [(d+k*lo,d+k*hi)]
  val : ∀ i, lo≤i → i<hi → t.readLE (d+k*i) k = revBytesNat k (m.readLE (a+k*i) k)

variable {l j r : Nat}

theorem Flips.start (m : Memory) (a d k l : Nat) : Flips m m a d k l l :=
  ⟨MemFrame.refl _ _,fun _ _ _ => by omega⟩

theorem Flips.link (x : Flips m m1 a d k l j) (y : Flips m1 m2 a d k j r)
    (lj : l≤j) (jr : j≤r) (ne : d+k*r≤a ∨ a+k*r≤d) : Flips m m2 a d k l r := by
  have := Nat.mul_le_mul_left k lj
  have := Nat.mul_le_mul_left k jr
  refine ⟨x.frame.trans y.frame (by simp;intros;omega),?_⟩
  intro i il ir
  have q := Nat.mul_le_mul_left k ir
  rw [Nat.mul_succ] at q
  by_cases e : i<j
  · have u := Nat.mul_le_mul_left k e
    rw [Nat.mul_succ] at u
    rw [y.frame.readLE _ _ (by simp;omega),x.val _ il e]
  · rw [y.val _ (by omega) ir,x.frame.readLE _ _ (by simp;omega)]

theorem Flips.snoc (x : Flips m m1 a d k l j) (lj : l≤j)
    (ne : d+k*(j+1)≤a ∨ a+k*(j+1)≤d) :
    Flips m (m1.writeLE (d+k*j) k (revBytesNat k (m1.readLE (a+k*j) k))) a d k l (j+1) := by
  refine x.link ?_ lj (by omega) ne
  constructor
  · rw [Nat.mul_succ,← Nat.add_assoc]
    exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp)
  · intro i il ir
    rw [show i=j by omega,readLE_writeLE_self,Nat.mod_eq_of_lt (rev_bound _ _)]

theorem Flips.bank32 (f : Flips m m1 a d 4 0 16) :
    Bank m1 d (Spec.SHA256.blockWords (outBytes m a 64)) := by
  intro i hi
  simp [Spec.SHA256.blockWords] at hi
  exact (f.val i (by omega) hi).trans (block32 _ _ _ hi).symm


theorem Flips.bank64 (f : Flips m m1 a d 8 0 16) :
    Bank m1 d (Spec.SHA512.blockWords (outBytes m a 128)) := by
  intro i hi
  simp [Spec.SHA512.blockWords] at hi
  exact (f.val i (by omega) hi).trans (block64 _ _ _ hi).symm

end Sha
end HarnessX86.Process

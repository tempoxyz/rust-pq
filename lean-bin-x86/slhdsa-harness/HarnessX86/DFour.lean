import HarnessX86.DLoads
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

variable {l j : Nat}

theorem Flips.extend (x : Flips m m1 a d k l j) (lj : l≤j)
    (ne : d+k*(j+1)≤a ∨ a+k*(j+1)≤d) :
    Flips m (m1.writeLE (d+k*j) k (revBytesNat k (m.readLE (a+k*j) k))) a d k l (j+1) := by
  have y := x.snoc lj ne
  rw [Nat.mul_succ] at ne
  rw [x.frame.readLE _ _ (by simp;omega)] at y
  exact y

theorem Flips.four (m : Memory) (a d k l : Nat) (ne : d+k*(l+4)≤a ∨ a+k*(l+4)≤d) :
    Flips m
      (((m.writeLE (d+k*l) k (revBytesNat k (m.readLE (a+k*l) k))).writeLE
        (d+k*(l+1)) k (revBytesNat k (m.readLE (a+k*(l+1)) k))).writeLE
        (d+k*(l+2)) k (revBytesNat k (m.readLE (a+k*(l+2)) k)) |>.writeLE
        (d+k*(l+3)) k (revBytesNat k (m.readLE (a+k*(l+3)) k))) a d k l (l+4) := by
  have sub (i : Nat) (hi : i≤l+4) : d+k*i≤a ∨ a+k*i≤d := by
    have := Nat.mul_le_mul_left k hi
    omega
  have x := Flips.start m a d k l
  have y := x.extend (by omega) (sub _ (by omega))
  have z := y.extend (by omega) (sub _ (by omega))
  have b := z.extend (by omega) (sub _ (by omega))
  exact b.extend (by omega) (sub _ (by omega))

theorem small4 (m : Memory) (a : Nat) :
    m.readLE a 4 % 4294967296 = m.readLE a 4 := Nat.mod_eq_of_lt (readLE_lt _ _ _)

theorem reverse4 (x : Nat) :
    revBytesNat 4 x % 4294967296 = revBytesNat 4 x := Nat.mod_eq_of_lt (rev_bound _ _)

end Sha
end HarnessX86.Process

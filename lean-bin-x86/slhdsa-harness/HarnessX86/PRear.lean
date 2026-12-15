import HarnessX86.PPublish
import HarnessX86.ESeedZero
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}
variable {b x y : Span}

/-- The last loaded lane also contains two non-payload bytes: mask
the old value, keeping those bytes exactly, even for FORS pair blocks. -/
theorem next_rear (b x y : Span) (n : Nat) (hn : 4≤n) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (rear b x n)) &&& 4294901760#64 |||
      BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 64 (BitVec.ofNat 32 (y.get (n-4) 4)) >>> 16)) =
        BitVec.ofNat 64 (rear b y n) := by
  have h := rear_lt b x n
  have h' := rear_lt b y n
  have l := y.bound4 (n-4)
  have k : y.get (n-4) 4 /65536=y.get (n-2) 2 := by
    have := y.bound2 (n-4)
    rw [y.pair,show n-4+2=n-2 by omega];omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or,BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.reducePow,Nat.reduceMod]
  have u := orLast (y.get (n-2) 2) (rear b x n) (y.bound2 _)
  rw [show rear b x n%4294967296%18446744073709551616=rear b x n%4294967296 by omega,
    show (y.get (n-4) 4%4294967296%18446744073709551616 / 65536%4294967296%18446744073709551616) =
      y.get (n-2) 2 by omega,u,Nat.mod_eq_of_lt (by omega : rear b y n<18446744073709551616)]
  rw [Nat.mod_eq_of_lt h]
  unfold rear
  have := x.bound2 (n-2)
  omega

end Sha.Portable
end HarnessX86.Process

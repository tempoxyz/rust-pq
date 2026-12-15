import HarnessX86.VArea
import HarnessX86.Memcmp
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

def field (m : Memory) (ptr n : Nat) := Spec.toInt (outBytes m ptr n)

theorem firstByte (m : Memory) (a : Nat) : field m a 0 = 0 := rfl

theorem fieldStep (m : Memory) (a i : Nat) :
    field m a (i+1) = 256 * field m a i + (m.bytes (a+i)).toNat := by
  rw [field,outBytes_succ,Spec.toInt,List.foldl_append];rfl

theorem fieldLt (m : Memory) (a n : Nat) : field m a n < 256^n := by
  induction n with
  | zero => rw [firstByte];decide
  | succ i ih => rw [fieldStep,Nat.pow_succ];have := (m.bytes (a+i)).isLt;omega

abbrev byte (m : Memory) (a : Nat) := (m.bytes a).setWidth 64

theorem more (x : Nat) (b : BitVec 8) :
    BitVec.ofNat 64 (256*x+b.toNat) = b.setWidth 64 ||| BitVec.ofNat 64 x <<< 8 := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  rw [BitVec.toNat_ofNat,BitVec.toNat_or,BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : b.toNat<2^64),
    Nat.or_comm,show ((x%2^64) <<< 8)%2^64=(x%2^56) <<< 8 by simp only [Nat.shiftLeft_eq];omega,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b.toNat < 2^8),Nat.shiftLeft_eq]
  omega

theorem nextByte (m : Memory) (a i : Nat) :
    BitVec.ofNat 64 (field m a (i+1)) = byte m (a+i) ||| BitVec.ofNat 64 (field m a i) <<< 8 := by
  rw [fieldStep,more]

theorem unbyte (b : BitVec 8) : (b.setWidth 32).setWidth 64 = b.setWidth 64 := by bv_omega

theorem unbyteShift (b : BitVec 8) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (b.setWidth 32)) <<< 8).setWidth 64 = b.setWidth 64 <<< 8 := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp only [BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq];omega

end Verify
end HarnessX86.Process

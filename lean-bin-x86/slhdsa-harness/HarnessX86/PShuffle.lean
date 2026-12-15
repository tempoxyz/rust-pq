import HarnessX86.PPut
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
variable {z : Batch}

theorem get_low (x : Span) (p : Nat) :
    x.get p 16 % 4294967296 = x.get p 4 := by
  unfold Span.get
  rw [readLE_add _ _ 4 12,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (readLE_lt _ _ _)]

theorem pshuf (x : Span) (p imm : Nat) :
    pshufdNat (x.get p 16) imm % 4294967296=x.get (p+4*(imm%4)) 4 := by
  rw [show ∀ z, z % 4294967296=Janus.Arm64.elem z 32 0 by intro z;simp [Janus.Arm64.elem]]
  rw [elem_pshufd_0]
  unfold Span.get
  rw [← Nat.add_assoc]
  exact Janus.Tactic.elem_readLE _ (k:=4) (by omega)

theorem bv64 (v x : Nat) (e : v%4294967296=x) :
    BitVec.setWidth 64 (BitVec.ofNat 32 v)=BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.reducePow,e]

theorem unpack (x : Span) (p imm : Nat) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (pshufdNat (x.get p 16) imm)) =
      BitVec.ofNat 64 (x.get (p+4*(imm%4)) 4) := bv64 _ _ (pshuf _ _ _)

theorem bv16 (u : Nat) (hu : u%65536=x.get 0 2) :
    BitVec.setWidth 64 (BitVec.ofNat 16 u)=BitVec.ofNat 64 (x.get 0 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.reducePow,hu]

end Sha.Portable
end HarnessX86.Process

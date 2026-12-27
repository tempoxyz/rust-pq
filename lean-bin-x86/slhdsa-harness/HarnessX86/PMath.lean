import HarnessX86.PSwaps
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

theorem shld16 (z r : Nat) (h : r<2^32) :
    (z%4294967296*4294967296+r%4294967296)*65536/4294967296%4294967296 =
      r/65536+65536*(z%65536) := by omega

theorem restore (u r : Nat) (h : u<4294967296) (lo : r%256=u%256) :
    (u &&& 4294967040) ||| r%256 = u := by
  rw [lo,show u%256=u &&& (2^8-1) from (Nat.and_two_pow_sub_one_eq_mod u 8).symm,
      ← Nat.and_or_distrib_left,show 4294967040 ||| (2^8-1)=2^32-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h]

theorem join16 (u v : Nat) (hv : v<65536) :
    u%4294967296*65536%4294967296 ||| v = v+65536*(u%65536) := by
  rw [show u%4294967296*65536%4294967296=(u%65536) <<< 16 by rw [Nat.shiftLeft_eq];omega,
    ← Nat.shiftLeft_add_eq_or_of_lt (i:=16) hv,Nat.shiftLeft_eq];omega

theorem highLow (u : Nat) (h : u<65536) : (u &&& 65280) ||| u%256 = u := by
  rw [show u%256=u &&& (2^8-1) from (Nat.and_two_pow_sub_one_eq_mod u 8).symm,
      ← Nat.and_or_distrib_left,show 65280 ||| (2^8-1)=2^16-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h]

theorem orLast (u z : Nat) (hu : u<65536) :
    ((z%4294967296 &&& 4294901760) ||| u) = u + 65536*(z%4294967296/65536) := by
  have mask : (z%4294967296 &&& 4294901760)=(z%4294967296/65536) <<< 16 := by
    have hi : (z%4294967296 &&& 4294901760) / 2^16=z%4294967296/65536 := by
      rw [Nat.and_div_two_pow,show 4294901760/2^16=2^16-1 by decide,
        Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
    have lo : (z%4294967296 &&& 4294901760)%2^16=0 := by
      rw [Nat.and_mod_two_pow,show 4294901760%2^16=0 by decide,Nat.and_zero]
    rw [Nat.shiftLeft_eq]
    omega
  rw [mask,← Nat.shiftLeft_add_eq_or_of_lt (i:=16) hu,Nat.shiftLeft_eq];omega

theorem pack_lt (x : Nat) : pack4 x < 2^128 := by
  unfold pack4 ExecSSE.pintOp ExecSSE.lanes ExecSSE.sel
  exact Janus.Tactic.ofElems_lt _ _ _

theorem front_raw (b : Span) (tag : Nat) :
    (tag%4294967296*65536%4294967296+b.get 16 2%4294967296)%4294967296=front b tag := by
  have := b.bound2 16
  unfold front;omega

theorem shld_middle (x : Span) (z tag : Nat) (lo : z%65536=x.get 0 2) (ht : tag<2^32) :
    ((BitVec.ofNat 32 ((z%4294967296*4294967296+tag%4294967296)*65536/4294967296)
        &&& 4294967040#32) ||| BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 (tag/65536)))).toNat =
      middle x tag := by
  simp only [BitVec.toNat_or,BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_setWidth,
    Nat.reducePow,Nat.reduceMod]
  rw [shld16 _ _ ht,lo,show tag/65536%18446744073709551616%256%4294967296=tag/65536%256 by omega]
  exact restore (middle x tag) _ (middle_lt _ ht) (by unfold middle;omega)

end Sha.Portable
end HarnessX86.Process

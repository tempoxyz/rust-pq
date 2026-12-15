/- SHAKE FORS public-key recovery (Algorithm 17). The linked code contains
two copies of the parent hash with different input orders. These are
separate instruction sequences, not a branch-free assumption. -/
import HarnessX86.FFeed16
import HarnessX86.FFeed24
import HarnessX86.FFeed32
import HarnessX86.BaseB
import HarnessX86.HashCall
import HarnessX86.Auth
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest

structure F where
  hash : Hash
  b2 : BaseB.Site
  n : Nat
  pc : Nat
  aa : Nat
  bb : Nat
  acc : Nat
  ar : Nat
  br : Nat
  x : Nat
  y : Nat
  tmp : Nat
  hreg : Nat
  dp : Nat
  tree : Nat
  be : Nat
  sig : Nat
  len : Nat
  num : Nat
  d : Nat
  stride : Nat
  idx : Nat
  a : Nat
  seeded : Nat
  head : Nat
  leaf : Nat
  climb : Nat
  load : Nat
  up : Nat
  preFold : Nat
  cross : Nat
  finish : Nat
  dupl : Nat
  pad : Nat
  perm : Nat
  pull : Nat
  emit : Nat
  ret : Nat
  fail : Nat
  bad : Nat
  large : Nat
  fold : ByteLoop

structure Lane where
  src : Nat
  dst : Nat
  first : Nat
  second : Nat
  pad : Nat
  perm : Nat
  pull : Nat
  one : ByteLoop
  two : ByteLoop
  three : ByteLoop
  four : ByteLoop

abbrev f16 : F :=
  ⟨hash16,BaseB.rec16,
   16,0x21af90,64,392,600,12,3,320,368,
   64,2,272,280,288,296,304,312,336,
   344,352,360,0x21b12f,0x21b1b9,0x21b251,0x21b260,0x21b292,0x21b877,
   0x21b89a,0x21b90b,0x21b91b,0x21b933,0x21b933,0x21b97b,0x21b97b,0x21b97b,0x21ba13,
   0x21ba25,0x21ba39,0x21ba43,f16_9⟩

abbrev f16L : Lane :=
  ⟨320,368,0x21b611,0x21b831,0x21b831,0x21b877,0x21b877,f16_1,f16_3,f16_5,f16_7⟩
abbrev f16R : Lane :=
  ⟨368,320,0x21b6a1,0x21b831,0x21b831,0x21b877,0x21b877,f16_2,f16_4,f16_6,f16_8⟩
abbrev f24 : F :=
  ⟨hash24,BaseB.rec24,
   24,0x21e510,144,416,648,3,12,352,624,
   64,6,96,104,112,120,128,136,384,
   392,400,408,0x21e6d4,0x21e759,0x21e810,0x21e860,0x21e8a4,0x21e830,
   0x21efe0,0x21f05b,0x21f06b,0x21f086,0x21f09d,0x21f0ee,0x21f138,0x21f152,0x21f171,
   0x21f148,0x21f18d,0x21f197,f24_9⟩

abbrev f24L : Lane :=
  ⟨352,624,0x21ec31,0x21ee51,0x21ee62,0x21eeab,0x21eef9,f24_1,f24_3,f24_5,f24_7⟩
abbrev f24R : Lane :=
  ⟨624,352,0x21ecc1,0x21ef21,0x21ef32,0x21ef7b,0x21efc9,f24_2,f24_4,f24_6,f24_8⟩
abbrev f32 : F :=
  ⟨hash32,BaseB.rec32,
   32,0x221e50,112,416,664,3,12,352,624,
   320,2,64,72,80,88,96,104,384,
   392,400,408,0x221fec,0x222066,0x2220fb,0x222146,0x22217f,0x222110,
   0x2228c0,0x22293b,0x22294b,0x222963,0x222976,0x2229c1,0x222a05,0x222a1f,0x222a3e,
   0x222a15,0x222a5a,0x222a64,f32_9⟩

abbrev f32L : Lane :=
  ⟨352,624,0x222511,0x222731,0x222744,0x22278a,0x2227d9,f32_1,f32_3,f32_5,f32_7⟩
abbrev f32R : Lane :=
  ⟨624,352,0x2225a1,0x222801,0x222814,0x22285a,0x2228a9,f32_2,f32_4,f32_6,f32_8⟩

structure Args where
  sp : Nat
  d : Nat
  a : Nat
  k : Nat
  sig : Nat
  len : Nat
  md : Nat
  bytes : Nat
  seed : Nat
  ad : Nat
  layer : Nat
  tree : Nat
  kp : Nat

def Args.address (z : Args) : Spec.Adrs := ⟨z.layer,z.tree,Spec.FORS_TREE,z.kp,0,0⟩
def Args.bits (z : Args) : BaseB.Args := ⟨z.sp,z.a,z.k,z.md,z.bytes,0⟩
abbrev F.frame (f : F) := f.acc+264
def F.total (f : F) (z : Args) := z.k*(z.a+1)*f.n
abbrev pushes := [3,12,13,14,15,5]

structure Profile (f : F) (p : Spec.Params) (z : Args) : Prop where
  family : p.family = .shake
  width : p.n = f.n
  a : p.a = z.a
  k : p.k = z.k

structure Layout (f : F) : Prop where
  positive : 0 < f.n
  size : f.n ≤ 32
  width : f.hash.n = f.n
  one : f.hash.two = false
  frame : f.frame ≤ 1024
  align : f.frame%16=0
  low : 64 ≤ f.aa
  between : f.aa+208 ≤ f.bb
  above : f.bb+208 ≤ f.acc
  along : f.aa+208 ≤ f.x ∧ f.x+f.n ≤ f.bb
  apart : f.x+f.n ≤ f.y ∧ (f.y+f.n ≤ f.bb ∨ f.bb+208 ≤ f.y ∧ f.y+f.n ≤ f.acc)
  tmp : 64 ≤ f.tmp ∧ ((f.n=16 ∧ f.tmp=f.aa) ∨
    ((f.tmp+f.n ≤ f.aa ∨ f.aa+208 ≤ f.tmp) ∧ f.tmp+f.n ≤ f.x))
  xy : f.aa+208 ≤ f.y
  ar : f.ar=3 ∨ f.ar=12
  br : f.br=3 ∨ f.br=12
  hreg : f.hreg=2 ∨ f.hreg=6
  base : f.b2.d=f.aa
  seedPc : f.seeded < 2^47
  leafPc : f.leaf < 2^47
  be : f.be+8 ≤ f.aa ∨ (f.aa+208 ≤ f.be ∧ f.be+8 ≤ f.x)
  b2entry : f.b2.extent ≤ f.frame+24

theorem layout16 : Layout f16 := by constructor <;> decide
theorem layout24 : Layout f24 := by constructor <;> decide
theorem layout32 : Layout f32 := by constructor <;> decide

end Forest
end HarnessX86.Process

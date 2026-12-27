import HarnessX86.SSpace
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain

/-- Stack and register layout of the WOTS+ signer. The hash counter runs
from zero to the message digit, not from the digit to fifteen. -/
structure C where
  v : SignF.S
  first : LoopPc
  second : LoopPc
  third : LoopPc
  n : Nat
  aa : Nat
  bb : Nat
  x : Nat
  tmp : Nat
  ix : Nat
  jr : Nat
  ir : Nat
  ar : Nat
  body : Nat
  ab : Nat
  ba : Nat
  pad : Nat
  perm : Nat
  update : Nat
  done : Nat
  pull : Nat
  ld : Nat
  tr : Nat
  kp : Nat
  turns : Nat
  header : Nat
  derive : Nat
  branch : Nat
  row : Nat
  spill : Nat
  layer : Nat
  leaf : Nat
  stamp : Nat
  tab : Nat
  total : Nat
  tag : Nat
  layerReg : Nat
  outer : Nat
  delta : Nat

abbrev c16 : C :=
  ⟨SignF.s16,⟨0x219af9,0x219af0,0x219b60⟩,⟨0x219bc9,0x219bc0,0x219c30⟩,⟨0x219c69,0x219c60,0x219cd0⟩,
   16,160,512,720,160,12,13,14,5,0x219a70,0x219c46,0x219ce6,0x219ce6,0x219d2f,0x219d2f,0x219d4d,0,80,72,32,40,0x21991b,0x219a18,0x219a57,0x219996,104,64,88,112,128,120,12,2,0x219dda,456⟩
abbrev c24 : C :=
  ⟨SignF.s24,⟨0x21d5d9,0x21d5d0,0x21d640⟩,⟨0x21d6a9,0x21d6a0,0x21d710⟩,⟨0x21d749,0x21d740,0x21d7b0⟩,
   24,224,512,32,176,14,13,12,5,0x21d558,0x21d726,0x21d7c6,0x21d7dd,0x21d826,0x21d530,0x21d881,0x21d86c,68,56,136,8,0x21d3dd,0x21d4e1,0x21d51d,0x21d460,96,24,88,104,112,128,12,13,0x21d92c,792⟩
abbrev c32 : C :=
  ⟨SignF.s32,⟨0x220ef9,0x220ef0,0x220f60⟩,⟨0x220fc9,0x220fc0,0x221030⟩,⟨0x221069,0x221060,0x2210d0⟩,
   32,208,544,48,144,13,5,12,14,0x220e75,0x221046,0x2210e6,0x2210f9,0x221142,0x220e50,0x2211a1,0x22118c,32,104,136,0,0x220d00,0x220e03,0x220e3c,0x220d7f,88,16,24,96,120,112,5,13,0x221252,856⟩
abbrev C.one (r : C) : ByteLoop :=
  ⟨r.first.head,r.first.latch,r.first.done,r.ix,4,r.v.pk,r.aa,r.n⟩
abbrev C.two (r : C) : ByteLoop :=
  ⟨r.second.head,r.second.latch,r.second.done,r.ix,4,r.bb,r.aa,32⟩
abbrev C.three (r : C) : ByteLoop :=
  ⟨r.third.head,r.third.latch,r.third.done,r.ix,4,r.x,r.bb,r.n⟩

structure Args where
  sp : Nat
  layer : Nat
  tree : Nat
  kp : Nat

def Args.forW (z : Args) : W.Args := ⟨z.sp,0,0,0,z.layer,z.tree,z.kp⟩

open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def ab (r : C) (sp : Nat) := [(sp-248,sp),(sp+r.aa,sp+r.aa+208),(sp+r.bb,sp+r.bb+208)]
def scratch (r : C) (sp : Nat) := (sp+r.tmp,sp+r.tmp+r.n) :: ab r sp
def work (r : C) (sp : Nat) := (sp+r.x,sp+r.x+r.n) :: scratch r sp

structure Layout (r : C) : Prop where
  width : r.n=r.v.n ∧ 0 < r.n ∧ r.n ≤ 32
  between : r.aa+208 ≤ r.bb
  above : r.bb+208 ≤ r.v.save
  slots : r.x+r.n ≤ r.v.save ∧ r.tmp+r.n ≤ r.v.save ∧ r.v.pk+r.n ≤ r.v.save
  xa : r.x+r.n ≤ r.aa ∨ r.aa+208 ≤ r.x
  xy : r.x+r.n ≤ r.bb ∨ r.bb+208 ≤ r.x
  pk : r.v.pk+r.n ≤ r.aa ∨ r.aa+208 ≤ r.v.pk
  fields : r.ld+4 ≤ r.aa ∧ r.tr+8 ≤ r.aa ∧ r.kp+4 ≤ r.aa
  pc : r.perm < 2^47 ∧ (r.perm < 0x21a3c0 ∨ 0x21a3c0+1382 ≤ r.perm)
  copy : r.ab < 2^47 ∧ r.ba < 2^47
  ix : r.ix=12 ∨ r.ix=13 ∨ r.ix=14
  jr : r.jr ∈ Stream.live ∧ r.jr≠4 ∧ r.jr≠3 ∧ r.jr≠15 ∧ r.jr≠r.ix
  ir : r.ir ∈ Stream.live ∧ r.ir≠r.ix ∧ r.ir≠r.jr
  ar : r.ar ∈ Stream.live ∧ r.ar≠r.ix ∧ r.ar≠r.jr
  outside : ∀ sp, Outside (sp+r.v.pk) r.n (work r sp) ∧
    Outside (sp+r.ld) 4 (work r sp) ∧ Outside (sp+r.tr) 8 (work r sp) ∧
    Outside (sp+r.kp) 4 (work r sp) ∧ Outside (sp+r.turns) 4 (work r sp)

macro "sc_layout" : tactic => `(tactic| (
  constructor <;> first | decide | (intro sp; simp [work,scratch,ab] <;> omega)))

theorem layout16 : Layout c16 := by sc_layout
theorem layout24 : Layout c24 := by sc_layout
theorem layout32 : Layout c32 := by sc_layout

structure Fields (r : C) (z : Args) (m : Memory) (d : Nat) : Prop where
  layer : m.readLE (z.sp+r.ld) 4=revBytesNat 4 z.layer
  tree : m.readLE (z.sp+r.tr) 8=revBytesNat 8 z.tree
  node : m.readLE (z.sp+r.kp) 4=revBytesNat 4 z.kp
  turns : m.readLE (z.sp+r.turns) 4=d

structure Core (r : C) (z : Args) (s : State) (i j : Nat) : Prop where
  stack : s.regs 4=BitVec.ofNat 64 z.sp
  ar : s.regs r.ar=BitVec.ofNat 64 (z.sp+r.aa)
  ir : s.regs r.ir=BitVec.ofNat 64 (i*2^24)
  jr : s.regs r.jr=BitVec.ofNat 64 j

def kept (s t : State) := t.regs 3=s.regs 3 ∧ t.regs 15=s.regs 15
theorem kept.trans (a : kept s t) (b : kept t u) : kept s u :=
  ⟨b.1.trans a.1,b.2.trans a.2⟩

end SignChain
end HarnessX86.Process

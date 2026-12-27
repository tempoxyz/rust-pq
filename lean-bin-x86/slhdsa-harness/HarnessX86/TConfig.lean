import HarnessX86.SignXmss
import HarnessX86.SignForest
import HarnessX86.VConstants
import HarnessX86.VAdvance
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignHT

/-- Stack slots and branch destinations for Algorithm 12. The 256-bit
code keeps a cached pointer to the growing hypertree signature. -/
structure H where
  w : SignTree.M
  n : Nat
  vec : Nat
  cache : Nat
  depth : Nat
  fs : Nat
  old : Nat
  begin : Nat
  sub : Nat
  finalPc : Nat
  ret : Nat
  both : Nat
  test : Nat
  move : Nat
  copied : Nat
  commit : Nat
  advance : Nat
  grown : Nat
  done : Nat
  bad : Nat

abbrev h16 : H :=
  ⟨SignTree.m16,16,376,384,28,744,9,0x2198f3,0x219ee1,0x219f17,0x219f11,0x219f27,0x219f37,0x219f54,0x219f6e,0x219f71,0x219f7c,0x219fe3,0x21a321,0x21a317⟩
abbrev h24 : H :=
  ⟨SignTree.m24,24,456,464,20,744,2,0x21d3b8,0x21da53,0x21da89,0x21da83,0x21daa9,0x21dac9,0x21dae6,0x21db00,0x21db03,0x21db0e,0x21db72,0x21deee,0x21dee4⟩
abbrev h32 : H :=
  ⟨SignTree.m32,32,456,424,12,792,2,0x220cc7,0x22136a,0x2213a0,0x22139a,0x2213c0,0x2213e8,0x2213fd,0x221418,0x22141b,0x221426,0x221493,0x221830,0x221826⟩

abbrev H.c (v : H) := v.w.c
abbrev H.s (v : H) := v.c.v
abbrev H.r (v : H) := v.s.v.r
abbrev H.lr (v : H) := v.w.q.lr
abbrev H.pr (v : H) := v.w.q.pr
abbrev H.jr (v : H) := v.w.jr
abbrev H.mask (v : H) := v.s.shift+8
abbrev H.raw (v : H) := v.c.aa
abbrev H.msg (v : H) := v.c.msg

open Arena
open SignChain (Args)
variable {v : H} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L x y len hp credit first last size basePtr : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def next (z : Args) (hp : Nat) : Args := ⟨z.sp,z.layer+1,z.tree >>> hp,z.tree%2^hp⟩

def reg (v : H) (s : State) (sp T j size : Nat) :=
  s.regs 4=BitVec.ofNat 64 sp ∧ s.regs 15=BitVec.ofNat 64 T ∧
  s.regs v.jr=BitVec.ofNat 64 j ∧ s.regs v.lr=BitVec.ofNat 64 size

def pair (v : H) (z : Args) (s : State) (ptr size : Nat) :=
  reg v s z.sp z.tree (z.layer+1) size ∧ s.regs v.pr=BitVec.ofNat 64 ptr ∧
  s.regs v.c.ar=BitVec.ofNat 64 (z.sp+v.raw)

def prior (v : H) (z : Args) (s : State) (ptr size len : Nat) :=
  pair v z s ptr size ∧ (v.n=32 → s.regs 2=BitVec.ofNat 64 len)

def carried (v : H) (s : State) (len : Nat) := v.n=32 → s.regs 2=BitVec.ofNat 64 len

def growArea (v : H) (sp origin : Nat) :=
  [(sp-120,sp),(sp+v.vec,sp+v.vec+24),(sp+v.cache,sp+v.cache+8),(Arena.base+origin,cursor+8)]

def recoveryArea (v : H) (sp off : Nat) :=
  [(sp-2048,sp),(sp+v.raw,sp+v.raw+v.n),(sp+v.msg,sp+v.msg+v.n),(Arena.base+off,cursor+8)]

def roads (v : H) (sp origin : Nat) :=
  (sp-4096,sp) :: (sp+v.raw,sp+v.raw+v.n) :: (sp+v.msg,sp+v.msg+v.n) ::
  (sp+v.c.leaf,sp+v.c.leaf+8) :: growArea v sp origin

def changes (v : H) (sp origin : Nat) :=
  (sp-4096,sp) :: (sp+v.raw,sp+v.raw+v.n) :: (sp+v.msg,sp+v.msg+v.n) ::
  (sp+v.c.leaf,sp+v.c.leaf+8) :: (sp+v.vec,sp+v.vec+24) ::
  (sp+v.cache,sp+v.cache+8) :: SignTree.changes v.w sp origin

structure Layout (v : H) : Prop where
  width : v.w.n=v.n ∧ v.r.n=v.n ∧ v.n=v.s.n
  live : v.c.ar ∈ [5,14] ∧ v.pr ∈ [13,14] ∧ v.jr ∈ [5,12,13] ∧ v.lr ∈ [12,14]
  index : v.pr≠v.jr ∧ v.pr≠v.lr ∧ v.jr≠v.lr
  ret : v.ret < 2^47 ∧ v.copied < 2^47 ∧ v.grown < 2^47
  stack : v.vec+24 ≤ v.s.save ∧ v.cache+8 ≤ v.s.save ∧ v.s.shift+16 ≤ v.s.save ∧
    v.msg+v.n ≤ v.s.save ∧ v.raw+v.n ≤ v.s.save
  cache : v.n=32 → v.cache+8 ≤ v.vec
  depth : v.depth+4 ≤ v.s.save
  regs : ∀ s t, saved s t → t.regs v.pr=s.regs v.pr ∧ t.regs v.lr=s.regs v.lr ∧
    t.regs v.jr=s.regs v.jr ∧ t.regs v.c.ar=s.regs v.c.ar
  sep : ∀ sp origin, bssEnd+4096≤sp →
    Outside (sp+v.vec) 24 (SignTree.changes v.w sp origin) ∧
    Outside (sp+v.s.hp) 8 (SignTree.changes v.w sp origin) ∧
    Outside (sp+v.depth) 4 (SignTree.changes v.w sp origin) ∧
    Outside (sp+v.s.pk) v.n (SignTree.changes v.w sp origin) ∧
    Outside (sp+v.msg) v.n (SignTree.changes v.w sp origin) ∧
    (v.n=32 → Outside (sp+v.cache) 8 (SignTree.changes v.w sp origin))

macro "st_hlayout" : tactic => `(tactic| (
  have := Append.consts.2.2.1
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_⟩
  · intro s t k; simp [H.c,H.pr,H.lr,H.jr,SignTree.M.q,SignTree.M.v,k.r5,k.r12,k.r13,k.r14]
  · intro sp origin lo
    simp [H.c,H.s,H.r,H.lr,H.pr,H.jr,H.mask,H.raw,H.msg,SignTree.M.q,SignTree.M.n,SignTree.M.v,SignChain.C.msg,SignTree.changes,SignChain.changes,SignChain.allRows,SignChain.area,SignChain.one,SignChain.work,SignChain.scratch,SignChain.ab,SignChain.C.amount] <;> omega))

theorem layout16 : Layout h16 := by st_hlayout
theorem layout24 : Layout h24 := by st_hlayout
theorem layout32 : Layout h32 := by st_hlayout

end SignHT
end HarnessX86.Process

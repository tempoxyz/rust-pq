import HarnessX86.SignWots
import HarnessX86.Xmss
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignTree

structure M where
  c : SignChain.C
  x : X
  head : Nat
  ret : Nat
  stop : Nat
  jr : Nat

abbrev m16 : M := ⟨SignChain.c16,x16,0x219e20,0x219e5a,0x219ed1,13⟩
abbrev m24 : M := ⟨SignChain.c24,x24,0x21d980,0x21d9b5,0x21da43,12⟩
abbrev m32 : M := ⟨SignChain.c32,x32,0x2212a0,0x2212d3,0x22135c,5⟩
abbrev M.v (w : M) := w.c.v
abbrev M.q (w : M) := w.v.xmss
abbrev M.n (w : M) := w.c.n
abbrev M.move (w : M) := w.v.chain.d

open Arena
open SignChain (Args)
variable {w : M} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len hp : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def node (w : M) (z : Args) : X.Args :=
  ⟨z.sp-16-w.x.frame,z.sp+w.q.src,z.sp+w.v.sk,z.sp+w.v.pk,z.layer,z.tree⟩

def ad (z : Args) : Spec.Adrs := {Spec.Adrs.zero with layer := z.layer,tree := z.tree}

def auth (z : Args) (p : Spec.Params) (pk sk : Bytes) (j : Nat) :=
  (List.range j).flatMap fun a => Spec.xmssNode p sk (SignF.sib z.kp a) a pk (ad z)

def block (z : Args) (p : Spec.Params) (md sk pk : Bytes) (j : Nat) :=
  SignChain.signature z p md sk pk ++ auth z p pk sk j

def childArea (w : M) (sp : Nat) := [(sp-4096,sp),(sp+w.q.src,sp+w.q.src+w.n)]
def area (w : M) (sp origin : Nat) :=
  (sp+w.q.d,sp+w.q.d+24) :: (Arena.base+origin,cursor+8) :: childArea w sp

structure Layout (w : M) : Prop where
  width : w.x.n=w.n ∧ w.q.n=w.n ∧ w.n≤32
  sizes : w.q.src+w.n ≤ w.v.save ∧ w.q.d+24 ≤ w.v.save ∧ w.move+24 ≤ w.v.save
  ret : w.ret < 2^47
  mode : w.q.mode=1 ∧ w.q.cache=w.q.d+8 ∧ (w.q.aux≠0 → w.q.aux=w.c.ar ∧ w.q.d=w.c.aa)
  preserved : 3 ∈ w.q.kept ∧ 15 ∈ w.q.kept ∧ w.c.ar ∈ w.q.kept ∧ w.jr ∈ w.q.kept
  slots : ∀ sp origin, bssEnd+4096≤sp →
    Outside (sp+w.v.sk) w.n (area w sp origin) ∧ Outside (sp+w.v.pk) w.n (area w sp origin) ∧
    Outside (sp+w.c.layer) 8 (area w sp origin) ∧ Outside (sp+w.c.leaf) 8 (area w sp origin) ∧
    Outside (sp+w.v.hp) 8 (area w sp origin) ∧ Outside (sp+w.q.d) 24 (childArea w sp)
  regs : ∀ s t, saved s t → t.regs w.c.ar=s.regs w.c.ar ∧ t.regs w.jr=s.regs w.jr ∧ t.regs w.q.lr=s.regs w.q.lr

macro "st_layout" : tactic => `(tactic| (
  have := Append.consts.2.2.1
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,?_⟩
  · intro sp origin lo; simp [area,childArea,M.n,M.v,M.q];omega
  · intro s t h; simp [M.q,M.v,h.r5,h.r12,h.r13,h.r14]))

theorem layout16 : Layout m16 := by st_layout
theorem layout24 : Layout m24 := by st_layout
theorem layout32 : Layout m32 := by st_layout

def Regs (w : M) (z : Args) (s : State) (j len : Nat) :=
  SignChain.fixedStart w.c z s ∧ s.regs w.jr=BitVec.ofNat 64 j ∧ s.regs w.q.lr=BitVec.ofNat 64 len

structure Book (w : M) (z : Args) (m : Memory) (hp : Nat) (pk sk : Bytes) : Prop where
  pk : outBytes m (z.sp+w.v.pk) w.n=pk
  sk : outBytes m (z.sp+w.v.sk) w.n=sk
  layer : m.readLE (z.sp+w.c.layer) 8=z.layer
  leaf : m.readLE (z.sp+w.c.leaf) 8=z.kp
  hg : m.readLE (z.sp+w.v.hp) 8=hp

structure Env (w : M) (z : Args) (m : Memory) (hp : Nat) (pk sk : Bytes) : Prop where
  space : SignF.Space w.v z.sp m
  book : Book w z m hp pk sk
  tree : z.tree<2^64
  layer : z.layer<2^32
  kp : z.kp<2^hp
  height : 0<hp ∧ hp≤9

end SignTree
end HarnessX86.Process

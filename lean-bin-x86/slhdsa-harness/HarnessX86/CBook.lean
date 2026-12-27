import HarnessX86.CLaunch
import HarnessX86.CSelect
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

/-- Live ranges of a signature chain. The address, raw Keccak state and
output staging area reuse space after earlier inputs are consumed. -/
def prfArea (r : C) (sp : Nat) :=
  [(sp-808,sp),(sp+r.aa,sp+r.aa+28),(sp+r.x,sp+r.x+r.n)]
def headArea (r : C) (sp : Nat) := (sp+r.v.chain.lk,sp+r.v.chain.lk+8) :: prfArea r sp
def logArea (r : C) (sp : Nat) :=
  [(sp+r.stamp,sp+r.stamp+4),(sp+r.spill,sp+r.spill+8),(sp+r.turns,sp+r.turns+4)]
def one (r : C) (sp : Nat) :=
  (sp-808,sp) :: (sp+r.v.chain.lk,sp+r.v.chain.lk+8) ::
  (sp+r.stamp,sp+r.stamp+4) :: (sp+r.spill,sp+r.spill+8) :: (sp+r.turns,sp+r.turns+4) :: work r sp
def area (r : C) (sp origin : Nat) :=
  (sp+r.v.chain.d,sp+r.v.chain.d+24) :: (sp+r.v.chain.cache,sp+r.v.chain.cache+8) ::
  (Arena.base+origin,cursor+8) :: one r sp

structure LayoutW (r : C) : Prop where
  main : SignF.Layout r.v
  append : r.v.chain.src=r.aa ∧ r.v.chain.n=r.n ∧ r.v.chain.mode=2 ∧ r.v.chain.aux=0 ∧ r.v.chain.lr=6
  high : r.derive < 2^47
  ranges : ∀ sp,
    Outside (sp+r.v.chain.d) 24 (one r sp) ∧ Outside (sp+r.v.chain.cache) 8 (one r sp) ∧
    Outside (sp+r.v.chain.lk) 8 (prfArea r sp) ∧ Outside (sp+r.v.chain.lk) 8 (logArea r sp) ∧
    Outside (sp+r.v.chain.lk) 8 (work r sp) ∧ Outside (sp+r.spill) 8 (work r sp) ∧
    Outside (sp+r.turns) 4 [(sp+r.stamp,sp+r.stamp+4),(sp+r.spill,sp+r.spill+8)] ∧
    Outside (sp+r.stamp) 4 [(sp+r.spill,sp+r.spill+8)]
  fixed : ∀ sp origin, bssEnd+4096≤sp →
    Outside (sp+r.v.pk) r.n (area r sp origin) ∧ Outside (sp+r.v.sk) r.n (area r sp origin) ∧
    Outside (sp+r.ld) 4 (area r sp origin) ∧ Outside (sp+r.tr) 8 (area r sp origin) ∧
    Outside (sp+r.kp) 4 (area r sp origin) ∧ Outside (sp+r.tab) 8 (area r sp origin) ∧
    Outside (sp+r.total) 8 (area r sp origin) ∧ Outside (sp+r.layer) 8 (area r sp origin) ∧
    Outside (sp+r.leaf) 8 (area r sp origin)
  hold : ∀ s t, saved s t → t.regs r.ar=s.regs r.ar ∧ t.regs r.tag=s.regs r.tag ∧
    t.regs r.clearReg=s.regs r.clearReg
  turn : r.tag ≠ 4 ∧ r.wlen<256
  top : r.delta+24 ≤ r.v.save
  kept : 3 ∈ r.v.chain.kept ∧ 15 ∈ r.v.chain.kept ∧ r.ar ∈ r.v.chain.kept
  restore : (r.tag,r.spill) ∈ r.v.chain.reload ∧ (r.layerReg,r.layer) ∈ r.v.chain.reload ∧
    (r.n=16 → (13,r.leaf) ∈ r.v.chain.reload)

macro "sc_outer " l:term : tactic => `(tactic| (
  have := Append.consts.2.2.1
  refine ⟨$l,by decide,by decide,?_,?_,?_,by decide,by decide,by decide,by decide⟩
  · intro sp; simp [one,work,scratch,ab,prfArea,logArea] <;> omega
  · intro sp origin lo; simp [area,one,work,scratch,ab] <;> omega
  · intro s t k; simp only [C.clearReg]; simp [k.r5,k.r12,k.r14]))

theorem outer16 : LayoutW c16 := by sc_outer SignF.layout16
theorem outer24 : LayoutW c24 := by sc_outer SignF.layout24
theorem outer32 : LayoutW c32 := by sc_outer SignF.layout32

structure Book (r : C) (z : Args) (m : Memory) (dp : Nat) (pk sk : Bytes) : Prop where
  pk : outBytes m (z.sp+r.v.pk) r.n=pk
  sk : outBytes m (z.sp+r.v.sk) r.n=sk
  layer : m.readLE (z.sp+r.ld) 4=revBytesNat 4 z.layer
  tree : m.readLE (z.sp+r.tr) 8=revBytesNat 8 z.tree
  node : m.readLE (z.sp+r.kp) 4=revBytesNat 4 z.kp
  digits : m.readLE (z.sp+r.tab) 8=dp
  size : m.readLE (z.sp+r.total) 8=r.wlen
  address : m.readLE (z.sp+r.layer) 8=z.layer
  leaf : m.readLE (z.sp+r.leaf) 8=z.kp

variable {ds : List Nat}
structure Env (r : C) (z : Args) (m : Memory) (origin dp : Nat) (ds : List Nat) (pk sk : Bytes) : Prop where
  space : SignF.Space r.v z.sp m
  book : Book r z m dp pk sk
  tree : z.tree < 2^64
  layer : z.layer < 2^32
  kp : z.kp < 2^32
  len : ds.length=r.wlen
  small : ∀ x ∈ ds, x ≤ 15
  values : Values m dp ds
  below : dp+4*ds.length ≤ Arena.base+origin
  top : Arena.base+origin ≤ cursor
  read : m.accessible dp (4*ds.length) false

theorem Env.pass (e : Env r z m origin dp ds pk sk) (l : LayoutW r) (f : MemFrame m m1 (area r z.sp origin))
    (rt : m1.regions=m.regions) : Env r z m1 origin dp ds pk sk := by
  have lo := e.space.lo
  have := Append.consts.2.2.1
  have := e.below
  have := e.top
  have : 0x200000+0x27db0 ≤ Arena.base := by decide
  obtain ⟨kp,ks,a,b,c,d,h,w,t⟩ := l.fixed z.sp origin lo
  have m0 := e.book
  exact ⟨e.space.pass f rt (by simp [area,one,work,scratch,ab];omega),
    ⟨(bytes_frame f _ _ kp).trans m0.pk,(bytes_frame f _ _ ks).trans m0.sk,
      (f.readLE _ _ a).trans m0.layer,(f.readLE _ _ b).trans m0.tree,(f.readLE _ _ c).trans m0.node,
      (f.readLE _ _ d).trans m0.digits,(f.readLE _ _ h).trans m0.size,(f.readLE _ _ w).trans m0.address,
      (f.readLE _ _ t).trans m0.leaf⟩,e.tree,e.layer,e.kp,e.len,e.small,
    e.values.pass f (by simp [area,one,work,scratch,ab];omega),e.below,e.top,(f.accessible _ _ _).trans e.read⟩

end SignChain
end HarnessX86.Process

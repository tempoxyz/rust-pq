import HarnessX86.FConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

structure Space (f : F) (z : Args) (m : Memory) : Prop where
  lo : bssEnd+1024 ≤ z.sp
  hi : z.sp+f.frame+24 ≤ 2^47
  align : z.sp%16=0
  stack : m.accessible (z.sp-1024) (1024+f.frame+24) true
  const : Tables m
  seedTop : z.seed+f.n ≤ 2^47
  seedAway : z.seed+f.n ≤ z.sp-1024 ∨ z.sp+f.frame+24 ≤ z.seed
  seed : m.accessible z.seed f.n false
  sigTop : z.sig+z.len ≤ 2^47
  sigAway : z.sig+z.len ≤ z.sp-1024 ∨ z.sp+f.frame+24 ≤ z.sig
  sig : m.accessible z.sig z.len false
  enough : f.total z ≤ z.len
  a : 0 < z.a ∧ z.a ≤ 14
  k : 0 < z.k ∧ z.k ≤ 35
  layer : z.layer < 2^32
  tree : z.tree < 2^64
  kp : z.kp < 2^32

theorem Space.wr (e : Space f z m) {n : Nat} (lo : z.sp-1024 ≤ a) (hi : a+n ≤ z.sp+f.frame+24) :
    m.accessible a n true := accessible_mono _ e.stack lo (by have := e.lo;omega)

theorem Space.rd (e : Space f z m) {n : Nat} (lo : z.sp-1024 ≤ a) (hi : a+n ≤ z.sp+f.frame+24) :
    m.accessible a n false := accessible_read_of_write _ (e.wr lo hi)

def work (f : F) (sp : Nat) := [(sp-1024,sp+f.acc+208)]

theorem Space.pass (e : Space f z m) (f' : MemFrame m m1 rs) (h : m1.regions = m.regions)
    (ro : Outside 0x200000 0x27db0 rs) : Space f z m1 :=
  ⟨e.lo,e.hi,e.align,(f'.accessible _ _ _).trans e.stack,e.const.frame f' h ro,e.seedTop,e.seedAway,
    (f'.accessible _ _ _).trans e.seed,e.sigTop,e.sigAway,(f'.accessible _ _ _).trans e.sig,e.enough,
    e.a,e.k,e.layer,e.tree,e.kp⟩

theorem Space.worked (e : Space f z m) (g : MemFrame m m1 (work f z.sp))
    (h : m1.regions = m.regions) : Space f z m1 := by
  have lo := e.lo
  have : 0x230000 ≤ bssEnd := by decide
  exact e.pass g h (by simp [work];omega)

def block (f : F) (sp : Nat) := [(sp-248,sp),(sp+f.aa,sp+f.aa+208),(sp+f.bb,sp+f.bb+208)]
def hashAreas (f : F) (sp : Nat) := (sp+f.tmp,sp+f.tmp+f.n) :: block f sp
def climbAreas (f : F) (sp : Nat) :=
  (sp+8,sp+16) :: (sp+f.x,sp+f.x+f.n) :: (sp+f.y,sp+f.y+f.n) :: hashAreas f sp
def nodeAreas (f : F) (sp : Nat) :=
  (sp-808,sp) :: (sp+40,sp+48) :: (sp+f.idx,sp+f.idx+8) :: climbAreas f sp
def rowAreas (f : F) (sp : Nat) := (sp+f.acc,sp+f.acc+208) :: nodeAreas f sp

theorem wide (g : Layout f) (b : MemFrame m m1 (block f sp)) : MemFrame m m1 (work f sp) := by
  have := g.between
  have := g.above
  exact b.mono (by simp [work,block];intros;omega)

theorem wideHash (g : Layout f) (b : MemFrame m m1 (hashAreas f sp)) : MemFrame m m1 (work f sp) := by
  have := g.between
  have := g.above
  have := g.along
  have := g.tmp
  exact b.mono (by simp [work,hashAreas,block];intros;omega)

theorem wideClimb (g : Layout f) (b : MemFrame m m1 (climbAreas f sp)) : MemFrame m m1 (work f sp) := by
  have := g.between
  have := g.above
  have := g.along
  have := g.tmp
  have := g.apart
  exact b.mono (by simp [work,climbAreas,hashAreas,block];intros;omega)

structure Core (f : F) (z : Args) (s : State) : Prop where
  stack : s.regs 4 = BitVec.ofNat 64 z.sp
  seed : s.regs 13 = BitVec.ofNat 64 z.seed
  height : s.regs 5 = BitVec.ofNat 64 z.a
  ar : s.regs f.ar = BitVec.ofNat 64 (z.sp+f.aa)
  br : s.regs f.br = BitVec.ofNat 64 (z.sp+f.bb)

theorem Core.pass (v : Core f z s) (g : Layout f) (w : Stream.Keep i s t) (hi : i=14 ∨ i=15) : Core f z t := by
  have := g.ar
  have := g.br
  exact ⟨(w 4 (by decide) (by omega)).trans v.stack,(w 13 (by decide) (by omega)).trans v.seed,
    (w 5 (by decide) (by omega)).trans v.height,(w f.ar (by simp [Stream.live];omega) (by omega)).trans v.ar,
    (w f.br (by simp [Stream.live];omega) (by omega)).trans v.br⟩

theorem Core.saved (v : Core f z s) (g : Layout f) (h : Process.saved s t)
    (sp : t.regs 4 = BitVec.ofNat 64 z.sp) : Core f z t :=
  v.pass g (Stream.keepOfSaved (i:=15) h (sp.trans v.stack.symm)) (Or.inr rfl)

end Forest
end HarnessX86.Process

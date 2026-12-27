import HarnessX86.RConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

structure Space (r : R) (z : Args) (m : Memory) : Prop where
  lo : bssEnd+1024 ≤ z.sp
  hi : z.sp+r.frame+20 ≤ 2^47
  align : z.sp%16 = 0
  seedTop : z.seed+r.n ≤ 2^47
  seedApart : z.seed+r.n ≤ z.sp-1024 ∨ z.sp+r.frame+20 ≤ z.seed
  stack : m.accessible (z.sp-1024) (1024+r.frame+20) true
  seed : m.accessible z.seed r.n false
  layer : z.layer < 2^32
  tree : z.tree < 2^64
  kp : z.kp < 2^32
  const : Tables m

theorem Space.wr (e : Space r z m) (b : z.sp-1024 ≤ a) (h : a+n ≤ z.sp+r.frame+20) :
    m.accessible a n true := accessible_mono _ e.stack b (by have := e.lo;omega)

theorem Space.rd (e : Space r z m) (b : z.sp-1024 ≤ a) (h : a+n ≤ z.sp+r.frame+20) :
    m.accessible a n false := accessible_read_of_write _ (e.wr b h)

theorem Space.pass (e : Space r z m) (f : MemFrame m m1 rs) (h : m1.regions = m.regions)
    (ro : Outside 0x200000 0x27db0 rs) : Space r z m1 :=
  ⟨e.lo,e.hi,e.align,e.seedTop,e.seedApart,(f.accessible _ _ _).trans e.stack,
    (f.accessible _ _ _).trans e.seed,e.layer,e.tree,e.kp,e.const.frame f h ro⟩

def ab (r : R) (sp : Nat) :=
  [(sp-248,sp),(sp+r.aa,sp+r.aa+208),(sp+r.bb,sp+r.bb+208)]
def stepWrites (r : R) (sp : Nat) :=
  (sp+r.x,sp+r.x+r.n) :: (sp+r.tmp,sp+r.tmp+r.n) :: ab r sp

theorem Space.ab (e : Space r z m) (f : MemFrame m m1 (Recovery.ab r z.sp))
    (h : m1.regions = m.regions) : Space r z m1 := by
  have lo := e.lo
  have : 0x230000 ≤ bssEnd := by decide
  exact e.pass f h (by simp [Recovery.ab];omega)

theorem Space.step (e : Space r z m) (f : MemFrame m m1 (stepWrites r z.sp))
    (h : m1.regions = m.regions) : Space r z m1 := by
  have lo := e.lo
  have : 0x230000 ≤ bssEnd := by decide
  exact e.pass f h (by simp [stepWrites,Recovery.ab];omega)

def stable (s t : State) : Prop :=
  t.regs 3 = s.regs 3 ∧ t.regs 4 = s.regs 4 ∧ t.regs 12 = s.regs 12 ∧
  t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs 14 ∧ t.regs 15 = s.regs 15

theorem stable.trans (h : stable s t) (k : stable t u) : stable s u :=
  ⟨k.1.trans h.1,k.2.1.trans h.2.1,k.2.2.1.trans h.2.2.1,k.2.2.2.1.trans h.2.2.2.1,
    k.2.2.2.2.1.trans h.2.2.2.2.1,k.2.2.2.2.2.trans h.2.2.2.2.2⟩

theorem stable.held (h : Process.held 5 s t) : stable s t :=
  ⟨h 3 (by decide) (by decide),h 4 (by decide) (by decide),h 12 (by decide) (by decide),
    h 13 (by decide) (by decide),h 14 (by decide) (by decide),h 15 (by decide) (by decide)⟩

theorem stable.ret (h : saved s t) (w : t.regs 4 = s.regs 4) : stable s t :=
  ⟨h.r3,w,h.r12,h.r13,h.r14,h.r15⟩

theorem stable.pull (h : Stream.Keep 5 s t) : stable s t :=
  ⟨h 3 (by decide) (by decide),h 4 (by decide) (by decide),h 12 (by decide) (by decide),
    h 13 (by decide) (by decide),h 14 (by decide) (by decide),h 15 (by decide) (by decide)⟩

structure Live (r : R) : Prop where
  seed : r.seedR ∈ [3,12,13,14,15] ∧ r.seedR ≠ r.jr
  a : r.ar ∈ [3,12,13,14,15] ∧ r.ar ≠ r.jr
  b : r.br ∈ [3,12,13,14,15] ∧ r.br ≠ r.jr
  idx : r.jr ∈ [3,12,13,15]

theorem stable.eq (h : stable s t) (b : i ∈ [3,12,13,14,15]) : t.regs i = s.regs i := by
  simp at b
  rcases b with rfl|rfl|rfl|rfl|rfl
  · exact h.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

structure Core (r : R) (z : Args) (s : State) (i : Nat) : Prop where
  stack : s.regs 4 = BitVec.ofNat 64 z.sp
  ar : s.regs r.ar = BitVec.ofNat 64 (z.sp+r.aa)
  br : s.regs r.br = BitVec.ofNat 64 (z.sp+r.bb)
  seed : s.regs r.seedR = BitVec.ofNat 64 z.seed
  extra : s.regs 14 = BitVec.ofNat 64 (if r.n=24 then i else z.sig)

theorem Core.pass (l : Live r) (c : Core r z s i) (k : stable s t) : Core r z t i :=
  ⟨k.2.1.trans c.stack,(k.eq l.a.1).trans c.ar,(k.eq l.b.1).trans c.br,(k.eq l.seed.1).trans c.seed,
    k.2.2.2.2.1.trans c.extra⟩

theorem stable.index (h : stable s t) (l : Live r) : t.regs r.jr = s.regs r.jr :=
  h.eq (by have := l.idx;simp at this ⊢;omega)

end Recovery
end HarnessX86.Process

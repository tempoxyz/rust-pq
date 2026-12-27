import HarnessX86.RAscend
import HarnessX86.HashCall
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}
variable {ptr : Nat} {ds : List Nat} {pk sig msg : Bytes}
def pending (r : R) (z : Args) (s : State) (i j : Nat) :=
  s.regs 5 = BitVec.ofNat 64 (j/2) ∧
  if r.n=24 then regs r z s i else
    s.regs 3 = BitVec.ofNat 64 z.hp ∧ s.regs 12 = BitVec.ofNat 64 z.hp ∧
    s.regs 13 = BitVec.ofNat 64 (i+1) ∧ s.regs 14 = BitVec.ofNat 64 (sibling r z i) ∧
    s.regs 15 = BitVec.ofNat 64 z.seed

def nodeM (r : R) (z : Args) (m : Memory) (i j : Nat) :=
  let a := z.sp+r.node
  let m := ((m.writeLE (a+8) 4 z.layer).writeLE a 8 z.tree).writeLE (a+12) 8 2
  ((m.writeLE (a+20) 4 (i+1)).writeLE (a+24) 4 (j/2)).writeLE (z.sp-8) 8 r.after

def paired (j a b : Nat) := if j%2=0 then a else b

def Child (r : R) : Prop :=
  ∀ (s : State) (z : Args) (i j : Nat), s.rip = BitVec.ofNat 64 r.climb →
    walk r z s i j → Pts r z s.mem →
    s.mem.readLE (z.sp+r.len) 8 = r.sigLen z.hp →
    (r.n=24 → s.mem.readLE (z.sp+48) 8 = z.sig+1224) →
    i < z.hp → z.hp ≤ 9 → j < 2^32 → z.layer < 2^32 → z.tree < 2^64 →
    z.sig+r.sigLen z.hp ≤ 2^47 → 8 ≤ z.sp → z.sp+r.frame+20 ≤ 2^47 →
    s.mem.accessible (z.sp-8) (8+r.frame+20) true →
    ReachesRet image (BitVec.ofNat 64 r.tree.entry) s fun t =>
      pending r z t i j ∧ t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧
      t.regs 7 = BitVec.ofNat 64 (z.sp+r.buffer) ∧ t.regs 6 = BitVec.ofNat 64 z.seed ∧
      t.regs 2 = BitVec.ofNat 64 (z.sp+r.node) ∧
      t.regs 1 = BitVec.ofNat 64 (paired j (z.sp+r.tmp) (sibling r z i)) ∧
      t.regs 8 = BitVec.ofNat 64 (paired j (sibling r z i) (z.sp+r.tmp)) ∧
      t.mem = nodeM r z s.mem i j


theorem pending.pass (h : pending r z s i j) (b : saved s t) : pending r z t i j := by
  simpa only [pending,regs,b.r3,b.r5,b.r12,b.r13,b.r14,b.r15] using h

def trail (r : R) (sp : Nat) := [(sp-808,sp),(sp+r.tmp,sp+r.tmp+r.n),(sp+r.aa,sp+r.acc)]

structure WalkLayout (r : R) : Prop where
  node : r.aa ≤ r.node ∧ r.node+28 ≤ r.acc
  buffer : r.aa ≤ r.buffer ∧ r.buffer+r.n ≤ r.acc
  apart : r.node+28 ≤ r.buffer ∨ r.buffer+r.n ≤ r.node
  after : r.after < 2^47
  two : r.tree.two = true
  code : r.tree.Code
  dis : ∀ sp, Outside (sp+r.d) 8 (trail r sp) ∧ Outside (sp+r.len) 8 (trail r sp) ∧
        (r.n=24 → Outside (sp+48) 8 (trail r sp) ∧
          Outside (sp+r.d) 8 [(sp+48,sp+56)] ∧ Outside (sp+r.len) 8 [(sp+48,sp+56)] ∧
          Outside (sp+r.tmp) r.n [(sp+48,sp+56)])

theorem geom16 : WalkLayout v16 := by
  refine ⟨by decide,by decide,by decide,by decide,rfl,tree16_code,?_⟩
  intro sp; simp [trail] <;> omega
theorem geom24 : WalkLayout v24 := by
  refine ⟨by decide,by decide,by decide,by decide,rfl,tree24_code,?_⟩
  intro sp; simp [trail] <;> omega
theorem geom32 : WalkLayout v32 := by
  refine ⟨by decide,by decide,by decide,by decide,rfl,tree32_code,?_⟩
  intro sp; simp [trail] <;> omega

end Recovery
end HarnessX86.Process

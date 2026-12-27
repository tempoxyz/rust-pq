import HarnessX86.RAddress
import HarnessX86.RStatic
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

open Arena

def stackPart (r : R) (sp : Nat) := [(sp-1024,sp+r.acc+208)]
def frontPart (r : R) (sp origin : Nat) :=
  [(sp-1024,sp+r.acc+208),(Arena.base+origin,cursor+8)]

def Away (r : R) (z : Args) (off a n : Nat) : Prop :=
  (a+n ≤ z.sp-1024 ∨ z.sp+r.frame+20 ≤ a) ∧ (a+n ≤ Arena.base+off ∨ cursor+8 ≤ a)

theorem Away.out (h : Away r z off a n) : Outside a n (inner r z.sp off) := by
  simp [inner];unfold Away at h;omega

structure Inputs (r : R) (z : Args) (m : Memory) (off a : Nat) : Prop where
  space : Space r z m
  pool : Pool m off
  budget : off+3072 ≤ limit
  height : 0 < z.hp ∧ z.hp ≤ 9
  dst : z.sp+r.frame+20 ≤ z.d
  top : z.d+r.n ≤ 2^47
  write : m.accessible z.d r.n true
  seed : Away r z off z.seed r.n
  sig : Away r z off z.sig (r.sigLen z.hp)
  sigTop : z.sig+r.sigLen z.hp ≤ 2^47
  sigRd : m.accessible z.sig (r.sigLen z.hp) false
  msg : Away r z off a r.n
  msgTop : a+r.n ≤ 2^47
  msgRd : m.accessible a r.n false

theorem codeLo : 0x200000+0x27db0 ≤ Arena.base ∧ 0x227da0+8 ≤ cursor ∧ cursor+8 ≤ bssEnd := by decide

theorem Space.inner (e : Space r z m) (f : MemFrame m m1 (Recovery.inner r z.sp off))
    (h : m1.regions = m.regions) : Space r z m1 := by
  have h1 := codeLo.1
  have h2 := e.lo
  have h3 : Arena.base ≤ bssEnd := by decide
  exact e.pass f h (by simp [Recovery.inner];omega)

theorem innerFront (f : MemFrame m m1 (frontPart r sp off)) : MemFrame m m1 (inner r sp off) :=
  f.mono (by simp [frontPart,inner,R.frame];intros;omega)

theorem innerStack (f : MemFrame m m1 (stackPart r sp)) : MemFrame m m1 (inner r sp off) :=
  f.mono (by simp [stackPart,inner,R.frame];intros;omega)

theorem respect (l : Layout r) (k : Slots r) (f : MemFrame m m1 (rowWrites r sp)) :
    MemFrame m m1 (stackPart r sp) :=
  (lane_top l k f).mono (by simp [stackPart];intros;omega)

theorem sized (l : Layout r) (hh : z.hp ≤ 9) :
    r.count+z.hp < 256 ∧ r.count*r.n ≤ r.sigLen z.hp ∧ 0 < r.sigLen z.hp ∧ r.sigLen z.hp < 2^32 := by
  have := l.size
  have := l.positive
  have small := Nat.mul_le_mul (show r.count+z.hp ≤ 76 by unfold R.count;omega) l.size
  have pos := Nat.mul_pos (show 0 < r.count by unfold R.count;omega) l.positive
  have bound := Nat.mul_le_mul_right r.n (Nat.le_add_right r.count z.hp)
  unfold R.sigLen
  have : r.count=2*r.n+3 := rfl
  omega

structure DigData (r : R) (z : Args) (m : Memory) (ptr : Nat) (ds : List Nat) : Prop where
  vals : Values m ptr ds
  length : ds.length = r.count
  small : ∀ x ∈ ds, x ≤ 15
  rd : m.accessible ptr (4*r.count) false
  bd : ptr+4*r.count ≤ cursor

theorem DigData.pass (d : DigData r z m ptr ds) (h : bssEnd+1024 ≤ z.sp)
    (f : MemFrame m m1 (stackPart r z.sp)) : DigData r z m1 ptr ds := by
  have := codeLo.2.2
  have b := d.bd
  refine ⟨d.vals.pass f ?_,d.length,d.small,(f.accessible _ _ _).trans d.rd,d.bd⟩
  simp [stackPart,d.length];omega

end Recovery
end HarnessX86.Process

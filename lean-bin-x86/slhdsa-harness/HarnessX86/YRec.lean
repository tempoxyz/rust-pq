import HarnessX86.YLayout
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tree
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open X (fits Regs Args)
variable {pk sk : Bytes} {p : Spec.Params} {z : Args} {h j side : Nat}
variable {c : Code}

def childFrame (c : Code) (z : Args) (h k : Nat) :=
  [(z.sp-room (h+1),z.sp-8),(z.sp+c.children+k*c.size,z.sp+c.children+k*c.size+c.size)]

/-- A recursive call writes to the chosen child slice, not the sibling or
    any of the parent's live slots. -/
theorem recurse (l : Layout c) (ih : Correct c p h) (k : Nat) (hk : k≤1)
    (e : Env c z (h+1) s.mem) (cache : Seed.Cached s.mem z.seed c.size pk)
    (pc : s.rip=BitVec.ofNat 64 c.entry) (h4 : s.regs 4=BitVec.ofNat 64 (z.sp-8))
    (r : Regs (c.child z k) s i h) (f : fits i h) (hh : h<2^32)
    (a : s.mem.readLE z.sp 4=z.layer) (ra : s.mem.readLE (z.sp-8) 8=ret) (hr : ret<2^47) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ saved s t ∧ MemFrame s.mem t.mem (childFrame c z h k) ∧
      outBytes t.mem (z.sp+c.children+k*c.size) c.size=outcome p c z s.mem pk i h := by
  have lo := e.lo
  have fr := l.frame
  have dep := floor (h+1)
  have eq : (c.child z k).sp+c.frame=z.sp := by simp [Code.child];omega
  refine (ih s (c.child z k) i ret pk (e.down l k hk) cache pc (by rw [eq];exact h4)
    r f hh (by rw [eq];exact a) (by rw [eq];exact ra) hr).mono ?_
  rintro t ⟨t4,cr,g,b⟩
  rw [eq] at t4
  have sz : room (h+1)=room h+272 := by unfold room;omega
  exact ⟨t4,cr,g.mono (by simp [childFrame,fullFrame,Code.child];intros;omega),b⟩

end Sha.Tree
end HarnessX86.Process

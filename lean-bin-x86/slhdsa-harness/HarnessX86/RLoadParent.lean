import HarnessX86.RMove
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

def LoadParent (r : R) (nxt : Nat) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 r.after → s.regs 4 = BitVec.ofNat 64 sp →
    sp%16=0 → sp+r.frame ≤ 2^47 → s.mem.accessible sp r.frame true →
    ReachesRet image (BitVec.ofNat 64 nxt) s fun t =>
      saved s t ∧ t.regs 4 = BitVec.ofNat 64 sp ∧ t.mem = copyMem s.mem (sp+r.tmp) (sp+r.buffer) r.n

macro "r_parent " v:term " to " ch:num " via " st:ident src:num dst:num : tactic => `(tactic| (
  intro s sp pc h4 al top hw
  simp only [$v:term,R.frame,Nat.reduceAdd] at top hw
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [$ch]
  all_goals first | exact $st s.mem (sp+$src) (sp+$dst) | (simp [saved,setRegF,h4];exact $st s.mem (sp+$src) (sp+$dst))))

theorem loadParent16 : LoadParent v16 0x21c127 := by r_parent v16 to 0x21c127 via store16 328 0
theorem loadParent24 : LoadParent v24 0x21f955 := by r_parent v24 to 0x21f955 via store24 376 16
theorem loadParent32 : LoadParent v32 0x223207 := by r_parent v32 to 0x223207 via store32 128 16

end Recovery
end HarnessX86.Process

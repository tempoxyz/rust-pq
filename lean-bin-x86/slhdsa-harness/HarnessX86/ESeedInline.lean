import HarnessX86.ESeedWords
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Seed
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open W32 (swaps swaps_zero swaps_join swap_four swap_one)
variable {p b : Nat} {pk : Bytes}

theorem first206030 (s : State) (sp : Nat)
    (pc : s.rip=0x205fcc#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (al : sp%16=0) (hi : sp+608≤2^47) (hw : s.mem.accessible (sp+544) 64 true)
    (zero : s.xmm 0=0#128)
    (hr : s.mem.accessible (sp+144) 16 false) :
    ReachesRet image 0x206030 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 0=16#64 ∧ stable rd2060c0.live s t ∧
      t.mem=words16 s.mem (sp+144) (sp+544) := by
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x206030]
  all_goals try refine ⟨by simp [stable,rd2060c0,setRegF],?_⟩
  all_goals rfl

theorem first225922 (s : State) (sp : Nat)
    (pc : s.rip=0x2258c7#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (al : sp%16=0) (hi : sp+400≤2^47) (hw : s.mem.accessible (sp+336) 64 true)
    (zero : s.xmm 0=0#128)
    (hr : s.mem.accessible (sp+272) 16 false)
    (read : s.mem.accessible (sp+56) 8 false) :
    ReachesRet image 0x225922 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 0=16#64 ∧ t.regs 2=BitVec.ofNat 64 (s.mem.readLE (sp+56) 8) ∧
      t.regs 14=s.regs 14 ∧ t.regs 15=s.regs 15 ∧
      t.mem=words16 s.mem (sp+272) (sp+336) := by
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x225922]
  all_goals try refine ⟨by simp [stable,rd2259a9,setRegF],?_⟩
  all_goals rfl

end Sha.Seed
end HarnessX86.Process

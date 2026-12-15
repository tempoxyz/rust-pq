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

theorem first218c20 (s : State) (sp : Nat)
    (pc : s.rip=0x218bc0#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (al : sp%16=0) (hi : sp+208≤2^47) (hw : s.mem.accessible (sp+144) 64 true)
    (zero : s.xmm 0=0#128)
    (hr : s.mem.accessible 0x1228dda 16 false) :
    ReachesRet image 0x218c20 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 0=16#64 ∧ stable rd218cb0.live s t ∧
      t.mem=words16 s.mem 0x1228dda (sp+144) := by
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x218c20]
  refine ⟨by simp [stable,rd218cb0,setRegF],?_⟩
  all_goals rfl

theorem first20e720 (s : State) (sp a : Nat)
    (pc : s.rip=0x20e6bf#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (al : sp%16=0) (hi : sp+160≤2^47) (hw : s.mem.accessible (sp+96) 64 true)
    (zero : s.xmm 0=0#128)
    (h6 : s.regs 6=BitVec.ofNat 64 a) (ha : a+24≤2^47)
    (hr : s.mem.accessible a 24 false)
    (h1 : s.regs 1=BitVec.ofNat 64 (s.mem.readLE (a+16) 4))
    (h0 : s.regs 0=BitVec.ofNat 64 (s.mem.readLE (a+20) 4)) :
    ReachesRet image 0x20e720 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 0=16#64 ∧ stable rd20e7a0.live s t ∧
      t.mem=words24 s.mem a (sp+96) := by
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x20e720]
  refine ⟨by simp [stable,rd20e7a0,setRegF],?_⟩
  simp only [small4,reverse4]
  rfl

theorem first214dd0 (s : State) (sp a : Nat)
    (pc : s.rip=0x214d59#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (al : sp%16=0) (hi : sp+160≤2^47) (hw : s.mem.accessible (sp+96) 64 true)
    (zero : s.xmm 0=0#128)
    (h6 : s.regs 6=BitVec.ofNat 64 a) (ha : a+32≤2^47)
    (hne : a+32≤sp+96 ∨ sp+160≤a)
    (hr : s.mem.accessible a 32 false) :
    ReachesRet image 0x214dd0 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 0=16#64 ∧ stable rd214e50.live s t ∧
      t.mem=words32 s.mem a (sp+96) := by
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x214dd0]
  refine ⟨by simp [stable,rd214e50,setRegF],?_⟩
  all_goals rfl

end Sha.Seed
end HarnessX86.Process

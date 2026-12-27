import HarnessX86.HStream
import HarnessX86.StreamRun
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Absorb

macro "stack_body " lb:num " or " full:num " or " err:num " at " off:num : tactic => `(tactic| (
  simp only [Body,Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have eq : src = sp := by rw [r4] at rs; bv_omega
  subst src
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + $off) 8 = pos := by
    simp only [Nat.add_assoc,Nat.reduceAdd] at hm
    exact hm
  janus64_run until [$lb,$full,$err]
  all_goals
    refine ⟨?_,?_⟩
    · intro r _ _
      simp [setRegF,show r ≠ 0 by omega,show r ≠ 1 by omega,show r ≠ 2 by omega]
    · simp only [feedAt,xorAt,hand,zextFeed,show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_zero,Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])))

macro "stack_full " n:num " at " point:num : tactic => `(tactic| (
  simp only [Stream.Full,Nat.add_zero]
  intro s sp a i pc h4 hs hi h0 hb hl lo up ha hw hr hm
  have eq : a=sp := by rw [h4] at hs;bv_omega
  subst a
  have hm' : s.mem.readLE (sp+$point) 8 = 135 := hm
  have b : s.regs $n = BitVec.ofNat 64 (sp + ($point-200)) := hb
  janus64_run until [0x21a3c0]
  all_goals first | bv_omega | (simp [saved,setRegF,feedAt,xorAt,zextFeed,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] <;> bv_omega)))


end Absorb
end HarnessX86.Process

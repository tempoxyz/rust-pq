import HarnessX86.FillSteps
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace ZeroFill
open Memops

theorem joinZero (m : Memory) (d n k : Nat) :
    (m.writeLE d n 0).writeLE (d+n) k 0 = m.writeLE d (n+k) 0 := by
  refine mem_ext rfl (fun x => ?_)
  simp only [writeLE, Nat.zero_div]
  split <;> split <;> first | rfl | (split <;> first | rfl | omega) | omega

theorem block (s : State) (pc : s.rip = 0x205a30#64) (d n i : Nat)
    (h0 : s.regs 0 = BitVec.ofNat 64 d) (h6 : s.regs 6 = 0)
    (h7 : s.regs 7 = BitVec.ofNat 64 i) (h2 : s.regs 2 = BitVec.ofNat 64 n)
    (hi : i+8 ≤ n) (hd : d+n ≤ 2^47) (hw : s.mem.accessible d n true) :
    ReachesRet image 0x205a5e s fun t =>
      t.regs 0 = s.regs 0 ∧ t.regs 1 = s.regs 1 ∧ t.regs 2 = s.regs 2 ∧
      t.regs 6 = s.regs 6 ∧ t.regs 7 = BitVec.ofNat 64 (i+8) ∧ t.regs 4 = s.regs 4 ∧ saved s t ∧
      t.flags.zf = some (decide (i+8=n)) ∧ t.mem = s.mem.writeLE (d+i) 8 0 := by
  janus64_run until [0x205a5e]
  refine ⟨by bv_omega,by simp [saved,setRegF],?_,?_⟩
  · simp;omega
  · simp only [← Nat.add_assoc]
    repeat' rw [joinZero]
    try rfl

theorem byte (s : State) (pc : s.rip = 0x205a70#64) (d n i : Nat)
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (h6 : s.regs 6 = 0)
    (h2 : s.regs 2 = BitVec.ofNat 64 i) (h1 : s.regs 1 = BitVec.ofNat 64 n)
    (hi : i+1 ≤ n) (hd : d+n ≤ 2^47) (hw : s.mem.accessible d n true) :
    ReachesRet image 0x205a7a s fun t =>
      t.regs 0 = s.regs 0 ∧ t.regs 1 = s.regs 1 ∧ t.regs 2 = BitVec.ofNat 64 (i+1) ∧
      t.regs 6 = s.regs 6 ∧ t.regs 7 = s.regs 7 ∧ t.regs 4 = s.regs 4 ∧ saved s t ∧
      t.flags.zf = some (decide (i+1=n)) ∧ t.mem = s.mem.writeLE (d+i) 1 0 := by
  janus64_run until [0x205a7a]
  all_goals simp [saved,setRegF] <;> omega

end ZeroFill
end HarnessX86.Process

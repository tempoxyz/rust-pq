import HarnessX86.USeries
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

theorem three (s : State) (sp a i : Nat) (pc : s.rip=0x2112d0#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (h14 : s.regs 14=BitVec.ofNat 64 (a+64*i+150))
    (h0 : s.regs 0=BitVec.ofNat 64 (70+24*i)) (hi : i+3≤51)
    (hs : sp+2440≤2^47) (ha : a+4288≤2^47) (ne : sp+2440≤a ∨ a+4288≤sp)
    (hw : s.mem.accessible sp 2440 true) (hr : s.mem.accessible a 4288 false) :
    ReachesRet image (BitVec.ofNat 64 (if i+3=51 then 0x211324 else 0x2112d0)) s fun t =>
      t.regs 14=BitVec.ofNat 64 (a+64*(i+3)+150) ∧ t.regs 0=BitVec.ofNat 64 (70+24*(i+3)) ∧
      Still s t ∧ t.regs 13=s.regs 13 ∧ t.mem=triple s.mem (sp+158+24*i) (a+64*i+22) := by
  janus64_run until [0x211324,0x2112d0]
  all_goals
    split <;> first | apply ReachesRet.done rfl | bv_omega
    refine ⟨?_,?_,by simp [Still,setRegF],rfl,?_⟩
    · simp [setRegF];bv_omega
    · simp [setRegF];bv_omega
    · dsimp only
      simp only [triple, Nat.add_assoc,Nat.reduceAdd]
      all_goals repeat' first | rfl | omega | congr 1

end Sha.Thash
end HarnessX86.Process

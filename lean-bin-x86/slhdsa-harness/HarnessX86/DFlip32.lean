import HarnessX86.DFour
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}

theorem flip32_0 (s : State) (sp a i n : Nat) (pc : s.rip=0x20b40e#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (src : s.regs 6=BitVec.ofNat 64 a)
    (ix : s.regs 1=BitVec.ofNat 64 i) (sz : s.regs 2=BitVec.ofNat 64 n)
    (hi : i+64≤n) (ha : a+n≤2^47) (hs : sp+72≤2^47)
    (ne : sp+72≤a+i ∨ a+i+64≤sp+8)
    (hw : s.mem.accessible (sp+8) 64 true) (hr : s.mem.accessible (a+i) 64 false) :
    ReachesRet image (0x20b473#64) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ saved s t ∧ t.regs 7=s.regs 7 ∧ t.regs 6=s.regs 6 ∧
      t.regs 1=s.regs 1 ∧ t.regs 2=s.regs 2 ∧
      Flips s.mem t.mem (a+i) (sp+8) 4 0 4 := by
  janus64_run until [0x20b473]
  all_goals try omega
  refine ⟨by simp [saved,setRegF],?_⟩
  have f := Flips.four s.mem (a+i) (sp+8) 4 0 (by omega)
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.add_assoc,small4,reverse4,Nat.add_zero] at f ⊢
  exact f

theorem flip32_1 (s : State) (sp a i n : Nat) (pc : s.rip=0x20b473#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (src : s.regs 6=BitVec.ofNat 64 a)
    (ix : s.regs 1=BitVec.ofNat 64 i) (sz : s.regs 2=BitVec.ofNat 64 n)
    (hi : i+64≤n) (ha : a+n≤2^47) (hs : sp+72≤2^47)
    (ne : sp+72≤a+i ∨ a+i+64≤sp+8)
    (hw : s.mem.accessible (sp+8) 64 true) (hr : s.mem.accessible (a+i) 64 false) :
    ReachesRet image (0x20b4cf#64) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ saved s t ∧ t.regs 7=s.regs 7 ∧ t.regs 6=s.regs 6 ∧
      t.regs 1=s.regs 1 ∧ t.regs 2=s.regs 2 ∧
      Flips s.mem t.mem (a+i) (sp+8) 4 4 8 := by
  janus64_run until [0x20b4cf]
  all_goals try omega
  refine ⟨by simp [saved,setRegF],?_⟩
  have f := Flips.four s.mem (a+i) (sp+8) 4 4 (by omega)
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.add_assoc,small4,reverse4] at f ⊢
  exact f

theorem flip32_2 (s : State) (sp a i n : Nat) (pc : s.rip=0x20b4cf#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (src : s.regs 6=BitVec.ofNat 64 a)
    (ix : s.regs 1=BitVec.ofNat 64 i) (sz : s.regs 2=BitVec.ofNat 64 n)
    (hi : i+64≤n) (ha : a+n≤2^47) (hs : sp+72≤2^47)
    (ne : sp+72≤a+i ∨ a+i+64≤sp+8)
    (hw : s.mem.accessible (sp+8) 64 true) (hr : s.mem.accessible (a+i) 64 false) :
    ReachesRet image (0x20b52b#64) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ saved s t ∧ t.regs 7=s.regs 7 ∧ t.regs 6=s.regs 6 ∧
      t.regs 1=s.regs 1 ∧ t.regs 2=s.regs 2 ∧
      Flips s.mem t.mem (a+i) (sp+8) 4 8 12 := by
  janus64_run until [0x20b52b]
  all_goals try omega
  refine ⟨by simp [saved,setRegF],?_⟩
  have f := Flips.four s.mem (a+i) (sp+8) 4 8 (by omega)
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.add_assoc,small4,reverse4] at f ⊢
  exact f

theorem flip32_3 (s : State) (sp a i n : Nat) (pc : s.rip=0x20b52b#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (src : s.regs 6=BitVec.ofNat 64 a)
    (ix : s.regs 1=BitVec.ofNat 64 i) (sz : s.regs 2=BitVec.ofNat 64 n)
    (hi : i+64≤n) (ha : a+n≤2^47) (hs : sp+72≤2^47)
    (ne : sp+72≤a+i ∨ a+i+64≤sp+8)
    (hw : s.mem.accessible (sp+8) 64 true) (hr : s.mem.accessible (a+i) 64 false) :
    ReachesRet image (0x20b590#64) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ saved s t ∧ t.regs 7=s.regs 7 ∧ t.regs 6=s.regs 6 ∧
      t.regs 1=s.regs 1 ∧ t.regs 2=s.regs 2 ∧ t.regs 0=16#64 ∧
      Flips s.mem t.mem (a+i) (sp+8) 4 12 16 := by
  janus64_run until [0x20b590]
  all_goals try omega
  refine ⟨by simp [saved,setRegF],?_⟩
  have f := Flips.four s.mem (a+i) (sp+8) 4 12 (by omega)
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.add_assoc,small4,reverse4] at f ⊢
  exact f

end Sha
end HarnessX86.Process

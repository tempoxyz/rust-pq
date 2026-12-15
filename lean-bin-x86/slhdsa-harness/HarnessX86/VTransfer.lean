import HarnessX86.VReverse
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

abbrev V.pack (v : V) := if v.n=16 then 0x2242f5 else if v.n=24 then 0x22475d else 0x224e1e
abbrev V.feed (v : V) := if v.n=16 then 0x22430d else if v.n=24 then 0x224865 else 0x224f7d

def Transfer (v : V) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 v.pack →
    s.regs 4 = BitVec.ofNat 64 sp → bssEnd+2048 ≤ sp → sp+v.frame ≤ 2^47 →
    s.mem.accessible sp v.frame true → s.mem.accessible inputBase inputSize false →
    ReachesRet image (BitVec.ofNat 64 v.feed) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ saved s t ∧ t.regs 9 = s.regs 9 ∧
      (v.n≠16 → t.regs 0 = s.regs 0) ∧ t.mem = rootCopy v s.mem sp

theorem transfer16 : Transfer v16 := by
  intro s sp pc h4 lo hi wr rd
  simp only [V.frame,Nat.reduceAdd] at hi wr
  simp only [bssEnd,inputBase,inputSize,Nat.reduceAdd] at rd lo
  janus64_run until [0x22430d]
  all_goals
    apply ReachesRet.done rfl
    simp [saved,setRegF,rootCopy,h4]
    exact twice s.mem (seed+16) (sp+64)

macro "v_transfer " pc0:num : tactic => `(tactic| (
  intro s sp pc h4 lo hi wr rd
  simp only [V.frame,Nat.reduceAdd] at hi wr
  simp only [bssEnd,inputBase,inputSize,Nat.reduceAdd] at rd lo
  janus64_run until [$pc0]
  all_goals apply ReachesRet.done rfl
  all_goals simp [saved,setRegF,h4,rootCopy,reverseCopy,seed,inputBase,Nat.add_assoc]))

theorem transfer24 : Transfer v24 := by v_transfer 0x224865
theorem transfer32 : Transfer v32 := by v_transfer 0x224f7d

end Verify
end HarnessX86.Process

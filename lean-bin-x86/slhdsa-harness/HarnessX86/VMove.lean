import HarnessX86.VLaunch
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

def Move (v : V) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 v.back → s.regs 4 = BitVec.ofNat 64 (sp-32) →
    32 ≤ sp → sp%16=0 → sp+v.frame ≤ 2^47 → s.mem.accessible sp v.frame true →
    ReachesRet image (BitVec.ofNat 64 v.advance) s fun t =>
      saved s t ∧ t.regs 4 = BitVec.ofNat 64 sp ∧ t.mem = copyMem s.mem (sp+v.node) (sp+v.tmp) v.n

macro "v_move " v:term " to " ch:num " via " st:ident src:num dst:num : tactic => `(tactic| (
  intro s sp pc h4 lo al top hw
  simp only [$v:term,V.frame,Nat.reduceAdd] at top hw
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  have align2 : ∀ k : Nat, (sp-32+k)%16 = k%16 := by intro k; rw [Nat.add_mod,show (sp-32)%16=0 by omega,Nat.zero_add,Nat.mod_mod]
  janus64_run [align2,align,al] until [$ch]
  all_goals
    simp [saved,setRegF,h4]
    refine ⟨by bv_omega,?_⟩
    have b1 : sp-32+($src+32) = sp+$src := by omega
    have b2 : sp-32+($dst+32) = sp+$dst := by omega
    have b3 : sp-32+($src+48) = sp+($src+16) := by omega
    have b4 : sp-32+($dst+48) = sp+($dst+16) := by omega
    simp only [Nat.reduceAdd] at b1 b2 b3 b4
    simp only [b1,b2,b3,b4]
    exact $st s.mem (sp+$src) (sp+$dst)))

theorem move16 : Move v16 := by v_move v16 to 0x224645 via store16 184 48
theorem move24 : Move v24 := by v_move v24 to 0x224bb2 via store24 208 32
theorem move32 : Move v32 := by v_move v32 to 0x2252e6 via store32 216 32

end Verify
end HarnessX86.Process

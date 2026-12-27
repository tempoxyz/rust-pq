import HarnessX86.VProof
import HarnessX86.Stdout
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

def Send (ret : Nat) : Prop :=
  ∀ (s : State) (sp : Nat) (b : Bool), s.rip = BitVec.ofNat 64 ret →
    s.regs 4 = BitVec.ofNat 64 sp → answer s b → sp+1 ≤ 2^47 → s.mem.accessible sp 1 true →
    ReachesRet image 0x204aa3#64 s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 7 = BitVec.ofNat 64 sp ∧ t.regs 6 = 1#64 ∧
      t.mem.regions = s.mem.regions ∧ outBytes t.mem sp 1 = [if b then 1#8 else 0#8]

macro "v_send" : tactic => `(tactic| (
  intro s sp b pc h4 hb top wr
  unfold answer at hb
  janus64_run
  all_goals
    rw [out_store]
    simp [leBytes]
    all_goals first | exact hb | bv_omega))

theorem send8ae : Send 0x2058ae := by v_send
theorem send8f0 : Send 0x2058f0 := by v_send
theorem send8cf : Send 0x2058cf := by v_send
theorem send869 : Send 0x205869 := by v_send
theorem send82c : Send 0x20582c := by v_send
theorem send88d : Send 0x20588d := by v_send

theorem Send.done (c : Send ret) (pc : s.rip = BitVec.ofNat 64 ret) (h4 : s.regs 4 = BitVec.ofNat 64 sp)
    (b : Bool) (a : answer s b) (lo : 16 ≤ sp) (hi : sp+1 ≤ 2^47)
    (hw : s.mem.accessible (sp-16) 17 true) :
    Runs image s [] [if b then 1#8 else 0#8] 0 := by
  refine Process.via (c s sp b pc h4 a hi (accessible_mono _ hw (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,t6,rt,out⟩
  have wt : t.mem.accessible (sp-16) 17 true := by
    unfold accessible;rw [rt];exact hw
  exact lastWrite t sp sp 1 _ tp t4 t7 t6 (by decide) (by decide) lo (by omega)
    (accessible_mono _ wt (by omega) (by omega)) hi (Or.inr (Nat.le_refl _))
    (accessible_read_of_write _ (accessible_mono _ wt (by omega) (by omega))) out

end Verify
end HarnessX86.Process

import HarnessX86.ZSpace
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

abbrev Z.slot (v : Z) := if v.n=16 then v.s.out else v.stage
abbrev Z.width (v : Z) := if v.n=16 then 8 else v.n

def Clean (v : Z) : Prop :=
  ∀ (s : State) (sp pos out : Nat), s.rip=BitVec.ofNat 64 v.back → s.regs 4=BitVec.ofNat 64 sp →
    sp%16=0 → sp+v.s.save≤2^47 → s.mem.accessible sp v.s.save true →
    s.mem.readLE (sp+v.aa+200) 8=pos → pos<136 → prior v s out → out<2^47 →
    ReachesRet image (BitVec.ofNat 64 (if v.n=16 then v.pad+28 else v.pad)) s fun t =>
      Keep s t ∧ MemFrame s.mem t.mem [(sp+v.slot,sp+v.slot+v.width)] ∧
      (v.n=16 → t.regs 0=BitVec.ofNat 64 pos ∧ t.mem.readLE (sp+v.s.out) 8=out)

theorem clean16 : Clean z16 := by
  intro s sp pos out pc h4 al hi wr hm ok r ob
  have h13 := r (by decide)
  simp [Nat.add_assoc] at hi wr hm h13
  janus64_run until [0x219213,0x219ff0]
  all_goals first | omega | skip
  all_goals simp [Keep,setRegF,Z.slot,Z.width]
  all_goals exact memFrame_writeLE' ..


theorem clean24 : Clean z24 := by
  intro s sp pos out pc h4 al hi wr hm ok r ob
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  simp at hi wr
  janus64_run [align,al] until [0x21ccae]
  simp [Keep,Z.slot,Z.width,Z.stage]
  repeat apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _

theorem clean32 : Clean z32 := by
  intro s sp pos out pc h4 al hi wr hm ok r ob
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  simp at hi wr
  janus64_run [align,al] until [0x2205aa]
  simp [Keep,Z.slot,Z.width,Z.stage]
  repeat apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _

end PrfMsg
end HarnessX86.Process

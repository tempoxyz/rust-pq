import HarnessX86.RSpace
import HarnessX86.FillBody
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

def Clean (r : R) (pc stop : Nat) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 pc → s.regs 4 = BitVec.ofNat 64 sp →
    sp%16 = 0 → sp+r.acc ≤ 2^47 → s.mem.accessible sp r.acc true →
    ReachesRet image (BitVec.ofNat 64 stop) s fun t =>
      t.regs = s.regs ∧ MemFrame s.mem t.mem [(sp+r.tmp,sp+r.tmp+r.n)]

theorem clean16 : Clean v16 v16.copy2 v16.pad := by
  intro s sp pc _ _ _ _
  exact ReachesRet.done pc ⟨rfl,MemFrame.refl _ _⟩

macro "clear_squeeze " hd:num : tactic => `(tactic| (
  intro s sp pc h4 hal hs hw
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by
    intro k;rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  dsimp only [v16,v24,v32] at hs hw ⊢
  janus64_run [align,hal] until [$hd]
  repeat apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _))

theorem clean24 : Clean v24 v24.copy2 v24.pad := by clear_squeeze 0x21f6d2
theorem clean32 : Clean v32 v32.copy2 v32.pad := by clear_squeeze 0x222f7e
theorem tail16 : Clean v16 v16.lastCopy v16.lastPad := by clear_squeeze 0x21bff6
theorem tail24 : Clean v24 v24.lastCopy v24.lastPad := by clear_squeeze 0x21f847
theorem tail32 : Clean v32 v32.lastCopy v32.lastPad := by clear_squeeze 0x2230f3

end Recovery
end HarnessX86.Process

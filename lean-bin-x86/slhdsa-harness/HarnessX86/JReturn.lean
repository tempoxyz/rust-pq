import HarnessX86.JConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Serialize
open Arena
variable {v : J} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i a n k x y off origin ptr cap d ret len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def Return (f : J) : Prop :=
  ∀ (s t : State) (sp ret : Nat), t.rip = BitVec.ofNat 64 f.finish → t.regs 4 = BitVec.ofNat 64 sp →
    sp+f.frame ≤ 2^47 → ret < 2^47 → t.mem.accessible (sp+f.save) 56 true →
    slots s t.mem (sp+f.save) pushes → t.mem.readLE (sp+f.frame-8) 8 = ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 (sp+f.frame) ∧ saved s u ∧ u.mem = t.mem

macro "js_ret " v:term : tactic => `(tactic| (
  intro s t sp ret pc h4 hs hr hw h ra
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [J.frame,$v:term,Nat.add_assoc] at g3 g12 g13 g14 g15 g5 ra hw hs ⊢
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega))

theorem return_k16 : Return k16 := by js_ret k16
theorem return_k24 : Return k24 := by js_ret k24
theorem return_k32 : Return k32 := by js_ret k32
theorem return_s16 : Return s16 := by js_ret s16
theorem return_s24 : Return s24 := by js_ret s24
theorem return_s32 : Return s32 := by js_ret s32
end Serialize
end HarnessX86.Process

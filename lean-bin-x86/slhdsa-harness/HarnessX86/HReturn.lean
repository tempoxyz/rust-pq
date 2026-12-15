import HarnessX86.HEnter
import HarnessX86.HAllocate
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace HMsg
variable {z : H} {s t u : State} {m m1 : Memory} {sp off d r seed root a len n ret : Nat}

def Return (z : H) : Prop :=
  ∀ (s t : State) (sp ret : Nat), t.rip = BitVec.ofNat 64 z.afterFinish →
    t.regs 4 = BitVec.ofNat 64 sp → sp+504 ≤ 2^47 → ret < 2^47 →
    t.mem.accessible sp 504 true → slots s t.mem (sp+440) pushes → t.mem.readLE (sp+488) 8 = ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 (sp+496) ∧ saved s u ∧ u.mem = t.mem

macro "h_pop" : tactic => `(tactic| (
  intro s t sp ret pc h4 top hr hw h ra
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [Nat.add_assoc] at g3 g12 g13 g14 g15 g5
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega))

structure Back (z : H) : Prop where
  bound : z.pc+0x300 < 2^47
  allocate : Allocate z
  clone : Clone z
  call : CallFinish z
  ret : Return z

theorem ret16 : Return h16 := by h_pop
theorem back16 : Back h16 := ⟨by decide,alloc16,clone16,call16,ret16⟩

theorem ret24 : Return h24 := by h_pop
theorem back24 : Back h24 := ⟨by decide,alloc24,clone24,call24,ret24⟩

theorem ret32 : Return h32 := by h_pop
theorem back32 : Back h32 := ⟨by decide,alloc32,clone32,call32,ret32⟩

end HMsg
end HarnessX86.Process

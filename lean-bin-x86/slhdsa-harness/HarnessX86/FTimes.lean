import HarnessX86.FTable
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

def Times (f : F) (pc dest : Nat) : Prop :=
  ∀ (s : State) (sp i a : Nat), s.rip = BitVec.ofNat 64 pc → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs 2 = BitVec.ofNat 64 i → i < 35 → a ≤ 14 → i*(a+1) < 525 →
    sp+f.acc ≤ 2^47 → s.mem.accessible sp f.acc true → s.mem.readLE (sp+f.stride) 8 = a+1 →
    ReachesRet image (BitVec.ofNat 64 dest) s fun t =>
      saved s t ∧ t.regs 4 = s.regs 4 ∧ t.regs 2 = s.regs 2 ∧
      t.regs 1 = BitVec.ofNat 64 (i*(a+1)) ∧ t.mem = s.mem

macro "f_times " v:term " to " dst:num : tactic => `(tactic| (
  intro s sp i a pc h4 h2 ih ah ph up hw d
  simp only [$v:term] at d up hw
  janus64_run until [$dst]
  all_goals simp [saved,setRegF]
  all_goals rw [BitVec.ofNat_mul]))

theorem times16 : Times f16 0x21b1d5 0x21b1e1 := by f_times f16 to 0x21b1e1
theorem times24 : Times f24 0x21e772 0x21e77e := by f_times f24 to 0x21e77e
theorem times32 : Times f32 0x22207f 0x22208b := by f_times f32 to 0x22208b

end Forest
end HarnessX86.Process

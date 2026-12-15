import HarnessX86.FTip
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

def Advance (f : F) : Prop :=
  ∀ (s : State) (sp a k : Nat), s.rip = BitVec.ofNat 64 f.leaf → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs 5 = BitVec.ofNat 64 a → 0 < a → a ≤ 14 → k < 525 → sp+48 ≤ 2^47 →
    s.mem.accessible (sp+40) 8 true → s.mem.readLE (sp+40) 8 = k →
    ReachesRet image (BitVec.ofNat 64 f.climb) s fun t =>
      saved s t ∧ t.regs 4 = s.regs 4 ∧ t.regs f.hreg = 0 ∧
        t.mem = s.mem.writeLE (sp+40) 8 (k+1)

macro "f_advance " addr:num last:num : tactic => `(tactic| (
  intro s sp a k pc h4 h5 al au hk top hw m
  janus64_run until [$addr,$last]
  all_goals try (exfalso;bv_omega)
  all_goals simp [saved,setRegF]))

theorem advance16 : Advance f16 := by f_advance 0x21b260 0x21b89a
theorem advance24 : Advance f24 := by f_advance 0x21e860 0x21efe0
theorem advance32 : Advance f32 := by f_advance 0x222146 0x2228c0

end Forest
end HarnessX86.Process

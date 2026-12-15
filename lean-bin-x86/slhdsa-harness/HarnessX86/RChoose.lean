import HarnessX86.RSpace
import HarnessX86.WAddr
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

def Choose (r : R) (cmp : Nat) : Prop :=
  ∀ (s : State) (sp i j : Nat), s.rip = BitVec.ofNat 64 cmp → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs r.jr = BitVec.ofNat 64 j → i < 256 → j ≤ 15 →
    sp+r.acc ≤ 2^47 → s.mem.accessible sp r.acc true → s.mem.readLE (sp+r.kp+4) 4 = i →
    ReachesRet image (BitVec.ofNat 64 (if j=15 then r.done else r.body)) s fun t =>
      stable s t ∧ t.mem = if j=15 then s.mem else s.mem.writeLE (sp+r.be+8) 4 (i*2^24)

macro "r_choose " v:term " or " fin:num " via " go:num : tactic => `(tactic| (
  intro s sp i j pc r4 rj hi hj ht hw rd
  simp only [$v:term,Nat.add_assoc,Nat.reduceAdd] at rj ht hw rd ⊢
  janus64_run until [$fin,$go]
  · simp only [ite_eq_left (by bv_omega : j=15)]
    exact ReachesRet.done rfl ⟨by simp [stable],rfl⟩
  · simp only [ite_eq_right (by bv_omega : j≠15)]
    refine ReachesRet.done rfl ⟨by simp [stable,setRegF],?_⟩
    rw [Nat.mod_eq_of_lt (by omega : i < 4294967296),W.small_rev i hi,
      Nat.mod_eq_of_lt (by omega : i*2^24 < 4294967296)]))

theorem choose16 : Choose v16 0x21bc90 := by r_choose v16 or 0x21bf4b via 0x21bcb0
theorem choose24 : Choose v24 0x21f42a := by r_choose v24 or 0x21f780 via 0x21f461
theorem choose32 : Choose v32 0x222cd6 := by r_choose v32 or 0x223020 via 0x222d17

end Recovery
end HarnessX86.Process

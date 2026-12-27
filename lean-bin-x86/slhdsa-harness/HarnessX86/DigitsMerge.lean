import HarnessX86.DigitsFront
import HarnessX86.DigitsPack
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Digits
open Arena
variable {z : D} {s t u : State} {m m1 : Memory} {sp d a n ret ptr cap off i k : Nat} {ds : List Nat} {xs : Bytes}
variable {origin last old : Nat}

def joinMem (m : Memory) (sp d ptr len src : Nat) :=
  let m1 := m.writeLE (ptr+len*4+8) 4 (m.readLE (src+8) 4)
  let m := m1.writeLE (ptr+len*4) 8 (m.readLE src 8)
  moveHeader (m.writeLE (sp+48) 8 (len+3)) (sp+32) d (len+3)

def Merge (z : D) : Prop :=
  ∀ (s : State) (sp d ptr len src : Nat), s.rip = BitVec.ofNat 64 z.merge →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs 3 = BitVec.ofNat 64 src → s.regs 6 = BitVec.ofNat 64 len →
    sp%16 = 0 → sp+128 ≤ d → d+24 ≤ 2^47 → src+12 ≤ sp → ptr+len*4+12 ≤ sp →
    (src+12 ≤ ptr+len*4 ∨ ptr+len*4+12 ≤ src) →
    s.mem.accessible sp 128 true → s.mem.accessible d 24 true →
    s.mem.accessible src 12 false → s.mem.accessible (ptr+len*4) 12 true →
    s.mem.readLE (sp+64) 8 = d → s.mem.readLE (sp+40) 8 = ptr →
    ReachesRet image (BitVec.ofNat 64 z.endAt) s fun t =>
      t.regs 4 = s.regs 4 ∧ t.mem = joinMem s.mem sp d ptr len src

def Return (z : D) : Prop :=
  ∀ (s t : State) (sp ret : Nat), t.rip = BitVec.ofNat 64 z.endAt →
    t.regs 4 = BitVec.ofNat 64 sp → sp+128 ≤ 2^47 → ret < 2^47 →
    t.mem.accessible sp 128 true → slots s t.mem (sp+72) pushes → t.mem.readLE (sp+120) 8 = ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 (sp+128) ∧ saved s u ∧ u.mem = t.mem

macro "dig_merge " stop:num : tactic => `(tactic| (
  intro s sp d ptr len src pc h4 h3 h6 al away top slo plo sep hw hd hr hp rd rp
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [$stop]
  have h : s.mem.readLE (src+8) 4 < 4294967296 := readLE_lt _ _ 4
  rw [Nat.mod_eq_of_lt h]
  simp only [joinMem,moveHeader]
  rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_disjoint _ _ (by omega),
      readLE_writeLE_disjoint _ _ (by omega)]))

macro "dig_return" : tactic => `(tactic| (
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

theorem merge16 : Merge d16 := by dig_merge 0x2099b9
theorem ret16 : Return d16 := by dig_return

theorem merge24 : Merge d24 := by dig_merge 0x20fd59
theorem ret24 : Return d24 := by dig_return

theorem merge32 : Merge d32 := by dig_merge 0x216439
theorem ret32 : Return d32 := by dig_return

end Digits
end HarnessX86.Process

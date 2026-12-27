import HarnessX86.ESeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Seed
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open W32 (swaps swaps_zero swaps_join swap_four swap_one)
variable {p b : Nat} {pk : Bytes}

theorem cast4 (m : Memory) (a : Nat) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (m.readLE a 4))=BitVec.ofNat 64 (m.readLE a 4) := by
  have : m.readLE a 4<2^32 := readLE_lt _ _ _
  bv_omega

def clear24 (m : Memory) (sp : Nat) :=
  let m := m.writeLE (sp+336) 16 0
  let m := m.writeLE (sp+320) 16 0
  let m := m.writeLE (sp+304) 16 0
  let m := m.writeLE (sp+288) 16 0
  let m := m.writeLE (sp+272) 16 0
  let m := m.writeLE (sp+256) 16 0
  let m := m.writeLE (sp+240) 16 0
  let m := m.writeLE (sp+224) 16 0
  let m := m.writeLE (sp+208) 16 0
  let m := m.writeLE (sp+192) 16 0
  let m := m.writeLE (sp+176) 16 0
  let m := m.writeLE (sp+160) 16 0
  m

theorem clear24_frame (m : Memory) (sp : Nat) :
    MemFrame m (clear24 m sp) [(sp+160,sp+352)] := by
  unfold clear24
  iterate 12 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _

theorem zero24 (s : State) (sp d a : Nat)
    (pc : s.rip=0x20e630#64) (h4 : s.regs 4=BitVec.ofNat 64 (sp+536))
    (h7 : s.regs 7=BitVec.ofNat 64 d) (h6 : s.regs 6=BitVec.ofNat 64 a)
    (al : sp%16=0) (hi : sp+536≤2^47) (hd : d<2^47) (hw : s.mem.accessible sp 536 true)
    (ha : a+24≤2^47) (hne : sp+536≤a ∨ a+24≤sp) (hr : s.mem.accessible a 24 false) :
    ReachesRet image 0x20e6bf s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 6=BitVec.ofNat 64 a ∧
      t.regs 9=BitVec.ofNat 64 a ∧ t.xmm 0=0#128 ∧
      t.regs 1=BitVec.ofNat 64 (s.mem.readLE (a+16) 4) ∧
      t.regs 0=BitVec.ofNat 64 (s.mem.readLE (a+20) 4) ∧
      t.mem=clear24 ((spill s (sp+488) pushes).writeLE (sp+24) 8 d) sp := by
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x20e6bf]
  all_goals try rw [Nat.mod_eq_of_lt (show d<2^64 by omega)]
  exact ⟨by bv_omega,cast4 _ _,cast4 _ _,rfl⟩


def clear32 (m : Memory) (sp : Nat) :=
  let m := m.writeLE (sp+160) 16 0
  let m := m.writeLE (sp+176) 16 0
  let m := m.writeLE (sp+192) 16 0
  let m := m.writeLE (sp+208) 16 0
  let m := m.writeLE (sp+224) 16 0
  let m := m.writeLE (sp+240) 16 0
  let m := m.writeLE (sp+256) 16 0
  let m := m.writeLE (sp+272) 16 0
  let m := m.writeLE (sp+288) 16 0
  let m := m.writeLE (sp+304) 16 0
  let m := m.writeLE (sp+320) 16 0
  let m := m.writeLE (sp+336) 16 0
  m

theorem clear32_frame (m : Memory) (sp : Nat) :
    MemFrame m (clear32 m sp) [(sp+160,sp+352)] := by
  unfold clear32
  iterate 12 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _

theorem zero32 (s : State) (sp d a : Nat)
    (pc : s.rip=0x214cd0#64) (h4 : s.regs 4=BitVec.ofNat 64 (sp+536))
    (h7 : s.regs 7=BitVec.ofNat 64 d) (h6 : s.regs 6=BitVec.ofNat 64 a)
    (al : sp%16=0) (hi : sp+536≤2^47) (hd : d<2^47) (hw : s.mem.accessible sp 536 true) :
    ReachesRet image 0x214d59 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 6=BitVec.ofNat 64 a ∧
      t.regs 9=BitVec.ofNat 64 a ∧ t.xmm 0=0#128 ∧
      t.mem=clear32 ((spill s (sp+488) pushes).writeLE (sp+24) 8 d) sp := by
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x214d59]
  all_goals try rw [Nat.mod_eq_of_lt (show d<2^64 by omega)]
  exact ⟨by bv_omega,rfl⟩

end Sha.Seed
end HarnessX86.Process

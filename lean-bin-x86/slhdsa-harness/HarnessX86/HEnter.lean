import HarnessX86.HConfig
import HarnessX86.Spill
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace HMsg
variable {z : H} {s t u : State} {m m1 : Memory} {sp off d r seed root a len n ret : Nat}

abbrev pushes := [3,12,13,14,15,5]

def opening (s : State) (sp d n : Nat) : Memory :=
  let m := spill s (sp+440) pushes
  (m.writeLE (sp+8) 8 n).writeLE sp 8 d

def Enter (z : H) : Prop :=
  ∀ (s : State) (sp d n : Nat), s.rip = BitVec.ofNat 64 z.pc → s.regs 4 = BitVec.ofNat 64 (sp+488) →
    s.regs 7 = BitVec.ofNat 64 d → s.regs 6 = BitVec.ofNat 64 n →
    d < 2^47 → n < 2^47 → sp%16 = 0 → sp+504 ≤ 2^47 → s.mem.accessible sp 504 true →
    ReachesRet image (BitVec.ofNat 64 z.rnd.head) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 5 = s.regs 2 ∧ t.regs 13 = s.regs 1 ∧
      t.regs 12 = s.regs 8 ∧ t.regs 15 = s.regs 9 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
      t.mem = zeroBlocks (opening s sp d n) (sp+16) 13

def NextKey (z : H) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 z.rnd.done → s.regs 4 = BitVec.ofNat 64 sp →
    ReachesRet image (BitVec.ofNat 64 z.pk.head) s fun t =>
      t.regs 4 = s.regs 4 ∧ t.regs 13 = s.regs 13 ∧ t.regs 12 = s.regs 12 ∧
      t.regs 15 = s.regs 15 ∧ t.regs 0 = s.regs 0 ∧ t.regs 5 = 0 ∧ t.mem = s.mem

def NextRoot (z : H) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 z.pk.done → s.regs 4 = BitVec.ofNat 64 sp →
    ReachesRet image (BitVec.ofNat 64 z.root.head) s fun t =>
      t.regs 4 = s.regs 4 ∧ t.regs 12 = s.regs 12 ∧ t.regs 15 = s.regs 15 ∧
      t.regs 0 = s.regs 0 ∧ t.regs 13 = 0 ∧ t.mem = s.mem

def NextMsg (z : H) : Prop :=
  ∀ (s : State) (sp len : Nat), s.rip = BitVec.ofNat 64 z.root.done → s.regs 4 = BitVec.ofNat 64 sp →
    sp+504 ≤ 2^47 → s.mem.accessible sp 504 true → s.mem.readLE (sp+496) 8 = len →
    0 < len → len < 2^47 →
    ReachesRet image (BitVec.ofNat 64 (z.msg len).head) s fun t =>
      t.regs 4 = s.regs 4 ∧ t.regs 15 = s.regs 15 ∧ t.regs 0 = s.regs 0 ∧
      t.regs 12 = 0 ∧ t.regs 14 = BitVec.ofNat 64 (sp+16) ∧
      t.regs 3 = BitVec.ofNat 64 len ∧ t.mem = s.mem

macro "h_enter " hd:num : tactic => `(tactic| (
  intro s sp d n pc h4 h7 h6 hd hn hal hi hw
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by
    intro k;rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [$hd]
  exact ⟨by bv_omega,rfl⟩))

macro "h_next " hd:num : tactic => `(tactic| (
  intro s sp pc h4
  janus64_run until [$hd]))

macro "h_msg " hd:num " or " done:num : tactic => `(tactic| (
  intro s sp len pc h4 hi hw hl hn bound
  janus64_run until [$hd,$done]
  all_goals bv_omega))

theorem enter16 : Enter h16 := by h_enter 0x21aa79
theorem key16 : NextKey h16 := by h_next 0x21aae9
theorem root16 : NextRoot h16 := by h_next 0x21ab59
theorem loop16 : NextMsg h16 := by h_msg 0x21abd8 or 0x21ac2f

theorem enter24 : Enter h24 := by h_enter 0x21e029
theorem key24 : NextKey h24 := by h_next 0x21e099
theorem root24 : NextRoot h24 := by h_next 0x21e109
theorem loop24 : NextMsg h24 := by h_msg 0x21e188 or 0x21e1df

theorem enter32 : Enter h32 := by h_enter 0x221959
theorem key32 : NextKey h32 := by h_next 0x2219c9
theorem root32 : NextRoot h32 := by h_next 0x221a39
theorem loop32 : NextMsg h32 := by h_msg 0x221ab8 or 0x221b0f

end HMsg
end HarnessX86.Process

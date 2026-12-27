import HarnessX86.Arena
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Arena

abbrev pop : Kind → Nat
  | .fast => 0x205b5d
  | _ => 0x20c48e

def result (m : Memory) (d p size : Nat) :=
  ((m.writeLE (d+8) 8 p).writeLE (d+16) 8 size).writeLE d 8 0

def Emit (k : Kind) : Prop :=
  ∀ (s : State) (d p size : Nat), s.rip = BitVec.ofNat 64 k.emit →
    s.regs 7 = BitVec.ofNat 64 d → s.regs 3 = BitVec.ofNat 64 p →
    s.regs k.sizeReg = BitVec.ofNat 64 size →
    d+24 ≤ 2^47 → p < 2^47 → size ≤ limit → s.mem.accessible d 24 true →
    ReachesRet image (BitVec.ofNat 64 (pop k)) s fun t =>
      t.regs 4 = s.regs 4 ∧ t.regs k.restored = s.regs k.restored ∧ t.mem = result s.mem d p size

theorem emitFast : Emit .fast := by
  intro s d p size pc h7 h3 h1 hd hp hs hw
  simp [Kind.emit,Kind.sizeReg,Kind.restored,pop,limit] at pc h1 hs ⊢
  janus64_run until [0x205b5d]
  rfl

theorem emitByte : Emit .byte := by
  intro s d p size pc h7 h3 h0 hd hp hs hw
  simp [Kind.emit,Kind.sizeReg,Kind.restored,pop,limit] at pc h0 hs ⊢
  janus64_run until [0x20c48e]
  rfl

theorem emitWord : Emit .word := emitByte

def Restore (k : Kind) : Prop :=
  ∀ (s t : State) (sp ret : Nat), t.rip = BitVec.ofNat 64 (pop k) →
    t.regs 4 = BitVec.ofNat 64 sp → sp+48 ≤ 2^47 → ret < 2^47 →
    t.mem.accessible sp 48 true → slots s t.mem sp k.pushed → t.mem.readLE (sp+40) 8 = ret →
    t.regs k.restored = s.regs k.restored →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 (sp+48) ∧ saved s u ∧ u.mem = t.mem

theorem restoreFast : Restore .fast := by
  intro s t sp ret pc h4 hs hr hw h ra hold
  simp only [pop,Kind.restored] at pc hold
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g14 := h 2 14 rfl
  have g15 := h 3 15 rfl
  have g5 := h 4 5 rfl
  simp at g3 g12 g14 g15 g5
  janus64_run
  all_goals simp [saved,setRegF,hold] <;> bv_omega

theorem restoreByte : Restore .byte := by
  intro s t sp ret pc h4 hs hr hw h ra hold
  simp only [pop,Kind.restored] at pc hold
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  simp at g3 g12 g13 g14 g15
  janus64_run
  all_goals simp [saved,setRegF,hold] <;> bv_omega

theorem restoreWord : Restore .word := restoreByte

end Arena
end HarnessX86.Process

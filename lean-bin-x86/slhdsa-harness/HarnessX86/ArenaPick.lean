import HarnessX86.ArenaAlign
import HarnessX86.Clone
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Arena

def Initial (k : Kind) : Prop :=
  ∀ (s : State) (cap off : Nat), s.rip = BitVec.ofNat 64 k.pick →
    s.regs k.sizeReg = BitVec.ofNat 64 (k.bytes cap) → s.regs 6 = 0 →
    k.Meta s → 0 < cap → k.endOff off cap ≤ limit →
    s.mem.readLE cursor 8 = off → s.mem.accessible cursor 8 true →
    ReachesRet image (BitVec.ofNat 64 k.emit) s fun t =>
      t.regs 4 = s.regs 4 ∧ t.regs 7 = s.regs 7 ∧
      t.regs k.sizeReg = s.regs k.sizeReg ∧ t.regs k.restored = s.regs k.restored ∧
      t.regs 3 = BitVec.ofNat 64 (k.fresh off) ∧
      t.mem = s.mem.writeLE cursor 8 (k.endOff off cap)

theorem firstFast : Initial .fast := by
  intro s cap off pc hn h6 meta0 hc hf co hw
  simp [Kind.pick,Kind.emit,Kind.sizeReg,Kind.bytes,Kind.restored,Kind.Meta,
    Kind.fresh,Kind.endOff,base,cursor,limit] at pc hn meta0 hf co hw ⊢
  janus64_run until [0x205b0b,0x205b49,0x205b74]
  all_goals try bv_omega

theorem firstByte : Initial .byte := by
  rintro s cap off pc hn h6 ⟨h8,h9⟩ hc hf co hw
  simp [Kind.pick,Kind.emit,Kind.sizeReg,Kind.bytes,Kind.restored,
    Kind.fresh,Kind.endOff,base,cursor,limit] at pc hn hf co hw ⊢
  obtain ⟨ma,mb,mc⟩ := aligned1 off (by omega)
  janus64_run until [0x20c47b,0x20c46d,0x20c478,0x20c4a6]
  all_goals simp only [ma,mb,mc,true_and,show off+1+2264495-2264496=off by omega] at *
  all_goals first | bv_omega | (exact ⟨by bv_omega,rfl⟩) | (exfalso;omega)

theorem firstWord : Initial .word := by
  rintro s cap off pc hn h6 ⟨h8,h9⟩ hc hf co hw
  simp [Kind.pick,Kind.emit,Kind.sizeReg,Kind.bytes,Kind.restored,
    Kind.fresh,Kind.endOff,base,cursor,limit] at pc hn hf co hw ⊢
  obtain ⟨ma,mb,mc⟩ := aligned4 off (by omega)
  janus64_run until [0x20c47b,0x20c46d,0x20c478,0x20c4a6]
  all_goals simp only [ma,mb,mc,and_true] at *
  all_goals first | bv_omega | (exact ⟨by bv_omega,rfl⟩) | (exfalso;omega)

end Arena
end HarnessX86.Process

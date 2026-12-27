import HarnessX86.ArenaAlign
import HarnessX86.Clone
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Arena

def Move (k : Kind) : Prop :=
  ∀ (s : State) (sp cap old off : Nat), s.rip = BitVec.ofNat 64 k.pick →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs k.sizeReg = BitVec.ofNat 64 (k.bytes cap) →
    s.regs 6 = BitVec.ofNat 64 old → k.Meta s → 0 < old → old ≤ cap → k.endOff off cap ≤ limit →
    s.mem.readLE cursor 8 = off → s.mem.accessible cursor 8 true →
    s.mem.accessible 0x227da0 8 false → s.mem.readLE 0x227da0 8 = 0x205990 →
    bssEnd+8 ≤ sp → sp ≤ 2^47 → s.mem.accessible (sp-8) 8 true →
    ReachesRet image 0x205990 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (k.fresh off) ∧
      t.regs 6 = s.regs k.src ∧ t.regs 2 = BitVec.ofNat 64 (k.bytes old) ∧
      t.regs 3 = BitVec.ofNat 64 (k.fresh off) ∧ t.regs 15 = s.regs 7 ∧
      t.regs 12 = s.regs k.sizeReg ∧ t.regs k.restored = s.regs k.restored ∧
      t.mem = (s.mem.writeLE cursor 8 (k.endOff off cap)).writeLE (sp-8) 8 k.after

theorem moveFast : Move .fast := by
  rintro s sp cap old off pc h4 hn h6 m0 hp le hf co hw ga got lo hi hs
  simp [Kind.pick,Kind.after,Kind.src,Kind.sizeReg,Kind.bytes,Kind.restored,Kind.Meta,
    Kind.fresh,Kind.endOff,base,cursor,limit,bssEnd,inputBase,inputSize] at pc hn m0 hf co hw lo ⊢
  janus64_run until [0x205990,0x205b22,0x205b06,0x205b66]
  all_goals try bv_omega

theorem moveByte : Move .byte := by
  rintro s sp cap old off pc h4 hn h6 ⟨h8,h9⟩ hp le hf co hw ga got lo hi hs
  simp [Kind.pick,Kind.after,Kind.src,Kind.sizeReg,Kind.bytes,Kind.restored,
    Kind.fresh,Kind.endOff,base,cursor,limit,bssEnd,inputBase,inputSize] at pc hn hf co hw lo ⊢
  obtain ⟨ma,mb,mc⟩ := aligned1 off (by omega)
  janus64_run until [0x205990,0x20c426,0x20c41f,0x20c498]
  all_goals simp only [ma,mb,mc,true_and,show off+1+2264495-2264496=off by omega] at *
  all_goals try omega
  repeat' first | apply And.intro | exact True.intro | rfl | bv_omega | apply (BitVec.ofNat_mul _ _).symm

theorem moveWord : Move .word := by
  rintro s sp cap old off pc h4 hn h6 ⟨h8,h9⟩ hp le hf co hw ga got lo hi hs
  simp [Kind.pick,Kind.after,Kind.src,Kind.sizeReg,Kind.bytes,Kind.restored,
    Kind.fresh,Kind.endOff,base,cursor,limit,bssEnd,inputBase,inputSize] at pc hn hf co hw lo ⊢
  obtain ⟨ma,mb,mc⟩ := aligned4 off (by omega)
  janus64_run until [0x205990,0x20c426,0x20c41f,0x20c498]
  all_goals simp only [ma,mb,mc,and_true] at *
  all_goals try omega
  repeat' first | apply And.intro | exact True.intro | rfl | bv_omega | apply (BitVec.ofNat_mul _ _).symm

def Back (k : Kind) : Prop :=
  ∀ (s : State) (p : Nat), s.rip = BitVec.ofNat 64 k.after →
    s.regs 3 = BitVec.ofNat 64 p → 0 < p → p < 2^47 →
    ReachesRet image (BitVec.ofNat 64 k.emit) s fun t =>
      t.regs 4 = s.regs 4 ∧ t.regs 7 = s.regs 15 ∧
      t.regs k.sizeReg = s.regs 12 ∧ t.regs k.restored = s.regs k.restored ∧
      t.regs 3 = s.regs 3 ∧ t.mem = s.mem

theorem backFast : Back .fast := by
  intro s p pc h3 lo hi
  simp [Kind.after,Kind.sizeReg,Kind.restored,Kind.emit] at pc ⊢
  janus64_run until [0x205b0b,0x205b49]
  all_goals bv_omega

theorem backByte : Back .byte := by
  intro s p pc h3 lo hi
  simp [Kind.after,Kind.sizeReg,Kind.restored,Kind.emit] at pc ⊢
  janus64_run until [0x20c47b,0x20c46d]
  all_goals bv_omega

theorem backWord : Back .word := backByte

end Arena
end HarnessX86.Process

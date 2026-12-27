import HarnessX86.RSpace
import HarnessX86.PadWord
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

abbrev lastPos (r : R) := (r.n+32+r.count*r.n)%136

def Pad (r : R) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 r.pad → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs r.ar = BitVec.ofNat 64 (sp+r.aa) → 248 ≤ sp → sp+r.acc ≤ 2^47 →
    s.mem.accessible (sp-248) (248+r.acc) true →
    s.mem.readLE (sp+r.aa+200) 8 = r.n+32+r.n →
    ReachesRet image 0x21a3c0 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+r.aa) ∧
      saved s t ∧ t.mem = (pad s.mem (sp+r.aa) (r.n+32+r.n)).writeLE (sp-8) 8 r.perm

def FinalPad (r : R) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 r.lastPad → s.regs 4 = BitVec.ofNat 64 sp →
    248 ≤ sp → sp+r.acc ≤ 2^47 → s.mem.accessible (sp-248) (248+r.acc) true →
    s.mem.readLE (sp+r.aa+200) 8 = lastPos r →
    ReachesRet image 0x21a3c0 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+r.aa) ∧
      t.regs 15 = s.regs 15 ∧ t.regs 12 = s.regs 12 ∧ t.regs 14 = s.regs 14 ∧
      t.mem = (pad s.mem (sp+r.aa) (lastPos r)).writeLE (sp-8) 8 r.lastPerm

theorem pad_word (m : Memory) (p k : Nat) (h : k < 128) :
    pad m p k = (xorAt m p k 0x1f).writeLE (p+128) 8 (BitVec.ofNat 64 (m.readLE (p+128) 8) ^^^ 9223372036854775808#64).toNat := by
  have e : m.readLE (p+128) 8 = (xorAt m p k 0x1f).readLE (p+128) 8 := by
    unfold xorAt
    rw [readLE_writeLE_disjoint _ _ (by omega)]
  rw [BitVec.toNat_xor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (readLE_lt _ _ _),e]
  exact (xorHighByte _ _).symm

macro "r_pad" : tactic => `(tactic| (
  intro s sp pc h4 har lo up hw hm
  simp only [Nat.add_assoc,Nat.reduceAdd] at har up hw hm ⊢
  janus64_run until [0x21a3c0]
  refine ⟨by bv_omega,by simp [saved,setRegF],?_⟩
  rw [pad_word _ _ _ (by decide)]
  rfl))

macro "r_fpad" : tactic => `(tactic| (
  intro s sp pc h4 lo up hw hm
  simp only [lastPos,R.count,Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod] at up hw hm ⊢
  janus64_run until [0x21a3c0]
  refine ⟨by bv_omega,by bv_omega,?_⟩
  rw [pad_word _ _ _ (by decide)]
  rfl))

theorem pad16 : Pad v16 := by r_pad
theorem finalPad16 : FinalPad v16 := by r_fpad

theorem pad24 : Pad v24 := by r_pad
theorem finalPad24 : FinalPad v24 := by r_fpad

theorem pad32 : Pad v32 := by r_pad
theorem finalPad32 : FinalPad v32 := by r_fpad

end Recovery
end HarnessX86.Process

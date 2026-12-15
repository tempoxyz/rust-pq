import HarnessX86.FHash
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

abbrev F.result (f : F) := if f.n=16 then f.aa else f.bb

def FinishCopy (f : F) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 f.finish → s.regs 4 = BitVec.ofNat 64 sp →
    8 ≤ sp → sp+f.frame ≤ 2^47 → s.mem.accessible (sp-8) 8 true → HasCopy s.mem →
    ReachesRet image 0x205990 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+f.aa) ∧
      t.regs 6 = BitVec.ofNat 64 (sp+f.acc) ∧ t.regs 2 = 208 ∧
      t.mem = s.mem.writeLE (sp-8) 8 f.dupl

def FinishPad (f : F) : Prop :=
  ∀ (s : State) (sp pos : Nat), s.rip = BitVec.ofNat 64 f.pad → s.regs 4 = BitVec.ofNat 64 sp →
    248 ≤ sp → sp+f.acc ≤ 2^47 → s.mem.accessible (sp-248) (248+f.acc) true →
    s.mem.readLE (sp+f.aa+200) 8 = pos → pos < 128 → pos%8 = 0 →
    ReachesRet image 0x21a3c0 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+f.aa) ∧
      t.mem = (pad s.mem (sp+f.aa) pos).writeLE (sp-8) 8 f.perm

macro "f_finish_copy " v:term : tactic => `(tactic| (
  rintro s sp pc h4 lo top hw ⟨ha,hg⟩
  simp only [$v:term,F.frame,Nat.reduceAdd] at top ⊢
  janus64_run until [0x205990]
  all_goals repeat' first | apply And.intro | rfl | bv_omega))

macro "f_finish_pad " v:term : tactic => `(tactic| (
  intro s sp pos pc h4 lo hi hw hm ok al
  simp only [$v:term,Nat.add_assoc,Nat.reduceAdd] at hi hw hm ⊢
  have hand : pos &&& 18446744073709551608 = pos := by rw [and_m8 pos (by omega)];omega
  have sh : pos*8%64 = 0 := by omega
  janus64_run [hand,sh] until [0x21a3c0]
  all_goals try (exfalso;omega)
  refine ⟨by bv_omega,by bv_omega,?_⟩
  rw [Recovery.pad_word _ _ _ ok]
  simp only [xorAt,show 8*(pos/8) = pos by omega,al,Nat.mul_zero,BitVec.shiftLeft_zero,Nat.add_assoc,Nat.reduceAdd]
  rw [Nat.add_comm pos]
  all_goals rfl))

theorem fc16 : FinishCopy f16 := by f_finish_copy f16
theorem ft16 : Clear f16.dupl f16.pad f16.n f16.acc f16.bb := by
  intro s sp pc _ _ _ _;exact ReachesRet.done pc ⟨rfl,MemFrame.refl _ _⟩
theorem fp16 : FinishPad f16 := by f_finish_pad f16
theorem fc24 : FinishCopy f24 := by f_finish_copy f24
theorem ft24 : Clear f24.dupl f24.pad f24.n f24.acc f24.bb := by
  f_clear 0x21f09d
theorem fp24 : FinishPad f24 := by f_finish_pad f24
theorem fc32 : FinishCopy f32 := by f_finish_copy f32
theorem ft32 : Clear f32.dupl f32.pad f32.n f32.acc f32.bb := by
  f_clear 0x222976
theorem fp32 : FinishPad f32 := by f_finish_pad f32

end Forest
end HarnessX86.Process

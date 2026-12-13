import Harness.Sha2.Fors32Code
import Harness.Sha2.FBatch32Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors32Calls
import Harness.Shake.Fpk16Frame
import Harness.Sha2.FTreeIndex
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors32
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32 Harness.Sha2.FBatch32
arm64_proof_prelude

def Hold (s : State) (d : Info) (out : BitVec 64) (i z : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = d.seed ∧
  s.readReg64 (.gpr 20#5) = d.ap ∧
  s.readReg64 (.gpr 21#5) = d.skp ∧
  s.readReg64 (.gpr 22#5) = out ∧
  s.readReg64 (.gpr 23#5) = (s.sp + 32#64) ∧
  s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 z ∧
  s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 i

theorem holdPass {s t : State} {d : Info} {out : BitVec 64} {i z : Nat}
    (r : Hold s d out i z) (st : t.sp = s.sp) (c : CalleeSavedPreserved s t) : Hold t d out i z := by
  obtain ⟨x19, x20, x21, x22, x23, x24, x25⟩ := r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c.1,x19]
  · rw [c.2.1,x20]
  · rw [c.2.2.1,x21]
  · rw [c.2.2.2.1,x22]
  · rw [c.2.2.2.2.1,st,x23]
  · rw [c.2.2.2.2.2.1,x24]
  · rw [c.2.2.2.2.2.2.1,x25]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem leftSite (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i (z+1)) (hz : z+1 < 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224a94#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : d.Reg out i (z+1) s)
    (next : ∀ t : State, t.pc = 0x224a70#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → t.readReg64 .lr = 0x224ac4#64 →
      d.Reg (t.sp + 54#64) (2*i) z t → Hold t d out i (z+1) → KeepRegs [27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := fors32_hasCode
  obtain ⟨x0,x1,x2,x3,x4,x5⟩ := r
  simp only [Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5] at x0 x1 x2 x3 x4 x5
  have lim := f.children.2.bound
  wp_sym_steps 12
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp [wp_norm]
    all_goals first | assumption | exact leftIndex lim | exact rightIndex lim | exact previousHeight hz
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [wp_norm,Shake.Fpk16.swN i (by omega),Shake.Fpk16.swN (z+1) (by omega)] <;> first | rfl | assumption
  · refine ⟨fun j hj => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem rightSite (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i (z+1)) (hz : z+1 < 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224ac4#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Hold s d out i (z+1))
    (next : ∀ t : State, t.pc = 0x224a70#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → t.readReg64 .lr = 0x224ae4#64 →
      d.Reg (t.sp + 86#64) (2*i+1) z t → Hold t d out i (z+1) → KeepRegs [27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := fors32_hasCode
  obtain ⟨x19,x20,x21,x22,x23,x24,x25⟩ := r
  have lim := f.children.2.bound
  wp_sym_steps 8
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp [wp_norm]
    all_goals first | assumption | exact leftIndex lim | exact rightIndex lim | exact previousHeight hz
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [wp_norm] <;> assumption
  · refine ⟨fun j hj => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Fors32

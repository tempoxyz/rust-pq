import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Kg16Specs
import Harness.Sha2.SkBlocks16Frame
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16
arm64_proof_prelude

/- The unrolled stores overwrite exactly the domain byte of every active block. -/
set_option maxRecDepth 40000 in
set_option maxHeartbeats 26000000 in
theorem setDomain (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214b84#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = (s.sp + 560#64) →
      t.readReg64 (.gpr 1#5) = (s.sp + 4848#64) →
      t.readReg64 (.gpr 2#5) = 4288#64 →
      t.readReg64 (.gpr 30#5) = 0x214c2c#64 →
      t.readReg64 (.gpr 19#5) = (s.sp + 4848#64) → KeepRegsV [20#5, 21#5, 24#5, 26#5, 27#5] s t →
      SepWP Harness.Text.textProg target t
      (SkBlocks16.TBb (s.sp + 4848#64) 0#8 35 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (SkBlocks16.TBb (s.sp + 4848#64) 5#8 35 ∗ F) post := by
  have hcode := sign16_hasCode
  simp only [SkBlocks16.TBb,emp_sepConj,Nat.reduceMul,Nat.reduceAdd,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc] at next ⊢
  wp_sym_steps 42
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Sign16

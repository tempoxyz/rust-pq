import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16Pairs
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 8000000 in
theorem many (s : State) (d : Info) (a k : Nat) (hk : 0 < k) (hw : k ≤ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21b25c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 240#64))
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (2*k))
    (x22 : s.readReg64 (.gpr 22#5) = 3#64)
    (next : ∀ t : State, t.pc = 0x21b290#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 22#5, 23#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 240#64) ↦ₛ rows (stage d 3#32) a (2*k)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 240#64) ↦ₛ rows (stage d 6#32) a (2*k)) ∗ F) post := by
  have hcode := fBatch16_hasCode
  wp_sym_steps 2
  refine pairs d k (s.sp + 240#64) a _ F target post hw ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm,show k ≠ 0 by omega]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm,x22]
  intro u up ur ua us cu
  refine leavePairs u _ target post up ur ua ?_
  intro t tp tr ta ts ct
  refine next t tp tr ta (by simpa only [wp_norm] using ts.trans us) ?_
  have h := cu.trans ct
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · rw [h.1 r hr]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simpa only [wp_norm] using h.2.2

end Harness.Sha2.FBatch16

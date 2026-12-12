import Harness.Sha2.Xmss32Code
import Harness.Sha2.ThashVals32NeonA
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Kg32Specs
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xmss32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

/-- Form the four pairs of shifted tree lanes from the ELF's shift tables. -/
theorem prepA (s : State) (tree : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227154#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (t : s.readReg64 (.gpr 23#5) = tree) (base : s.readReg64 (.gpr 24#5) = s.sp + 32#64)
    (next : ∀ sf : State, sf.pc = 0x227198#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readVReg128 0#5 = (rev64 tree >>> 40) ++ (rev64 tree >>> 32) →
      sf.readVReg128 1#5 = (rev64 tree >>> 24) ++ (rev64 tree >>> 16) →
      sf.readVReg128 2#5 = (rev64 tree >>> 8) ++ rev64 tree →
      sf.readVReg128 3#5 = (rev64 tree >>> 56) ++ (rev64 tree >>> 48) →
      sf.readReg64 (.gpr 8#5) = 0x200000#64 →
      sf.readReg64 (.gpr 9#5) = 128#64 →
      sf.readReg64 (.gpr 10#5) = s.sp + 33#64 →
      KeepRegs [19#5, 20#5, 21#5, 25#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf (Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s (Tables ∗ F) post := by
  have hcode := xmss_hasCode
  have hor : s.sp + 32#64 ||| 1#64 = s.sp + 33#64 := by
    have h := hal; simp only [State.spAligned, beq_iff_eq] at h
    exact ThashVals32.orOne _ h
  simp only [Tables] at next ⊢
  wp_sym_steps 17
  apply next
  all_goals try (simp [wp_norm, hrun]; done)
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Xmss32

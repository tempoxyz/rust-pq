import Harness.Sha2.Portable.Extend
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched

namespace Harness.Sha2.Portable
arm64_proof_prelude

set_option maxHeartbeats 24000000 in
/-- Eight LDP/STP Q pairs copy the expanded schedule to the caller, restoring FP
and returning to LR. The schedule is arbitrary here: no dependence on its values. -/
theorem copy_return (s : State) (out fp : BitVec 64) (bytes old : List (BitVec 8))
    (hb : bytes.length = 256) (ho : old.length = 256)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2349c4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = out)
    (hnext : ∀ s' : State, s'.pc = s.readReg64 .lr → s'.status = .Running →
      s'.sp = s.sp + 272#64 → s'.readReg64 Reg.fp = fp → KeepRegsV schedKeep s s' →
      SepWP Harness.Text.textProg target s'
        ((s.sp ↦ₛ bytes) ∗ (out ↦ₛ bytes) ∗ ((s.sp + 256#64) ↦₆₄ fp) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((s.sp ↦ₛ bytes) ∗ (out ↦ₛ old) ∗ ((s.sp + 256#64) ↦₆₄ fp) ∗ F) post := by
  have hcode := schedule_hasCode
  obtain ⟨ws, hws, rfl⟩ := exists_unpackL 32 bytes hb
  obtain ⟨ys, hys, rfl⟩ := exists_unpackL 32 old ho
  simp only [← pointsToWords64_eq_pointsToBytes] at hnext ⊢
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, rfl⟩ : ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31, ws = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31] := by
    match ws, hws with
    | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, rfl⟩
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, rfl⟩ : ∃ y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31, ys = [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31] := by
    match ys, hys with
    | [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31], _ => exact ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, rfl⟩
  simp only [pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd,
    sepConj_emp, sepConj_assoc] at hnext ⊢
  wp_sym_steps 19
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun]) (by simp [wp_norm])
    (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [wp_norm]
  · simp [wp_norm]

end Harness.Sha2.Portable

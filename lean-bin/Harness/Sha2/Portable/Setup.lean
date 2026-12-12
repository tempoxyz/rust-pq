import Harness.Sha2.Portable.Extend
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched

namespace Harness.Sha2.Portable
arm64_proof_prelude

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- Save FP; initialize the 48 schedule-extension words with six pairs of Q stores.
The overflow guard is false because there is a complete block at the offset. -/
theorem setup (s : State) (off : Nat) (hoff : off + 64 < 2 ^ 64)
    (ys : List (BitVec 8)) (hy : ys.length = 192) (fp : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2347b0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 off)
    (hnext : ∀ s' : State, s'.pc = 0x2347dc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp - 272#64 →
      s'.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) →
      s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 off →
      KeepRegs schedKeep s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp - 272#64 + 64#64) ↦ₛ List.replicate 192 0#8) ∗
         ((s.sp - 272#64 + 256#64) ↦₆₄ s.readReg64 Reg.fp) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 272#64 + 64#64) ↦ₛ ys) ∗ ((s.sp - 272#64 + 256#64) ↦₆₄ fp) ∗ F) post := by
  have hcode := schedule_hasCode
  have h5 := hi_false off 5#64 (by simp; omega)
  obtain ⟨ws, hws, rfl⟩ := exists_unpackL 24 ys hy
  rw [← pointsToWords64_eq_pointsToBytes]
  rw [show List.replicate 192 0#8 = unpackL [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] from rfl,
    ← pointsToWords64_eq_pointsToBytes] at hnext
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, rfl⟩ : ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23, ws = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23] := by
    match ws, hws with
    | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, rfl⟩
  simp only [pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd,
    sepConj_emp, sepConj_assoc] at hnext ⊢
  wp_sym_steps 11
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_ (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hx2]) ?_
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

end Harness.Sha2.Portable

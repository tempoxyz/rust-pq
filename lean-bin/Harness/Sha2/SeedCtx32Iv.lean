import Harness.Sha2.SeedCtx32Code
import Harness.Sha2.SeedCtx16Pro
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.SeedCtx32
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

open Harness.Sha2.SeedCtx16 in
theorem le_bytes (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    unpack64 (le8 b0 b1 b2 b3 b4 b5 b6 b7) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  simp only [le8, unpack64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    iterate 8 (rcases j with _ | j; · simp)
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem load512 (s : State) (pk : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) (v0 v1 v2 v3 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x2248dc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hpk : s.readReg64 (.gpr 20#5) = pk)
    (next : ∀ sf : State, sf.pc = 0x220dcc#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → sf.readReg64 .lr = 0x224a20#64 →
      sf.readReg64 (.gpr 0#5) = (s.sp + 160#64) → sf.readReg64 (.gpr 1#5) = 0x2002b0#64 →
      sf.readReg64 (.gpr 2#5) = (s.sp + 32#64) → sf.readReg64 (.gpr 3#5) = 128#64 →
      sf.readReg64 (.gpr 4#5) = 0#64 → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf →
      ∀ w0 w1 w2 w3 : BitVec 64,
      unpack64 w0 = [b0, b1, b2, b3, b4, b5, b6, b7] →
      unpack64 w1 = [b8, b9, b10, b11, b12, b13, b14, b15] →
      unpack64 w2 = [b16, b17, b18, b19, b20, b21, b22, b23] →
      unpack64 w3 = [b24, b25, b26, b27, b28, b29, b30, b31] →
      SepWP Harness.Text.textProg target sf
        ((pk ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ ((s.sp + 32#64) ↦₆₄ w0) ∗
       ((s.sp + 40#64) ↦₆₄ w1) ∗
       ((s.sp + 48#64) ↦₆₄ w2) ∗
       ((s.sp + 56#64) ↦₆₄ w3) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((pk ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ ((s.sp + 32#64) ↦₆₄ v0) ∗
       ((s.sp + 40#64) ↦₆₄ v1) ∗
       ((s.sp + 48#64) ↦₆₄ v2) ∗
       ((s.sp + 56#64) ↦₆₄ v3) ∗ F) post := by
  have hcode := seedCtx_hasCode
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, sepConj_assoc,
    BitVec.add_assoc, BitVec.reduceAdd] at next ⊢
  wp_sym_steps 81
  refine next _ (by simp [wp_norm]) (by simp [wp_norm,hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
    _ _ _ _ ?_ ?_ ?_ ?_
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
  · simp; exact le_bytes b0 b1 b2 b3 b4 b5 b6 b7
  · simp; exact le_bytes b8 b9 b10 b11 b12 b13 b14 b15
  · simp; exact le_bytes b16 b17 b18 b19 b20 b21 b22 b23
  · simp; exact le_bytes b24 b25 b26 b27 b28 b29 b30 b31

end Harness.Sha2.SeedCtx32

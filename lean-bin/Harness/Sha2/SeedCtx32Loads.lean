import Harness.Sha2.SeedCtx32Code
import Harness.Sha2.SeedCtx16Pro
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.SeedCtx32
open Harness.Sha2.SeedCtx16 Harness.Sha2.Sched
arm64_proof_prelude

set_option maxRecDepth 20000 in
set_option maxHeartbeats 48000000 in
theorem loads (s : State) (pk : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (u0 u1 u2 u3 v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2245f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hpk : s.readReg64 (.gpr 20#5) = pk)
    (next : ∀ sf : State, sf.pc = 0x224748#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → sf.readReg64 (.gpr 8#5) = 48#64 → KeepRegs [19#5, 20#5, 21#5] s sf →
      ∀ z0 z1 z2 z3 w0 w1 w2 w3 : BitVec 64,
      w0 = ((b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3)) →
      w1 = ((b12 ++ b13 ++ b14 ++ b15) ++ (b8 ++ b9 ++ b10 ++ b11)) →
      w2 = ((b20 ++ b21 ++ b22 ++ b23) ++ (b16 ++ b17 ++ b18 ++ b19)) →
      w3 = ((b28 ++ b29 ++ b30 ++ b31) ++ (b24 ++ b25 ++ b26 ++ b27)) →
      SepWP Harness.Text.textProg target sf
        ((pk ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗
         (s.sp ↦₆₄ z0) ∗
       ((s.sp + 8#64) ↦₆₄ z1) ∗
       ((s.sp + 16#64) ↦₆₄ z2) ∗
       ((s.sp + 24#64) ↦₆₄ z3) ∗
       ((s.sp + 224#64) ↦₆₄ w0) ∗
       ((s.sp + 232#64) ↦₆₄ w1) ∗
       ((s.sp + 240#64) ↦₆₄ w2) ∗
       ((s.sp + 248#64) ↦₆₄ w3) ∗
       ((s.sp + 256#64) ↦₆₄ 0#64) ∗
       ((s.sp + 264#64) ↦₆₄ 0#64) ∗
       ((s.sp + 272#64) ↦₆₄ 0#64) ∗
       ((s.sp + 280#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((pk ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗
       (s.sp ↦₆₄ u0) ∗
       ((s.sp + 8#64) ↦₆₄ u1) ∗
       ((s.sp + 16#64) ↦₆₄ u2) ∗
       ((s.sp + 24#64) ↦₆₄ u3) ∗ ((s.sp + 224#64) ↦₆₄ v0) ∗
       ((s.sp + 232#64) ↦₆₄ v1) ∗
       ((s.sp + 240#64) ↦₆₄ v2) ∗
       ((s.sp + 248#64) ↦₆₄ v3) ∗
       ((s.sp + 256#64) ↦₆₄ v4) ∗
       ((s.sp + 264#64) ↦₆₄ v5) ∗
       ((s.sp + 272#64) ↦₆₄ v6) ∗
       ((s.sp + 280#64) ↦₆₄ v7) ∗ F) post := by
  have hcode := seedCtx_hasCode
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, sepConj_assoc,
    BitVec.add_assoc, BitVec.reduceAdd] at next ⊢
  wp_sym_steps 86
  refine next _ (by simp [wp_norm]) (by simp [wp_norm,hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) ?_ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 32, (pure x : Id (BitVec 32)) = x from fun _ => rfl]
    simp only [Harness.Adrs.byteswap32_eq_be32]
    exact (lo_cell _ _).trans (bytes_cell b0 b1 b2 b3 b4 b5 b6 b7)
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 32, (pure x : Id (BitVec 32)) = x from fun _ => rfl]
    simp only [Harness.Adrs.byteswap32_eq_be32]
    exact (hi_cell _ _).trans (bytes_cell b8 b9 b10 b11 b12 b13 b14 b15)
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 32, (pure x : Id (BitVec 32)) = x from fun _ => rfl]
    simp only [Harness.Adrs.byteswap32_eq_be32]
    exact (lo_cell _ _).trans (bytes_cell b16 b17 b18 b19 b20 b21 b22 b23)
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 32, (pure x : Id (BitVec 32)) = x from fun _ => rfl]
    simp only [Harness.Adrs.byteswap32_eq_be32]
    exact (hi_cell _ _).trans (bytes_cell b24 b25 b26 b27 b28 b29 b30 b31)

end Harness.Sha2.SeedCtx32

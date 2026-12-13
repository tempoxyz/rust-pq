import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.SeedCtx16Pro
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxRecDepth 30000 in
set_option maxHeartbeats 64000000 in
theorem loadFirst (s : State) (pr ps pk : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (u0 u1 u2 u3 v0 v1 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215de4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = pr)
    (x27 : s.readReg64 (.gpr 27#5) = ps)
    (x25 : s.readReg64 (.gpr 25#5) = pk)
    (next : ∀ t : State, t.pc = 0x215f24#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 9#5) = pk →
      KeepRegsV [19#5, 20#5, 22#5, 23#5, 24#5, 26#5, 25#5] s t →
      ∀ z0 z1 z2 z3 w0 w1 : BitVec 64,
      w0 = ((b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3)) →
      w1 = ((b12 ++ b13 ++ b14 ++ b15) ++ (b8 ++ b9 ++ b10 ++ b11)) →
      z2 = SeedCtx16.le8 b16 b17 b18 b19 b20 b21 b22 b23 → z3 = SeedCtx16.le8 b24 b25 b26 b27 b28 b29 b30 b31 →
      SepWP Harness.Text.textProg target t
      ((pr ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       (ps ↦ₛ [b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗
       ((s.sp + 16#64) ↦₆₄ z0) ∗
       ((s.sp + 24#64) ↦₆₄ z1) ∗
       ((s.sp + 32#64) ↦₆₄ z2) ∗
       ((s.sp + 40#64) ↦₆₄ z3) ∗
       ((s.sp + 176#64) ↦₆₄ w0) ∗
       ((s.sp + 184#64) ↦₆₄ w1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((pr ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       (ps ↦ₛ [b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗
       ((s.sp + 16#64) ↦₆₄ u0) ∗
       ((s.sp + 24#64) ↦₆₄ u1) ∗
       ((s.sp + 32#64) ↦₆₄ u2) ∗
       ((s.sp + 40#64) ↦₆₄ u3) ∗
       ((s.sp + 176#64) ↦₆₄ v0) ∗
       ((s.sp + 184#64) ↦₆₄ v1) ∗ F) post := by
  have hcode := hMsg16_hasCode
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, sepConj_assoc,
    BitVec.add_assoc, BitVec.reduceAdd] at next ⊢
  wp_sym_steps 80
  refine next _ (by simp [wp_norm]) (by simp [wp_norm,hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) ?_ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · exact ⟨by intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm], trivial, by simp [wp_norm]⟩
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 32, (pure x : Id (BitVec 32)) = x from fun _ => rfl]
    simp only [Harness.Adrs.byteswap32_eq_be32]
    exact (SeedCtx16.lo_cell _ _).trans (SeedCtx16.bytes_cell b0 b1 b2 b3 b4 b5 b6 b7)
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 32, (pure x : Id (BitVec 32)) = x from fun _ => rfl]
    simp only [Harness.Adrs.byteswap32_eq_be32]
    exact (SeedCtx16.hi_cell _ _).trans (SeedCtx16.bytes_cell b8 b9 b10 b11 b12 b13 b14 b15)
  all_goals simp [wp_norm,SeedCtx16.le8]

end Harness.Sha2.HMsg16

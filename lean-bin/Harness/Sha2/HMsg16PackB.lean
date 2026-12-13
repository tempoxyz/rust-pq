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
theorem loadLast (s : State) (pk pm : BitVec 64) (b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8)
    (u4 u5 u6 u7 v2 v3 v4 v5 v6 v7 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215f24#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x9 : s.readReg64 (.gpr 9#5) = pk)
    (x25 : s.readReg64 (.gpr 25#5) = pk)
    (x23 : s.readReg64 (.gpr 23#5) = pm)
    (next : ∀ t : State, t.pc = 0x216074#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 8#5) = 48#64 →
      KeepRegsV [19#5, 20#5, 22#5, 23#5, 24#5, 26#5] s t →
      ∀ z4 z5 z6 z7 w2 w3 w4 w5 w6 w7 : BitVec 64,
      w2 = ((b20 ++ b21 ++ b22 ++ b23) ++ (b16 ++ b17 ++ b18 ++ b19)) →
      w3 = ((b28 ++ b29 ++ b30 ++ b31) ++ (b24 ++ b25 ++ b26 ++ b27)) →
      w4 = ((b36 ++ b37 ++ b38 ++ b39) ++ (b32 ++ b33 ++ b34 ++ b35)) →
      w5 = ((b44 ++ b45 ++ b46 ++ b47) ++ (b40 ++ b41 ++ b42 ++ b43)) →
      w6 = ((b52 ++ b53 ++ b54 ++ b55) ++ (b48 ++ b49 ++ b50 ++ b51)) →
      w7 = ((b60 ++ b61 ++ b62 ++ b63) ++ (b56 ++ b57 ++ b58 ++ b59)) →
      SepWP Harness.Text.textProg target t
      ((pk ↦ₛ [b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47]) ∗
       (pm ↦ₛ [b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63]) ∗
       ((s.sp + 32#64) ↦₆₄ SeedCtx16.le8 b16 b17 b18 b19 b20 b21 b22 b23) ∗
       ((s.sp + 40#64) ↦₆₄ SeedCtx16.le8 b24 b25 b26 b27 b28 b29 b30 b31) ∗
       ((s.sp + 48#64) ↦₆₄ z4) ∗
       ((s.sp + 56#64) ↦₆₄ z5) ∗
       ((s.sp + 64#64) ↦₆₄ z6) ∗
       ((s.sp + 72#64) ↦₆₄ z7) ∗
       ((s.sp + 192#64) ↦₆₄ w2) ∗
       ((s.sp + 200#64) ↦₆₄ w3) ∗
       ((s.sp + 208#64) ↦₆₄ w4) ∗
       ((s.sp + 216#64) ↦₆₄ w5) ∗
       ((s.sp + 224#64) ↦₆₄ w6) ∗
       ((s.sp + 232#64) ↦₆₄ w7) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((pk ↦ₛ [b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47]) ∗
       (pm ↦ₛ [b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63]) ∗
       ((s.sp + 32#64) ↦₆₄ SeedCtx16.le8 b16 b17 b18 b19 b20 b21 b22 b23) ∗
       ((s.sp + 40#64) ↦₆₄ SeedCtx16.le8 b24 b25 b26 b27 b28 b29 b30 b31) ∗
       ((s.sp + 48#64) ↦₆₄ u4) ∗
       ((s.sp + 56#64) ↦₆₄ u5) ∗
       ((s.sp + 64#64) ↦₆₄ u6) ∗
       ((s.sp + 72#64) ↦₆₄ u7) ∗
       ((s.sp + 192#64) ↦₆₄ v2) ∗
       ((s.sp + 200#64) ↦₆₄ v3) ∗
       ((s.sp + 208#64) ↦₆₄ v4) ∗
       ((s.sp + 216#64) ↦₆₄ v5) ∗
       ((s.sp + 224#64) ↦₆₄ v6) ∗
       ((s.sp + 232#64) ↦₆₄ v7) ∗ F) post := by
  have hcode := hMsg16_hasCode
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, sepConj_assoc,
    BitVec.add_assoc, BitVec.reduceAdd] at next ⊢
  wp_sym_steps 84
  refine next _ (by simp [wp_norm]) (by simp [wp_norm,hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) ?_ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨by intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm], trivial, by simp [wp_norm]⟩
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 32, (pure x : Id (BitVec 32)) = x from fun _ => rfl]
    simp only [Harness.Adrs.byteswap32_eq_be32]
    exact (SeedCtx16.lo_cell _ _).trans (SeedCtx16.bytes_cell b16 b17 b18 b19 b20 b21 b22 b23)
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 32, (pure x : Id (BitVec 32)) = x from fun _ => rfl]
    simp only [Harness.Adrs.byteswap32_eq_be32]
    exact (SeedCtx16.hi_cell _ _).trans (SeedCtx16.bytes_cell b24 b25 b26 b27 b28 b29 b30 b31)
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 32, (pure x : Id (BitVec 32)) = x from fun _ => rfl]
    simp only [Harness.Adrs.byteswap32_eq_be32]
    exact (SeedCtx16.lo_cell _ _).trans (SeedCtx16.bytes_cell b32 b33 b34 b35 b36 b37 b38 b39)
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 32, (pure x : Id (BitVec 32)) = x from fun _ => rfl]
    simp only [Harness.Adrs.byteswap32_eq_be32]
    exact (SeedCtx16.hi_cell _ _).trans (SeedCtx16.bytes_cell b40 b41 b42 b43 b44 b45 b46 b47)
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 32, (pure x : Id (BitVec 32)) = x from fun _ => rfl]
    simp only [Harness.Adrs.byteswap32_eq_be32]
    exact (SeedCtx16.lo_cell _ _).trans (SeedCtx16.bytes_cell b48 b49 b50 b51 b52 b53 b54 b55)
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 32, (pure x : Id (BitVec 32)) = x from fun _ => rfl]
    simp only [Harness.Adrs.byteswap32_eq_be32]
    exact (SeedCtx16.hi_cell _ _).trans (SeedCtx16.bytes_cell b56 b57 b58 b59 b60 b61 b62 b63)

end Harness.Sha2.HMsg16

import Harness.Sha2.Xpk16Code
import Harness.Sha2.Xpk16Math
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk16Path
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

set_option maxRecDepth 60000 in
set_option maxHeartbeats 18000000 in
theorem step_tail (s : State) (seed tree q : BitVec 64) (j ti r extra : Nat) (out node : List (BitVec 8))
    (hout : out.length = 16) (hnode : node.length = 16)
    (hj : j+2 < 2^32) (ht : ti < 2^32) (hr : 0 < r) (hr32 : r < 2^32)
    (he : 0 < extra) (he32 : extra < 2^32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218f98#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (reg : Paired s seed tree q j ti r extra)
    (next : ∀ t : State, t.pc = (if r = 1 then 0x219084#64 else 0x219048#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      AtLevel t seed tree (q+16#64) (j+1) (ti/2) (r-1) (extra-1) →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4496#64) ↦ₛ out) ∗
       ((s.sp + 168#64) ↦ₛ out) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4496#64) ↦ₛ out) ∗
       ((s.sp + 168#64) ↦ₛ node) ∗ F) post := by
  have hcode := xpk16_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := reg
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, rfl⟩ := Harness.Shake.Climb16.len16 out hout
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, rfl⟩ := Harness.Shake.Climb16.len16 node hnode
  rw [Harness.Shake.Climb16.split16 (s.sp + 168#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    show s.sp + 168#64 + 8#64 = s.sp + 176#64 from by bv_omega, Harness.Shake.Thash16.bytes16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 44
  rw [Harness.Shake.Xpk16.sub1_eq0 r hr hr32]
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [← Harness.Shake.Xpk16.pair_bytes (s.sp + 168#64), Harness.Shake.Thash16.bytes16]
    simp only [BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]
  · by_cases h : r = 1 <;> simp [wp_norm,h]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [wp_norm] <;> first | assumption | (apply BitVec.eq_of_toNat_eq; simp; omega)

end Harness.Sha2.Xpk16

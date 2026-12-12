/- Copy the eight SHA-512 state words from a read-only mapping.
The 64-byte case takes the fixed middle path in the linked musl memcpy. -/
import Harness.Sha2.CopyCode
import Harness.Sha2.Sha512CompressOk
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SF
open Harness.Sha2.C512
arm64_proof_prelude

set_option maxHeartbeats 8000000 in
theorem copyIV (s : State) (dst src : BitVec 64) (st : List (BitVec 64)) (hst : st.length = 8)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x234370#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 .x0 = dst) (hx1 : s.readReg64 .x1 = src)
    (hx2 : s.readReg64 .x2 = 64#64)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf → sf.readReg64 .x0 = dst →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ enc64 st) ∗ (src ↦₆₄ᵣ* st) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 64 ∗ (src ↦₆₄ᵣ* st) ∗ F) post := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩ :
      ∃ t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64, st = [t0, t1, t2, t3, t4, t5, t6, t7] :=
    match st, hst with
    | [t0, t1, t2, t3, t4, t5, t6, t7], _ => ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩
  have hcode := copy_hasCode
  rw [C512.mr64]
  simp only [sepExists_sepConj_left]
  refine SepWP.exists_elim fun z0 => SepWP.exists_elim fun z1 => SepWP.exists_elim fun z2 =>
    SepWP.exists_elim fun z3 => SepWP.exists_elim fun z4 => SepWP.exists_elim fun z5 =>
    SepWP.exists_elim fun z6 => SepWP.exists_elim fun z7 => ?_
  simp only [st8, pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd, sepConj_assoc] at hnext ⊢
  wp_sym_steps 6
  wp_sym_steps 11
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · unfold CalleeSavedPreserved; simp [wp_norm]
  · simp [wp_norm,hx0]

end Harness.Sha2.SF

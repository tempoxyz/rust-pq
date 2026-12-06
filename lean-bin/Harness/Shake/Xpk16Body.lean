/-
`xmss_pk_from_sig::<16>`'s outer loop body: chain `c`'s end copied to `sp + 640` and absorbed into
the public-key sponge at `sp + 160`, then the counter step (`0x2291c8`, the absorb loop, `0x228fc8`).
-/
import Harness.Shake.Xpk16Wots
import Harness.Shake.Xpk16Load
import Harness.Shake.Xpk16Loops
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16

namespace Harness.Shake.Xpk16

arm64_proof_prelude

theorem m640 (x : BitVec 64) :
    memRegion (x + 640#64) 208 = memRegion (x + 640#64) 16 ∗ memRegion (x + 656#64) 192 := by
  rw [show memRegion (x + 640#64) 208 = memRegion (x + 640#64) (16 + 192) from rfl,
    memRegion_split _ 16 192 (by decide), BitVec.add_assoc]; rfl

/-- The registers the copy and absorb keep. -/
abbrev KO : List (BitVec 5) := [19#5, 20#5, 21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem ocopy (s : State) (v : List (BitVec 8)) (hv : v.length = 16) (A : Sponge.Lanes)
    (hA : A.length = 25) (k c : Nat) (hk : k < 136) (hc : c < 35)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2291c8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h24 : s.readReg64 (.gpr 24#5) = s.sp + 368#64) (h27 : s.readReg64 (.gpr 27#5) = s.sp + 160#64)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 640#64)
    (h22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 c)
    (hnext : ∀ s' : State, s'.pc = (if c + 1 = 35 then 0x229234#64 else 0x228fd8#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (c + 1) → KeepRegsV KO s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 160#64) ↦₆₄* (Sponge.absorbL (A, k) v).1) ∗
         ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (Sponge.absorbL (A, k) v).2) ∗
         ((s.sp + 368#64) ↦ₛ v) ∗ memRegion (s.sp + 640#64) 208 ∗
         ((s.sp + 48#64) ↦₆₄ 35#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 160#64) ↦₆₄* A) ∗ ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((s.sp + 368#64) ↦ₛ v) ∗ memRegion (s.sp + 640#64) 208 ∗
       ((s.sp + 48#64) ↦₆₄ 35#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  obtain ⟨z0, z1, hz, hzm⟩ := exists_unpack64_of_length_16 hv
  rw [m640]
  refine sepWP_of_pre_eq (P' := memRegion (s.sp + 640#64) 16 ∗ (((s.sp + 160#64) ↦₆₄* A) ∗
      ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 k) ∗ ((s.sp + 368#64) ↦ₛ v) ∗
      memRegion (s.sp + 656#64) 192 ∗ ((s.sp + 48#64) ↦₆₄ 35#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F))
    (by ac_rfl) ?_
  refine sepWP_mem16 fun d0 d1 => ?_
  rw [hzm, show s.sp + 368#64 + 8#64 = s.sp + 376#64 from by rw [BitVec.add_assoc]; rfl,
    show s.sp + 640#64 + 8#64 = s.sp + 648#64 from by rw [BitVec.add_assoc]; rfl]
  have hcode := xpk16_hasCode
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (pkl_loop v hv 15 _ (s.sp + 160#64) (s.sp + 640#64) A k 0
    (((s.sp + 368#64) ↦ₛ v) ∗ memRegion (s.sp + 656#64) 192 ∗ ((s.sp + 48#64) ↦₆₄ 35#64) ∗ F)
    target post hA hk rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_pkl, wp_norm]
    rw [hzm, hzm]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, h28]
  · simp [wp_norm, h27]
  intro sf hpcf hrunf half hspf hx8f hx28f hx27f hkf
  simp only [wp_norm] at hspf hx28f hx27f
  have e22 : sf.readReg64 (.gpr 22#5) = BitVec.ofNat 64 c := by
    rw [hkf.1 22#5 (by decide)]; simp [wp_norm, h22]
  simp only [Inv_pkl, List.drop_zero]
  rw [← hspf]
  wp_sym_steps 4
  rw [hspf]
  wp_reframe [(s.sp + 640#64) ↦ₛ v]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hv) ?_
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ⟨fun r hr => ?_, trivial, ?_⟩)
  · simp only [hspf, wp_norm]
    rw [hzm, m640]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · simp only [wp_norm, e22]
    rw [beq_succ c 35 hc (by decide)]
    by_cases h34 : c + 1 = 35 <;> simp [h34] <;> omega
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  · simp only [wp_norm, e22]; exact succ_ofNat c (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm, hx28f, hx27f, h28, h27] <;>
      (rw [hkf.1 _ (by decide)]; simp [wp_norm])
  · simp only [wp_norm]; rw [hkf.2.2]; simp [wp_norm]

end Harness.Shake.Xpk16

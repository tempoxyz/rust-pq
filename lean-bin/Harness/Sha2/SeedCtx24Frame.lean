import Harness.Sha2.SeedCtx24Spec
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.SeedCtx24
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

/-- Disjoint saved-register area, two hash workspaces and call stack. -/
theorem frame (sp : BitVec 64) :
    stackFrameAt sp 1936 =
      stackFrameAt sp 96 ∗ memRegion (sp - 560#64) 16 ∗
       memRegion ((sp - 560#64) + 16#64) 24 ∗
       memRegion ((sp - 560#64) + 40#64) 104 ∗
       memRegion ((sp - 560#64) + 144#64) 64 ∗
       memRegion ((sp - 560#64) + 208#64) 64 ∗
       memRegion ((sp - 560#64) + 272#64) 192 ∗
       stackFrameAt (sp - 560#64) 1376 := by
  rw [show stackFrameAt sp 1936 = _ from stackFrameAt_split sp 560 1376,
    show stackFrameAt sp 560 = _ from stackFrameAt_split sp 96 464,
    stackFrameAt_eq_memRegion _ 464 (by decide),
    show sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 464 = sp - 560#64 from by bv_omega,
    memRegion_split' (b := (sp - 560#64)) (N := 464) (n := 16) (k := 448) (b' := (sp - 560#64) + 16#64) rfl rfl (by decide),
    memRegion_split' (b := (sp - 560#64) + 16#64) (N := 448) (n := 24) (k := 424) (b' := (sp - 560#64) + 40#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp - 560#64) + 40#64) (N := 424) (n := 104) (k := 320) (b' := (sp - 560#64) + 144#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp - 560#64) + 144#64) (N := 320) (n := 64) (k := 256) (b' := (sp - 560#64) + 208#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp - 560#64) + 208#64) (N := 256) (n := 64) (k := 192) (b' := (sp - 560#64) + 272#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [sepConj_assoc]

theorem slots (sp : BitVec 64) :
    stackFrameAt sp 96 =
      ∃∗ w0, ∃∗ w1, ∃∗ w2, ∃∗ w3, ∃∗ w4, ∃∗ w5, ∃∗ w6, ∃∗ w7, ∃∗ w8, ∃∗ w9, ∃∗ w10, ∃∗ w11,
        ((sp - 96#64) ↦₆₄ w0) ∗
       ((sp - 88#64) ↦₆₄ w1) ∗
       ((sp - 80#64) ↦₆₄ w2) ∗
       ((sp - 72#64) ↦₆₄ w3) ∗
       ((sp - 64#64) ↦₆₄ w4) ∗
       ((sp - 56#64) ↦₆₄ w5) ∗
       ((sp - 48#64) ↦₆₄ w6) ∗
       ((sp - 40#64) ↦₆₄ w7) ∗
       ((sp - 32#64) ↦₆₄ w8) ∗
       ((sp - 24#64) ↦₆₄ w9) ∗
       ((sp - 16#64) ↦₆₄ w10) ∗
       ((sp - 8#64) ↦₆₄ w11) := by
  rw [stackFrameAt_eq_memRegion sp 96 (by decide), Mgf.mr96]
  simp only [
    show sp - 96#64 + 8#64 = sp - 88#64 from by bv_omega,
    show sp - 96#64 + 16#64 = sp - 80#64 from by bv_omega,
    show sp - 96#64 + 24#64 = sp - 72#64 from by bv_omega,
    show sp - 96#64 + 32#64 = sp - 64#64 from by bv_omega,
    show sp - 96#64 + 40#64 = sp - 56#64 from by bv_omega,
    show sp - 96#64 + 48#64 = sp - 48#64 from by bv_omega,
    show sp - 96#64 + 56#64 = sp - 40#64 from by bv_omega,
    show sp - 96#64 + 64#64 = sp - 32#64 from by bv_omega,
    show sp - 96#64 + 72#64 = sp - 24#64 from by bv_omega,
    show sp - 96#64 + 80#64 = sp - 16#64 from by bv_omega,
    show sp - 96#64 + 88#64 = sp - 8#64 from by bv_omega]

end Harness.Sha2.SeedCtx24

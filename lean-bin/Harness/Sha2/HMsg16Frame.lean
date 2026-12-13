import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16Enter
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem space (s0 : State) :
    stackFrameAt s0.sp 1280 =
      (memRegion (s0.sp - 96#64) 8 ∗
       memRegion (s0.sp - 88#64) 8 ∗
       memRegion (s0.sp - 80#64) 8 ∗
       memRegion (s0.sp - 72#64) 8 ∗
       memRegion (s0.sp - 64#64) 8 ∗
       memRegion (s0.sp - 56#64) 8 ∗
       memRegion (s0.sp - 48#64) 8 ∗
       memRegion (s0.sp - 40#64) 8 ∗
       memRegion (s0.sp - 32#64) 8 ∗
       memRegion (s0.sp - 24#64) 8 ∗
       memRegion (s0.sp - 16#64) 8 ∗
       memRegion (s0.sp - 8#64) 8 ∗
       memRegion ((s0.sp - 96#64 - 464#64) + 88#64) 8 ∗
       memRegion ((s0.sp - 96#64 - 464#64) + 96#64) 8 ∗
       memRegion ((s0.sp - 96#64 - 464#64) + 104#64) 8 ∗
       memRegion (s0.sp - 560#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 80#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 432#64) 32 ∗
       memRegion ((s0.sp - 560#64) + 8#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 16#64) 64 ∗
       memRegion ((s0.sp - 560#64) + 144#64) 32 ∗
       memRegion ((s0.sp - 560#64) + 176#64) 256 ∗
       memRegion ((s0.sp - 560#64) + 112#64) 32 ∗
       stackFrameAt (s0.sp - 560#64) 720) := by
  rw [show 1280 = 560+720 from rfl, stackFrameAt_split _ 560 720,
    stackFrameAt_eq_memRegion _ 560 (by decide)]
  change memRegion (s0.sp - 560#64) 560 ∗ _ = _
  rw [memRegion_split' (b := (s0.sp - 560#64)) (N := 560) (n := 8) (k := 552)
      (b' := ((s0.sp - 560#64) + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 8#64)) (N := 552) (n := 8) (k := 544)
      (b' := ((s0.sp - 560#64) + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 16#64)) (N := 544) (n := 64) (k := 480)
      (b' := ((s0.sp - 560#64) + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 80#64)) (N := 480) (n := 8) (k := 472)
      (b' := ((s0.sp - 560#64) + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 88#64)) (N := 472) (n := 8) (k := 464)
      (b' := ((s0.sp - 560#64) + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 96#64)) (N := 464) (n := 8) (k := 456)
      (b' := ((s0.sp - 560#64) + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 104#64)) (N := 456) (n := 8) (k := 448)
      (b' := ((s0.sp - 560#64) + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 112#64)) (N := 448) (n := 32) (k := 416)
      (b' := ((s0.sp - 560#64) + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 144#64)) (N := 416) (n := 32) (k := 384)
      (b' := ((s0.sp - 560#64) + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 176#64)) (N := 384) (n := 256) (k := 128)
      (b' := ((s0.sp - 560#64) + 432#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 432#64)) (N := 128) (n := 32) (k := 96)
      (b' := ((s0.sp - 560#64) + 464#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 464#64)) (N := 96) (n := 8) (k := 88)
      (b' := ((s0.sp - 560#64) + 472#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 472#64)) (N := 88) (n := 8) (k := 80)
      (b' := ((s0.sp - 560#64) + 480#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 480#64)) (N := 80) (n := 8) (k := 72)
      (b' := ((s0.sp - 560#64) + 488#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 488#64)) (N := 72) (n := 8) (k := 64)
      (b' := ((s0.sp - 560#64) + 496#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 496#64)) (N := 64) (n := 8) (k := 56)
      (b' := ((s0.sp - 560#64) + 504#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 504#64)) (N := 56) (n := 8) (k := 48)
      (b' := ((s0.sp - 560#64) + 512#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 512#64)) (N := 48) (n := 8) (k := 40)
      (b' := ((s0.sp - 560#64) + 520#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 520#64)) (N := 40) (n := 8) (k := 32)
      (b' := ((s0.sp - 560#64) + 528#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 528#64)) (N := 32) (n := 8) (k := 24)
      (b' := ((s0.sp - 560#64) + 536#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 536#64)) (N := 24) (n := 8) (k := 16)
      (b' := ((s0.sp - 560#64) + 544#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 544#64)) (N := 16) (n := 8) (k := 8)
      (b' := ((s0.sp - 560#64) + 552#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  rw [show s0.sp - 96#64 - 464#64 = s0.sp - 560#64 by bv_omega,
    show (s0.sp - 560#64 + 464#64) = s0.sp - 96#64 by bv_omega,
    show (s0.sp - 560#64 + 472#64) = s0.sp - 88#64 by bv_omega,
    show (s0.sp - 560#64 + 480#64) = s0.sp - 80#64 by bv_omega,
    show (s0.sp - 560#64 + 488#64) = s0.sp - 72#64 by bv_omega,
    show (s0.sp - 560#64 + 496#64) = s0.sp - 64#64 by bv_omega,
    show (s0.sp - 560#64 + 504#64) = s0.sp - 56#64 by bv_omega,
    show (s0.sp - 560#64 + 512#64) = s0.sp - 48#64 by bv_omega,
    show (s0.sp - 560#64 + 520#64) = s0.sp - 40#64 by bv_omega,
    show (s0.sp - 560#64 + 528#64) = s0.sp - 32#64 by bv_omega,
    show (s0.sp - 560#64 + 536#64) = s0.sp - 24#64 by bv_omega,
    show (s0.sp - 560#64 + 544#64) = s0.sp - 16#64 by bv_omega,
    show (s0.sp - 560#64 + 552#64) = s0.sp - 8#64 by bv_omega]
  frame_perm

theorem release (s0 : State) :
    Park s0 ∗
       memRegion ((s0.sp - 560#64) + 88#64) 24 ∗
       memRegion (s0.sp - 560#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 80#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 432#64) 32 ∗
       memRegion ((s0.sp - 560#64) + 8#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 16#64) 64 ∗
       memRegion ((s0.sp - 560#64) + 144#64) 32 ∗
       memRegion ((s0.sp - 560#64) + 176#64) 256 ∗
       memRegion ((s0.sp - 560#64) + 112#64) 32 ∗
       stackFrameAt (s0.sp - 560#64) 720 ⊢ stackFrameAt s0.sp 1280 := by
  rw [space, memRegion_split' (b := ((s0.sp - 560#64) + 88#64)) (N := 24) (n := 8) (k := 16)
      (b' := ((s0.sp - 560#64) + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 560#64) + 96#64)) (N := 16) (n := 8) (k := 8)
      (b' := ((s0.sp - 560#64) + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  unfold Park
  rw [show s0.sp - 96#64 - 464#64 = s0.sp - 560#64 by bv_omega]
  refine Entails.trans (Entails.of_eq ?_) (Entails.trans (sepConj_mono_left
    (P := ((s0.sp - 96#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
       ((s0.sp - 88#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
       ((s0.sp - 80#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗
       ((s0.sp - 72#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗
       ((s0.sp - 64#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
       ((s0.sp - 56#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
       ((s0.sp - 48#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
       ((s0.sp - 40#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
       ((s0.sp - 32#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
       ((s0.sp - 24#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
       ((s0.sp - 16#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
       ((s0.sp - 8#64) ↦₆₄ s0.readReg64 (.gpr 19#5))) (P' := memRegion (s0.sp - 96#64) 8 ∗
       memRegion (s0.sp - 88#64) 8 ∗
       memRegion (s0.sp - 80#64) 8 ∗
       memRegion (s0.sp - 72#64) 8 ∗
       memRegion (s0.sp - 64#64) 8 ∗
       memRegion (s0.sp - 56#64) 8 ∗
       memRegion (s0.sp - 48#64) 8 ∗
       memRegion (s0.sp - 40#64) 8 ∗
       memRegion (s0.sp - 32#64) 8 ∗
       memRegion (s0.sp - 24#64) 8 ∗
       memRegion (s0.sp - 16#64) 8 ∗
       memRegion (s0.sp - 8#64) 8) (Q := memRegion ((s0.sp - 560#64) + 88#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 96#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 104#64) 8 ∗
       memRegion (s0.sp - 560#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 80#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 432#64) 32 ∗
       memRegion ((s0.sp - 560#64) + 8#64) 8 ∗
       memRegion ((s0.sp - 560#64) + 16#64) 64 ∗
       memRegion ((s0.sp - 560#64) + 144#64) 32 ∗
       memRegion ((s0.sp - 560#64) + 176#64) 256 ∗
       memRegion ((s0.sp - 560#64) + 112#64) 32 ∗
       stackFrameAt (s0.sp - 560#64) 720) ?_) (Entails.of_eq ?_))
  · frame_perm
  · repeat' first | apply sepConj_mono | exact Entails.refl _ | apply pointsTo64_entails_memRegion
  · frame_perm

end Harness.Sha2.HMsg16

import Harness.Sha2.HMsg32Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg32Enter
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem space (s0 : State) :
    stackFrameAt s0.sp 2048 =
      (memRegion ((s0.sp - 400#64) + 304#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 312#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 320#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 328#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 336#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 344#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 352#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 360#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 368#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 376#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 384#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 392#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 24#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 32#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 40#64) 8 ∗
       memRegion (s0.sp - 400#64) 16 ∗
       memRegion ((s0.sp - 400#64) + 16#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 112#64) 192 ∗
       memRegion ((s0.sp - 400#64) + 48#64) 64 ∗
       stackFrameAt (s0.sp - 400#64) 1648) := by
  rw [show 2048 = 400+1648 from rfl, stackFrameAt_split _ 400 1648,
    stackFrameAt_eq_memRegion _ 400 (by decide)]
  change memRegion (s0.sp - 400#64) 400 ∗ _ = _
  rw [memRegion_split' (b := (s0.sp - 400#64)) (N := 400) (n := 16) (k := 384)
      (b' := ((s0.sp - 400#64) + 16#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 16#64)) (N := 384) (n := 8) (k := 376)
      (b' := ((s0.sp - 400#64) + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 24#64)) (N := 376) (n := 8) (k := 368)
      (b' := ((s0.sp - 400#64) + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 32#64)) (N := 368) (n := 8) (k := 360)
      (b' := ((s0.sp - 400#64) + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 40#64)) (N := 360) (n := 8) (k := 352)
      (b' := ((s0.sp - 400#64) + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 48#64)) (N := 352) (n := 64) (k := 288)
      (b' := ((s0.sp - 400#64) + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 112#64)) (N := 288) (n := 192) (k := 96)
      (b' := ((s0.sp - 400#64) + 304#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 304#64)) (N := 96) (n := 8) (k := 88)
      (b' := ((s0.sp - 400#64) + 312#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 312#64)) (N := 88) (n := 8) (k := 80)
      (b' := ((s0.sp - 400#64) + 320#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 320#64)) (N := 80) (n := 8) (k := 72)
      (b' := ((s0.sp - 400#64) + 328#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 328#64)) (N := 72) (n := 8) (k := 64)
      (b' := ((s0.sp - 400#64) + 336#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 336#64)) (N := 64) (n := 8) (k := 56)
      (b' := ((s0.sp - 400#64) + 344#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 344#64)) (N := 56) (n := 8) (k := 48)
      (b' := ((s0.sp - 400#64) + 352#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 352#64)) (N := 48) (n := 8) (k := 40)
      (b' := ((s0.sp - 400#64) + 360#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 360#64)) (N := 40) (n := 8) (k := 32)
      (b' := ((s0.sp - 400#64) + 368#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 368#64)) (N := 32) (n := 8) (k := 24)
      (b' := ((s0.sp - 400#64) + 376#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 376#64)) (N := 24) (n := 8) (k := 16)
      (b' := ((s0.sp - 400#64) + 384#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 384#64)) (N := 16) (n := 8) (k := 8)
      (b' := ((s0.sp - 400#64) + 392#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

theorem release (s0 : State) :
    Park s0 ∗
       memRegion ((s0.sp - 400#64) + 24#64) 24 ∗
       memRegion (s0.sp - 400#64) 16 ∗
       memRegion ((s0.sp - 400#64) + 16#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 112#64) 192 ∗
       memRegion ((s0.sp - 400#64) + 48#64) 64 ∗
       stackFrameAt (s0.sp - 400#64) 1648 ⊢ stackFrameAt s0.sp 2048 := by
  rw [space, memRegion_split' (b := ((s0.sp - 400#64) + 24#64)) (N := 24) (n := 8) (k := 16)
      (b' := ((s0.sp - 400#64) + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 400#64) + 32#64)) (N := 16) (n := 8) (k := 8)
      (b' := ((s0.sp - 400#64) + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  unfold Park
  refine Entails.trans (Entails.of_eq ?_) (Entails.trans (sepConj_mono_left
    (P := (((s0.sp - 400#64) + 304#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
       (((s0.sp - 400#64) + 312#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
       (((s0.sp - 400#64) + 320#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗
       (((s0.sp - 400#64) + 328#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗
       (((s0.sp - 400#64) + 336#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
       (((s0.sp - 400#64) + 344#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
       (((s0.sp - 400#64) + 352#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
       (((s0.sp - 400#64) + 360#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
       (((s0.sp - 400#64) + 368#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
       (((s0.sp - 400#64) + 376#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
       (((s0.sp - 400#64) + 384#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
       (((s0.sp - 400#64) + 392#64) ↦₆₄ s0.readReg64 (.gpr 19#5))) (P' := memRegion ((s0.sp - 400#64) + 304#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 312#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 320#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 328#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 336#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 344#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 352#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 360#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 368#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 376#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 384#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 392#64) 8) (Q := memRegion ((s0.sp - 400#64) + 24#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 32#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 40#64) 8 ∗
       memRegion (s0.sp - 400#64) 16 ∗
       memRegion ((s0.sp - 400#64) + 16#64) 8 ∗
       memRegion ((s0.sp - 400#64) + 112#64) 192 ∗
       memRegion ((s0.sp - 400#64) + 48#64) 64 ∗
       stackFrameAt (s0.sp - 400#64) 1648) ?_) (Entails.of_eq ?_))
  · frame_perm
  · repeat' first | apply sepConj_mono | exact Entails.refl _ | apply pointsTo64_entails_memRegion
  · frame_perm

end Harness.Sha2.HMsg32

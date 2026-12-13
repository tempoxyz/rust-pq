import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentNarrow
import Harness.Sha2.Fpk16ParentScatter
import Harness.Sha2.Fpk16ParentCompress
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude


namespace Path

set_option maxHeartbeats 24000000 in
theorem prime (s : State) (d : Args)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216b64#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x216d84#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Header t d 0 → BitVec.truncate 64 (t.readVReg128 8#5) = rev64 d.tree → (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       ((s.sp + 368#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 8 16))) ∗
       ((s.sp + 376#64) ↦₆₄ 0#64) ∗
       ((s.sp + 384#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 16 16))) ∗
       ((s.sp + 392#64) ↦₆₄ 0#64) ∗
       ((s.sp + 400#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 24 16))) ∗
       ((s.sp + 408#64) ↦₆₄ 0#64) ∗
       ((s.sp + 416#64) ↦₃₂ d.typ) ∗
       ((s.sp + 424#64) ↦₃₂ d.layer) ∗
       ((s.sp + 432#64) ↦₆₄ (((be32 d.kp).extractLsb' 24 16) ++ ((be32 d.kp).extractLsb' 16 16) ++ ((be32 d.kp).extractLsb' 8 16) ++ ((be32 d.kp).extractLsb' 0 16))) ∗
       ((s.sp + 440#64) ↦₆₄ 0#64) ∗
       ((s.sp + 512#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 520#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       memRegion (s.sp + 368#64) 8 ∗
       memRegion (s.sp + 376#64) 8 ∗
       memRegion (s.sp + 384#64) 8 ∗
       memRegion (s.sp + 392#64) 8 ∗
       memRegion (s.sp + 400#64) 8 ∗
       memRegion (s.sp + 408#64) 8 ∗
       memRegion (s.sp + 416#64) 4 ∗
       memRegion (s.sp + 424#64) 4 ∗
       memRegion (s.sp + 432#64) 8 ∗
       memRegion (s.sp + 440#64) 8 ∗
       memRegion (s.sp + 512#64) 8 ∗
       memRegion (s.sp + 520#64) 8 ∗ F) post := by
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z520 => ?_
  refine SepWP.exists_elim fun z512 => ?_
  refine SepWP.exists_elim fun z440 => ?_
  refine SepWP.exists_elim fun z432 => ?_
  refine SepWP.exists_elim fun z424 => ?_
  refine SepWP.exists_elim fun z416 => ?_
  refine SepWP.exists_elim fun z408 => ?_
  refine SepWP.exists_elim fun z400 => ?_
  refine SepWP.exists_elim fun z392 => ?_
  refine SepWP.exists_elim fun z384 => ?_
  refine SepWP.exists_elim fun z376 => ?_
  refine SepWP.exists_elim fun z368 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (loadShifts s d z512 z520 g
    (((s.sp + 368#64) ↦₆₄ z368) ∗
       ((s.sp + 376#64) ↦₆₄ z376) ∗
       ((s.sp + 384#64) ↦₆₄ z384) ∗
       ((s.sp + 392#64) ↦₆₄ z392) ∗
       ((s.sp + 400#64) ↦₆₄ z400) ∗
       ((s.sp + 408#64) ↦₆₄ z408) ∗
       ((s.sp + 432#64) ↦₆₄ z432) ∗
       ((s.sp + 440#64) ↦₆₄ z440) ∗
       ((s.sp + 416#64) ↦₃₂ z416) ∗
       ((s.sp + 424#64) ↦₃₂ z424) ∗
       F) target post hpc hrun hal x20 x26 x28 x29 ?_)
  · frame_perm
  intro u up ur ua us u8 u12 u19 u20 u21 u22 u25 u27 u28 u29 cu v0 v1 v2 v3 v5
  rw [← us] at u21 u27
  refine Harness.Sha2.Sched.pre_eq ?_ (narrowTree u d z416 z424
    (((s.sp + 368#64) ↦₆₄ z368) ∗
       ((s.sp + 376#64) ↦₆₄ z376) ∗
       ((s.sp + 384#64) ↦₆₄ z384) ∗
       ((s.sp + 392#64) ↦₆₄ z392) ∗
       ((s.sp + 400#64) ↦₆₄ z400) ∗
       ((s.sp + 408#64) ↦₆₄ z408) ∗
       ((s.sp + 432#64) ↦₆₄ z432) ∗
       ((s.sp + 440#64) ↦₆₄ z440) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       ((s.sp + 512#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 520#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       Tables ∗
       F)
    target post up ur ua u8 u12 u19 u20 u21 u22 u25 u27 u28 u29 v0 v1 v2 v3 v5 ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts rt tv cv b
  rw [us] at ts ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (scatterKp t d z368 z376 z384 z392 z400 z408 z432 z440
    (((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       ((s.sp + 512#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 520#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 416#64) ↦₃₂ d.typ) ∗
       ((s.sp + 424#64) ↦₃₂ d.layer) ∗
       F) target post tp tr ta b rt ?_)
  · rw [ts];frame_perm
  intro w wp wr wa ws rw0 cw c368 c376 c384 c392 c400 c408 c432 c440 h368 h376 h384 h392 h400 h408 h432 h440
  rw [ts] at ws ⊢
  subst c368 c376 c384 c392 c400 c408 c432 c440
  refine Harness.Sha2.Sched.pre_eq ?_ (next w wp wr wa ws rw0 ((Chain16.d8_keep cw).trans tv)
    ((congrArg Prod.snd cw).trans (cv.trans (congrArg Prod.snd cu))))
  frame_perm

end Path

end Harness.Sha2.Fpk16

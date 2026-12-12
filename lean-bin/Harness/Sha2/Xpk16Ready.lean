import Harness.Sha2.Xpk16Code
import Harness.Sha2.Xpk16Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Sha2.Xpk16Narrow
import Harness.Sha2.Xpk16Scatter
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem ready (s : State) (sigp : BitVec 64) (len : Nat)
    (tree : BitVec 64) (kp : BitVec 32) (hL : len < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218d64#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = tree)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (kp))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (x26 : s.readReg64 (.gpr 26#5) = sigp)
    (next : ∀ t : State, t.pc = 0x218e18#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp len tree kp 0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 24#64) ↦₆₄ sigp) ∗
       ((s.sp + 56#64) ↦₆₄ tree) ∗
       ((s.sp + 64#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 72#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 8 16))) ∗
       ((s.sp + 88#64) ↦₆₄ 0#64) ∗
       ((s.sp + 96#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 16 16))) ∗
       ((s.sp + 104#64) ↦₆₄ 0#64) ∗
       ((s.sp + 112#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 24 16))) ∗
       ((s.sp + 120#64) ↦₆₄ 0#64) ∗
       ((s.sp + 128#64) ↦₆₄ (((be32 kp).extractLsb' 24 16) ++ ((be32 kp).extractLsb' 16 16) ++ ((be32 kp).extractLsb' 8 16) ++ ((be32 kp).extractLsb' 0 16))) ∗
       ((s.sp + 136#64) ↦₆₄ 0#64) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 (len / 16)) ∗
       Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       Tables ∗ F) post := by
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z152 => ?_
  refine SepWP.exists_elim fun z136 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z112 => ?_
  refine SepWP.exists_elim fun z104 => ?_
  refine SepWP.exists_elim fun z96 => ?_
  refine SepWP.exists_elim fun z88 => ?_
  refine SepWP.exists_elim fun z80 => ?_
  refine SepWP.exists_elim fun z72 => ?_
  refine SepWP.exists_elim fun z64 => ?_
  refine SepWP.exists_elim fun z56 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  refine SepWP.exists_elim fun z16 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (shifts s sigp len tree kp
    (((s.sp + 16#64) ↦₆₄ z16) ∗
       ((s.sp + 24#64) ↦₆₄ z24) ∗
       ((s.sp + 56#64) ↦₆₄ z56) ∗
       ((s.sp + 64#64) ↦₆₄ z64) ∗
       ((s.sp + 72#64) ↦₆₄ z72) ∗
       ((s.sp + 80#64) ↦₆₄ z80) ∗
       ((s.sp + 88#64) ↦₆₄ z88) ∗
       ((s.sp + 96#64) ↦₆₄ z96) ∗
       ((s.sp + 104#64) ↦₆₄ z104) ∗
       ((s.sp + 112#64) ↦₆₄ z112) ∗
       ((s.sp + 120#64) ↦₆₄ z120) ∗
       ((s.sp + 128#64) ↦₆₄ z128) ∗
       ((s.sp + 136#64) ↦₆₄ z136) ∗
       ((s.sp + 152#64) ↦₆₄ z152) ∗ F) target post hpc hrun hal x19 x22 x21 x26 ?_)
  · frame_perm
  intro t tp tr ta ts tv t8 t9 t19 t22 t21 t26 tv0 tv1 tv2 tv3
  refine Harness.Sha2.Sched.pre_eq ?_ (narrow t sigp len tree kp hL z16 z24 z56 z152
    (((s.sp + 64#64) ↦₆₄ z64) ∗
       ((s.sp + 72#64) ↦₆₄ z72) ∗
       ((s.sp + 80#64) ↦₆₄ z80) ∗
       ((s.sp + 88#64) ↦₆₄ z88) ∗
       ((s.sp + 96#64) ↦₆₄ z96) ∗
       ((s.sp + 104#64) ↦₆₄ z104) ∗
       ((s.sp + 112#64) ↦₆₄ z112) ∗
       ((s.sp + 120#64) ↦₆₄ z120) ∗
       ((s.sp + 128#64) ↦₆₄ z128) ∗
       ((s.sp + 136#64) ↦₆₄ z136) ∗ F) target post tp tr ta t8 t9 t19 t22 t21 t26 tv0 tv1 tv2 tv3 ?_)
  · rw [ts];frame_perm
  intro u up ur ua us uv u20 u22 u24 u26 uv0 uv1
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (scatter u sigp len tree kp z64 z72 z80 z88 z96 z104 z112 z120 z128 z136
    (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 24#64) ↦₆₄ sigp) ∗
       ((s.sp + 56#64) ↦₆₄ tree) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 (len / 16)) ∗ Tables ∗ F) target post up ur ua u20 u22 u24 u26 uv0 uv1 ?_)
  · rw [us];frame_perm
  intro v c64 c72 c80 c88 c96 c104 c112 c120 c128 c136 vp vr va vs vv rv h64 h72 h80 h88 h96 h104 h112 h120 h128 h136
  subst c64 c72 c80 c88 c96 c104 c112 c120 c128 c136
  rw [us] at vs ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next v vp vr va vs (vv.trans (uv.trans tv)) rv)
  frame_perm

end Harness.Sha2.Xpk16

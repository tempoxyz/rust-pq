import Harness.Sha2.Xpk32Code
import Harness.Sha2.Xpk32Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Sha2.Xpk32Prep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem ready (s : State) (sigp : BitVec 64) (len : Nat)
    (tree : BitVec 64) (kp : BitVec 32) (hL : len < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227434#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x24 : s.readReg64 (.gpr 24#5) = tree)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (kp))
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len)
    (x26 : s.readReg64 (.gpr 26#5) = sigp)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 336#64))
    (next : ∀ t : State, t.pc = 0x2274bc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp len tree kp 0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 112#64) ↦₆₄ sigp) ∗
       ((s.sp + 120#64) ↦₆₄ tree) ∗
       ((s.sp + 136#64) ↦₃₂ kp) ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 8 16))) ∗
       ((s.sp + 152#64) ↦₆₄ 0#64) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 16 16))) ∗
       ((s.sp + 168#64) ↦₆₄ 0#64) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 24 16))) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       ((s.sp + 192#64) ↦₆₄ (((be32 kp).extractLsb' 24 16) ++ ((be32 kp).extractLsb' 16 16) ++ ((be32 kp).extractLsb' 8 16) ++ ((be32 kp).extractLsb' 0 16))) ∗
       ((s.sp + 200#64) ↦₆₄ 0#64) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 200#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       Tables ∗ F) post := by
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z264 => ?_
  refine SepWP.exists_elim fun z256 => ?_
  refine SepWP.exists_elim fun z248 => ?_
  refine SepWP.exists_elim fun z240 => ?_
  refine SepWP.exists_elim fun z232 => ?_
  refine SepWP.exists_elim fun z224 => ?_
  refine SepWP.exists_elim fun z216 => ?_
  refine SepWP.exists_elim fun z208 => ?_
  refine SepWP.exists_elim fun z200 => ?_
  refine SepWP.exists_elim fun z192 => ?_
  refine SepWP.exists_elim fun z184 => ?_
  refine SepWP.exists_elim fun z176 => ?_
  refine SepWP.exists_elim fun z168 => ?_
  refine SepWP.exists_elim fun z160 => ?_
  refine SepWP.exists_elim fun z152 => ?_
  refine SepWP.exists_elim fun z144 => ?_
  refine SepWP.exists_elim fun z136 => ?_
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z112 => ?_
  refine SepWP.exists_elim fun z104 => ?_
  refine seed_fields s sigp len tree kp hL z104 z112 z120 z144 z152 z160 z168 z176 z184 z192 z200 z208 z216 z224 z232 z240 z248 z256 z264 z136
    F target post hpc hrun hal x24 x21 x22 x26 x19 ?_
  intro t c104 c112 c120 c144 c152 c160 c168 c176 c184 c192 c200 c208 c216 c224 c232 c240 c248 c256 c264 c136 tp tr ta ts tv rt h104 h112 h120 h136 h144 h152 h160 h168 h176 h184 h192 h200 h208 h216 h224 h232 h240 h248 h256 h264
  subst c104 c112 c120 c144 c152 c160 c168 c176 c184 c192 c200 c208 c216 c224 c232 c240 c248 c256 c264 c136
  exact next t tp tr ta ts tv rt

end Harness.Sha2.Xpk32

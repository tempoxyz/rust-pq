import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Key
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
import Harness.Sha2.Vfy32Forest
import Harness.Shake.Sign16Blk3
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude


open Harness.Sha2.Vfy32 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')

/- Register spills and page-by-page stack probes. -/
set_option maxRecDepth 21000 in
set_option maxHeartbeats 18000000 in
theorem probePages (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x22310c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x223134#64 → t.status = .Running → t.spAligned = true →
      t.sp = s.sp - 5040#64 →
      t.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) →
      t.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      t.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      t.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shake.Xmss16.Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
       ((s.sp - 112#64) ↦₆₄ (BitVec.truncate 64 (s.readVReg128 8#5))) ∗
       ((s.sp - 4208#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 4208#64) 8 ∗
       memRegion (s.sp - 112#64) 8 ∗
       memRegion (s.sp - 96#64) 8 ∗
       memRegion (s.sp - 88#64) 8 ∗
       memRegion (s.sp - 80#64) 8 ∗
       memRegion (s.sp - 72#64) 8 ∗
       memRegion (s.sp - 64#64) 8 ∗
       memRegion (s.sp - 56#64) 8 ∗
       memRegion (s.sp - 48#64) 8 ∗
       memRegion (s.sp - 40#64) 8 ∗
       memRegion (s.sp - 32#64) 8 ∗
       memRegion (s.sp - 24#64) 8 ∗
       memRegion (s.sp - 16#64) 8 ∗
       memRegion (s.sp - 8#64) 8 ∗ F) post := by
  have hcode := sign32_hasCode
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z4928 => ?_
  refine SepWP.exists_elim fun z832 => ?_
  refine SepWP.exists_elim fun z5032 => ?_
  refine SepWP.exists_elim fun z5024 => ?_
  refine SepWP.exists_elim fun z5016 => ?_
  refine SepWP.exists_elim fun z5008 => ?_
  refine SepWP.exists_elim fun z5000 => ?_
  refine SepWP.exists_elim fun z4992 => ?_
  refine SepWP.exists_elim fun z4984 => ?_
  refine SepWP.exists_elim fun z4976 => ?_
  refine SepWP.exists_elim fun z4968 => ?_
  refine SepWP.exists_elim fun z4960 => ?_
  refine SepWP.exists_elim fun z4952 => ?_
  refine SepWP.exists_elim fun z4944 => ?_
  wp_sym_steps 10
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,Shake.Xmss16.Saved,sepConj_assoc]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simp only [wp_norm];exact spAligned_sub _ _ hal
  all_goals simp [wp_norm]

end Harness.Sha2.Sign32

import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Probe
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors16Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
import Harness.Sha2.Vfy16Forest
import Harness.Shake.Sign16Blk3
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude


open Harness.Sha2.Vfy16 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')

def Padding (sp : BitVec 64) : SepProp :=
      memRegion (sp + 8#64) 8 ∗
       memRegion (sp + 64#64) 4 ∗
       memRegion (sp + 192#64) 8 ∗
       memRegion (sp + 288#64) 8

theorem openFrame (sp : BitVec 64) :
    stackFrameAt sp 29728 =
      memRegion (sp - 8304#64) 8 ∗
       memRegion (sp - 4208#64) 8 ∗
       memRegion (sp - 112#64) 8 ∗
       memRegion (sp - 96#64) 8 ∗
       memRegion (sp - 88#64) 8 ∗
       memRegion (sp - 80#64) 8 ∗
       memRegion (sp - 72#64) 8 ∗
       memRegion (sp - 64#64) 8 ∗
       memRegion (sp - 56#64) 8 ∗
       memRegion (sp - 48#64) 8 ∗
       memRegion (sp - 40#64) 8 ∗
       memRegion (sp - 32#64) 8 ∗
       memRegion (sp - 24#64) 8 ∗
       memRegion (sp - 16#64) 8 ∗
       memRegion (sp - 8#64) 8 ∗
       memRegion (sp - 9248#64) 944 ∗
       memRegion (sp - 8296#64) 4088 ∗
       memRegion (sp - 4200#64) 4088 ∗
       memRegion (sp - 104#64) 8 ∗
       Work (sp - 9248#64) := by
  rw [show 29728 = 9248 + 20480 by decide,stackFrameAt_split sp 9248 20480,
    stackFrameAt_eq_memRegion _ 9248,
    show BitVec.ofNat 64 9248 = 9248#64 by rfl]
  rw [memRegion_split' (b := (sp - 9248#64)) (N := 9248) (n := 944) (k := 8304)
      (b' := ((sp - 9248#64) + 944#64)) rfl rfl (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 944#64)) (N := 8304) (n := 8) (k := 8296)
      (b' := ((sp - 9248#64) + 952#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 952#64)) (N := 8296) (n := 4088) (k := 4208)
      (b' := ((sp - 9248#64) + 5040#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 5040#64)) (N := 4208) (n := 8) (k := 4200)
      (b' := ((sp - 9248#64) + 5048#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 5048#64)) (N := 4200) (n := 4088) (k := 112)
      (b' := ((sp - 9248#64) + 9136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 9136#64)) (N := 112) (n := 8) (k := 104)
      (b' := ((sp - 9248#64) + 9144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 9144#64)) (N := 104) (n := 8) (k := 96)
      (b' := ((sp - 9248#64) + 9152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 9152#64)) (N := 96) (n := 8) (k := 88)
      (b' := ((sp - 9248#64) + 9160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 9160#64)) (N := 88) (n := 8) (k := 80)
      (b' := ((sp - 9248#64) + 9168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 9168#64)) (N := 80) (n := 8) (k := 72)
      (b' := ((sp - 9248#64) + 9176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 9176#64)) (N := 72) (n := 8) (k := 64)
      (b' := ((sp - 9248#64) + 9184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 9184#64)) (N := 64) (n := 8) (k := 56)
      (b' := ((sp - 9248#64) + 9192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 9192#64)) (N := 56) (n := 8) (k := 48)
      (b' := ((sp - 9248#64) + 9200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 9200#64)) (N := 48) (n := 8) (k := 40)
      (b' := ((sp - 9248#64) + 9208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 9208#64)) (N := 40) (n := 8) (k := 32)
      (b' := ((sp - 9248#64) + 9216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 9216#64)) (N := 32) (n := 8) (k := 24)
      (b' := ((sp - 9248#64) + 9224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 9224#64)) (N := 24) (n := 8) (k := 16)
      (b' := ((sp - 9248#64) + 9232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 9232#64)) (N := 16) (n := 8) (k := 8)
      (b' := ((sp - 9248#64) + 9240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  rw [show ((sp - 9248#64) + 944#64) = (sp - 8304#64) by bv_omega,
    show ((sp - 9248#64) + 952#64) = (sp - 8296#64) by bv_omega,
    show ((sp - 9248#64) + 5040#64) = (sp - 4208#64) by bv_omega,
    show ((sp - 9248#64) + 5048#64) = (sp - 4200#64) by bv_omega,
    show ((sp - 9248#64) + 9136#64) = (sp - 112#64) by bv_omega,
    show ((sp - 9248#64) + 9144#64) = (sp - 104#64) by bv_omega,
    show ((sp - 9248#64) + 9152#64) = (sp - 96#64) by bv_omega,
    show ((sp - 9248#64) + 9160#64) = (sp - 88#64) by bv_omega,
    show ((sp - 9248#64) + 9168#64) = (sp - 80#64) by bv_omega,
    show ((sp - 9248#64) + 9176#64) = (sp - 72#64) by bv_omega,
    show ((sp - 9248#64) + 9184#64) = (sp - 64#64) by bv_omega,
    show ((sp - 9248#64) + 9192#64) = (sp - 56#64) by bv_omega,
    show ((sp - 9248#64) + 9200#64) = (sp - 48#64) by bv_omega,
    show ((sp - 9248#64) + 9208#64) = (sp - 40#64) by bv_omega,
    show ((sp - 9248#64) + 9216#64) = (sp - 32#64) by bv_omega,
    show ((sp - 9248#64) + 9224#64) = (sp - 24#64) by bv_omega,
    show ((sp - 9248#64) + 9232#64) = (sp - 16#64) by bv_omega,
    show ((sp - 9248#64) + 9240#64) = (sp - 8#64) by bv_omega]
  unfold Work
  frame_perm

set_option maxRecDepth 26000 in
set_option maxHeartbeats 32000000 in
theorem localSlots (sp : BitVec 64) :
    memRegion sp 9136 ∗
       memRegion (sp + 9144#64) 8 ∗ Work sp =
      memRegion (sp + 296#64) 16 ∗
       Scratch sp ∗
       memRegion (sp + 312#64) 16 ∗
       memRegion (sp + 328#64) 24 ∗
       Work sp ∗
       Padding sp := by
  unfold Scratch Padding
  rw [memRegion_split' (b := sp) (N := 9136) (n := 8) (k := 9128)
      (b' := (sp + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := (sp + 8#64)) (N := 9128) (n := 8) (k := 9120)
      (b' := (sp + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 16#64)) (N := 9120) (n := 8) (k := 9112)
      (b' := (sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 24#64)) (N := 9112) (n := 8) (k := 9104)
      (b' := (sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 32#64)) (N := 9104) (n := 8) (k := 9096)
      (b' := (sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 40#64)) (N := 9096) (n := 8) (k := 9088)
      (b' := (sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 48#64)) (N := 9088) (n := 8) (k := 9080)
      (b' := (sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 56#64)) (N := 9080) (n := 8) (k := 9072)
      (b' := (sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 64#64)) (N := 9072) (n := 4) (k := 9068)
      (b' := (sp + 68#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 68#64)) (N := 9068) (n := 4) (k := 9064)
      (b' := (sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 72#64)) (N := 9064) (n := 4) (k := 9060)
      (b' := (sp + 76#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 76#64)) (N := 9060) (n := 4) (k := 9056)
      (b' := (sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 80#64)) (N := 9056) (n := 8) (k := 9048)
      (b' := (sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 88#64)) (N := 9048) (n := 4) (k := 9044)
      (b' := (sp + 92#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 92#64)) (N := 9044) (n := 4) (k := 9040)
      (b' := (sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 96#64)) (N := 9040) (n := 4) (k := 9036)
      (b' := (sp + 100#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 100#64)) (N := 9036) (n := 12) (k := 9024)
      (b' := (sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 112#64)) (N := 9024) (n := 4) (k := 9020)
      (b' := (sp + 116#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 116#64)) (N := 9020) (n := 12) (k := 9008)
      (b' := (sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 128#64)) (N := 9008) (n := 4) (k := 9004)
      (b' := (sp + 132#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 132#64)) (N := 9004) (n := 12) (k := 8992)
      (b' := (sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 144#64)) (N := 8992) (n := 4) (k := 8988)
      (b' := (sp + 148#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 148#64)) (N := 8988) (n := 12) (k := 8976)
      (b' := (sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 160#64)) (N := 8976) (n := 4) (k := 8972)
      (b' := (sp + 164#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 164#64)) (N := 8972) (n := 12) (k := 8960)
      (b' := (sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 176#64)) (N := 8960) (n := 4) (k := 8956)
      (b' := (sp + 180#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 180#64)) (N := 8956) (n := 12) (k := 8944)
      (b' := (sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 192#64)) (N := 8944) (n := 8) (k := 8936)
      (b' := (sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 200#64)) (N := 8936) (n := 4) (k := 8932)
      (b' := (sp + 204#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 204#64)) (N := 8932) (n := 4) (k := 8928)
      (b' := (sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 208#64)) (N := 8928) (n := 8) (k := 8920)
      (b' := (sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 216#64)) (N := 8920) (n := 4) (k := 8916)
      (b' := (sp + 220#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 220#64)) (N := 8916) (n := 4) (k := 8912)
      (b' := (sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 224#64)) (N := 8912) (n := 4) (k := 8908)
      (b' := (sp + 228#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 228#64)) (N := 8908) (n := 12) (k := 8896)
      (b' := (sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 240#64)) (N := 8896) (n := 4) (k := 8892)
      (b' := (sp + 244#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 244#64)) (N := 8892) (n := 12) (k := 8880)
      (b' := (sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 256#64)) (N := 8880) (n := 4) (k := 8876)
      (b' := (sp + 260#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 260#64)) (N := 8876) (n := 12) (k := 8864)
      (b' := (sp + 272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 272#64)) (N := 8864) (n := 4) (k := 8860)
      (b' := (sp + 276#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 276#64)) (N := 8860) (n := 12) (k := 8848)
      (b' := (sp + 288#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 288#64)) (N := 8848) (n := 8) (k := 8840)
      (b' := (sp + 296#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 296#64)) (N := 8840) (n := 16) (k := 8824)
      (b' := (sp + 312#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 312#64)) (N := 8824) (n := 16) (k := 8808)
      (b' := (sp + 328#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 328#64)) (N := 8808) (n := 24) (k := 8784)
      (b' := (sp + 352#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 352#64)) (N := 8784) (n := 8) (k := 8776)
      (b' := (sp + 360#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 360#64)) (N := 8776) (n := 8) (k := 8768)
      (b' := (sp + 368#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 368#64)) (N := 8768) (n := 4) (k := 8764)
      (b' := (sp + 372#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 372#64)) (N := 8764) (n := 4) (k := 8760)
      (b' := (sp + 376#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 376#64)) (N := 8760) (n := 4) (k := 8756)
      (b' := (sp + 380#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 380#64)) (N := 8756) (n := 4) (k := 8752)
      (b' := (sp + 384#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 384#64)) (N := 8752) (n := 112) (k := 8640)
      (b' := (sp + 496#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 496#64)) (N := 8640) (n := 24) (k := 8616)
      (b' := (sp + 520#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 520#64)) (N := 8616) (n := 16) (k := 8600)
      (b' := (sp + 536#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 536#64)) (N := 8600) (n := 8) (k := 8592)
      (b' := (sp + 544#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 544#64)) (N := 8592) (n := 8) (k := 8584)
      (b' := (sp + 552#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 552#64)) (N := 8584) (n := 8) (k := 8576)
      (b' := (sp + 560#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 560#64)) (N := 8576) (n := 8) (k := 8568)
      (b' := (sp + 568#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 568#64)) (N := 8568) (n := 8) (k := 8560)
      (b' := (sp + 576#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 576#64)) (N := 8560) (n := 8) (k := 8552)
      (b' := (sp + 584#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 584#64)) (N := 8552) (n := 8) (k := 8544)
      (b' := (sp + 592#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 592#64)) (N := 8544) (n := 4256) (k := 4288)
      (b' := (sp + 4848#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 4848#64)) (N := 4288) (n := 8) (k := 4280)
      (b' := (sp + 4856#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 4856#64)) (N := 4280) (n := 8) (k := 4272)
      (b' := (sp + 4864#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 4864#64)) (N := 4272) (n := 8) (k := 4264)
      (b' := (sp + 4872#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 4872#64)) (N := 4264) (n := 232) (k := 4032)
      (b' := (sp + 5104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

theorem reprobe (sp : BitVec 64) :
    memRegion (sp - 8304#64) 8 ∗
       memRegion (sp - 4208#64) 8 ∗
       memRegion (sp - 9248#64) 944 ∗
       memRegion (sp - 8296#64) 4088 ∗
       memRegion (sp - 4200#64) 4088 ∗
       memRegion (sp - 104#64) 8 ∗
       Work (sp - 9248#64) =
      memRegion ((sp - 9248#64) + 296#64) 16 ∗
       Scratch (sp - 9248#64) ∗
       memRegion ((sp - 9248#64) + 312#64) 16 ∗
       memRegion ((sp - 9248#64) + 328#64) 24 ∗
       Work (sp - 9248#64) ∗
       Padding (sp - 9248#64) := by
  rw [← localSlots]
  rw [memRegion_split' (b := (sp - 9248#64)) (N := 9136) (n := 944) (k := 8192)
      (b' := ((sp - 9248#64) + 944#64)) rfl rfl (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 944#64)) (N := 8192) (n := 8) (k := 8184)
      (b' := ((sp - 9248#64) + 952#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 952#64)) (N := 8184) (n := 4088) (k := 4096)
      (b' := ((sp - 9248#64) + 5040#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9248#64) + 5040#64)) (N := 4096) (n := 8) (k := 4088)
      (b' := ((sp - 9248#64) + 5048#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  rw [show ((sp - 9248#64) + 944#64) = (sp - 8304#64) by bv_omega,
    show ((sp - 9248#64) + 952#64) = (sp - 8296#64) by bv_omega,
    show ((sp - 9248#64) + 5040#64) = (sp - 4208#64) by bv_omega,
    show ((sp - 9248#64) + 5048#64) = (sp - 4200#64) by bv_omega,
    show ((sp - 9248#64) + 9144#64) = (sp - 104#64) by bv_omega]
  frame_perm

set_option maxRecDepth 14000 in
set_option maxHeartbeats 20000000 in
theorem openSigner (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21434c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x21437c#64 → t.status = .Running → t.spAligned = true →
      t.sp = s.sp - 9248#64 →
      t.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) →
      t.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      t.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      t.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shake.Xmss16.Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
       ((s.sp - 112#64) ↦₆₄ (BitVec.truncate 64 (s.readVReg128 8#5))) ∗
       (memRegion (t.sp + 296#64) 16 ∗
       Scratch t.sp ∗
       memRegion (t.sp + 312#64) 16 ∗
       memRegion (t.sp + 328#64) 24 ∗
       Work t.sp ∗
       Padding t.sp) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (stackFrameAt s.sp 29728 ∗ F) post := by
  rw [openFrame]
  refine Harness.Sha2.Sched.pre_eq ?_ (probePages s (memRegion (s.sp - 9248#64) 944 ∗
       memRegion (s.sp - 8296#64) 4088 ∗
       memRegion (s.sp - 4200#64) 4088 ∗
       memRegion (s.sp - 104#64) 8 ∗
       Work (s.sp - 9248#64) ∗ F) target post hpc hrun hal ?_)
  · frame_perm
  intro t tp tr ta ts t0 t1 t2 t3 ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts t0 t1 t2 t3 ct)
  rw [ts,← reprobe]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp - 8304#64) (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp - 4208#64) (0#64)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Sign16

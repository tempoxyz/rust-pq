import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Probe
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

def Padding (sp : BitVec 64) : SepProp :=
      memRegion (sp + 8#64) 16 ∗
       memRegion (sp + 72#64) 4 ∗
       memRegion (sp + 112#64) 12

theorem openFrame (sp : BitVec 64) :
    stackFrameAt sp 25520 =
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
       memRegion (sp - 5040#64) 832 ∗
       memRegion (sp - 4200#64) 4088 ∗
       memRegion (sp - 104#64) 8 ∗
       Work (sp - 5040#64) := by
  rw [show 25520 = 5040 + 20480 by decide,stackFrameAt_split sp 5040 20480,
    stackFrameAt_eq_memRegion _ 5040,
    show BitVec.ofNat 64 5040 = 5040#64 by rfl]
  rw [memRegion_split' (b := (sp - 5040#64)) (N := 5040) (n := 832) (k := 4208)
      (b' := ((sp - 5040#64) + 832#64)) rfl rfl (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 832#64)) (N := 4208) (n := 8) (k := 4200)
      (b' := ((sp - 5040#64) + 840#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 840#64)) (N := 4200) (n := 4088) (k := 112)
      (b' := ((sp - 5040#64) + 4928#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 4928#64)) (N := 112) (n := 8) (k := 104)
      (b' := ((sp - 5040#64) + 4936#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 4936#64)) (N := 104) (n := 8) (k := 96)
      (b' := ((sp - 5040#64) + 4944#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 4944#64)) (N := 96) (n := 8) (k := 88)
      (b' := ((sp - 5040#64) + 4952#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 4952#64)) (N := 88) (n := 8) (k := 80)
      (b' := ((sp - 5040#64) + 4960#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 4960#64)) (N := 80) (n := 8) (k := 72)
      (b' := ((sp - 5040#64) + 4968#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 4968#64)) (N := 72) (n := 8) (k := 64)
      (b' := ((sp - 5040#64) + 4976#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 4976#64)) (N := 64) (n := 8) (k := 56)
      (b' := ((sp - 5040#64) + 4984#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 4984#64)) (N := 56) (n := 8) (k := 48)
      (b' := ((sp - 5040#64) + 4992#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 4992#64)) (N := 48) (n := 8) (k := 40)
      (b' := ((sp - 5040#64) + 5000#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 5000#64)) (N := 40) (n := 8) (k := 32)
      (b' := ((sp - 5040#64) + 5008#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 5008#64)) (N := 32) (n := 8) (k := 24)
      (b' := ((sp - 5040#64) + 5016#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 5016#64)) (N := 24) (n := 8) (k := 16)
      (b' := ((sp - 5040#64) + 5024#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 5024#64)) (N := 16) (n := 8) (k := 8)
      (b' := ((sp - 5040#64) + 5032#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  rw [show ((sp - 5040#64) + 832#64) = (sp - 4208#64) by bv_omega,
    show ((sp - 5040#64) + 840#64) = (sp - 4200#64) by bv_omega,
    show ((sp - 5040#64) + 4928#64) = (sp - 112#64) by bv_omega,
    show ((sp - 5040#64) + 4936#64) = (sp - 104#64) by bv_omega,
    show ((sp - 5040#64) + 4944#64) = (sp - 96#64) by bv_omega,
    show ((sp - 5040#64) + 4952#64) = (sp - 88#64) by bv_omega,
    show ((sp - 5040#64) + 4960#64) = (sp - 80#64) by bv_omega,
    show ((sp - 5040#64) + 4968#64) = (sp - 72#64) by bv_omega,
    show ((sp - 5040#64) + 4976#64) = (sp - 64#64) by bv_omega,
    show ((sp - 5040#64) + 4984#64) = (sp - 56#64) by bv_omega,
    show ((sp - 5040#64) + 4992#64) = (sp - 48#64) by bv_omega,
    show ((sp - 5040#64) + 5000#64) = (sp - 40#64) by bv_omega,
    show ((sp - 5040#64) + 5008#64) = (sp - 32#64) by bv_omega,
    show ((sp - 5040#64) + 5016#64) = (sp - 24#64) by bv_omega,
    show ((sp - 5040#64) + 5024#64) = (sp - 16#64) by bv_omega,
    show ((sp - 5040#64) + 5032#64) = (sp - 8#64) by bv_omega]
  unfold Work
  frame_perm

set_option maxRecDepth 26000 in
set_option maxHeartbeats 32000000 in
theorem localSlots (sp : BitVec 64) :
    memRegion sp 4928 ∗
       memRegion (sp + 4936#64) 8 ∗ Work sp =
      memRegion (sp + 256#64) 32 ∗
       Scratch sp ∗
       memRegion (sp + 288#64) 32 ∗
       memRegion (sp + 320#64) 24 ∗
       Work sp ∗
       Padding sp := by
  unfold Scratch Padding
  rw [memRegion_split' (b := sp) (N := 4928) (n := 8) (k := 4920)
      (b' := (sp + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := (sp + 8#64)) (N := 4920) (n := 16) (k := 4904)
      (b' := (sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 24#64)) (N := 4904) (n := 8) (k := 4896)
      (b' := (sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 32#64)) (N := 4896) (n := 8) (k := 4888)
      (b' := (sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 40#64)) (N := 4888) (n := 8) (k := 4880)
      (b' := (sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 48#64)) (N := 4880) (n := 8) (k := 4872)
      (b' := (sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 56#64)) (N := 4872) (n := 8) (k := 4864)
      (b' := (sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 64#64)) (N := 4864) (n := 8) (k := 4856)
      (b' := (sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 72#64)) (N := 4856) (n := 4) (k := 4852)
      (b' := (sp + 76#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 76#64)) (N := 4852) (n := 4) (k := 4848)
      (b' := (sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 80#64)) (N := 4848) (n := 8) (k := 4840)
      (b' := (sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 88#64)) (N := 4840) (n := 4) (k := 4836)
      (b' := (sp + 92#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 92#64)) (N := 4836) (n := 4) (k := 4832)
      (b' := (sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 96#64)) (N := 4832) (n := 8) (k := 4824)
      (b' := (sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 104#64)) (N := 4824) (n := 8) (k := 4816)
      (b' := (sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 112#64)) (N := 4816) (n := 12) (k := 4804)
      (b' := (sp + 124#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 124#64)) (N := 4804) (n := 4) (k := 4800)
      (b' := (sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 128#64)) (N := 4800) (n := 4) (k := 4796)
      (b' := (sp + 132#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 132#64)) (N := 4796) (n := 4) (k := 4792)
      (b' := (sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 136#64)) (N := 4792) (n := 4) (k := 4788)
      (b' := (sp + 140#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 140#64)) (N := 4788) (n := 4) (k := 4784)
      (b' := (sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 144#64)) (N := 4784) (n := 8) (k := 4776)
      (b' := (sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 152#64)) (N := 4776) (n := 8) (k := 4768)
      (b' := (sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 160#64)) (N := 4768) (n := 8) (k := 4760)
      (b' := (sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 168#64)) (N := 4760) (n := 4) (k := 4756)
      (b' := (sp + 172#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 172#64)) (N := 4756) (n := 4) (k := 4752)
      (b' := (sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 176#64)) (N := 4752) (n := 8) (k := 4744)
      (b' := (sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 184#64)) (N := 4744) (n := 4) (k := 4740)
      (b' := (sp + 188#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 188#64)) (N := 4740) (n := 4) (k := 4736)
      (b' := (sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 192#64)) (N := 4736) (n := 4) (k := 4732)
      (b' := (sp + 196#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 196#64)) (N := 4732) (n := 4) (k := 4728)
      (b' := (sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 200#64)) (N := 4728) (n := 4) (k := 4724)
      (b' := (sp + 204#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 204#64)) (N := 4724) (n := 4) (k := 4720)
      (b' := (sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 208#64)) (N := 4720) (n := 8) (k := 4712)
      (b' := (sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 216#64)) (N := 4712) (n := 4) (k := 4708)
      (b' := (sp + 220#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 220#64)) (N := 4708) (n := 4) (k := 4704)
      (b' := (sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 224#64)) (N := 4704) (n := 8) (k := 4696)
      (b' := (sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 232#64)) (N := 4696) (n := 8) (k := 4688)
      (b' := (sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 240#64)) (N := 4688) (n := 8) (k := 4680)
      (b' := (sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 248#64)) (N := 4680) (n := 8) (k := 4672)
      (b' := (sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 256#64)) (N := 4672) (n := 32) (k := 4640)
      (b' := (sp + 288#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 288#64)) (N := 4640) (n := 32) (k := 4608)
      (b' := (sp + 320#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 320#64)) (N := 4608) (n := 24) (k := 4584)
      (b' := (sp + 344#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 344#64)) (N := 4584) (n := 8) (k := 4576)
      (b' := (sp + 352#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 352#64)) (N := 4576) (n := 8) (k := 4568)
      (b' := (sp + 360#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 360#64)) (N := 4568) (n := 4) (k := 4564)
      (b' := (sp + 364#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 364#64)) (N := 4564) (n := 4) (k := 4560)
      (b' := (sp + 368#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 368#64)) (N := 4560) (n := 4) (k := 4556)
      (b' := (sp + 372#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 372#64)) (N := 4556) (n := 4) (k := 4552)
      (b' := (sp + 376#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 376#64)) (N := 4552) (n := 128) (k := 4424)
      (b' := (sp + 504#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 504#64)) (N := 4424) (n := 24) (k := 4400)
      (b' := (sp + 528#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 528#64)) (N := 4400) (n := 8) (k := 4392)
      (b' := (sp + 536#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 536#64)) (N := 4392) (n := 8) (k := 4384)
      (b' := (sp + 544#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 544#64)) (N := 4384) (n := 8) (k := 4376)
      (b' := (sp + 552#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 552#64)) (N := 4376) (n := 8) (k := 4368)
      (b' := (sp + 560#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 560#64)) (N := 4368) (n := 8) (k := 4360)
      (b' := (sp + 568#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 568#64)) (N := 4360) (n := 8) (k := 4352)
      (b' := (sp + 576#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 576#64)) (N := 4352) (n := 8) (k := 4344)
      (b' := (sp + 584#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 584#64)) (N := 4344) (n := 8) (k := 4336)
      (b' := (sp + 592#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 592#64)) (N := 4336) (n := 24) (k := 4312)
      (b' := (sp + 616#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 616#64)) (N := 4312) (n := 8) (k := 4304)
      (b' := (sp + 624#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 624#64)) (N := 4304) (n := 8) (k := 4296)
      (b' := (sp + 632#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 632#64)) (N := 4296) (n := 8) (k := 4288)
      (b' := (sp + 640#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 640#64)) (N := 4288) (n := 232) (k := 4056)
      (b' := (sp + 872#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 4936#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 4940#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

theorem reprobe (sp : BitVec 64) :
    memRegion (sp - 4208#64) 8 ∗
       memRegion (sp - 5040#64) 832 ∗
       memRegion (sp - 4200#64) 4088 ∗
       memRegion (sp - 104#64) 8 ∗
       Work (sp - 5040#64) =
      memRegion ((sp - 5040#64) + 256#64) 32 ∗
       Scratch (sp - 5040#64) ∗
       memRegion ((sp - 5040#64) + 288#64) 32 ∗
       memRegion ((sp - 5040#64) + 320#64) 24 ∗
       Work (sp - 5040#64) ∗
       Padding (sp - 5040#64) := by
  rw [← localSlots]
  rw [memRegion_split' (b := (sp - 5040#64)) (N := 4928) (n := 832) (k := 4096)
      (b' := ((sp - 5040#64) + 832#64)) rfl rfl (by decide),
    memRegion_split' (b := ((sp - 5040#64) + 832#64)) (N := 4096) (n := 8) (k := 4088)
      (b' := ((sp - 5040#64) + 840#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  rw [show ((sp - 5040#64) + 832#64) = (sp - 4208#64) by bv_omega,
    show ((sp - 5040#64) + 840#64) = (sp - 4200#64) by bv_omega,
    show ((sp - 5040#64) + 4936#64) = (sp - 104#64) by bv_omega]
  frame_perm

set_option maxRecDepth 14000 in
set_option maxHeartbeats 20000000 in
theorem openSigner (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x22310c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x223134#64 → t.status = .Running → t.spAligned = true →
      t.sp = s.sp - 5040#64 →
      t.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) →
      t.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      t.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      t.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shake.Xmss16.Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
       ((s.sp - 112#64) ↦₆₄ (BitVec.truncate 64 (s.readVReg128 8#5))) ∗
       (memRegion (t.sp + 256#64) 32 ∗
       Scratch t.sp ∗
       memRegion (t.sp + 288#64) 32 ∗
       memRegion (t.sp + 320#64) 24 ∗
       Work t.sp ∗
       Padding t.sp) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (stackFrameAt s.sp 25520 ∗ F) post := by
  rw [openFrame]
  refine Harness.Sha2.Sched.pre_eq ?_ (probePages s (memRegion (s.sp - 5040#64) 832 ∗
       memRegion (s.sp - 4200#64) 4088 ∗
       memRegion (s.sp - 104#64) 8 ∗
       Work (s.sp - 5040#64) ∗ F) target post hpc hrun hal ?_)
  · frame_perm
  intro t tp tr ta ts t0 t1 t2 t3 ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts t0 t1 t2 t3 ct)
  rw [ts,← reprobe]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp - 4208#64) (0#64)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Sign32

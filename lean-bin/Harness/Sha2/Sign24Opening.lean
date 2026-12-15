import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Probe
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors24Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
import Harness.Sha2.Vfy24Forest
import Harness.Shake.Sign16Blk3
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude


open Harness.Sha2.Vfy24 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')

def Padding (sp : BitVec 64) : SepProp :=
      memRegion (sp + 8#64) 16 ∗
       memRegion (sp + 56#64) 4 ∗
       memRegion (sp + 80#64) 4 ∗
       memRegion (sp + 112#64) 8 ∗
       memRegion (sp + 264#64) 4 ∗
       memRegion (sp + 384#64) 8

theorem openFrame (sp : BitVec 64) :
    stackFrameAt sp 29840 =
      memRegion (sp - 9360#64) 8 ∗
       memRegion (sp - 8288#64) 8 ∗
       memRegion (sp - 4192#64) 8 ∗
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
       memRegion (sp - 9352#64) 1064 ∗
       memRegion (sp - 8280#64) 4088 ∗
       memRegion (sp - 4184#64) 4088 ∗
       Work (sp - 9360#64) := by
  rw [show 29840 = 9360 + 20480 by decide,stackFrameAt_split sp 9360 20480,
    stackFrameAt_eq_memRegion _ 9360,
    show BitVec.ofNat 64 9360 = 9360#64 by rfl]
  rw [memRegion_split' (b := (sp - 9360#64)) (N := 9360) (n := 8) (k := 9352)
      (b' := ((sp - 9360#64) + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 8#64)) (N := 9352) (n := 1064) (k := 8288)
      (b' := ((sp - 9360#64) + 1072#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 1072#64)) (N := 8288) (n := 8) (k := 8280)
      (b' := ((sp - 9360#64) + 1080#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 1080#64)) (N := 8280) (n := 4088) (k := 4192)
      (b' := ((sp - 9360#64) + 5168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 5168#64)) (N := 4192) (n := 8) (k := 4184)
      (b' := ((sp - 9360#64) + 5176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 5176#64)) (N := 4184) (n := 4088) (k := 96)
      (b' := ((sp - 9360#64) + 9264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 9264#64)) (N := 96) (n := 8) (k := 88)
      (b' := ((sp - 9360#64) + 9272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 9272#64)) (N := 88) (n := 8) (k := 80)
      (b' := ((sp - 9360#64) + 9280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 9280#64)) (N := 80) (n := 8) (k := 72)
      (b' := ((sp - 9360#64) + 9288#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 9288#64)) (N := 72) (n := 8) (k := 64)
      (b' := ((sp - 9360#64) + 9296#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 9296#64)) (N := 64) (n := 8) (k := 56)
      (b' := ((sp - 9360#64) + 9304#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 9304#64)) (N := 56) (n := 8) (k := 48)
      (b' := ((sp - 9360#64) + 9312#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 9312#64)) (N := 48) (n := 8) (k := 40)
      (b' := ((sp - 9360#64) + 9320#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 9320#64)) (N := 40) (n := 8) (k := 32)
      (b' := ((sp - 9360#64) + 9328#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 9328#64)) (N := 32) (n := 8) (k := 24)
      (b' := ((sp - 9360#64) + 9336#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 9336#64)) (N := 24) (n := 8) (k := 16)
      (b' := ((sp - 9360#64) + 9344#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 9344#64)) (N := 16) (n := 8) (k := 8)
      (b' := ((sp - 9360#64) + 9352#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  rw [show ((sp - 9360#64) + 8#64) = (sp - 9352#64) by bv_omega,
    show ((sp - 9360#64) + 1072#64) = (sp - 8288#64) by bv_omega,
    show ((sp - 9360#64) + 1080#64) = (sp - 8280#64) by bv_omega,
    show ((sp - 9360#64) + 5168#64) = (sp - 4192#64) by bv_omega,
    show ((sp - 9360#64) + 5176#64) = (sp - 4184#64) by bv_omega,
    show ((sp - 9360#64) + 9264#64) = (sp - 96#64) by bv_omega,
    show ((sp - 9360#64) + 9272#64) = (sp - 88#64) by bv_omega,
    show ((sp - 9360#64) + 9280#64) = (sp - 80#64) by bv_omega,
    show ((sp - 9360#64) + 9288#64) = (sp - 72#64) by bv_omega,
    show ((sp - 9360#64) + 9296#64) = (sp - 64#64) by bv_omega,
    show ((sp - 9360#64) + 9304#64) = (sp - 56#64) by bv_omega,
    show ((sp - 9360#64) + 9312#64) = (sp - 48#64) by bv_omega,
    show ((sp - 9360#64) + 9320#64) = (sp - 40#64) by bv_omega,
    show ((sp - 9360#64) + 9328#64) = (sp - 32#64) by bv_omega,
    show ((sp - 9360#64) + 9336#64) = (sp - 24#64) by bv_omega,
    show ((sp - 9360#64) + 9344#64) = (sp - 16#64) by bv_omega,
    show ((sp - 9360#64) + 9352#64) = (sp - 8#64) by bv_omega]
  unfold Work
  frame_perm

set_option maxRecDepth 26000 in
set_option maxHeartbeats 32000000 in
theorem localSlots (sp : BitVec 64) :
    memRegion sp 9264 ∗ Work sp =
      memRegion (sp + 392#64) 24 ∗
       Scratch sp ∗
       memRegion (sp + 416#64) 24 ∗
       memRegion (sp + 440#64) 24 ∗
       Work sp ∗
       Padding sp := by
  unfold Scratch Padding
  rw [memRegion_split' (b := sp) (N := 9264) (n := 8) (k := 9256)
      (b' := (sp + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := (sp + 8#64)) (N := 9256) (n := 16) (k := 9240)
      (b' := (sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 24#64)) (N := 9240) (n := 8) (k := 9232)
      (b' := (sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 32#64)) (N := 9232) (n := 8) (k := 9224)
      (b' := (sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 40#64)) (N := 9224) (n := 8) (k := 9216)
      (b' := (sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 48#64)) (N := 9216) (n := 8) (k := 9208)
      (b' := (sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 56#64)) (N := 9208) (n := 4) (k := 9204)
      (b' := (sp + 60#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 60#64)) (N := 9204) (n := 4) (k := 9200)
      (b' := (sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 64#64)) (N := 9200) (n := 8) (k := 9192)
      (b' := (sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 72#64)) (N := 9192) (n := 8) (k := 9184)
      (b' := (sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 80#64)) (N := 9184) (n := 4) (k := 9180)
      (b' := (sp + 84#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 84#64)) (N := 9180) (n := 4) (k := 9176)
      (b' := (sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 88#64)) (N := 9176) (n := 4) (k := 9172)
      (b' := (sp + 92#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 92#64)) (N := 9172) (n := 4) (k := 9168)
      (b' := (sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 96#64)) (N := 9168) (n := 8) (k := 9160)
      (b' := (sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 104#64)) (N := 9160) (n := 8) (k := 9152)
      (b' := (sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 112#64)) (N := 9152) (n := 8) (k := 9144)
      (b' := (sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 120#64)) (N := 9144) (n := 4) (k := 9140)
      (b' := (sp + 124#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 124#64)) (N := 9140) (n := 4) (k := 9136)
      (b' := (sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 128#64)) (N := 9136) (n := 8) (k := 9128)
      (b' := (sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 136#64)) (N := 9128) (n := 4) (k := 9124)
      (b' := (sp + 140#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 140#64)) (N := 9124) (n := 4) (k := 9120)
      (b' := (sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 144#64)) (N := 9120) (n := 4) (k := 9116)
      (b' := (sp + 148#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 148#64)) (N := 9116) (n := 12) (k := 9104)
      (b' := (sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 160#64)) (N := 9104) (n := 4) (k := 9100)
      (b' := (sp + 164#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 164#64)) (N := 9100) (n := 12) (k := 9088)
      (b' := (sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 176#64)) (N := 9088) (n := 4) (k := 9084)
      (b' := (sp + 180#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 180#64)) (N := 9084) (n := 12) (k := 9072)
      (b' := (sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 192#64)) (N := 9072) (n := 8) (k := 9064)
      (b' := (sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 200#64)) (N := 9064) (n := 8) (k := 9056)
      (b' := (sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 208#64)) (N := 9056) (n := 8) (k := 9048)
      (b' := (sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 216#64)) (N := 9048) (n := 8) (k := 9040)
      (b' := (sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 224#64)) (N := 9040) (n := 8) (k := 9032)
      (b' := (sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 232#64)) (N := 9032) (n := 8) (k := 9024)
      (b' := (sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 240#64)) (N := 9024) (n := 8) (k := 9016)
      (b' := (sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 248#64)) (N := 9016) (n := 8) (k := 9008)
      (b' := (sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 256#64)) (N := 9008) (n := 4) (k := 9004)
      (b' := (sp + 260#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 260#64)) (N := 9004) (n := 4) (k := 9000)
      (b' := (sp + 264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 264#64)) (N := 9000) (n := 4) (k := 8996)
      (b' := (sp + 268#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 268#64)) (N := 8996) (n := 4) (k := 8992)
      (b' := (sp + 272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 272#64)) (N := 8992) (n := 4) (k := 8988)
      (b' := (sp + 276#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 276#64)) (N := 8988) (n := 12) (k := 8976)
      (b' := (sp + 288#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 288#64)) (N := 8976) (n := 4) (k := 8972)
      (b' := (sp + 292#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 292#64)) (N := 8972) (n := 12) (k := 8960)
      (b' := (sp + 304#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 304#64)) (N := 8960) (n := 4) (k := 8956)
      (b' := (sp + 308#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 308#64)) (N := 8956) (n := 12) (k := 8944)
      (b' := (sp + 320#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 320#64)) (N := 8944) (n := 4) (k := 8940)
      (b' := (sp + 324#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 324#64)) (N := 8940) (n := 12) (k := 8928)
      (b' := (sp + 336#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 336#64)) (N := 8928) (n := 8) (k := 8920)
      (b' := (sp + 344#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 344#64)) (N := 8920) (n := 8) (k := 8912)
      (b' := (sp + 352#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 352#64)) (N := 8912) (n := 8) (k := 8904)
      (b' := (sp + 360#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 360#64)) (N := 8904) (n := 8) (k := 8896)
      (b' := (sp + 368#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 368#64)) (N := 8896) (n := 8) (k := 8888)
      (b' := (sp + 376#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 376#64)) (N := 8888) (n := 8) (k := 8880)
      (b' := (sp + 384#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 384#64)) (N := 8880) (n := 8) (k := 8872)
      (b' := (sp + 392#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 392#64)) (N := 8872) (n := 24) (k := 8848)
      (b' := (sp + 416#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 416#64)) (N := 8848) (n := 24) (k := 8824)
      (b' := (sp + 440#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 440#64)) (N := 8824) (n := 24) (k := 8800)
      (b' := (sp + 464#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 464#64)) (N := 8800) (n := 8) (k := 8792)
      (b' := (sp + 472#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 472#64)) (N := 8792) (n := 8) (k := 8784)
      (b' := (sp + 480#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 480#64)) (N := 8784) (n := 4) (k := 8780)
      (b' := (sp + 484#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 484#64)) (N := 8780) (n := 4) (k := 8776)
      (b' := (sp + 488#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 488#64)) (N := 8776) (n := 4) (k := 8772)
      (b' := (sp + 492#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 492#64)) (N := 8772) (n := 4) (k := 8768)
      (b' := (sp + 496#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 496#64)) (N := 8768) (n := 120) (k := 8648)
      (b' := (sp + 616#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 616#64)) (N := 8648) (n := 24) (k := 8624)
      (b' := (sp + 640#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 640#64)) (N := 8624) (n := 24) (k := 8600)
      (b' := (sp + 664#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 664#64)) (N := 8600) (n := 8) (k := 8592)
      (b' := (sp + 672#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 672#64)) (N := 8592) (n := 8) (k := 8584)
      (b' := (sp + 680#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 680#64)) (N := 8584) (n := 8) (k := 8576)
      (b' := (sp + 688#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 688#64)) (N := 8576) (n := 8) (k := 8568)
      (b' := (sp + 696#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 696#64)) (N := 8568) (n := 8) (k := 8560)
      (b' := (sp + 704#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 704#64)) (N := 8560) (n := 8) (k := 8552)
      (b' := (sp + 712#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 712#64)) (N := 8552) (n := 8) (k := 8544)
      (b' := (sp + 720#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 720#64)) (N := 8544) (n := 4256) (k := 4288)
      (b' := (sp + 4976#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 4976#64)) (N := 4288) (n := 8) (k := 4280)
      (b' := (sp + 4984#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 4984#64)) (N := 4280) (n := 8) (k := 4272)
      (b' := (sp + 4992#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 4992#64)) (N := 4272) (n := 8) (k := 4264)
      (b' := (sp + 5000#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 5000#64)) (N := 4264) (n := 232) (k := 4032)
      (b' := (sp + 5232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

theorem reprobe (sp : BitVec 64) :
    memRegion (sp - 9360#64) 8 ∗
       memRegion (sp - 8288#64) 8 ∗
       memRegion (sp - 4192#64) 8 ∗
       memRegion (sp - 9352#64) 1064 ∗
       memRegion (sp - 8280#64) 4088 ∗
       memRegion (sp - 4184#64) 4088 ∗
       Work (sp - 9360#64) =
      memRegion ((sp - 9360#64) + 392#64) 24 ∗
       Scratch (sp - 9360#64) ∗
       memRegion ((sp - 9360#64) + 416#64) 24 ∗
       memRegion ((sp - 9360#64) + 440#64) 24 ∗
       Work (sp - 9360#64) ∗
       Padding (sp - 9360#64) := by
  rw [← localSlots]
  rw [memRegion_split' (b := (sp - 9360#64)) (N := 9264) (n := 8) (k := 9256)
      (b' := ((sp - 9360#64) + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 8#64)) (N := 9256) (n := 1064) (k := 8192)
      (b' := ((sp - 9360#64) + 1072#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 1072#64)) (N := 8192) (n := 8) (k := 8184)
      (b' := ((sp - 9360#64) + 1080#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 1080#64)) (N := 8184) (n := 4088) (k := 4096)
      (b' := ((sp - 9360#64) + 5168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((sp - 9360#64) + 5168#64)) (N := 4096) (n := 8) (k := 4088)
      (b' := ((sp - 9360#64) + 5176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  rw [show ((sp - 9360#64) + 8#64) = (sp - 9352#64) by bv_omega,
    show ((sp - 9360#64) + 1072#64) = (sp - 8288#64) by bv_omega,
    show ((sp - 9360#64) + 1080#64) = (sp - 8280#64) by bv_omega,
    show ((sp - 9360#64) + 5168#64) = (sp - 4192#64) by bv_omega,
    show ((sp - 9360#64) + 5176#64) = (sp - 4184#64) by bv_omega]
  frame_perm

set_option maxRecDepth 14000 in
set_option maxHeartbeats 20000000 in
theorem openSigner (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21beb8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x21bee8#64 → t.status = .Running → t.spAligned = true →
      t.sp = s.sp - 9360#64 →
      t.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) →
      t.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      t.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      t.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shake.Xmss16.Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
       (memRegion (t.sp + 392#64) 24 ∗
       Scratch t.sp ∗
       memRegion (t.sp + 416#64) 24 ∗
       memRegion (t.sp + 440#64) 24 ∗
       Work t.sp ∗
       Padding t.sp) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (stackFrameAt s.sp 29840 ∗ F) post := by
  rw [openFrame]
  refine Harness.Sha2.Sched.pre_eq ?_ (probePages s (memRegion (s.sp - 9352#64) 1064 ∗
       memRegion (s.sp - 8280#64) 4088 ∗
       memRegion (s.sp - 4184#64) 4088 ∗
       Work (s.sp - 9360#64) ∗ F) target post hpc hrun hal ?_)
  · frame_perm
  intro t tp tr ta ts t0 t1 t2 t3 ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts t0 t1 t2 t3 ct)
  rw [ts,← reprobe]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp - 9360#64) (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp - 8288#64) (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp - 4192#64) (0#64)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Sign24

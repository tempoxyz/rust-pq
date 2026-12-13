import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16View
import Harness.Sha2.Sign16Cache
import Harness.Sha2.Sign16Begin
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors16Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 32000000 in
theorem ready (s : State) (d : Info) (dp : BitVec 64) (a k : Nat) (aux par : BitVec 64) (off0 : Nat)
    (g : Valid d 16) (loc : Local d s.sp) (hf : off0 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215048#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k)
    (x29 : s.readReg64 (.gpr 29#5) = aux)
    (x25 : s.readReg64 (.gpr 25#5) = par)
    (next : ∀ t : State, t.pc = 0x21516c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 4848#64) →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 0 →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 24#5) = 1#64 → (∀ r ∈ [21#5, 28#5], t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧ (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      BitVec.truncate 64 (t.readVReg128 8#5) = (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8))) →
      SepWP Harness.Text.textProg target t
      (Cached s.sp d dp a k ∗
       VMo (s.sp + 536#64) off0 0 1#64 off0 [] ∗
       ((s.sp + 552#64) ↦₆₄ 0#64) ∗
       ((s.sp + 80#64) ↦₆₄ 0#64) ∗
       ((s.sp + 16#64) ↦₆₄ aux) ∗
       ((s.sp + 24#64) ↦₆₄ par) ∗
       (Env d ∗
       ((s.sp + 4856#64) ↦₆₄ dp)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 68#64) 4 ∗
       memRegion (s.sp + 72#64) 4 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 96#64) 4 ∗
       memRegion (s.sp + 112#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 144#64) 4 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 176#64) 4 ∗
       memRegion (s.sp + 200#64) 4 ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 224#64) 4 ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 256#64) 4 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 536#64) 8 ∗
       memRegion (s.sp + 544#64) 8 ∗
       memRegion (s.sp + 552#64) 8 ∗
       memRegion (s.sp + 9144#64) 8 ∗
       (Env d ∗
       ((s.sp + 4856#64) ↦₆₄ dp)) ∗
       HeapAt off0 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (cache s d dp a k aux par
    (((s.sp + 569#64) ↦₈ 0#8) ∗
       ((s.sp + 570#64) ↦₈ 0#8) ∗
       ((s.sp + 571#64) ↦₈ 0#8) ∗
       ((s.sp + 572#64) ↦₃₂ 3#32) ∗
       Tables ∗
       KTab ∗
       Kg16.PairLen ∗
       HeapAt off0 ∗ F) target post hpc hrun hal x26 x27 x29 x25 ?_)
  · rw [envView s d dp g loc];frame_perm
  intro t y16 y24 y56 y68 y72 y80 y88 y96 y112 y128 y144 y160 y176 y200 y216 y224 y240 y256 y272 y536 y544 y552 y9144 tp tr ta ts t19 t22 t26 t24 kt vt e16 e24 e56 e68 e72 e80 e88 e96 e112 e128 e144 e160 e176 e200 e216 e224 e240 e256 e272 e536 e544 e552 e9144
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts t19 t22 t26 t24 kt vt)

  refine Entails.of_eq ?_
  rw [Cached,(vmo_empty (s.sp + 536#64) off0 hf).2,envView s d dp g loc]
  simp only [BitVec.add_assoc,BitVec.reduceAdd,e16, e24, e56, e68, e72, e80, e88, e96, e112, e128, e144, e160, e176, e200, e216, e224, e240, e256, e272, e536, e544, e552, e9144]
  frame_perm

end Harness.Sha2.Sign16

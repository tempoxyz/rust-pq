import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32View
import Harness.Sha2.Sign32Cache
import Harness.Sha2.Sign32Begin
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 32000000 in
theorem ready (s : State) (d : Info) (dp : BitVec 64) (a k : Nat) (aux cur : BitVec 64) (off0 : Nat)
    (g : Valid d 32) (loc : Local d s.sp) (hf : off0 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223864#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k)
    (x28 : s.readReg64 (.gpr 28#5) = aux)
    (x29 : s.readReg64 (.gpr 29#5) = cur)
    (next : ∀ t : State, t.pc = 0x2239d4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 17#5) = (s.sp + 616#64) →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 0 →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 0 →
      t.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (iv d).2.1 →
      t.readReg64 (.gpr 23#5) = 1#64 → (∀ r ∈ [20#5, 21#5], t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧ (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      BitVec.truncate 64 (t.readVReg128 8#5) = (((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ (d.sk.getD 24 0#8) ++ (d.sk.getD 25 0#8)) ++ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) →
      SepWP Harness.Text.textProg target t
      (Cached s.sp d dp a k aux cur ∗
       VMo (s.sp + 528#64) off0 0 1#64 off0 [] ∗
       ((s.sp + 544#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       (Env d ∗
       ((s.sp + 624#64) ↦₆₄ dp) ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 76#64) 4 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 184#64) 4 ∗
       memRegion (s.sp + 188#64) 4 ∗
       memRegion (s.sp + 192#64) 4 ∗
       memRegion (s.sp + 196#64) 4 ∗
       memRegion (s.sp + 200#64) 4 ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 528#64) 8 ∗
       memRegion (s.sp + 536#64) 8 ∗
       memRegion (s.sp + 544#64) 8 ∗
       memRegion (s.sp + 4936#64) 4 ∗
       (Env d ∗
       ((s.sp + 624#64) ↦₆₄ dp) ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64)) ∗
       ((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       HeapAt off0 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (cache s d dp a k aux cur
    (((s.sp + 569#64) ↦₈ 0#8) ∗
       ((s.sp + 570#64) ↦₈ 0#8) ∗
       ((s.sp + 571#64) ↦₈ 0#8) ∗
       ((s.sp + 572#64) ↦₃₂ 3#32) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       ThashVals16.Tab2 ∗
       ((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       HeapAt off0 ∗ F) target post hpc hrun hal x27 x26 x28 x29 ?_)
  · rw [envView s d dp g loc];frame_perm
  intro t y56 y64 y76 y80 y88 y92 y96 y104 y124 y128 y132 y136 y140 y144 y152 y160 y184 y188 y192 y196 y200 y216 y240 y248 y528 y536 y544 y4936 tp tr ta ts t17 t24 t22 t25 t23 kt vt e56 e64 e76 e80 e88 e92 e96 e104 e124 e128 e132 e136 e140 e144 e152 e160 e184 e188 e192 e196 e200 e216 e528 e536 e544 e4936
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts t17 t24 t22 t25 t23 kt vt)
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 240#64) y240) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 248#64) y248) ?_
  refine Entails.of_eq ?_
  rw [Cached,(vmo_empty (s.sp + 528#64) off0 hf).2,envView s d dp g loc]
  simp only [BitVec.add_assoc,BitVec.reduceAdd,e56, e64, e76, e80, e88, e92, e96, e104, e124, e128, e132, e136, e140, e144, e152, e160, e184, e188, e192, e196, e200, e216, e528, e536, e544, e4936]
  frame_perm

end Harness.Sha2.Sign32

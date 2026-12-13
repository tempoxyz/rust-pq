import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24View
import Harness.Sha2.Sign24Cache
import Harness.Sha2.Sign24Begin
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors24Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 32000000 in
theorem ready (s : State) (d : Info) (dp : BitVec 64) (a k : Nat) (aux : BitVec 64) (off0 : Nat)
    (g : Valid d 24) (loc : Local d s.sp) (hf : off0 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21cc70#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k)
    (x29 : s.readReg64 (.gpr 29#5) = aux)
    (next : ∀ t : State, t.pc = 0x21cdd0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 18#5) = (s.sp + 4976#64) →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 0 →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0 →
      t.readReg64 (.gpr 20#5) = 1#64 → (∀ r ∈ [21#5, 28#5], t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧ (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      True →
      SepWP Harness.Text.textProg target t
      (Cached s.sp d dp a k aux ∗
       VMo (s.sp + 664#64) off0 0 1#64 off0 [] ∗
       ((s.sp + 680#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 368#64) 8 ∗
       memRegion (s.sp + 376#64) 8 ∗
       (Env d ∗
       ((s.sp + 4984#64) ↦₆₄ dp) ∗
       (0x200210#64 ↦₆₄ᵣ 0#64) ∗ (0x200218#64 ↦₆₄ᵣ 0x37000000000#64)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 60#64) 4 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 84#64) 4 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 120#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 144#64) 4 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 176#64) 4 ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 256#64) 4 ∗
       memRegion (s.sp + 268#64) 4 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 288#64) 4 ∗
       memRegion (s.sp + 304#64) 4 ∗
       memRegion (s.sp + 320#64) 4 ∗
       memRegion (s.sp + 368#64) 8 ∗
       memRegion (s.sp + 376#64) 8 ∗
       memRegion (s.sp + 664#64) 8 ∗
       memRegion (s.sp + 672#64) 8 ∗
       memRegion (s.sp + 680#64) 8 ∗
       (Env d ∗
       ((s.sp + 4984#64) ↦₆₄ dp) ∗
       (0x200210#64 ↦₆₄ᵣ 0#64) ∗ (0x200218#64 ↦₆₄ᵣ 0x37000000000#64)) ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       HeapAt off0 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (cache s d dp a k aux
    (((s.sp + 697#64) ↦₈ 0#8) ∗
       ((s.sp + 698#64) ↦₈ 0#8) ∗
       ((s.sp + 699#64) ↦₈ 0#8) ∗
       ((s.sp + 700#64) ↦₃₂ 3#32) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       ThashVals16.Tab2 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       HeapAt off0 ∗ F) target post hpc hrun hal x26 x27 x29 ?_)
  · rw [envView s d dp g loc];frame_perm
  intro t y60 y64 y72 y84 y88 y92 y96 y104 y120 y136 y144 y160 y176 y192 y208 y224 y256 y268 y272 y288 y304 y320 y368 y376 y664 y672 y680 tp tr ta ts t18 t25 t26 t23 t20 kt vt e60 e64 e72 e84 e88 e92 e96 e104 e120 e136 e144 e160 e176 e192 e208 e224 e256 e268 e272 e288 e304 e320 e664 e672 e680
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts t18 t25 t26 t23 t20 kt vt)
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 368#64) y368) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 376#64) y376) ?_
  refine Entails.of_eq ?_
  rw [Cached,(vmo_empty (s.sp + 664#64) off0 hf).2,envView s d dp g loc]
  simp only [BitVec.add_assoc,BitVec.reduceAdd,e60, e64, e72, e84, e88, e92, e96, e104, e120, e136, e144, e160, e176, e192, e208, e224, e256, e268, e272, e288, e304, e320, e664, e672, e680]
  frame_perm

end Harness.Sha2.Sign24

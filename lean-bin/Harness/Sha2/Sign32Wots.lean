import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32ReadRows
import Harness.Sha2.Sign32Rows
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

set_option maxRecDepth 24000 in
set_option maxHeartbeats 25000000 in
theorem wots (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (lo : Nat) (hmsg : msg.length = 32) (hsk : sk.length = 32)
    (hf : lo+12000 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223378#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 layer)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 kp)
    (next : ∀ (t : State) (off0 cap : Nat) (ptr : BitVec 64) (off : Nat),
      lo ≤ off0 → off0 ≤ lo+1800 → VIo off0 cap (wotsBytes pk sk msg layer tree kp).length off ptr →
      t.pc = 0x223458#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((wotsBytes pk sk msg layer tree kp).length) →
      t.readReg64 (.gpr 26#5) = ptr → t.readReg64 (.gpr 21#5) = tree →
      KeepRegsV [20#5, 21#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 592#64) 24 ∗
       ((s.sp + 528#64) ↦ₛ msg) ∗
       memRegion (s.sp + 616#64) 4288 ∗
       memRegion (newPtr1 lo) (off0-lo) ∗
       VMo (s.sp + 4904#64) off0 cap ptr off (wotsBytes pk sk msg layer tree kp) ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 ((wotsBytes pk sk msg layer tree kp).length)) ∗
       memRegion (s.sp + 560#64) 8 ∗
       memRegion (s.sp + 568#64) 4 ∗
       memRegion (s.sp + 572#64) 4 ∗
       memRegion (s.sp + 576#64) 4 ∗
       memRegion (s.sp + 580#64) 4 ∗
       memRegion (s.sp + 584#64) 4 ∗
       ((s.sp + 216#64) ↦₆₄ (s.sp + 638#64)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 616#64) 4288 ∗
       memRegion (s.sp + 592#64) 24 ∗
       ((s.sp + 528#64) ↦ₛ msg) ∗
       HeapAt lo ∗
       memRegion (s.sp + 560#64) 8 ∗
       memRegion (s.sp + 568#64) 4 ∗
       memRegion (s.sp + 572#64) 4 ∗
       memRegion (s.sp + 576#64) 4 ∗
       memRegion (s.sp + 580#64) 4 ∗
       memRegion (s.sp + 584#64) 4 ∗
       ((s.sp + 216#64) ↦₆₄ (s.sp + 638#64)) ∗
       memRegion (s.sp + 4904#64) 24 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (signedRows hms hmc s pk sk msg layer tree kp lo hmsg hsk (by omega)
    (((s.sp + 216#64) ↦₆₄ (s.sp + 638#64)) ∗
       memRegion (s.sp + 4904#64) 24 ∗ F) target post hpc hrun hal x21 x27 x29 ?_)
  · frame_perm
  intro u off0 low high up ur ua us ku
  have hb := chain_len pk sk msg layer tree kp hmsg
  refine Harness.Sha2.Sched.pre_eq ?_ (readRows hmc u  (chainSign pk sk msg layer tree kp) hb
    off0 (by omega) (stackFrameAt (s.sp - BitVec.ofNat 64 112) (20480 - 112) ∗
       ((s.sp + 256#64) ↦ₛ sk) ∗
       ((s.sp + 472#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 376#64) ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       RoX ∗
       memRegion (s.sp + 592#64) 24 ∗
       ((s.sp + 528#64) ↦ₛ msg) ∗
       memRegion (newPtr1 lo) (off0-lo) ∗
       ((s.sp + 4904#64) ↦ₛ List.replicate 0 0#8) ∗
       Ad (s.sp + 560#64) layer tree 0#32 kp 0#32 0#32 ∗ F) target post up ur ua ?_)
  · rw [us,Bank,splitWork s.sp 112 (by decide),
      memRegion_split' (b := (s.sp + 4904#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 4912#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4912#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 4920#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro t cap ptr off hv tp tr ta ts tl tm kt
  rw [extractWots] at hv tl ⊢
  have kh := ku.trans (KeepRegsV.mono (by decide) kt)
  refine SepWP.weaken_pre ?_ (next t off0 cap ptr off low high hv tp tr ta (ts.trans us)
    tl tm ((kh.1 21#5 (by decide)).trans x21) kh)
  rw [us]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 560#64) (tree)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 568#64) (layer)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 572#64) (0#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 576#64) (kp)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 580#64) (0#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 584#64) (0#32)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 616#64)) hb) ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length
    (a := (s.sp + 4904#64)) (List.length_replicate (n := 0) (a := 0#8))) ?_
  refine Entails.of_eq ?_
  rw [Bank,splitWork s.sp 112 (by decide),memRegion_zero (s.sp + 4904#64)]
  rw [stackFrameAt_eq_memRegion s.sp 112 (by decide),stackFrameAt_eq_memRegion (s.sp - 112#64) (20480-112) (by decide)]
  simp only [emp_sepConj,RoX,RoW,KTab,BitVec.sub_sub,BitVec.reduceAdd,Nat.reduceSub]
  frame_perm

end Harness.Sha2.Sign32

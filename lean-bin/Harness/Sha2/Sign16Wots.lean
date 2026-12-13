import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16ReadRows
import Harness.Sha2.Sign16Rows
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

set_option maxRecDepth 24000 in
set_option maxHeartbeats 25000000 in
theorem wots (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (lo : Nat) (hmsg : msg.length = 16) (hsk : sk.length = 16)
    (hf : lo+12000 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2145d8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 4848#64))
    (x24 : s.readReg64 (.gpr 24#5) = (s.sp + 4848#64))
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 layer)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 kp)
    (next : ∀ (t : State) (off0 cap : Nat) (ptr : BitVec 64) (off : Nat),
      lo ≤ off0 → off0 ≤ lo+1800 → VIo off0 cap (wotsBytes pk sk msg layer tree kp).length off ptr →
      t.pc = 0x214cd0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((wotsBytes pk sk msg layer tree kp).length) →
      t.readReg64 (.gpr 23#5) = ptr → t.readReg64 (.gpr 21#5) = tree →
      KeepRegsV [19#5, 24#5, 26#5, 27#5] s t →
      SepWP Harness.Text.textProg target t
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 536#64) 24 ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       memRegion (s.sp + 560#64) 4288 ∗
       memRegion (newPtr1 lo) (off0-lo) ∗
       VMo (s.sp + 4848#64) off0 cap ptr off (wotsBytes pk sk msg layer tree kp) ∗
       ((s.sp + 4864#64) ↦₆₄ BitVec.ofNat 64 ((wotsBytes pk sk msg layer tree kp).length)) ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 4872#64) 4264 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 560#64) 4288 ∗
       memRegion (s.sp + 536#64) 24 ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       HeapAt lo ∗
       memRegion (s.sp + 4848#64) 4288 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (signedRows hms hmc s pk sk msg layer tree kp lo hmsg hsk (by omega)
    (F) target post hpc hrun hal x19 x24 x21 x26 x27 ?_)
  · frame_perm
  intro u off0 low high up ur ua us ku
  have hb := chain_len pk sk msg layer tree kp hmsg
  refine Harness.Sha2.Sched.pre_eq ?_ (readRows hmc u tree (chainSign pk sk msg layer tree kp) hb
    off0 (by omega) (stackFrameAt (s.sp - BitVec.ofNat 64 112) (20480 - 112) ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗
       ((s.sp + 448#64) ↦ₛ enc32 (seedSt pk)) ∗
       RoX ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 112#64) ↦₆₄ 0x3830282018100800#64) ∗
       ((s.sp + 120#64) ↦₆₄ 0xffffffffffffffff#64) ∗
       ((s.sp + 128#64) ↦₆₄ 0x0#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
       ((s.sp + 144#64) ↦₆₄ 0xfffffffffffffff0#64) ∗
       ((s.sp + 152#64) ↦₆₄ 0xffffffffffffffe8#64) ∗
       ((s.sp + 160#64) ↦₆₄ 0xffffffffffffffe0#64) ∗
       ((s.sp + 168#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
       ((s.sp + 176#64) ↦₆₄ 0xffffffffffffffd0#64) ∗
       ((s.sp + 184#64) ↦₆₄ 0xffffffffffffffc8#64) ∗
       memRegion (s.sp + 536#64) 24 ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       memRegion (newPtr1 lo) (off0-lo) ∗
       ((s.sp + 2800#64) ↦ₛ List.replicate 2048 0#8) ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 4872#64) 4264 ∗ F) target post up ur ua ?_)
  · rw [us,Bank,splitWork s.sp 112 (by decide),
      memRegion_split' (b := (s.sp + 4848#64)) (N := 4288) (n := 8) (k := 4280)
      (b' := (s.sp + 4856#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4856#64)) (N := 4280) (n := 8) (k := 4272)
      (b' := (s.sp + 4864#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4864#64)) (N := 4272) (n := 8) (k := 4264)
      (b' := (s.sp + 4872#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro t cap ptr off hv tp tr ta ts tl tm treeOut kt
  rw [extractWots] at hv tl ⊢
  have kh := ku.trans (KeepRegsV.mono (by decide) kt)
  refine SepWP.weaken_pre ?_ (next t off0 cap ptr off low high hv tp tr ta (ts.trans us)
    tl tm treeOut kh)
  rw [us]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 216#64) (tree)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 560#64)) hb) ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length
    (a := (s.sp + 2800#64)) (List.length_replicate (n := 2048) (a := 0#8))) ?_
  refine Entails.of_eq ?_
  rw [Bank,splitWork s.sp 112 (by decide),memRegion_split' (b := (s.sp + 560#64)) (N := 4288) (n := 2240) (k := 2048)
      (b' := (s.sp + 2800#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]

  frame_perm

end Harness.Sha2.Sign16

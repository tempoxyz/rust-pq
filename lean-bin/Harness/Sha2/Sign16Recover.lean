import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Agreement
import Harness.Sha2.Sign16Jump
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
set_option maxHeartbeats 24000000 in
theorem recover (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (d : Info) (md ptr : BitVec 64) (bytes : List (BitVec 8))
    (a k off cap : Nat) (leaf mask par height : BitVec 64)
    (g : Forest.Good (recoverArgs s.sp d md ptr bytes a k) 16) (loc : Local d s.sp) (hf : off+9500 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21549c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 ((signedForest d bytes a k).length))
    (x24 : s.readReg64 (.gpr 24#5) = ptr)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k)
    (x28 : s.readReg64 (.gpr 28#5) = md)
    (next : ∀ (t : State) (last : Nat), last ≤ off+9000 →
      t.pc = 0x214540#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 24#5) = ptr →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (signedForest d bytes a k).length →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 28#5) = md →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 bytes.length →
      t.readReg64 (.gpr 19#5) = leaf →
      t.readReg64 (.gpr 20#5) = height →
      t.readReg64 (.gpr 22#5) = mask →
      t.readReg64 (.gpr 25#5) = par → KeepRegsV [21#5] s t →
      SepWP Harness.Text.textProg target t
      ((s.sp ↦₆₄ (s.sp + 352#64)) ∗
       ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
       ((s.sp + 24#64) ↦₆₄ par) ∗
       ((s.sp + 32#64) ↦₆₄ leaf) ∗
       ((s.sp + 40#64) ↦₆₄ mask) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 (signedForest d bytes a k).length) ∗
       ((s.sp + 208#64) ↦₆₄ height) ∗
       ((s.sp + 536#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 544#64) ↦₆₄ ptr) ∗
       ((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 ((signedForest d bytes a k).length)) ∗
       ((s.sp + 520#64) ↦ₛ (forestPK d bytes a k)) ∗
       (ptr ↦ₛ (signedForest d bytes a k)) ∗
       (md ↦ₛ bytes) ∗
       ((s.sp + 352#64) ↦₆₄ d.tree) ∗
       ((s.sp + 360#64) ↦₃₂ 0#32) ∗
       ((s.sp + 364#64) ↦₃₂ 3#32) ∗
       ((s.sp + 368#64) ↦₃₂ d.kp) ∗
       Vfy16.XEnv d.seed d.pk ∗
       Work s.sp ∗
       HeapAt last ∗
       memRegion (newPtr1 off) (last-off) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
       ((s.sp + 24#64) ↦₆₄ par) ∗
       ((s.sp + 32#64) ↦₆₄ leaf) ∗
       ((s.sp + 40#64) ↦₆₄ mask) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 (signedForest d bytes a k).length) ∗
       ((s.sp + 208#64) ↦₆₄ height) ∗
       ((s.sp + 544#64) ↦₆₄ ptr) ∗
       memRegion s.sp 8 ∗
       ((s.sp + 536#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 ((signedForest d bytes a k).length)) ∗
       memRegion (s.sp + 520#64) 16 ∗
       (ptr ↦ₛ (signedForest d bytes a k)) ∗
       (md ↦ₛ bytes) ∗
       ((s.sp + 352#64) ↦₆₄ d.tree) ∗
       ((s.sp + 360#64) ↦₃₂ 0#32) ∗
       ((s.sp + 364#64) ↦₃₂ 3#32) ∗
       ((s.sp + 368#64) ↦₃₂ d.kp) ∗
       Vfy16.XEnv d.seed d.pk ∗
       Work s.sp ∗
       HeapAt off ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (issue s md ptr (BitVec.ofNat 64 bytes.length) a k (signedForest d bytes a k).length
    leaf mask par height g.am g.km (((s.sp + 536#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 ((signedForest d bytes a k).length)) ∗
       memRegion (s.sp + 520#64) 16 ∗
       (ptr ↦ₛ (signedForest d bytes a k)) ∗
       (md ↦ₛ bytes) ∗
       ((s.sp + 352#64) ↦₆₄ d.tree) ∗
       ((s.sp + 360#64) ↦₃₂ 0#32) ∗
       ((s.sp + 364#64) ↦₃₂ 3#32) ∗
       ((s.sp + 368#64) ↦₃₂ d.kp) ∗
       Vfy16.XEnv d.seed d.pk ∗
       Work s.sp ∗
       HeapAt off ∗ F) target post hpc hrun hal x20 x24 x26 x27 x28 ?_)
  · frame_perm
  intro u up ur ua us u0 u1 u2 u3 u4 u5 u6 u7 u30 r24 r23 r26 r27 r28 r29 r19 r20 r22 r25 ku
  refine SepWP.weaken_pre ?_ (Vfy16.callForest hms hmc u (recoverArgs s.sp d md ptr bytes a k) off g hf
    (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
       ((s.sp + 24#64) ↦₆₄ par) ∗
       ((s.sp + 32#64) ↦₆₄ leaf) ∗
       ((s.sp + 40#64) ↦₆₄ mask) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 (signedForest d bytes a k).length) ∗
       ((s.sp + 208#64) ↦₆₄ height) ∗
       ((s.sp + 536#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 544#64) ↦₆₄ ptr) ∗
       ((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 ((signedForest d bytes a k).length)) ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 4656) (20480 - 4656) ∗ F) 0x214540#64 target post up ur ua u30 u0 u1 u2 u3 u4 u5 u6
    (u7.trans loc.2.1.symm) ?_)
  · refine Entails.of_eq ?_
    rw [us,splitWork s.sp 4656 (by decide),show (20480:Nat)-4656=15824 from rfl]
    simp only [recoverArgs,BitVec.add_assoc,BitVec.reduceAdd]

    frame_perm
  intro t tp tr ta ts ct last budget
  refine Harness.Sha2.Sched.pre_eq ?_ (next t last budget tp tr ta (ts.trans us)
    (ct.2.2.2.2.2.1.trans r24) (ct.2.2.2.2.1.trans r23) (ct.2.2.2.2.2.2.2.1.trans r26) (ct.2.2.2.2.2.2.2.2.1.trans r27) (ct.2.2.2.2.2.2.2.2.2.1.trans r28) (ct.2.2.2.2.2.2.2.2.2.2.1.trans r29) (ct.1.trans r19) (ct.2.1.trans r20) (ct.2.2.2.1.trans r22) (ct.2.2.2.2.2.2.1.trans r25)
    (ku.trans (KeepRegsV.of_calleeSaved (by decide) ct)))
  rw [us,splitWork s.sp 4656 (by decide),show (20480:Nat)-4656=15824 from rfl]
  rw [show Fpk16.result (recoverArgs s.sp d md ptr bytes a k) = (forestPK d bytes a k) from rfl]
  simp only [recoverArgs,newPtr1,BitVec.add_assoc,BitVec.reduceAdd];frame_perm

end Harness.Sha2.Sign16

import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Agreement
import Harness.Sha2.Sign24Jump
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
set_option maxHeartbeats 24000000 in
theorem recover (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (d : Info) (md ptr : BitVec 64) (bytes : List (BitVec 8))
    (a k off cap : Nat) (mask height : BitVec 64)
    (g : Forest.Good (recoverArgs s.sp d md ptr bytes a k) 24) (loc : Local d s.sp) (hf : off+9500 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21d1b8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = ptr)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ((signedForest d bytes a k).length))
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k)
    (x28 : s.readReg64 (.gpr 28#5) = md)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 bytes.length)
    (next : ∀ (t : State) (last : Nat), last ≤ off+9000 →
      t.pc = 0x21c0d4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = ptr →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (signedForest d bytes a k).length →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 28#5) = md →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 bytes.length →
      t.readReg64 (.gpr 20#5) = height →
      t.readReg64 (.gpr 23#5) = mask → KeepRegsV [21#5] s t →
      SepWP Harness.Text.textProg target t
      ((s.sp ↦₆₄ (s.sp + 464#64)) ∗
       ((s.sp + 24#64) ↦₆₄ mask) ∗
       ((s.sp + 248#64) ↦₆₄ height) ∗
       ((s.sp + 664#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 672#64) ↦₆₄ ptr) ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 ((signedForest d bytes a k).length)) ∗
       ((s.sp + 640#64) ↦ₛ (forestPK d bytes a k)) ∗
       (ptr ↦ₛ (signedForest d bytes a k)) ∗
       (md ↦ₛ bytes) ∗
       ((s.sp + 464#64) ↦₆₄ d.tree) ∗
       ((s.sp + 472#64) ↦₃₂ 0#32) ∗
       ((s.sp + 476#64) ↦₃₂ 3#32) ∗
       ((s.sp + 480#64) ↦₃₂ d.kp) ∗
       Vfy24.XEnv d.seed d.pk ∗
       Work s.sp ∗
       HeapAt last ∗
       memRegion (newPtr1 off) (last-off) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ mask) ∗
       ((s.sp + 248#64) ↦₆₄ height) ∗
       ((s.sp + 672#64) ↦₆₄ ptr) ∗
       memRegion s.sp 8 ∗
       ((s.sp + 664#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 ((signedForest d bytes a k).length)) ∗
       memRegion (s.sp + 640#64) 24 ∗
       (ptr ↦ₛ (signedForest d bytes a k)) ∗
       (md ↦ₛ bytes) ∗
       ((s.sp + 464#64) ↦₆₄ d.tree) ∗
       ((s.sp + 472#64) ↦₃₂ 0#32) ∗
       ((s.sp + 476#64) ↦₃₂ 3#32) ∗
       ((s.sp + 480#64) ↦₃₂ d.kp) ∗
       Vfy24.XEnv d.seed d.pk ∗
       Work s.sp ∗
       HeapAt off ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (issue s md ptr (BitVec.ofNat 64 bytes.length) a k (signedForest d bytes a k).length
    mask height g.am g.km (((s.sp + 664#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 ((signedForest d bytes a k).length)) ∗
       memRegion (s.sp + 640#64) 24 ∗
       (ptr ↦ₛ (signedForest d bytes a k)) ∗
       (md ↦ₛ bytes) ∗
       ((s.sp + 464#64) ↦₆₄ d.tree) ∗
       ((s.sp + 472#64) ↦₃₂ 0#32) ∗
       ((s.sp + 476#64) ↦₃₂ 3#32) ∗
       ((s.sp + 480#64) ↦₃₂ d.kp) ∗
       Vfy24.XEnv d.seed d.pk ∗
       Work s.sp ∗
       HeapAt off ∗ F) target post hpc hrun hal x20 x23 x26 x27 x28 x29 ?_)
  · frame_perm
  intro u up ur ua us u0 u1 u2 u3 u4 u5 u6 u7 u30 r25 r24 r26 r27 r28 r29 r20 r23 ku
  refine SepWP.weaken_pre ?_ (Vfy24.callForest hms hmc u (recoverArgs s.sp d md ptr bytes a k) off g hf
    (((s.sp + 24#64) ↦₆₄ mask) ∗
       ((s.sp + 248#64) ↦₆₄ height) ∗
       ((s.sp + 664#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 672#64) ↦₆₄ ptr) ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 ((signedForest d bytes a k).length)) ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 6800) (20480 - 6800) ∗ F) 0x21c0d4#64 target post up ur ua u30 u0 u1 u2 u3 u4 u5 u6
    (u7.trans loc.2.1.symm) ?_)
  · refine Entails.of_eq ?_
    rw [us,splitWork s.sp 6800 (by decide),show (20480:Nat)-6800=13680 from rfl]
    simp only [recoverArgs,BitVec.add_assoc,BitVec.reduceAdd]

    frame_perm
  intro t tp tr ta ts ct last budget
  refine Harness.Sha2.Sched.pre_eq ?_ (next t last budget tp tr ta (ts.trans us)
    (ct.2.2.2.2.2.2.1.trans r25) (ct.2.2.2.2.2.1.trans r24) (ct.2.2.2.2.2.2.2.1.trans r26) (ct.2.2.2.2.2.2.2.2.1.trans r27) (ct.2.2.2.2.2.2.2.2.2.1.trans r28) (ct.2.2.2.2.2.2.2.2.2.2.1.trans r29) (ct.2.1.trans r20) (ct.2.2.2.2.1.trans r23)
    (ku.trans (KeepRegsV.of_calleeSaved (by decide) ct)))
  rw [us,splitWork s.sp 6800 (by decide),show (20480:Nat)-6800=13680 from rfl]
  rw [show Fpk24.result (recoverArgs s.sp d md ptr bytes a k) = (forestPK d bytes a k) from rfl]
  simp only [recoverArgs,newPtr1,BitVec.add_assoc,BitVec.reduceAdd];frame_perm

end Harness.Sha2.Sign24

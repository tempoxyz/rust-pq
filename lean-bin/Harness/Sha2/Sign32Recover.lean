import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Agreement
import Harness.Sha2.Sign32Jump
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
set_option maxHeartbeats 24000000 in
theorem recover (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (d : Info) (md ptr : BitVec 64) (bytes : List (BitVec 8))
    (a k off cap : Nat) (leaf mask : BitVec 64)
    (g : Forest.Good (recoverArgs s.sp d md ptr bytes a k) 32) (loc : Local d s.sp) (hf : off+9500 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223e04#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ((signedForest d bytes a k).length))
    (x23 : s.readReg64 (.gpr 23#5) = ptr)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 bytes.length)
    (x29 : s.readReg64 (.gpr 29#5) = md)
    (next : ∀ (t : State) (last : Nat), last ≤ off+9000 →
      t.pc = 0x223338#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (signedForest d bytes a k).length →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 29#5) = md →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 bytes.length →
      t.readReg64 (.gpr 19#5) = leaf →
      t.readReg64 (.gpr 23#5) = mask → KeepRegsV [20#5, 21#5] s t →
      SepWP Harness.Text.textProg target t
      ((s.sp ↦₆₄ (s.sp + 344#64)) ∗
       ((s.sp + 24#64) ↦₆₄ leaf) ∗
       ((s.sp + 32#64) ↦₆₄ mask) ∗
       ((s.sp + 200#64) ↦₆₄ ptr) ∗
       ((s.sp + 528#64) ↦ₛ (forestPK d bytes a k)) ∗
       (ptr ↦ₛ (signedForest d bytes a k)) ∗
       (md ↦ₛ bytes) ∗
       ((s.sp + 344#64) ↦₆₄ d.tree) ∗
       ((s.sp + 352#64) ↦₃₂ 0#32) ∗
       ((s.sp + 356#64) ↦₃₂ 3#32) ∗
       ((s.sp + 360#64) ↦₃₂ d.kp) ∗
       Vfy32.XEnv d.seed d.pk ∗
       Work s.sp ∗
       HeapAt last ∗
       memRegion (newPtr1 off) (last-off) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ leaf) ∗
       ((s.sp + 32#64) ↦₆₄ mask) ∗
       ((s.sp + 536#64) ↦₆₄ ptr) ∗
       memRegion s.sp 8 ∗
       memRegion (s.sp + 200#64) 8 ∗
       ((s.sp + 528#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 ((signedForest d bytes a k).length)) ∗
       memRegion (s.sp + 552#64) 8 ∗
       (ptr ↦ₛ (signedForest d bytes a k)) ∗
       (md ↦ₛ bytes) ∗
       ((s.sp + 344#64) ↦₆₄ d.tree) ∗
       ((s.sp + 352#64) ↦₃₂ 0#32) ∗
       ((s.sp + 356#64) ↦₃₂ 3#32) ∗
       ((s.sp + 360#64) ↦₃₂ d.kp) ∗
       Vfy32.XEnv d.seed d.pk ∗
       Work s.sp ∗
       HeapAt off ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (issue s md ptr (BitVec.ofNat 64 bytes.length) a k (signedForest d bytes a k).length
    leaf mask g.am g.km (((s.sp + 528#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 ((signedForest d bytes a k).length)) ∗
       memRegion (s.sp + 552#64) 8 ∗
       (ptr ↦ₛ (signedForest d bytes a k)) ∗
       (md ↦ₛ bytes) ∗
       ((s.sp + 344#64) ↦₆₄ d.tree) ∗
       ((s.sp + 352#64) ↦₃₂ 0#32) ∗
       ((s.sp + 356#64) ↦₃₂ 3#32) ∗
       ((s.sp + 360#64) ↦₃₂ d.kp) ∗
       Vfy32.XEnv d.seed d.pk ∗
       Work s.sp ∗
       HeapAt off ∗ F) target post hpc hrun hal x22 x23 x26 x27 x28 x29 ?_)
  · frame_perm
  intro u up ur ua us u0 u1 u2 u3 u4 u5 u6 u7 u30 r22 r27 r26 r29 r28 r19 r23 ku
  refine SepWP.weaken_pre ?_ (Vfy32.callForest hms hmc u (recoverArgs s.sp d md ptr bytes a k) off g hf
    (((s.sp + 24#64) ↦₆₄ leaf) ∗
       ((s.sp + 32#64) ↦₆₄ mask) ∗
       ((s.sp + 200#64) ↦₆₄ ptr) ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 7088) (20480 - 7088) ∗ F) 0x223338#64 target post up ur ua u30 u0 u1 u2 u3 u4 u5 u6
    (u7.trans loc.2.1.symm) ?_)
  · refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 528#64) (BitVec.ofNat 64 cap)) ?_
    refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 536#64) ptr) ?_
    refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 544#64) (BitVec.ofNat 64 (signedForest d bytes a k).length)) ?_
    refine Entails.of_eq ?_
    rw [us,splitWork s.sp 7088 (by decide),show (20480:Nat)-7088=13392 from rfl]
    simp only [recoverArgs,BitVec.add_assoc,BitVec.reduceAdd]
    rw [memRegion_split' (b := (s.sp + 528#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 536#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 536#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 544#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 544#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 552#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro t tp tr ta ts ct last budget
  refine Harness.Sha2.Sched.pre_eq ?_ (next t last budget tp tr ta (ts.trans us)
    (ct.2.2.2.1.trans r22) (ct.2.2.2.2.2.2.2.2.1.trans r27) (ct.2.2.2.2.2.2.2.1.trans r26) (ct.2.2.2.2.2.2.2.2.2.2.1.trans r29) (ct.2.2.2.2.2.2.2.2.2.1.trans r28) (ct.1.trans r19) (ct.2.2.2.2.1.trans r23)
    (ku.trans (KeepRegsV.of_calleeSaved (by decide) ct)))
  rw [us,splitWork s.sp 7088 (by decide),show (20480:Nat)-7088=13392 from rfl]
  rw [show Fpk32.result (recoverArgs s.sp d md ptr bytes a k) = (forestPK d bytes a k) from rfl]
  simp only [recoverArgs,newPtr1,BitVec.add_assoc,BitVec.reduceAdd];frame_perm

end Harness.Sha2.Sign32

import Harness.Sha2.Thash32Code
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Kg32Specs
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.Thash32Neon
import Harness.Sha2.Thash32Frame
import Harness.Sha2.Thash32Grow
import Harness.Sha2.Thash32Hash
import Harness.Sha2.Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Thash32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 9800000 in
theorem body (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (out seed a mp : BitVec 64)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (st : List (BitVec 64)) (msg : List (BitVec 8)) (off : Nat)
    (hst : st.length = 8) (hl : 22 < msg.length) (hf : off+msg.length+2092 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21687c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (lr : s.readReg64 .lr = 0x228194#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 8#64))
    (x1 : s.readReg64 (.gpr 1#5) = 0#64)
    (x2 : s.readReg64 (.gpr 2#5) = 22#64)
    (x3 : s.readReg64 (.gpr 3#5) = 1#64)
    (x4 : s.readReg64 (.gpr 4#5) = 1#64)
    (x19 : s.readReg64 (.gpr 19#5) = out)
    (x20 : s.readReg64 (.gpr 20#5) = seed)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 msg.length)
    (x22 : s.readReg64 (.gpr 22#5) = mp)
    (x23 : s.readReg64 (.gpr 23#5) = a)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 layer)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 w3)
    (x26 : s.readReg64 (.gpr 26#5) = tree)
    (next : ∀ t : State, t.pc = 0x228350#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      KeepRegs [27#5,28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 8#64) ↦₆₄ BitVec.ofNat 64 (22+msg.length)) ∗
       ((s.sp + 16#64) ↦₆₄ (newPtr1 (off+22))) ∗
       ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (22+msg.length)) ∗
       memRegion (s.sp + 32#64) 64 ∗
       stackFrameAt s.sp 1648 ∗
       ((newPtr1 off) ↦ₛ adc layer tree typ kp w2 w3) ∗
       ((newPtr1 (off+22)) ↦ₛ (adc layer tree typ kp w2 w3 ++ msg)) ∗
       SF.HeapPost (off+22+(22+msg.length)) ∗
       (out ↦ₛ (SF.sha512From st 128 (adc layer tree typ kp w2 w3 ++ msg)).take 32) ∗
       (seed ↦ₛ C512.enc64 st) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
       (mp ↦ₛ msg) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 8#64) ↦₆₄ 0#64) ∗
       ((s.sp + 16#64) ↦₆₄ 1#64) ∗
       ((s.sp + 24#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 32#64) 64 ∗
       stackFrameAt s.sp 1648 ∗
       HeapAt off ∗
       (seed ↦ₛ C512.enc64 st) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
       (mp ↦ₛ msg) ∗
       memRegion out 32 ∗ F) post := by
  have hac := adc_length layer tree typ kp w2 w3
  have len : (adc layer tree typ kp w2 w3 ++ msg).length = 22+msg.length := by rw [List.length_append,hac]
  rw [show stackFrameAt s.sp 1648 = _ from stackFrameAt_split s.sp 112 1536]
  refine Harness.Sha2.Sched.pre_eq ?_ (Buf.fresh hmc s (s.sp+8#64) 22 off (by decide) (by omega)
    (((s.sp + 24#64) ↦₆₄ 0#64) ∗
       (seed ↦ₛ C512.enc64 st) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
       (mp ↦ₛ msg) ∗
       memRegion out 32 ∗
       memRegion (s.sp + 32#64) 64 ∗
       stackFrameAt (s.sp - 112#64) 1536 ∗
       F) 0x228194#64 target post hpc hrun hal lr x0 x1 x2 x3 x4 ?_)
  · simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro u up ur ua us cu
  have ku : KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s u := KeepRegs.of_calleeSaved (by decide) cu
  refine Harness.Sha2.Sched.pre_eq ?_ (serialize u a (newPtr1 off) layer tree typ kp w2 w3 msg.length hl (by omega)
    ((mp ↦ₛ msg) ∗
       memRegion out 32 ∗
       (seed ↦ₛ C512.enc64 st) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 32#64) 64 ∗
       stackFrameAt s.sp 112 ∗
       stackFrameAt (s.sp - 112#64) 1536 ∗
       HeapAt (off+22) ∗
       F) target post up ur ua
    ((ku.1 23#5 (by decide)).trans x23) ((ku.1 25#5 (by decide)).trans x25) ((ku.1 26#5 (by decide)).trans x26) ((ku.1 24#5 (by decide)).trans x24) ((ku.1 21#5 (by decide)).trans x21) ?_)
  · rw [us]
    simp only [BitVec.add_assoc, BitVec.reduceAdd];frame_perm
  intro v vp vr va vs _ v24 kv
  have vs0 := vs.trans us
  have kv0 := (KeepRegs.mono (rs' := [19#5, 20#5, 21#5, 22#5, 27#5, 28#5]) (by decide) ku).trans kv
  refine Harness.Sha2.Sched.pre_eq ?_ (append hmc v mp (adc layer tree typ kp w2 w3) msg off hac hl (by omega)
    (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
     (seed ↦ₛ C512.enc64 st) ∗
     (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
     memRegion out 32 ∗
     memRegion (s.sp + 32#64) 64 ∗
     stackFrameAt (s.sp - 112#64) 1536 ∗
     F) target post vp vr va
    ((kv0.1 21#5 (by decide)).trans x21) ((kv0.1 22#5 (by decide)).trans x22) v24 ?_)
  · rw [us,vs0];frame_perm
  intro r rp rr ra rs r23 r24 kr
  have rs0 := rs.trans vs0
  have kr0 := kv0.trans kr
  refine Harness.Sha2.Sched.pre_eq ?_ (hash hms hmc r out seed (newPtr1 (off+22)) st (adc layer tree typ kp w2 w3 ++ msg) msg.length (off+22+(22+msg.length)) hst
    len (by omega) (by omega)
    (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
       (mp ↦ₛ msg) ∗
       ((newPtr1 off) ↦ₛ adc layer tree typ kp w2 w3) ∗
       ((s.sp + 8#64) ↦₆₄ BitVec.ofNat 64 (22+msg.length)) ∗
       ((s.sp + 16#64) ↦₆₄ (newPtr1 (off+22))) ∗
       F) target post rp rr ra ((kr0.1 19#5 (by decide)).trans x19) ((kr0.1 20#5 (by decide)).trans x20) ((kr0.1 21#5 (by decide)).trans x21) r23 r24 ?_)
  · rw [vs0,rs0,show stackFrameAt s.sp 1648 = _ from stackFrameAt_split s.sp 112 1536];frame_perm
  intro t tp tr ta ts kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans rs0) ((KeepRegs.mono (rs' := [27#5, 28#5]) (by decide) kr0).trans kt))
  rw [rs0];frame_perm

end Harness.Sha2.Thash32

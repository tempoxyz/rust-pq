import Harness.Sha2.Fors32Code
import Harness.Sha2.FBatch32Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors32Pad
import Harness.Sha2.Fors32Extract
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors32
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32 Harness.Sha2.FBatch32
arm64_proof_prelude

theorem stackPart (sp : BitVec 64) (z : Nat) (hz : z < 32) :
    stackFrameAt sp (size z) = stackFrameAt sp 1376 ∗ stackFrameAt (sp - BitVec.ofNat 64 1376) (size z - 1376) := by
  have e : size z = 1376 + (size z - 1376) := by unfold size; omega
  conv => lhs; rw [e]
  exact stackFrameAt_split sp 1376 _ (by unfold size;omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem collapse (s0 s : State) (d : Info) (out : BitVec 64) (i z : Nat)
    (f : Fits i (z+1)) (hz : z+1 < 32) (hms : MemsetOk) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224ae4#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Hold s d out i (z+1)) (hk : KeepRegs [27#5, 28#5] s0 s)
    (next : ∀ t : State, t.pc = 0x224db8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      (t.readReg64 .lr = s0.readReg64 .lr ∧ CalleeSavedPreserved s0 t) → SepWP Harness.Text.textProg target t
      (Saved s.sp s0 ∗
       d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗ ThashVals16.Tab2 ∗
       stackFrameAt s.sp (size z) ∗
       (out ↦ₛ node d (z+1) i) ∗
       memRegion s.sp 224 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Saved s.sp s0 ∗
       ((s.sp + 54#64) ↦ₛ node d z (2*i)) ∗
       ((s.sp + 86#64) ↦ₛ node d z (2*i+1)) ∗
       memRegion s.sp 32 ∗
       memRegion (s.sp + 32#64) 22 ∗
       memRegion (s.sp + 118#64) 42 ∗
       memRegion (s.sp + 160#64) 64 ∗
       memRegion out 32 ∗
       d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗ ThashVals16.Tab2 ∗
       stackFrameAt s.sp (size z) ∗ F) post := by
  have len := pairBlk_length _ _ _ (adc_length 0#32 d.tree 3#32 d.kp (BitVec.ofNat 32 (z+1)) (BitVec.ofNat 32 i)) (node_len d z (2*i)) (node_len d z (2*i+1))
  rw [stackPart s.sp z (by omega)]
  refine Harness.Sha2.Sched.pre_eq ?_ (pad s d out i z f hz hms
    ((d.skp ↦ₛ d.sk) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 1376) (size z - 1376) ∗
       memRegion out 32 ∗
       memRegion s.sp 32 ∗
       Saved s.sp s0 ∗
       memRegion (s.sp + 160#64) 64 ∗
       stackFrameAt s.sp 1376 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗ F) target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us u0 u1 u2 u3 u4 u22 u30 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (SF.call_c512 (C512.c512_ok hms hmc) u (s.sp + 160#64) d.seed (s.sp + 32#64)
    (seedSt512 d.pk) (pairBlk (adc 0#32 d.tree 3#32 d.kp (BitVec.ofNat 32 (z+1)) (BitVec.ofNat 32 i)) (node d z (2*i)) (node d z (2*i+1))) 0 (by omega) (by omega) (seedSt512_length _)
    ((d.skp ↦ₛ d.sk) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 1376) (size z - 1376) ∗
       d.A ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       memRegion out 32 ∗
       memRegion s.sp 32 ∗
       Saved s.sp s0 ∗ F) _ target post up ur ua u30 u0 u1 u2 (by rw [len];exact u3) u4 ?_)
  · rw [us];frame_perm
  intro v vp vr va vs cv
  have vsp := vs.trans us
  refine SepWP.weaken_pre ?_ (finish s0 v out (Spec.SHA512.compress (seedSt512 d.pk) (pairBlk (adc 0#32 d.tree 3#32 d.kp (BitVec.ofNat 32 (z+1)) (BitVec.ofNat 32 i)) (node d z (2*i)) (node d z (2*i+1)))) (SF.compress_length _ _)
    (memRegion (s.sp + 32#64) 128 ∗
       d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗ ThashVals16.Tab2 ∗
       stackFrameAt s.sp (size z) ∗ F) target post vp vr va (cv.2.2.2.1.trans u22)
    (hk.trans (ku.trans (KeepRegs.of_calleeSaved (by decide) cv))) ?_)
  · rw [vsp,us,List.drop_zero,List.take_of_length_le (by omega : (pairBlk (adc 0#32 d.tree 3#32 d.kp (BitVec.ofNat 32 (z+1)) (BitVec.ofNat 32 i)) (node d z (2*i)) (node d z (2*i+1))).length ≤ 128),stackPart s.sp z (by omega)]
    refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 32#64)) len) ?_
    exact Entails.of_eq (by frame_perm)
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans vsp) ct)
  rw [vsp,memRegion_split' (b := s.sp) (N := 224) (n := 32) (k := 192)
      (b' := (s.sp + 32#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 192) (n := 128) (k := 64)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [node,parent,truncH,Info.addr,adc]
  frame_perm

end Harness.Sha2.Fors32

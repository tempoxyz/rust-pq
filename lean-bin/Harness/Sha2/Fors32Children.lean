import Harness.Sha2.Fors32Code
import Harness.Sha2.FBatch32Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors32Sites
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors32
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32 Harness.Sha2.FBatch32
arm64_proof_prelude

/- The two children occupy different slices of the current stack frame.
The second invocation returns the whole first slice unchanged. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem children (z : Nat) (ih : subroutine_ok Harness.Text.textProg 0x224a70#64 (forsSpec z))
    (s : State) (d : Info) (out : BitVec 64) (i : Nat) (g : Valid d 32) (f : Fits i (z+1)) (hz : z+1 < 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224a94#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : d.Reg out i (z+1) s)
    (next : ∀ t : State, t.pc = 0x224ae4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Hold t d out i (z+1) → KeepRegs [27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 54#64) ↦ₛ node d z (2*i)) ∗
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
       stackFrameAt s.sp (size z) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗ ThashVals16.Tab2 ∗
       stackFrameAt s.sp (size z) ∗
       memRegion out 32 ∗
       memRegion s.sp 224 ∗ F) post := by
  refine leftSite s d out i z f hz _ target post hpc hrun hal r ?_
  intro u up ur ua us ul ru hu ku
  refine Harness.Sha2.Sched.pre_eq ?_ (call_fors z ih u d (u.sp + 54#64) (2*i) g f.children.1 (by omega)
    (memRegion s.sp 32 ∗
       memRegion (s.sp + 32#64) 22 ∗
       memRegion (s.sp + 118#64) 42 ∗
       memRegion (s.sp + 160#64) 64 ∗
       memRegion out 32 ∗ memRegion (s.sp + 86#64) 32 ∗ F) _ target post up ur ua ul ru ?_)
  · rw [us,memRegion_split' (b := s.sp) (N := 224) (n := 32) (k := 192)
      (b' := (s.sp + 32#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 192) (n := 22) (k := 170)
      (b' := (s.sp + 54#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 54#64)) (N := 170) (n := 32) (k := 138)
      (b' := (s.sp + 86#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 86#64)) (N := 138) (n := 32) (k := 106)
      (b' := (s.sp + 118#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 118#64)) (N := 106) (n := 42) (k := 64)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
  intro v vp vr va vs cv
  refine rightSite v d out i z f hz _ target post vp vr va (holdPass hu vs cv) ?_
  intro w wp wr wa ws wl rw' hw kw
  refine Harness.Sha2.Sched.pre_eq ?_ (call_fors z ih w d (w.sp + 86#64) (2*i+1) g f.children.2 (by omega)
    (memRegion s.sp 32 ∗
       memRegion (s.sp + 32#64) 22 ∗
       memRegion (s.sp + 118#64) 42 ∗
       memRegion (s.sp + 160#64) 64 ∗
       memRegion out 32 ∗ ((s.sp + 54#64) ↦ₛ node d z (2*i)) ∗ F) _ target post wp wr wa wl rw' ?_)
  · rw [ws,vs,us];frame_perm
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans (ws.trans (vs.trans us))) (holdPass hw ts ct)
    (ku.trans ((KeepRegs.of_calleeSaved (by decide) cv).trans (kw.trans (KeepRegs.of_calleeSaved (by decide) ct)))))
  rw [ws,vs,us]
  frame_perm

end Harness.Sha2.Fors32

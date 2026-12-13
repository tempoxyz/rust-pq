import Harness.Sha2.Fors16Code
import Harness.Sha2.FBatch16Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors16Sites
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors16
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16 Harness.Sha2.FBatch16
arm64_proof_prelude

/- The two children occupy different slices of the current stack frame.
The second invocation returns the whole first slice unchanged. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem children (z : Nat) (ih : subroutine_ok Harness.Text.textProg 0x216904#64 (forsSpec z))
    (s : State) (d : Info) (out : BitVec 64) (i : Nat) (g : Valid d 16) (f : Fits i (z+1)) (hz : z+1 < 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216924#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : d.Reg out i (z+1) s)
    (next : ∀ t : State, t.pc = 0x216970#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Hold t d out i (z+1) → KeepRegs [25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      ((s.sp ↦ₛ node d z (2*i)) ∗
       ((s.sp + 16#64) ↦ₛ node d z (2*i+1)) ∗
       memRegion (s.sp + 32#64) 28 ∗
       memRegion (s.sp + 60#64) 4 ∗
       memRegion out 16 ∗
       d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗ Kg16.PairLen ∗
       stackFrameAt s.sp (size z) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗ Kg16.PairLen ∗
       stackFrameAt s.sp (size z) ∗
       memRegion out 16 ∗
       memRegion s.sp 64 ∗ F) post := by
  refine leftSite s d out i z f hz _ target post hpc hrun hal r ?_
  intro u up ur ua us ul ru hu ku
  refine Harness.Sha2.Sched.pre_eq ?_ (call_fors z ih u d u.sp (2*i) g f.children.1 (by omega)
    (memRegion (s.sp + 32#64) 28 ∗
       memRegion (s.sp + 60#64) 4 ∗
       memRegion out 16 ∗ memRegion (s.sp + 16#64) 16 ∗ F) _ target post up ur ua ul ru ?_)
  · rw [us,memRegion_split' (b := s.sp) (N := 64) (n := 16) (k := 48)
      (b' := (s.sp + 16#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 16#64)) (N := 48) (n := 16) (k := 32)
      (b' := (s.sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 32) (n := 28) (k := 4)
      (b' := (s.sp + 60#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
  intro v vp vr va vs cv
  refine rightSite v d out i z f hz _ target post vp vr va (holdPass hu vs cv) ?_
  intro w wp wr wa ws wl rw' hw kw
  refine Harness.Sha2.Sched.pre_eq ?_ (call_fors z ih w d (w.sp + 16#64) (2*i+1) g f.children.2 (by omega)
    (memRegion (s.sp + 32#64) 28 ∗
       memRegion (s.sp + 60#64) 4 ∗
       memRegion out 16 ∗ (s.sp ↦ₛ node d z (2*i)) ∗ F) _ target post wp wr wa wl rw' ?_)
  · rw [ws,vs,us];frame_perm
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans (ws.trans (vs.trans us))) (holdPass hw ts ct)
    (ku.trans ((KeepRegs.of_calleeSaved (by decide) cv).trans (kw.trans (KeepRegs.of_calleeSaved (by decide) ct)))))
  rw [ws,vs,us]
  frame_perm

end Harness.Sha2.Fors16

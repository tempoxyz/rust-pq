import Harness.Sha2.Fors16Code
import Harness.Sha2.FBatch16Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors16Pair
import Harness.Sha2.Fors16Extract
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors16
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16 Harness.Sha2.FBatch16
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem collapse (s0 s : State) (d : Info) (out : BitVec 64) (i z : Nat)
    (hz : z+1 < 32) (hms : MemsetOk) (_hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216970#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Hold s d out i (z+1)) (hk : KeepRegs [25#5, 26#5, 27#5, 28#5] s0 s)
    (next : ∀ t : State, t.pc = 0x2169b4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      (t.readReg64 .lr = s0.readReg64 .lr ∧ CalleeSavedPreserved s0 t) → SepWP Harness.Text.textProg target t
      (Saved s.sp s0 ∗
       d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗ Kg16.PairLen ∗
       stackFrameAt s.sp (size z) ∗
       (out ↦ₛ node d (z+1) i) ∗
       memRegion s.sp 64 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Saved s.sp s0 ∗
       (s.sp ↦ₛ node d z (2*i)) ∗
       ((s.sp + 16#64) ↦ₛ node d z (2*i+1)) ∗
       memRegion (s.sp + 32#64) 28 ∗
       memRegion (s.sp + 60#64) 4 ∗
       memRegion out 16 ∗
       d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗ Kg16.PairLen ∗
       stackFrameAt s.sp (size z) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (hashChildren s d out i z hz hms
    (Saved s.sp s0 ∗ F) target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ku
  refine Harness.Sha2.Sched.pre_eq ?_ (reload s0 u
    (d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗ Kg16.PairLen ∗
       stackFrameAt s.sp (size z) ∗
       (out ↦ₛ node d (z+1) i) ∗
       memRegion s.sp 64 ∗ F) target post up ur ua (hk.trans ku) ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) ct)
  rw [us]

theorem exit (s0 s : State) (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2169b4#64) (hrun : s.status = .Running) (_hal : s.spAligned = true) (hsp : s.sp = (s0.sp - 128#64))
    (h : s.readReg64 .lr = s0.readReg64 .lr ∧ CalleeSavedPreserved s0 s)
    (next : ∀ t : State, t.pc = s0.readReg64 .lr → t.status = .Running → t.sp = s0.sp →
      CalleeSavedPreserved s0 t → post t F) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s F post := by
  have hcode := fors16_hasCode
  obtain ⟨hlr,cs⟩ := h
  wp_sym_steps 2
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm,hrun]) ?_
  refine next _ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · simp [wp_norm]
  · simpa only [CalleeSavedPreserved,wp_norm] using cs

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem recurse (z : Nat) (ih : subroutine_ok Harness.Text.textProg 0x216904#64 (forsSpec z)) (high : 7 ≤ z) (hms : MemsetOk) (hmc : MemcpyOk) : Body (z+1) := by
  intro s0 d out i g f hz post hp hr ha r next
  rw [ite_eq_right (by omega : ¬ z+1 < 8)] at hp
  rw [stepSize s0.sp z hz high]
  refine Harness.Sha2.Sched.pre_eq ?_ (start s0 d out i (z+1)
    (d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗ Kg16.PairLen ∗
       stackFrameAt (s0.sp - 128#64) (size z) ∗
       memRegion out 16 ∗
       memRegion (s0.sp - 128#64) 64) _ post hp hr ha r ?_)
  · frame_perm
  intro s sp sr sa ss rs ks
  refine Harness.Sha2.Sched.pre_eq ?_ (children z ih s d out i g f hz
    (Saved s.sp s0) _ post sp sr sa rs ?_)
  · rw [ss];frame_perm
  intro u up ur ua us ru ku
  refine Harness.Sha2.Sched.pre_eq ?_ (collapse s0 u d out i z hz hms hmc
    emp _ post up ur ua ru (ks.trans ku) ?_)
  · rw [us,sepConj_emp];frame_perm
  intro t tp tr ta ts ct
  refine SepWP.weaken_pre ?_ (exit s0 t _ post tp tr ta (ts.trans (us.trans ss)) ct next)
  rw [us,ss,sepConj_emp,stepSize s0.sp z hz high]
  refine Entails.trans (sepConj_mono_left (freeSaved _ _)) ?_
  exact Entails.of_eq (by frame_perm)

/-- The linked routine selects the batched implementation for heights
through seven. Above that threshold both recursive calls use the induction
hypothesis, including the right child's nonzero index. -/
theorem fors16_ok (hms : MemsetOk) (hmc : MemcpyOk) :
    ∀ z, subroutine_ok Harness.Text.textProg 0x216904#64 (forsSpec z) := by
  intro z
  induction z with
  | zero => exact body_ok 0 (small _ (by decide) hms hmc)
  | succ z ih =>
    apply body_ok
    by_cases h : z+1 < 8
    · exact small _ h hms hmc
    exact recurse z ih (by omega) hms hmc

end Harness.Sha2.Fors16

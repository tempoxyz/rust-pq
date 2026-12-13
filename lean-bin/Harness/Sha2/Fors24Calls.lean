import Harness.Sha2.Fors24Code
import Harness.Sha2.FBatch24Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors24Frame
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors24
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24 Harness.Sha2.FBatch24
arm64_proof_prelude

theorem call_fors (z : Nat) (h : subroutine_ok Harness.Text.textProg 0x21dd08#64 (forsSpec z))
    (s : State) (d : Info) (out : BitVec 64) (i : Nat) (g : Valid d 24) (f : Fits i z) (hz : z < 32)
    (F : SepProp) (lr target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21dd08#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (ret : s.readReg64 .lr = lr) (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = lr → t.status = .Running → t.spAligned = true →
      t.sp = s.sp → CalleeSavedPreserved s t →
      SepWP Harness.Text.textProg target t
      (d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗ ThashVals16.Tab2 ∗
       stackFrameAt s.sp (size z) ∗
       (out ↦ₛ node d z i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗ ThashVals16.Tab2 ∗
       stackFrameAt s.sp (size z) ∗
       memRegion out 24 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (d,out,i)) (F := F) hpc hrun hal ret ?_ ?_ ?_ ?_
  · intro R hm
    simp only [forsSpec]
    rw [sepConj_assoc,satisfies_pure_sepConj]
    exact ⟨⟨r,g,f,hz⟩,by simpa only [sepConj_assoc] using hm⟩
  · intro R' t _ h
    simp only [forsSpec,satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code t _ h
    simp only [forsSpec,satisfies_pure_sepConj] at h
    exact h.1
  intro t tp tr ts ct
  have ta : t.spAligned = true := by unfold State.spAligned at *; rw [ts]; exact hal
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ct)
  simp only [forsSpec,sepConj_assoc]

theorem body_ok (z : Nat) (b : Body z) : subroutine_ok Harness.Text.textProg 0x21dd08#64 (forsSpec z) := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨d,out,i⟩ R s p r hm a
  simp only [forsSpec] at hm
  rw [sepConj_assoc,satisfies_pure_sepConj] at hm
  obtain ⟨⟨reg,g,f,hz⟩,mem⟩ := hm
  refine ⟨_,mem,enterLevel s z hz _ _ _ p r a reg.2.2.2.1 ?_⟩
  intro u up ur ua us allR cv
  have ru : d.Reg out i z u := by simpa only [Info.Reg,allR] using reg
  rw [← allR .lr]
  refine Harness.Sha2.Sched.pre_eq ?_ (b u d out i g f hz _ up ur ua ru ?_)
  · rw [us]
  intro t _ _ ts ct
  refine ⟨?_,ts.trans us,?_⟩
  · simp only [forsSpec,us]
    exact fun h => h
  · simpa only [CalleeSavedPreserved,allR,cv] using ct

/-- The conditional dispatch is a tail branch: no recursive frame
has been allocated and the original return address is retained. -/
theorem small (z : Nat) (hz : z < 8) (hms : MemsetOk) (hmc : MemcpyOk) : Body z := by
  intro s d out i g f h post hpc hrun hal r next
  rw [ite_eq_left hz] at hpc
  have e : size z = 14688 := by unfold size;omega
  have hcode := fors24_hasCode
  wp_sym_steps 1
  refine SepWP.call_subroutine_frame (fBatch24_ok hms hmc) (x := (d,out,i,z))
    (F := ThashVals16.Tab2) (by simp [wp_norm]) (by simp [wp_norm,hrun])
    (by unfold State.spAligned at *;simpa [wp_norm] using hal)
    (ret_pc := s.readReg64 .lr) (by simp [wp_norm]) ?_ ?_ ?_ ?_
  · intro R hm
    simp only [fBatch24Spec]
    rw [sepConj_assoc,satisfies_pure_sepConj]
    refine ⟨⟨by simpa only [Info.Reg,wp_norm] using r, g,f,by omega⟩,?_⟩
    refine Satisfies.mono (Entails.of_eq ?_) hm
    simp only [State.sp_setPC,e]
    try frame_perm
  · intro R' t _ h
    simp only [fBatch24Spec,satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code t _ h
    simp only [fBatch24Spec,satisfies_pure_sepConj] at h
    exact h.1
  intro t tp tr ts ct
  simp only [wp_norm] at ts ct
  refine SepWP.done tp tr ?_
  refine cast (congrArg (post t) ?_) (next t tp tr ts ct)
  simp only [fBatch24Spec,State.sp_setPC,e]
  try frame_perm

end Harness.Sha2.Fors24

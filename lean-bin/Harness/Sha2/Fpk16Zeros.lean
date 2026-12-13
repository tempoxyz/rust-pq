import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Vectors
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem zeroArgs (s : State) (d : Args) (dp : BitVec 64) (z512 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217404#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1))
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x234500#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x217420#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 544#64) →
      t.readReg64 (.gpr 1#5) = 0#64 →
      t.readReg64 (.gpr 2#5) = 2240#64 →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1) →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 552#64) ↦₆₄ dp) ∗
       ((s.sp + 512#64) ↦₆₄ dp) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 552#64) ↦₆₄ dp) ∗
       ((s.sp + 512#64) ↦₆₄ z512) ∗ F) post := by
  have hcode := fpk16_hasCode
  wp_sym_steps 7
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm,x26]
  · simp only [wp_norm,x28]
  · simp only [wp_norm,x19]
  · simp only [wp_norm,x29]
  · simp [wp_norm]

set_option maxHeartbeats 14000000 in
theorem zeroData (s : State) (d : Args) (hms : MemsetOk) (dp : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217404#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1))
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x217420#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1) →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 512#64) ↦₆₄ dp) ∗
       ((s.sp + 544#64) ↦ₛ List.replicate 2240 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 512#64) 8 ∗
       memRegion (s.sp + 544#64) 8 ∗
       ((s.sp + 552#64) ↦₆₄ dp) ∗
       memRegion (s.sp + 560#64) 2224 ∗ F) post := by
  simp only [memRegion_eight (s.sp + 512#64), sepExists_sepConj_left]
  refine SepWP.exists_elim fun z512 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (zeroArgs s d dp z512
    (memRegion (s.sp + 544#64) 8 ∗
       memRegion (s.sp + 560#64) 2224 ∗
       F)
    target post hpc hrun hal x26 x28 x19 x29 ?_)
  · frame_perm
  intro u up ur ua us ul u0 u1 u2 u26 u28 u19 u29 cu
  refine SepWP.weaken_pre ?_ (call_memset hms u (s.sp + 544#64) 0#8 2240 (by decide) (((s.sp + 512#64) ↦₆₄ dp) ∗
       F)
    0x217420#64 target post up ur ua ul u0 (by simp [wp_norm,u1]) u2 ?_)
  · rw [memRegion_split' (b := (s.sp + 544#64)) (N := 2240) (n := 8) (k := 2232)
      (b' := (s.sp + 552#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 552#64)) (N := 2232) (n := 8) (k := 2224)
      (b' := (s.sp + 560#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 552#64) dp) ?_
    exact Entails.of_eq (by frame_perm)
  intro t tp tr ta ts ct _
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · exact (ct.2.2.2.2.2.2.2.1).trans u26
  · exact (ct.2.2.2.2.2.2.2.2.2.1).trans u28
  · exact (ct.1).trans u19
  · exact (ct.2.2.2.2.2.2.2.2.2.2.1).trans u29
  · exact (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2.trans cu

set_option maxHeartbeats 16000000 in
theorem zeroBound0 (s : State) (d : Args) (hms : MemsetOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217420#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1))
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x217430#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1) →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 2784#64) ↦ₛ List.replicate 140 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 2784#64) 140 ∗ F) post := by
  have hcode := fpk16_hasCode
  wp_sym_steps 4
  refine call_memset hms _ (s.sp + 2784#64) 0#8 140 (by decide) F 0x217430#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  refine next t tp tr ta (by simp only [wp_norm,ts]) ?_ ?_ ?_ ?_ ?_
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.1,x26]
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.2.2.1,x28]
  · simp only [wp_norm,ct.1,x19]
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.2.2.2.1,x29]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

set_option maxHeartbeats 16000000 in
theorem zeroBound1 (s : State) (d : Args) (hms : MemsetOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217430#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1))
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x217440#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1) →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 2924#64) ↦ₛ List.replicate 140 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 2924#64) 140 ∗ F) post := by
  have hcode := fpk16_hasCode
  wp_sym_steps 4
  refine call_memset hms _ (s.sp + 2924#64) 0#8 140 (by decide) F 0x217440#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  refine next t tp tr ta (by simp only [wp_norm,ts]) ?_ ?_ ?_ ?_ ?_
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.1,x26]
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.2.2.1,x28]
  · simp only [wp_norm,ct.1,x19]
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.2.2.2.1,x29]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

set_option maxHeartbeats 16000000 in
theorem zeros (s : State) (d : Args) (hms : MemsetOk) (dp : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217404#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1))
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x217440#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1) →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 512#64) ↦₆₄ dp) ∗
       ((s.sp + 544#64) ↦ₛ List.replicate 2240 0#8) ∗
       ((s.sp + 2784#64) ↦ₛ List.replicate 140 0#8) ∗
       ((s.sp + 2924#64) ↦ₛ List.replicate 140 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 512#64) 8 ∗
       memRegion (s.sp + 544#64) 8 ∗
       ((s.sp + 552#64) ↦₆₄ dp) ∗
       memRegion (s.sp + 560#64) 2224 ∗
       memRegion (s.sp + 2784#64) 140 ∗
       memRegion (s.sp + 2924#64) 140 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (zeroData s d hms dp (memRegion (s.sp + 2784#64) 140 ∗
       memRegion (s.sp + 2924#64) 140 ∗
       F)
    target post hpc hrun hal x26 x28 x19 x29 ?_)
  · frame_perm
  intro u up ur ua us u26 u28 u19 u29 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (zeroBound0 u d hms (((s.sp + 512#64) ↦₆₄ dp) ∗
       ((s.sp + 544#64) ↦ₛ List.replicate 2240 0#8) ∗
       memRegion (s.sp + 2924#64) 140 ∗
       F)
    target post up ur ua u26 u28 u19 u29 ?_)
  · rw [us];frame_perm
  intro v vp vr va vs v26 v28 v19 v29 cv
  refine Harness.Sha2.Sched.pre_eq ?_ (zeroBound1 v d hms (((s.sp + 512#64) ↦₆₄ dp) ∗
       ((s.sp + 544#64) ↦ₛ List.replicate 2240 0#8) ∗
       ((s.sp + 2784#64) ↦ₛ List.replicate 140 0#8) ∗
       F)
    target post vp vr va v26 v28 v19 v29 ?_)
  · rw [vs,us];frame_perm
  intro t tp tr ta ts t26 t28 t19 t29 ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans (vs.trans us)) t26 t28 t19 t29 (ct.trans (cv.trans cu)))
  rw [vs,us];frame_perm

end Harness.Sha2.Fpk16

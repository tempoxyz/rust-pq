import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Vectors
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem zeroArgs (s : State) (d : Args) (dp : BitVec 64) (z16 z232 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e824#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x24 : s.readReg64 (.gpr 24#5) = d.ctx)
    (next : ∀ t : State, t.pc = 0x234500#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21e844#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 240#64) →
      t.readReg64 (.gpr 1#5) = 0#64 →
      t.readReg64 (.gpr 2#5) = 2240#64 →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 248#64) ↦₆₄ dp) ∗
       ((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 232#64) ↦₆₄ dp) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 248#64) ↦₆₄ dp) ∗
       ((s.sp + 16#64) ↦₆₄ z16) ∗
       ((s.sp + 232#64) ↦₆₄ z232) ∗ F) post := by
  have hcode := fpk24_hasCode
  wp_sym_steps 8
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm,x25]
  · simp only [wp_norm,x28]
  · simp [wp_norm]

set_option maxHeartbeats 14000000 in
theorem zeroData (s : State) (d : Args) (hms : MemsetOk) (dp : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e824#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x24 : s.readReg64 (.gpr 24#5) = d.ctx)
    (next : ∀ t : State, t.pc = 0x21e844#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 232#64) ↦₆₄ dp) ∗
       ((s.sp + 240#64) ↦ₛ List.replicate 2240 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       ((s.sp + 248#64) ↦₆₄ dp) ∗
       memRegion (s.sp + 256#64) 2224 ∗ F) post := by
  simp only [memRegion_eight (s.sp + 16#64), memRegion_eight (s.sp + 232#64), sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z232 => ?_
  refine SepWP.exists_elim fun z16 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (zeroArgs s d dp z16 z232
    (memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 256#64) 2224 ∗
       F)
    target post hpc hrun hal x25 x28 x24 ?_)
  · frame_perm
  intro u up ur ua us ul u0 u1 u2 u25 u28 cu
  refine SepWP.weaken_pre ?_ (call_memset hms u (s.sp + 240#64) 0#8 2240 (by decide) (((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 232#64) ↦₆₄ dp) ∗
       F)
    0x21e844#64 target post up ur ua ul u0 (by simp [wp_norm,u1]) u2 ?_)
  · rw [memRegion_split' (b := (s.sp + 240#64)) (N := 2240) (n := 8) (k := 2232)
      (b' := (s.sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 248#64)) (N := 2232) (n := 8) (k := 2224)
      (b' := (s.sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 248#64) dp) ?_
    exact Entails.of_eq (by frame_perm)
  intro t tp tr ta ts ct _
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) ?_ ?_ ?_)
  · frame_perm
  · exact (ct.2.2.2.2.2.2.1).trans u25
  · exact (ct.2.2.2.2.2.2.2.2.2.1).trans u28
  · exact (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2.trans cu

set_option maxHeartbeats 16000000 in
theorem zeroBound0 (s : State) (d : Args) (hms : MemsetOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e844#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x21e854#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 2480#64) ↦ₛ List.replicate 140 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 2480#64) 140 ∗ F) post := by
  have hcode := fpk24_hasCode
  wp_sym_steps 4
  refine call_memset hms _ (s.sp + 2480#64) 0#8 140 (by decide) F 0x21e854#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  refine next t tp tr ta (by simp only [wp_norm,ts]) ?_ ?_ ?_
  · simp only [wp_norm,ct.2.2.2.2.2.2.1,x25]
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.2.2.1,x28]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

set_option maxHeartbeats 16000000 in
theorem zeroBound1 (s : State) (d : Args) (hms : MemsetOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e854#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x21e864#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 2620#64) ↦ₛ List.replicate 140 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 2620#64) 140 ∗ F) post := by
  have hcode := fpk24_hasCode
  wp_sym_steps 4
  refine call_memset hms _ (s.sp + 2620#64) 0#8 140 (by decide) F 0x21e864#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  refine next t tp tr ta (by simp only [wp_norm,ts]) ?_ ?_ ?_
  · simp only [wp_norm,ct.2.2.2.2.2.2.1,x25]
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.2.2.1,x28]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

set_option maxHeartbeats 16000000 in
theorem zeros (s : State) (d : Args) (hms : MemsetOk) (dp : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e824#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x24 : s.readReg64 (.gpr 24#5) = d.ctx)
    (next : ∀ t : State, t.pc = 0x21e864#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 232#64) ↦₆₄ dp) ∗
       ((s.sp + 240#64) ↦ₛ List.replicate 2240 0#8) ∗
       ((s.sp + 2480#64) ↦ₛ List.replicate 140 0#8) ∗
       ((s.sp + 2620#64) ↦ₛ List.replicate 140 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       ((s.sp + 248#64) ↦₆₄ dp) ∗
       memRegion (s.sp + 256#64) 2224 ∗
       memRegion (s.sp + 2480#64) 140 ∗
       memRegion (s.sp + 2620#64) 140 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (zeroData s d hms dp (memRegion (s.sp + 2480#64) 140 ∗
       memRegion (s.sp + 2620#64) 140 ∗
       F)
    target post hpc hrun hal x25 x28 x24 ?_)
  · frame_perm
  intro u up ur ua us u25 u28 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (zeroBound0 u d hms (((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 232#64) ↦₆₄ dp) ∗
       ((s.sp + 240#64) ↦ₛ List.replicate 2240 0#8) ∗
       memRegion (s.sp + 2620#64) 140 ∗
       F)
    target post up ur ua u25 u28 ?_)
  · rw [us];frame_perm
  intro v vp vr va vs v25 v28 cv
  refine Harness.Sha2.Sched.pre_eq ?_ (zeroBound1 v d hms (((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 232#64) ↦₆₄ dp) ∗
       ((s.sp + 240#64) ↦ₛ List.replicate 2240 0#8) ∗
       ((s.sp + 2480#64) ↦ₛ List.replicate 140 0#8) ∗
       F)
    target post vp vr va v25 v28 ?_)
  · rw [vs,us];frame_perm
  intro t tp tr ta ts t25 t28 ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans (vs.trans us)) t25 t28 (ct.trans (cv.trans cu)))
  rw [vs,us];frame_perm

end Harness.Sha2.Fpk24

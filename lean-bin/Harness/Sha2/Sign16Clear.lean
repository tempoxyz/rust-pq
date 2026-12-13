import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Memsets
import Harness.Sha2.Kg16Specs
import Harness.Sha2.SkBlocks16Pro
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem clearBlocks (hms : MemsetOk) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2145e4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 4848#64))
    (x24 : s.readReg64 (.gpr 24#5) = (s.sp + 4848#64))
    (next : ∀ t : State, t.pc = 0x214a18#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      KeepRegs SkBlocks16.KR s t → SepWP Harness.Text.textProg target t
      (SkBlocks16.Z (s.sp + 4848#64) 67 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 4848#64) 4288 ∗ F) post := by
  have hcode := sign16_hasCode
  rw [memRegion_split' (b := (s.sp + 4848#64)) (N := 4288) (n := 8) (k := 4280)
      (b' := (s.sp + 4856#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4856#64)) (N := 4280) (n := 8) (k := 4272)
      (b' := (s.sp + 4864#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4864#64)) (N := 4272) (n := 8) (k := 4264)
      (b' := (s.sp + 4872#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4872#64)) (N := 4264) (n := 8) (k := 4256)
      (b' := (s.sp + 4880#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4880#64)) (N := 4256) (n := 8) (k := 4248)
      (b' := (s.sp + 4888#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4888#64)) (N := 4248) (n := 8) (k := 4240)
      (b' := (s.sp + 4896#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4896#64)) (N := 4240) (n := 8) (k := 4232)
      (b' := (s.sp + 4904#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4904#64)) (N := 4232) (n := 8) (k := 4224)
      (b' := (s.sp + 4912#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z4904 => ?_
  refine SepWP.exists_elim fun z4896 => ?_
  refine SepWP.exists_elim fun z4888 => ?_
  refine SepWP.exists_elim fun z4880 => ?_
  refine SepWP.exists_elim fun z4872 => ?_
  refine SepWP.exists_elim fun z4864 => ?_
  refine SepWP.exists_elim fun z4856 => ?_
  refine SepWP.exists_elim fun z4848 => ?_
  wp_sym_steps 7
  refine Harness.Sha2.Sched.pre_eq ?_ (SkBlocks16.ms_gen hms _ (s.sp + 4848#64) 1 (by decide) F
    0x214600#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · change SkBlocks16.Z (s.sp + 4848#64) 1 ∗ F = _
    rw [SkBlocks16.Z,show 64*1=64 from rfl,SkBlocks16.zeros64]
    simp only [BitVec.add_assoc,BitVec.reduceAdd,Nat.reduceSub,sepConj_assoc]
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua us cu
  have ks : u.sp = s.sp := by simpa only [wp_norm] using us
  have cg := KeepRegs.of_calleeSaved (rs := SkBlocks16.KR) (by decide) cu
  have ku : KeepRegs SkBlocks16.KR s u := by
    refine ⟨fun r h => ?_,?_,?_⟩
    · rw [cg.1 r h]
      simp only [SkBlocks16.KR,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · rw [cg.2.1];simp [wp_norm]
    · rw [cg.2.2];simp [wp_norm]
  refine slots hms u (s.sp + 4848#64) F target post up ur ua ((ku.1 24#5 (by decide)).trans x24) ?_
  intro t tp tr ta ts kt
  exact next t tp tr ta (ts.trans ks) (ku.trans kt)

end Harness.Sha2.Sign16

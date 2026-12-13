import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

set_option maxHeartbeats 18000000 in
theorem probe (s : State) (d : Info) (out : BitVec 64) (i z : Nat)
    (w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w3312 w7408 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a6f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = 0x21a71c#64 → t.status = .Running → t.spAligned = true →
      t.sp = (s.sp - 11600#64) → d.Reg out i z t → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
       ((s.sp - 8288#64) ↦₆₄ 0#64) ∗
       ((s.sp - 4192#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Saved s.sp w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 ∗
       ((s.sp - 8288#64) ↦₆₄ w3312) ∗
       ((s.sp - 4192#64) ↦₆₄ w7408) ∗ F) post := by
  have hcode := fBatch16_hasCode
  simp only [Saved,sepConj_assoc] at next ⊢
  wp_sym_steps 11
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simp only [wp_norm];exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simpa only [Info.Reg,wp_norm] using r
  · simp [wp_norm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 14000000 in
theorem enter (s : State) (d : Info) (out : BitVec 64) (i z : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a6f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = 0x21a71c#64 → t.status = .Running → t.spAligned = true →
      t.sp = (s.sp - 11600#64) → d.Reg out i z t → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
       memRegion (s.sp - 11600#64) 11504 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (stackFrameAt s.sp 96 ∗
       memRegion (s.sp - 11600#64) 11504 ∗ F) post := by
  rw [stackFrameAt_eq_exists_pointsToWords64 s.sp 12,sepExists_sepConj_left]
  refine SepWP.exists_elim fun ws => ?_
  rw [sepConj_assoc]
  refine SepWP.pure_elim fun hw => ?_
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rfl⟩ : ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, ws = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] := by
    match ws,hw with
    | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11],_ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,rfl⟩
  rw [show s.sp - BitVec.ofNat 64 (8 * 12) = s.sp - 96#64 from rfl,
    Harness.Shake.Xmss16.saved_words]
  rw [memRegion_split' (b := (s.sp - 11600#64)) (N := 11504) (n := 3312) (k := 8192)
      (b' := ((s.sp - 11600#64) + 3312#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s.sp - 11600#64) + 3312#64)) (N := 8192) (n := 8) (k := 8184)
      (b' := ((s.sp - 11600#64) + 3320#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 11600#64) + 3320#64)) (N := 8184) (n := 4088) (k := 4096)
      (b' := ((s.sp - 11600#64) + 7408#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 11600#64) + 7408#64)) (N := 4096) (n := 8) (k := 4088)
      (b' := ((s.sp - 11600#64) + 7416#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  have eq3312 : (s.sp - 11600#64) + 3312#64 = s.sp - 8288#64 := by bv_omega
  have eq7408 : (s.sp - 11600#64) + 7408#64 = s.sp - 4192#64 := by bv_omega
  rw [eq3312, eq7408]
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun w7408 => ?_
  refine SepWP.exists_elim fun w3312 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (probe s d out i z a11 a10 a9 a8 a7 a6 a5 a4 a3 a2 a0 a1 w3312 w7408
    (memRegion (s.sp - 11600#64) 3312 ∗
       memRegion ((s.sp - 11600#64) + 3320#64) 4088 ∗
       memRegion ((s.sp - 11600#64) + 7416#64) 4088 ∗ F)
    target post hpc hrun hal r ?_)
  · frame_perm
  intro t tp tr ta ts rt ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts rt ct)
  rw [memRegion_split' (b := (s.sp - 11600#64)) (N := 11504) (n := 3312) (k := 8192)
      (b' := ((s.sp - 11600#64) + 3312#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s.sp - 11600#64) + 3312#64)) (N := 8192) (n := 8) (k := 8184)
      (b' := ((s.sp - 11600#64) + 3320#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 11600#64) + 3320#64)) (N := 8184) (n := 4088) (k := 4096)
      (b' := ((s.sp - 11600#64) + 7408#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 11600#64) + 7408#64)) (N := 4096) (n := 8) (k := 4088)
      (b' := ((s.sp - 11600#64) + 7416#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    eq3312, eq7408]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp - 8288#64) 0#64) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp - 4192#64) 0#64) ?_
  exact Entails.of_eq (by simp only [wp_norm];frame_perm)

end Harness.Sha2.FBatch16

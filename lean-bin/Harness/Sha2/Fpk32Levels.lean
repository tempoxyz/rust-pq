import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Height
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk32Wide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem pathLevel (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (j : Nat)
    (g : Good d 32) (hj : j < d.a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2250e8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Height s d j)
    (next : ∀ t : State, t.pc = (if (j+1)=d.a then 0x2256cc#64 else 0x2250e8#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Height t d (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (PathFixed s.sp d ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 48#64) ↦₆₄ prefixWord d) ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       row s.sp d (j+1) 0 d.k ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (PathFixed s.sp d ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 48#64) ↦₆₄ prefixWord d) ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       row s.sp d j 0 d.k ∗ F) post := by
  have hk := g.kp
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z184 => ?_
  refine SepWP.exists_elim fun z176 => ?_
  refine SepWP.exists_elim fun z168 => ?_
  refine C512.pre_eq ?_ (startLevel s d j z168 z176 z184 g hj (PathFixed s.sp d ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       row s.sp d j 0 d.k ∗
       F)
    target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine C512.pre_eq ?_ (across d hms hmc j g hj d.k 0 u
    (((s.sp + 48#64) ↦₆₄ prefixWord d) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       F) target post (by omega) ?_ ur ua ru ?_)
  · rw [us,Level];frame_perm
  · rw [ite_eq_right (by omega : 0 ≠ d.k)];exact up
  intro v vp vr va vs rv cv
  refine C512.pre_eq ?_ (testLevel v d j g hj
    (Level s.sp d j ∗
       row s.sp d (j+1) 0 d.k ∗
       ((s.sp + 48#64) ↦₆₄ prefixWord d) ∗
       F) target post vp vr va rv ?_)
  · rw [vs,us];frame_perm
  intro t tp tr ta ts rt ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans (vs.trans us)) rt (ct.trans (cv.trans cu)))
  rw [vs,us,Level]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 168#64) (secondWord d (BitVec.ofNat 32 (j+1)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 176#64) (hiHeight (BitVec.ofNat 32 (j+1)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 184#64) (BitVec.ofNat 64 (j+1))) ?_
  exact Entails.of_eq (by frame_perm)

theorem levels (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (g : Good d 32) (m : Nat) :
    ∀ (j : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    j+m = d.a → s.pc = (if j=d.a then 0x2256cc#64 else 0x2250e8#64) → s.status = .Running → s.spAligned = true → Height s d j →
    (∀ t : State, t.pc = 0x224e90#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (PathFixed s.sp d ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 48#64) ↦₆₄ prefixWord d) ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       row s.sp d d.a 0 d.k ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (PathFixed s.sp d ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 48#64) ↦₆₄ prefixWord d) ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       row s.sp d j 0 d.k ∗ F) post := by
  induction m with
  | zero =>
    intro j s F target post h hp hr ha r next
    rw [Nat.add_zero] at h
    subst j
    simp only [ite_true] at hp
    have hcode := fpk32_hasCode
    wp_sym_steps 1
    exact next _ (by simp [wp_norm]) (by simp [wp_norm,hr])
      (by unfold State.spAligned at *;simpa [wp_norm] using ha) (by simp [wp_norm]) (by simp only [wp_norm];exact r.2.2.2.2.2) (by simp [wp_norm])
  | succ m ih =>
    intro j s F target post h hp hr ha r next
    have hj : j < d.a := by omega
    rw [ite_eq_right (by omega : j ≠ d.a)] at hp
    refine pathLevel s d hms hmc j g hj F target post hp hr ha r ?_
    intro u up ur ua us ru cu
    refine C512.pre_eq ?_ (ih (j+1) u F target post (by omega) up ur ua ru ?_)
    · rw [us]
    · rw [us]
      intro t tp tr ta ts t28 ct
      exact next t tp tr ta ts t28 (ct.trans cu)

end Harness.Sha2.Fpk32

import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Lookup
import Harness.Sha2.Fpk32Rows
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

def PathFixed (p : BitVec 64) (d : Args) : SepProp :=
  Spilled p d ∗
       ((p + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((p + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((p + 192#64) ↦₆₄ d.sigp) ∗
       ((p + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       (d.sigp ↦ₛ d.sig) ∗
       memRegion (p + 240#64) 4 ∗
       memRegion (p + 3888#64) 640 ∗
       memRegion (p + 4528#64) 640 ∗
       memRegion (p + 208#64) 8 ∗
       memRegion (p + 216#64) 8 ∗
       memRegion (p + 224#64) 8 ∗
       memRegion (p + 232#64) 8 ∗
       ((p + 64#64) ↦₆₄ firstWord d)

def Level (p : BitVec 64) (d : Args) (j : Nat) : SepProp :=
  PathFixed p d ∗
  ((p + 168#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((p + 176#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (j+1))) ∗
       ((p + 184#64) ↦₆₄ BitVec.ofNat 64 (j+1))

set_option maxHeartbeats 18000000 in
theorem pathStep (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (i j : Nat)
    (g : Good d 32) (hi : i < d.k) (hj : j < d.a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22510c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Rise s d i j)
    (next : ∀ t : State, t.pc = (if i+1 = d.k then 0x2256c0#64 else 0x22510c#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Rise t d (i+1) j → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Level s.sp d j ∗
       laneAt s.sp d (j+1) i ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Level s.sp d j ∗
       laneAt s.sp d j i ∗ F) post := by
  have b := auth_range d i j g hi hj (Nat.le_refl 32)
  have ha : (auth d i j).length = 32 := by
    simp only [auth,ProofLib.ByteSlice.slice,List.length_take,List.length_drop];omega
  have ht := atIndex_bound d i j g hi
  have focus := pointsToBytes_focus d.sigp d.sig (d.start 32 i + 32 + 32*j) 32 b
  simp only [Level,PathFixed,sepConj_assoc] at next ⊢
  rw [memRegion_eight (s.sp + 232#64)]
  simp only [sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z => ?_
  refine C512.pre_eq ?_ (lookup s d i j z g hi hj
    (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + 64#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 168#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 176#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (j+1))) ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       (d.sigp ↦ₛ d.sig) ∗
       laneAt s.sp d j i ∗
       F)
    target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine C512.pre_eq ?_ (process u d hms hmc (s.sp + 2768#64 + BitVec.ofNat 64 (32*i)) (d.sigp + BitVec.ofNat 64 (d.start 32 i + 32 + 32*j)) i j (atIndex d i j)
    (auth d i j) (atNode d i j) g hi (by omega) ha (atNode_len ..) (by rw [us])
    (((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       (d.sigp ↦ₛ d.sig.take (d.start 32 i + 32 + 32*j)) ∗
       ((d.sigp + BitVec.ofNat 64 ((d.start 32 i + 32 + 32*j)+32)) ↦ₛ d.sig.drop ((d.start 32 i + 32 + 32*j)+32)) ∗
       F) target post up ur ua ru ?_)
  · rw [us,laneAt,focus]
    unfold auth
    frame_perm
  intro t tp tr ta ts rt ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu))
  rw [us,laneAt,nextNode,nextIndex,focus]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 232#64) (BitVec.ofNat 64 i)) ?_
  unfold auth
  exact Entails.of_eq (by frame_perm)

/-- Follow the real inner tree loop, preserving the unprocessed suffix. -/
theorem across (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (j : Nat) (g : Good d 32) (hj : j < d.a) (m : Nat) :
    ∀ (i : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    i + m = d.k → s.pc = (if i = d.k then 0x2256c0#64 else 0x22510c#64) → s.status = .Running → s.spAligned = true →
    Rise s d i j →
    (∀ t : State, t.pc = 0x2256c0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Rise t d d.k j → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Level s.sp d j ∗
       row s.sp d (j+1) i m ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (Level s.sp d j ∗
       row s.sp d j i m ∗ F) post := by
  induction m with
  | zero =>
    intro i s F target post h hp hr ha r next
    rw [Nat.add_zero] at h
    subst i
    simp only [ite_true] at hp
    exact next s hp hr ha rfl r rfl
  | succ m ih =>
    intro i s F target post h hp hr ha r next
    have hi : i < d.k := by omega
    rw [ite_eq_right (by omega : i ≠ d.k)] at hp
    rw [row]
    refine C512.pre_eq ?_ (pathStep s d hms hmc i j g hi hj
      (row s.sp d j (i+1) m ∗ F) target post hp hr ha r ?_)
    · rw [sepConj_assoc]
    intro u up ur ua us ru cu
    refine C512.pre_eq ?_ (ih (i+1) u (laneAt s.sp d (j+1) i ∗ F)
      target post (by omega) up ur ua ru ?_)
    · rw [us];frame_perm
    · rw [us]
      intro t tp tr ta ts rt ct
      refine C512.pre_eq ?_ (next t tp tr ta ts rt (ct.trans cu))
      rw [row]; ac_rfl

end Harness.Sha2.Fpk32

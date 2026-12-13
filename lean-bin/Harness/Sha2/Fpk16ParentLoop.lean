import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentLane
import Harness.Sha2.Fpk16ParentMatrix
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


namespace Path

theorem stripeInc (s : State) (d : Args) (j i : Nat) (g : Good d 16) (hj : j < d.a) (hi : i < d.k) :
    ((s.sp + 544#64) ↦ₛ stripe d j (i+1)) =
      ((s.sp + 544#64) ↦ₛ stripe d j i) ∗ ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) ↦ₛ msg d j i) := by
  have hl := stripeLen g hj i (by omega)
  unfold stripe at hl ⊢
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,pointsToBytes_append,hl]

set_option maxHeartbeats 20000000 in
theorem prepare (d : Args) (g : Good d 16) (j : Nat) (hj : j < d.a)
    (hmc : MemcpyOk) (left : Nat) :
    ∀ (i : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    i + left = d.k → s.pc = (if i = d.k then 0x216f30#64 else 0x216dc8#64) → s.status = .Running → s.spAligned = true →
    BitVec.truncate 64 (s.readVReg128 8#5) = rev64 d.tree → Lane s d j i →
    (∀ t : State, t.pc = 0x216f30#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Lane t d j d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Pad s.sp d j ∗
       (d.sigp ↦ₛ d.sig) ∗
       group s.sp d j (j+1) 0 d.k ∗
       ((s.sp + 544#64) ↦ₛ stripe d j d.k) ∗
       memRegion (s.sp + 544#64 + BitVec.ofNat 64 (64*d.k)) (2240-64*d.k) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (Pad s.sp d j ∗
       (d.sigp ↦ₛ d.sig) ∗
       group s.sp d j (j+1) 0 i ∗
       group s.sp d j j i left ∗
       ((s.sp + 544#64) ↦ₛ stripe d j i) ∗
       memRegion (s.sp + 544#64 + BitVec.ofNat 64 (64*i)) (2240-64*i) ∗ F) post := by
  induction left with
  | zero =>
    intro i s F target post h hl hr ha _ r next
    rw [Nat.add_zero] at h
    subst i
    simp only [ite_true] at hl
    simp only [group,emp_sepConj]
    exact next s hl hr ha rfl r rfl
  | succ left ih =>
    intro i s F target post h hl hr ha tree r next
    have hi : i < d.k := by omega
    have hk := g.km
    rw [ite_eq_right (by omega : i ≠ d.k)] at hl
    rw [group,cell,memRegion_split' (b := (s.sp + 544#64 + BitVec.ofNat 64 (64*i))) (n := 64)
      (k := 2240-64*(i+1)) (b' := (s.sp + 544#64 + BitVec.ofNat 64 (64*(i+1)))) (by omega) (by
        rw [BitVec.add_assoc (s.sp+544#64), ← BitVec.ofNat_add];congr 2) (by omega)]
    refine Harness.Sha2.Sched.pre_eq ?_ (one s d hmc j i g hj hi
      (((s.sp + 544#64) ↦ₛ stripe d j i) ∗
       memRegion (s.sp + 544#64 + BitVec.ofNat 64 (64*(i+1))) (2240-64*(i+1)) ∗
       group s.sp d j (j+1) 0 i ∗
       group s.sp d j j (i+1) left ∗
       F) target post hl hr ha tree r ?_)
    · frame_perm
    intro u up ur ua us ru cu
    have tv := (Chain16.d8_keep cu).trans tree
    refine Harness.Sha2.Sched.pre_eq ?_ (ih (i+1) u F target post (by omega) up ur ua tv ru ?_)
    · rw [us,snoc,Nat.zero_add,cell,stripeInc s d j i g hj hi]
      ac_rfl
    · rw [us]
      intro t tp tr ta ts rt ct
      exact next t tp tr ta ts rt (ct.trans cu)

set_option maxHeartbeats 26000000 in
theorem prepareAll (s : State) (d : Args) (hmc : MemcpyOk) (j : Nat)
    (g : Good d 16) (hj : j < d.a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216dc8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (tree : BitVec.truncate 64 (s.readVReg128 8#5) = rev64 d.tree) (r : Lane s d j 0)
    (next : ∀ t : State, t.pc = 0x216f30#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Lane t d j d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Pad s.sp d j ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 544#64) ↦ₛ stripe d j d.k) ∗
       memRegion (s.sp + 544#64 + BitVec.ofNat 64 (64*d.k)) (2240-64*d.k) ∗
       memRegion (s.sp + 3064#64) 560 ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (lanes d (j+1) 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (lanes d (j+1) 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Pad s.sp d j ∗
       (d.sigp ↦ₛ d.sig) ∗
       memRegion (s.sp + 544#64) 2240 ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗
       (((s.sp + 3064#64) ↦ₛ tier d j d.k) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (lanes d j 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (lanes d j 1))) ∗ F) post := by
  have hk := g.km
  have hp := g.kp
  rw [matrix]
  refine Harness.Sha2.Sched.pre_eq ?_ (prepare d g j hj hmc d.k 0 s
    (zeroTail s.sp d ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗
       F) target post (by omega) ?_ hrun hal tree r ?_)
  · simp only [group,emp_sepConj,show stripe d j 0 = [] from rfl,pointsToBytes_nil,Nat.mul_zero,
      Nat.sub_zero,BitVec.add_zero] <;> ac_rfl
  · rw [ite_eq_right (by omega : 0 ≠ d.k)];exact hpc
  intro t tp tr ta ts rt ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts rt ct)
  refine Entails.trans (Entails.of_eq (Q := (((s.sp + 3064#64) ↦ₛ tier d j d.k) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (lanes d (j+1) 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (lanes d (j+1) 1))) ∗
    (Pad s.sp d j ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 544#64) ↦ₛ stripe d j d.k) ∗
       memRegion (s.sp + 544#64 + BitVec.ofNat 64 (64*d.k)) (2240-64*d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗
       F)) ?_) ?_
  · rw [matrix];ac_rfl
  rw [show 16*(35-d.k) = 560-16*d.k by omega,show (s.sp + BitVec.ofNat 64 (3064+16*d.k)) =
    (s.sp+3064#64)+BitVec.ofNat 64 (16*d.k) by rw [BitVec.add_assoc,← BitVec.ofNat_add]]
  refine Mgf.ent2 (by sep_focus) (Buf.release (s.sp+3064#64) (tier d j d.k) (16*d.k)
    560 (tier_length ..) (by omega) (by decide)) ?_
  exact Entails.of_eq (by frame_perm)

end Path

end Harness.Sha2.Fpk16

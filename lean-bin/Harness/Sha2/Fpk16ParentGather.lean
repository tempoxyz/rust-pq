import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentChoice
import Harness.Sha2.Fpk16ParentFirst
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

/- Assemble only the k requested payloads, respecting every early exit. -/
set_option maxHeartbeats 8000000 in
theorem collect (d : Args) (j : Nat) (g : Good d 16) (hj : j < d.a) (hmc : MemcpyOk) (left : Nat) :
    ∀ (i : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    0 < i → i + left = d.k → s.pc = (if i = d.k then stop i else pcOf i) →
    s.status = .Running → s.spAligned = true → Pull s d j i →
    (∀ t : State, t.pc = stop d.k → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Pull t d j d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 544#64) ↦ₛ processed d j) ∗
       ((s.sp + 3064#64) ↦ₛ tier d (j+1) d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 544#64) ↦ₛ processed d j) ∗
       ((s.sp + 3064#64) ↦ₛ tier d (j+1) i) ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*i)) (16*(35-i)) ∗ F) post := by
  induction left with
  | zero =>
    intro i s F target post _ hl hp hr ha r next
    rw [Nat.add_zero] at hl
    subst i
    simp only [ite_true] at hp
    exact next s hp hr ha rfl r rfl
  | succ left ih =>
    intro i s F target post h0 hl hp hr ha r next
    have hi : i < d.k := by omega
    have h35 := Nat.lt_of_lt_of_le hi g.km
    rw [ite_eq_right (by omega : i ≠ d.k)] at hp
    rw [splitLeaves _ _ h35, payload _ _ _ _ g hj hi]
    obtain ⟨R,eq⟩ := tableFocus s.sp 34 i h0 (by omega)
    rw [eq,Entry]
    refine Harness.Sha2.Sched.pre_eq ?_ (stepCopy i h0 h35 d j g hi hmc s
      (((s.sp + 3064#64) ↦ₛ tier d (j+1) i) ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*(i+1))) (16*(35-(i+1))) ∗
       ((s.sp + 544#64) ↦ₛ (processed d j).take (64*i+22)) ∗
       (((s.sp + 544#64) + BitVec.ofNat 64 (64*i+22+16)) ↦ₛ (processed d j).drop (64*i+22+16)) ∗
       R ∗
       F) target post hp hr ha r ?_)
    · frame_perm
    intro u up ur ua us ru cu
    refine Harness.Sha2.Sched.pre_eq ?_ (ih (i+1) u F target post (by omega) (by omega) up ur ua ru ?_)
    · rw [us,appendParent,payload _ _ _ _ g hj hi,eq,Entry];frame_perm
    · rw [us]
      intro t tp tr ta ts rt ct
      exact next t tp tr ta ts rt (ct.trans cu)

set_option maxHeartbeats 16000000 in
theorem gatherCore (s : State) (d : Args) (hmc : MemcpyOk) (j : Nat)
    (g : Good d 16) (hj : j < d.a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216f54#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = (s.sp + 2784#64))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16*(d.a+1)))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (64*d.k))
    (x27 : s.readReg64 (.gpr 27#5) = (s.sp + 544#64))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = stop d.k → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Pull t d j d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 544#64) ↦ₛ processed d j) ∗
       ((s.sp + 3064#64) ↦ₛ tier d (j+1) d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 544#64) ↦ₛ processed d j) ∗
       memRegion (s.sp + 3064#64) 560 ∗ F) post := by
  have hk := g.kp
  rw [memRegion_split' (b := (s.sp + 3064#64)) (n := 16) (k := 544)
    (b' := (s.sp + 3080#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  have el := payload s.sp d j 0 g hj (by omega)
  rw [el]
  refine Harness.Sha2.Sched.pre_eq ?_ (firstMove s d j (atNode d 0 (j+1)) (atNode_len ..) g
    (memRegion (s.sp + 3080#64) 544 ∗
       ((s.sp + 544#64) ↦ₛ (processed d j).take (64*0+22)) ∗
       (((s.sp + 544#64) + BitVec.ofNat 64 (64*0+22+16)) ↦ₛ (processed d j).drop (64*0+22+16)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       TableAt s.sp 34 ∗
       F) target post hpc hrun hal x21 x24 x25 x27 x28 ?_)
  · frame_perm
  intro v vp vr va vs rv cv
  refine Harness.Sha2.Sched.pre_eq ?_ (collect d j g hj hmc (d.k-1) 1 v F target post
    (by decide) (by omega) ?_ vr va rv ?_)
  · rw [vs,el]
    have e1 : tier d (j+1) 1 = atNode d 0 (j+1) := by simp [tier,List.range_one]
    rw [e1]
    simp only [Nat.reduceMul,Nat.reduceSub,Nat.reduceAdd]
    ac_rfl
  · rw [ite_eq_right (by omega : 1 ≠ d.k)]
    exact vp
  · rw [vs]
    intro t tp tr ta ts rt ct
    exact next t tp tr ta ts rt (ct.trans cv)

end Path

end Harness.Sha2.Fpk16

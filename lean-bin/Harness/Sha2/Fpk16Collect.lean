import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Moves
import Harness.Sha2.Fpk16Pick
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

/- Assemble only the k requested payloads, respecting every early exit. -/
set_option maxHeartbeats 8000000 in
theorem collect (d : Args) (g : Good d 16) (hmc : MemcpyOk) (left : Nat) :
    ∀ (i : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    0 < i → i + left = d.k → s.pc = (if i = d.k then gStop i else gSite i) →
    s.status = .Running → s.spAligned = true → Pull s d i →
    (∀ t : State, t.pc = gStop d.k → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Pull t d d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 544#64) ↦ₛ output d) ∗
       ((s.sp + 3064#64) ↦ₛ leaves d d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 544#64) ↦ₛ output d) ∗
       ((s.sp + 3064#64) ↦ₛ leaves d i) ∗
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
    rw [splitLeaves _ _ h35, payload _ _ _ hi]
    obtain ⟨R,eq⟩ := tableFocus s.sp 34 i h0 (by omega)
    rw [eq,Entry]
    refine Harness.Sha2.Sched.pre_eq ?_ (oneMove i h0 h35 d g hi hmc s
      (((s.sp + 3064#64) ↦ₛ leaves d i) ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*(i+1))) (16*(35-(i+1))) ∗
       ((s.sp + 544#64) ↦ₛ (output d).take (64*i+22)) ∗
       (((s.sp + 544#64) + BitVec.ofNat 64 (64*i+22+16)) ↦ₛ (output d).drop (64*i+22+16)) ∗
       R ∗
       F) target post hp hr ha r ?_)
    · frame_perm
    intro u up ur ua us ru cu
    refine Harness.Sha2.Sched.pre_eq ?_ (ih (i+1) u F target post (by omega) (by omega) up ur ua ru ?_)
    · rw [us,appendLeaf,payload _ _ _ hi,eq,Entry];frame_perm
    · rw [us]
      intro t tp tr ta ts rt ct
      exact next t tp tr ta ts rt (ct.trans cu)

end Harness.Sha2.Fpk16

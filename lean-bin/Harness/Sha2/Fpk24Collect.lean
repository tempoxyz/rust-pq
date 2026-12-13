import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Moves
import Harness.Sha2.Fpk24Pick
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

/- Assemble only the k requested payloads, respecting every early exit. -/
set_option maxHeartbeats 8000000 in
theorem collect (d : Args) (g : Good d 24) (hmc : MemcpyOk) (left : Nat) :
    ∀ (i : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    0 < i → i + left = d.k → s.pc = (if i = d.k then 0x21e0d0#64 else gSite i) →
    s.status = .Running → s.spAligned = true → Pull s d →
    (∀ t : State, t.pc = 0x21e0d0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Pull t d → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 240#64) ↦ₛ output d) ∗
       ((s.sp + 2760#64) ↦ₛ leaves d d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (2760+24*d.k)) (24*(35-d.k)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 240#64) ↦ₛ output d) ∗
       ((s.sp + 2760#64) ↦ₛ leaves d i) ∗
       memRegion (s.sp + BitVec.ofNat 64 (2760+24*i)) (24*(35-i)) ∗ F) post := by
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

    refine Harness.Sha2.Sched.pre_eq ?_ (oneMove i h0 h35 d g hi hmc s
      (((s.sp + 2760#64) ↦ₛ leaves d i) ∗
       memRegion (s.sp + BitVec.ofNat 64 (2760+24*(i+1))) (24*(35-(i+1))) ∗
       ((s.sp + 240#64) ↦ₛ (output d).take (64*i+22)) ∗
       (((s.sp + 240#64) + BitVec.ofNat 64 (64*i+22+24)) ↦ₛ (output d).drop (64*i+22+24)) ∗
       F) target post hp hr ha r ?_)
    · frame_perm
    intro u up ur ua us ru cu
    refine Harness.Sha2.Sched.pre_eq ?_ (ih (i+1) u F target post (by omega) (by omega) up ur ua ru ?_)
    · rw [us,appendLeaf,payload _ _ _ hi];frame_perm
    · rw [us]
      intro t tp tr ta ts rt ct
      exact next t tp tr ta ts rt (ct.trans cu)

end Harness.Sha2.Fpk24

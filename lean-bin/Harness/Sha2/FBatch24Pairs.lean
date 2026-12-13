import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch24Two
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 8000000 in
theorem pairs (d : Info) (k : Nat) :
    ∀ (p : BitVec 64) (i : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    k ≤ 64 → s.pc = (if k = 0 then 0x2228c0#64 else 0x2228b0#64) → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 8#5) = p + 73#64 →
      s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (2*k) →
      s.readReg64 (.gpr 19#5) = 3#64 →
    (∀ t : State, t.pc = 0x2228c0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 24#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ rows (stage d 3#32) i (2*k)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ rows (stage d 6#32) i (2*k)) ∗ F) post := by
  induction k with
  | zero =>
    intro p i s F target post _ hp hr ha _ _ _ next
    have empty (f : Nat → List (BitVec 8)) : rows f i (2*0) = [] := rfl
    rw [empty] at next ⊢
    exact next s hp hr ha rfl ⟨fun _ _ => rfl,trivial,rfl⟩
  | succ k ih =>
    intro p i s F target post hk hp hr ha x8 x9 xt next
    rw [ite_eq_right (by omega : k+1 ≠ 0)] at hp
    rw [Nat.mul_succ,typedPair] at next ⊢
    refine Harness.Sha2.Sched.pre_eq ?_ (two s p k (by omega)
      (unchanged p d i ∗ unchanged (p+64#64) d (i+1) ∗
       ((p+128#64) ↦ₛ rows (stage d 6#32) (i+2) (2*k)) ∗ F) target post hp hr ha x8 x9 xt ?_)
    · simp only [sepConj_assoc];rfl
    intro u up ur ua us u8 u9 cu
    refine Harness.Sha2.Sched.pre_eq ?_ (ih (p+128#64) (i+2) u
      (((p+9#64) ↦₈ 3#8) ∗ ((p+73#64) ↦₈ 3#8) ∗ unchanged p d i ∗
        unchanged (p+64#64) d (i+1) ∗ F)
      target post (by omega) up ur ua u8 u9 ((cu.1 19#5 (by decide)).trans xt) ?_)
    · frame_perm
    intro t tp tr ta ts ct
    refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) (cu.trans ct))
    rw [show (3#32).extractLsb' 0 8 = 3#8 from rfl]
    ac_rfl

theorem leavePairs (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2228c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x2228dc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 24#5, 28#5] s t →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := fBatch24_hasCode
  wp_sym_steps 1
  refine next _ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨fun r h => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.FBatch24

import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Lane
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.ForestCounts
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

/-- Build one padded SHA-256 block per FORS tree together with its two counters. -/
theorem loop (d : Args) (g : Good d 32) (hmc : MemcpyOk) (hms : MemsetOk) (dp : BitVec 64) (left : Nat) :
    ∀ (i : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    i + left = d.k →
    s.pc = (if i = d.k then 0x2258f0#64 else 0x2257ac#64) →
    s.status = .Running → s.spAligned = true → Regs s d i →
    (∀ t : State, t.pc = 0x2258f0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shifts s.sp d ∗
       Stride s.sp d ∗
       IndexMem s.sp d dp ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 248#64) ↦ₛ batch d d.k) ∗
       ((s.sp + 2488#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2628#64) ↦ₛ enc32 (d.padded 1)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (Shifts s.sp d ∗
       Stride s.sp d ∗
       IndexMem s.sp d dp ∗
       (d.sigp ↦ₛ d.sig) ∗
       countersAt (s.sp + 2488#64) d 0 i ∗
       countersAt (s.sp + 2628#64) d 1 i ∗
       ((s.sp + 248#64) ↦ₛ batch d i) ∗
       ((s.sp + 248#64 + BitVec.ofNat 64 (64*i)) ↦ₛ List.replicate (64*(d.k-i)) 0#8) ∗ F) post := by
  induction left with
  | zero =>
    intro i s F target post hl hp hr ha r next
    rw [Nat.add_zero] at hl
    subst i
    simp only [ite_true] at hp
    simp only [end_counts,Nat.sub_self,Nat.mul_zero,List.replicate_zero,
      pointsToBytes_nil,emp_sepConj]
    refine Harness.Sha2.Sched.pre_eq ?_ (next s hp hr ha rfl r rfl)
    frame_perm
  | succ left ih =>
    intro i s F target post hl hp hr ha r next
    have hi : i < d.k := by omega
    have h35 := Nat.lt_of_lt_of_le hi g.km
    rw [ite_eq_right (by omega : i ≠ d.k)] at hp
    have more : 64 * (d.k - i) = 64 + 64 * (d.k - (i+1)) := by omega
    have add : (s.sp + 248#64 + BitVec.ofNat 64 (64*i)) + BitVec.ofNat 64 64 = (s.sp + 248#64 + BitVec.ofNat 64 (64*(i+1))) := by
      rw [BitVec.add_assoc (s.sp + 248#64), ← BitVec.ofNat_add]; congr 2
    rw [more,pointsToBytes_replicate_split,add,next_count _ _ 0 _ h35,next_count _ _ 1 _ h35]
    refine Harness.Sha2.Sched.pre_eq ?_ (one s d hmc hms dp i g hi
      (((s.sp + 248#64) ↦ₛ batch d i) ∗
       ((s.sp + 248#64 + BitVec.ofNat 64 (64*(i+1))) ↦ₛ List.replicate (64*(d.k-(i+1))) 0#8) ∗
       aside (s.sp + 2488#64) d 0 i ∗
       aside (s.sp + 2628#64) d 1 i ∗
       F) target post hp hr ha r ?_)
    · frame_perm
    intro u up ur ua us ru cu
    refine Harness.Sha2.Sched.pre_eq ?_ (ih (i+1) u F target post (by omega) up ur ua ru ?_)
    · rw [us,wrote_count _ _ 0,wrote_count _ _ 1]
      have combine : ((s.sp + 248#64) ↦ₛ batch d (i+1)) = ((s.sp + 248#64) ↦ₛ batch d i) ∗ ((s.sp + 248#64 + BitVec.ofNat 64 (64*i)) ↦ₛ raw d i) := by
        have bl := batch_length g i (by omega)
        unfold batch at bl ⊢
        rw [List.range_succ,List.flatMap_append,pointsToBytes_append,bl,List.flatMap_singleton]
      rw [combine] <;> ac_rfl
    · rw [us]
      intro t tp tr ta ts rt ct
      exact next t tp tr ta ts rt (ct.trans cu)

set_option maxHeartbeats 16000000 in
theorem prepare (s : State) (d : Args) (hmc : MemcpyOk) (hms : MemsetOk) (dp : BitVec 64)
    (g : Good d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2257ac#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Regs s d 0)
    (next : ∀ t : State, t.pc = 0x2258f0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d d.k →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shifts s.sp d ∗
       Stride s.sp d ∗
       IndexMem s.sp d dp ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 248#64) ↦ₛ batch d d.k) ∗
       ((s.sp + 2488#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2628#64) ↦ₛ enc32 (d.padded 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Shifts s.sp d ∗
       Stride s.sp d ∗
       IndexMem s.sp d dp ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 248#64) ↦ₛ List.replicate (64*d.k) 0#8) ∗
       ((s.sp + 2488#64) ↦ₛ List.replicate 140 0#8) ∗
       ((s.sp + 2628#64) ↦ₛ List.replicate 140 0#8) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (loop d g hmc hms dp d.k 0 s F target post
    (Nat.zero_add _) (by rw [ite_eq_right (by have := g.kp; omega : 0 ≠ d.k)];exact hpc)
    hrun hal r next)
  simp only [begin_counts,batch,List.range_zero,List.flatMap_nil,pointsToBytes_nil,emp_sepConj,
    Nat.mul_zero,BitVec.add_zero,Nat.sub_zero]
  frame_perm

end Harness.Sha2.Fpk32

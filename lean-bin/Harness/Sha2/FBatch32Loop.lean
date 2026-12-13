import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Lane
import Harness.Sha2.FTreeCounts
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

/- Initialize the active lanes, preserving all unused counter bytes. -/
set_option maxRecDepth 12000 in
theorem loop (d : Info) (g : Valid d 32) (hmc : MemcpyOk) (hms : MemsetOk)
    (a m : Nat) (hm : m ≤ 128) (lim : a+m < 2^32) (left : Nat) :
    ∀ (j : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    j + left = m →
    s.pc = (if j = m then 0x228ee4#64 else 0x228db8#64) →
    s.status = .Running → s.spAligned = true → Regs s d a m j →
    (∀ t : State, t.pc = 0x228ee4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d a m m → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shifts s.sp d ∗
       Stride s.sp m ∗
       (d.skp ↦ₛ d.sk) ∗
       ((s.sp + 256#64) ↦ₛ rows (raw d) a m) ∗
       ((s.sp + 8448#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8960#64) ↦ₛ enc32 (lanes a 1 m)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (Shifts s.sp d ∗
       Stride s.sp m ∗
       (d.skp ↦ₛ d.sk) ∗
       countersAt (s.sp + 8448#64) a 0 j ∗
       countersAt (s.sp + 8960#64) a 1 j ∗
       ((s.sp + 256#64) ↦ₛ rows (raw d) a j) ∗
       ((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) ↦ₛ List.replicate (64*(m-j)) 0#8) ∗ F) post := by
  induction left with
  | zero =>
    intro j s F target post hl hp hr ha r next
    rw [Nat.add_zero] at hl
    subst j
    simp only [ite_true] at hp
    simp only [end_counts,Nat.sub_self,Nat.mul_zero,List.replicate_zero,
      pointsToBytes_nil,emp_sepConj]
    refine Harness.Sha2.Sched.pre_eq ?_ (next s hp hr ha rfl r rfl)
    frame_perm
  | succ left ih =>
    intro j s F target post hl hp hr ha r next
    have hj : j < m := by omega
    have h128 := Nat.lt_of_lt_of_le hj hm
    rw [ite_eq_right (by omega : j ≠ m)] at hp
    have more : 64 * (m - j) = 64 + 64 * (m - (j+1)) := by omega
    have add : (s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + BitVec.ofNat 64 64 = (s.sp + 256#64 + BitVec.ofNat 64 (64*(j+1))) := by
      rw [BitVec.add_assoc (s.sp + 256#64), ← BitVec.ofNat_add]; congr 2
    rw [more,pointsToBytes_replicate_split,add,next_count _ _ 0 _ h128,next_count _ _ 1 _ h128]
    refine Harness.Sha2.Sched.pre_eq ?_ (one s d hmc hms a m j g hm hj lim
      (((s.sp + 256#64) ↦ₛ rows (raw d) a j) ∗
       ((s.sp + 256#64 + BitVec.ofNat 64 (64*(j+1))) ↦ₛ List.replicate (64*(m-(j+1))) 0#8) ∗
       aside (s.sp + 8448#64) a 0 j ∗
       aside (s.sp + 8960#64) a 1 j ∗ F) target post hp hr ha r ?_)
    · frame_perm
    intro u up ur ua us ru cu
    refine Harness.Sha2.Sched.pre_eq ?_ (ih (j+1) u F target post (by omega) up ur ua ru ?_)
    · rw [us,wrote_count _ _ 0,wrote_count _ _ 1,rows_inc,pointsToBytes_append,
        lengthRows _ _ (raw_len g)]
      ac_rfl
    · rw [us]
      intro t tp tr ta ts rt ct
      exact next t tp tr ta ts rt (ct.trans cu)

set_option maxRecDepth 12000 in
theorem prepare (s : State) (d : Info) (hmc : MemcpyOk) (hms : MemsetOk)
    (a m : Nat) (g : Valid d 32) (hp : 0 < m) (hm : m ≤ 128) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228db8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Regs s d a m 0)
    (next : ∀ t : State, t.pc = 0x228ee4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d a m m → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shifts s.sp d ∗
       Stride s.sp m ∗
       (d.skp ↦ₛ d.sk) ∗
       ((s.sp + 256#64) ↦ₛ rows (raw d) a m) ∗
       ((s.sp + 8448#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8960#64) ↦ₛ enc32 (lanes a 1 m)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Shifts s.sp d ∗
       Stride s.sp m ∗
       (d.skp ↦ₛ d.sk) ∗
       ((s.sp + 256#64) ↦ₛ List.replicate (64*m) 0#8) ∗
       ((s.sp + 8448#64) ↦ₛ List.replicate 512 0#8) ∗
       ((s.sp + 8960#64) ↦ₛ List.replicate 512 0#8) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (loop d g hmc hms a m hm lim m 0 s F target post
    (Nat.zero_add _) (by rw [ite_eq_right (by omega : 0 ≠ m)];exact hpc)
    hrun hal r next)
  rw [begin_counts,begin_counts,show rows (raw d) a 0 = [] from rfl,
    pointsToBytes_nil, emp_sepConj,Nat.mul_zero,BitVec.add_zero,Nat.sub_zero]
  frame_perm

end Harness.Sha2.FBatch32

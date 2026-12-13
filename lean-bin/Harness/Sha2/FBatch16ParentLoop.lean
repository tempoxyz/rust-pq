import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16Tier
import Harness.Sha2.FBatch16ParentLane
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

namespace Reduce

set_option maxHeartbeats 16000000 in
theorem fill (d : Info) (h a m : Nat) (xs ys : List (BitVec 32)) (hx : xs.length = 128) (hy : ys.length = 128) (hm : m ≤ 64) (lim : a+m < 2^32)
    (hmc : MemcpyOk) (l : Nat) :
    ∀ (j : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    j+l=m → s.pc = (if j = m then 0x21bcb8#64 else 0x21bb8c#64) → s.status = .Running → s.spAligned = true → Inner s a m j →
    (∀ t : State, t.pc = 0x21bcb8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Inner t a m m → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Pad s.sp d h ∗
       KeptAt s.sp d h a m ∗
       Slots (s.sp + 8432#64) xs a 0 m ∗
       Slots (s.sp + 8944#64) ys a 1 m ∗
       ((s.sp + 240#64) ↦ₛ rows (msg d h) a m) ∗
       memRegion (s.sp + 240#64 + BitVec.ofNat 64 (64*m)) (64*(128-m)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (Pad s.sp d h ∗
       KeptAt s.sp d h a j ∗
       ReadAt s.sp d h a j l ∗
       Slots (s.sp + 8432#64) xs a 0 j ∗
       Slots (s.sp + 8944#64) ys a 1 j ∗
       ((s.sp + 240#64) ↦ₛ rows (msg d h) a j) ∗
       memRegion (s.sp + 240#64 + BitVec.ofNat 64 (64*j)) (64*(128-j)) ∗ F) post := by
  induction l with
  | zero =>
    intro j s F target post hj hp hr ha r next
    rw [Nat.add_zero] at hj
    subst j
    simp only [ite_true] at hp
    rw [emptyRead,emp_sepConj]
    exact next s hp hr ha rfl r rfl
  | succ l ih =>
    intro j s F target post sum hp hr ha r next
    have hj : j < m := by omega
    have bx : j < xs.length := by omega
    have by' : j < ys.length := by omega
    rw [ite_eq_right (by omega : j ≠ m)] at hp
    rw [pairStep,before _ xs _ _ _ bx,before _ ys _ _ _ by',
      memRegion_split' (b := (s.sp + 240#64 + BitVec.ofNat 64 (64*j))) (N := 64*(128-j))
        (n := 64) (k := 64*(128-(j+1))) (b' := (s.sp + 240#64 + BitVec.ofNat 64 (64*(j+1))))
        (by omega) (by rw [BitVec.add_assoc (s.sp + 240#64),← BitVec.ofNat_add,Nat.mul_succ]) (by omega)]
    refine Harness.Sha2.Sched.pre_eq ?_ (oneParent s d h a m j hmc xs[j] ys[j] hj hm lim
      (KeptAt s.sp d h a j ∗
       ReadAt s.sp d h a (j+1) l ∗
       Held (s.sp + 8432#64) xs a 0 j ∗
       Held (s.sp + 8944#64) ys a 1 j ∗
       ((s.sp + 240#64) ↦ₛ rows (msg d h) a j) ∗
       memRegion (s.sp + 240#64 + BitVec.ofNat 64 (64*(j+1))) (64*(128-(j+1))) ∗ F) target post hp hr ha r ?_)
    · frame_perm
    intro u up ur ua us ru cu
    refine Harness.Sha2.Sched.pre_eq ?_ (ih (j+1) u F target post (by omega) up ur ua ru ?_)
    · rw [us,keptStep,after _ xs,after _ ys,rows_inc,pointsToBytes_append,lengthRows _ _ (msgLen d _)]
      frame_perm
    · rw [us]
      intro t tp tr ta ts rt ct
      exact next t tp tr ta ts rt (ct.trans cu)

set_option maxHeartbeats 16000000 in
theorem buildRows (s : State) (d : Info) (h a m : Nat) (xs ys : List (BitVec 32)) (hx : xs.length = 128) (hy : ys.length = 128)
    (pos : 0 < m) (hm : m ≤ 64) (lim : a+m < 2^32) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bb8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Inner s a m 0)
    (next : ∀ t : State, t.pc = 0x21bcb8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Inner t a m m → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Pad s.sp d h ∗
       Tier s.sp d h (2*a) (2*m) ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (patched xs a 0 m)) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (patched ys a 1 m)) ∗
       ((s.sp + 240#64) ↦ₛ rows (msg d h) a m) ∗
       memRegion (s.sp + 240#64 + BitVec.ofNat 64 (64*m)) (64*(128-m)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Pad s.sp d h ∗
       Tier s.sp d h (2*a) (2*m) ∗
       ((s.sp + 8432#64) ↦ₛ enc32 xs) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 ys) ∗
       memRegion (s.sp + 240#64) 8192 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (fill d h a m xs ys hx hy hm lim hmc m 0 s
    (memRegion (s.sp + BitVec.ofNat 64 (9456+16*(2*m))) (16*(128-(2*m))) ∗ F) target post (Nat.zero_add _)
    (by rw [ite_eq_right (by omega : 0 ≠ m)];exact hpc) hrun hal r ?_)
  · rw [startRead,emptyKept,emp_sepConj,start,start,show rows (msg d h) a 0 = [] from rfl,
      pointsToBytes_nil,emp_sepConj,Nat.mul_zero,BitVec.add_zero,Nat.sub_zero,show 64*128 = 8192 from rfl]
    frame_perm
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts rt ct)
  rw [Tier,KeptAt,Slots,Slots];frame_perm

end Reduce

end Harness.Sha2.FBatch16

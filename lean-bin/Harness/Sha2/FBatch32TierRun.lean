import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32Node
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem across (d : Info) (h a m : Nat) (lim : a+m < 2^32) (hm : m ≤ 64)
    (hms : MemsetOk) (hmc : MemcpyOk) (l : Nat) :
    ∀ (s : State) (j : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop), j+l=m →
    s.pc = (if j = m then 0x229e14#64 else 0x2298ac#64) → s.status = .Running → s.spAligned = true → Step s d m j →
    (∀ t : State, t.pc = 0x229e14#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Step t d m m → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 176#64) 80 ∗
       Spilled s.sp d ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 13568#64) 640 ∗
       memRegion (s.sp + 14208#64) 640 ∗
       ((s.sp + 9472#64) ↦ₛ rows (node d (h+1)) a m) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9472+32*m)) (32*m) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 176#64) 80 ∗
       Spilled s.sp d ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 13568#64) 640 ∗
       memRegion (s.sp + 14208#64) 640 ∗
       ((s.sp + 9472#64) ↦ₛ rows (node d (h+1)) a j) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9472+32*j)) (32*j) ∗
       ReadAt s.sp d h a j l ∗ F) post := by
  induction l with
  | zero =>
    intro s j F target post eq hp hr ha r next
    rw [Nat.add_zero] at eq
    subst j
    simp only [ite_true] at hp
    rw [emptyRead,emp_sepConj]
    exact next s hp hr ha rfl r rfl
  | succ l ih =>
    intro s j F target post eq hp hr ha r next
    have hj : j < m := by omega
    rw [ite_eq_right (by omega : j ≠ m)] at hp
    rw [pairStep]
    refine C512.pre_eq ?_ (hashNode s d h a m j lim hj hm hms hmc
      (((s.sp + 9472#64) ↦ₛ rows (node d (h+1)) a j) ∗ ReadAt s.sp d h a (j+1) l ∗ F)
      target post hp hr ha r ?_)
    · frame_perm
    intro u up ur ua us ru cu
    refine C512.pre_eq ?_ (ih u (j+1) F target post (by omega) up ur ua ru ?_)
    · rw [us,rows_inc,pointsToBytes_append,lengthRows _ _ (node_len d _)]
      rw [show (s.sp + BitVec.ofNat 64 (9472+32*j)) = (s.sp + 9472#64) + BitVec.ofNat 64 (32*j) by rw [BitVec.add_assoc,← BitVec.ofNat_add]]
      frame_perm
    · rw [us]
      intro t tp tr ta ts rt ct
      exact next t tp tr ta ts rt (ct.trans cu)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem reduceTier (s : State) (d : Info) (h a m : Nat) (lim : a+m < 2^32) (pos : 0 < m) (hm : m ≤ 64)
    (hms : MemsetOk) (hmc : MemcpyOk) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2298ac#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Step s d m 0)
    (next : ∀ t : State, t.pc = 0x229e14#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Step t d m m → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 176#64) 80 ∗
       Spilled s.sp d ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 13568#64) 640 ∗
       memRegion (s.sp + 14208#64) 640 ∗
       Tier s.sp d (h+1) a m ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 176#64) 80 ∗
       Spilled s.sp d ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 13568#64) 640 ∗
       memRegion (s.sp + 14208#64) 640 ∗
       Tier s.sp d h (2*a) (2*m) ∗ F) post := by
  refine C512.pre_eq ?_ (across d h a m lim hm hms hmc m s 0
    (memRegion (s.sp + BitVec.ofNat 64 (9472+32*(2*m))) (32*(128-(2*m))) ∗ F) target post (Nat.zero_add _)
    (by rw [ite_eq_right (by omega : 0 ≠ m)];exact hpc) hrun hal r ?_)
  · rw [startRead, show rows (node d (h+1)) a 0 = [] from rfl,pointsToBytes_nil,Nat.mul_zero,
      memRegion_zero,emp_sepConj,emp_sepConj]
    frame_perm
  intro t tp tr ta ts rt ct
  refine C512.pre_eq ?_ (next t tp tr ta ts rt ct)
  rw [Tier,memRegion_split' (b := (s.sp + BitVec.ofNat 64 (9472+32*m))) (N := 32*(128-m))
    (n := 32*m) (k := 32*(128-2*m)) (b' := (s.sp + BitVec.ofNat 64 (9472+32*(2*m))))
    (by omega) (by rw [BitVec.add_assoc,← BitVec.ofNat_add];congr 2 <;> omega) (by omega)]
  frame_perm

end Reduce

end Harness.Sha2.FBatch32

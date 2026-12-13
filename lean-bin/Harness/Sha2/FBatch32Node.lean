import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32Input
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

/- The output starts at lane j, the input at lane 2*j. In particular
the first store aliases the left child. Only release the child bytes once
the last read has moved both children into the message schedule. -/
theorem grant (sp : BitVec 64) (d : Info) (h a j : Nat) (hj : j < 64) :
    memRegion (sp + BitVec.ofNat 64 (9472+32*j)) (32*j) ∗
       ((sp + BitVec.ofNat 64 (9472+64*j)) ↦ₛ node d h (2*(a+j))) ∗
       ((sp + BitVec.ofNat 64 (9472+64*j+32)) ↦ₛ node d h (2*(a+j)+1)) ⊢
    memRegion (sp + BitVec.ofNat 64 (9472+32*j)) 32 ∗
       memRegion (sp + BitVec.ofNat 64 (9472+32*(j+1))) (32*(j+1)) := by
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length
    (a := (sp + BitVec.ofNat 64 (9472+64*j))) (node_len d h (2*(a+j)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length
    (a := (sp + BitVec.ofNat 64 (9472+64*j+32))) (node_len d h (2*(a+j)+1))) ?_
  have a1 : (sp + BitVec.ofNat 64 (9472+64*j+32)) = (sp + BitVec.ofNat 64 (9472+64*j)) + 32#64 := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have a2 : (sp + BitVec.ofNat 64 (9472+64*j)) = (sp + BitVec.ofNat 64 (9472+32*j)) + BitVec.ofNat 64 (32*j) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    congr 2 <;> omega
  have a3 : (sp + BitVec.ofNat 64 (9472+32*(j+1))) = (sp + BitVec.ofNat 64 (9472+32*j)) + 32#64 := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add];congr 2 <;> omega
  apply Entails.of_eq
  calc
    _ = memRegion (sp + BitVec.ofNat 64 (9472+32*j)) (32*(j+2)) := by
      rw [memRegion_split' (b := (sp + BitVec.ofNat 64 (9472+32*j))) (N := 32*(j+2))
        (n := 32*j) (k := 64) (by omega) a2 (by omega),
        memRegion_split' (b := (sp + BitVec.ofNat 64 (9472+64*j))) (N := 64) (n := 32) (k := 32) rfl a1 (by decide)]
      ac_rfl
    _ = _ := memRegion_split' (by omega) a3 (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem hashNode (s : State) (d : Info) (h a m j : Nat) (lim : a+m < 2^32) (hj : j < m) (hm : m ≤ 64) (hms : MemsetOk) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2298ac#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r0 : Step s d m j)
    (next : ∀ t : State, t.pc = (if j+1 = m then 0x229e14#64 else 0x2298ac#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Step t d m (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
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
       ((s.sp + BitVec.ofNat 64 (9472+32*j)) ↦ₛ node d (h+1) (a+j)) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9472+32*(j+1))) (32*(j+1)) ∗ F) post) :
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
       memRegion (s.sp + BitVec.ofNat 64 (9472+32*j)) (32*j) ∗
       ((s.sp + BitVec.ofNat 64 (9472+64*j)) ↦ₛ node d h (2*(a+j))) ∗
       ((s.sp + BitVec.ofNat 64 (9472+64*j+32)) ↦ₛ node d h (2*(a+j)+1)) ∗ F) post := by
  refine C512.pre_eq ?_ (readChildren s d h a m j lim hj hm hms
    (Spilled s.sp d ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 13568#64) 640 ∗ memRegion (s.sp + BitVec.ofNat 64 (9472+32*j)) (32*j) ∗ F) target post hpc hrun hal r0 ?_)
  · frame_perm
  intro u up ur ua us wu u8 cu
  refine SepWP.weaken_pre ?_ (closeHash u d hmc j m hj hm (mergeBlock d h (a+j))
    (((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 176#64) 80 ∗
       memRegion (s.sp + BitVec.ofNat 64 (9472+32*(j+1))) (32*(j+1)) ∗ F)
    target post up ur ua u8 wu ?_)
  · rw [us]
    refine Mgf.ent1 (F := (((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 176#64) 80 ∗
       Spilled s.sp d ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 13568#64) 640 ∗
       ((s.sp + 14208#64) ↦ₛ enc64 (Spec.SHA512.blockWords (mergeBlock d h (a+j)))) ∗
       ((s.sp + 14336#64) ↦ₛ List.replicate 512 0#8) ∗ F))
      (by frame_perm) (grant s.sp d h a j (by omega)) ?_
    exact Entails.of_eq (by frame_perm)
  intro t tp tr ta ts rt ct
  refine C512.pre_eq ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu))
  rw [us,node]
  unfold parent mergeBlock
  frame_perm

end Reduce

end Harness.Sha2.FBatch32

import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32Assemble
import Harness.Sha2.FBatch32Feed
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

def mergeBlock (d : Info) (h i : Nat) :=
  pairBlk (d.addr 3#32 (h+1) i).compress (node d h (2*i)) (node d h (2*i+1))

theorem packedEq (d : Info) (h i : Nat) (l r : Parts)
    (hl : l.bytes = node d h (2*i)) (hr : r.bytes = node d h (2*i+1)) :
    payloadBlock d h i l r = mergeBlock d h i := by
  rw [payloadBlock,hl,hr]
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem readChildren (s : State) (d : Info) (h a m j : Nat) (lim : a+m < 2^32) (hj : j < m) (hm : m ≤ 64) (hms : MemsetOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2298ac#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r0 : Step s d m j)
    (next : ∀ t : State, t.pc = 0x229bcc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Work t d j → t.readReg64 (.gpr 8#5) = 0#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 176#64) 80 ∗
       ((s.sp + BitVec.ofNat 64 (9472+64*j)) ↦ₛ node d h (2*(a+j))) ∗
       ((s.sp + BitVec.ofNat 64 (9472+64*j+32)) ↦ₛ node d h (2*(a+j)+1)) ∗
       ((s.sp + 14208#64) ↦ₛ enc64 (Spec.SHA512.blockWords (mergeBlock d h (a+j)))) ∗
       ((s.sp + 14336#64) ↦ₛ List.replicate 512 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 176#64) 80 ∗
       ((s.sp + BitVec.ofNat 64 (9472+64*j)) ↦ₛ node d h (2*(a+j))) ∗
       ((s.sp + BitVec.ofNat 64 (9472+64*j+32)) ↦ₛ node d h (2*(a+j)+1)) ∗
       memRegion (s.sp + 14208#64) 640 ∗ F) post := by
  obtain ⟨l,hl⟩ := parts_of _ (node_len d h (2*(a+j)))
  obtain ⟨r,hr⟩ := parts_of _ (node_len d h (2*(a+j)+1))
  have offset : (s.sp + BitVec.ofNat 64 (9472+64*j+32)) = (s.sp + BitVec.ofNat 64 (9472+64*j)) + 32#64 := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have pos := src s j (by omega)
  refine C512.pre_eq ?_ (guardIndex s d a m j lim hj
    (((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 176#64) 80 ∗
       ((s.sp + BitVec.ofNat 64 (9472+64*j)) ↦ₛ node d h (2*(a+j))) ∗
       ((s.sp + BitVec.ofNat 64 (9472+64*j+32)) ↦ₛ node d h (2*(a+j)+1)) ∗
       memRegion (s.sp + 14208#64) 640 ∗ F) target post hpc hrun hal r0 ?_)
  · try frame_perm
  intro u up ur ua us u8 wu ub cu
  refine C512.pre_eq ?_ (construct u d (s.sp + BitVec.ofNat 64 (9472+64*j)) j h (a+j) l r hms
    (by rw [us];exact pos) (srcAlign s j hal)
    (((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗ F) target post up ur ua u8 (by rw [us];exact ub) wu ?_)
  · rw [us,hl,hr,offset];frame_perm
  intro t tp tr ta ts wt t8 ct
  refine C512.pre_eq ?_ (next t tp tr ta (ts.trans us) wt t8 (ct.trans cu))
  rw [us,packedEq d _ _ l r hl hr,hl,hr,offset]
  frame_perm

end Reduce

end Harness.Sha2.FBatch32

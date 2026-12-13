import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Math
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

/-- The useful n-byte payload is 22 bytes into each 64-byte lane. -/
theorem extract_leaf (d : Args) (i : Nat) (hi : i < d.k) :
    ProofLib.ByteSlice.slice (output d) (64*i+22) 32 = leaf d i := by
  have h := leaf_at d hi
  have ha := adrs_compress_length (d.address i)
  have hl := leaf_length d i
  have hx := congrArg (fun b : List (BitVec 8) => (b.drop 22).take 32) h
  simp only [Spec.SHA256.blockAt,List.drop_take,List.take_take,List.drop_drop,
    Nat.reduceSub,show min 32 42 = 32 from rfl,cooked,shortBlk,List.append_assoc] at hx
  rw [ProofLib.ByteSlice.slice,hx]
  rw [Kg16.drop_len_append _ _ 22 0 ha,List.drop_zero,← hl,List.take_left]

theorem payload (sp : BitVec 64) (d : Args) (i : Nat) (hi : i < d.k) :
    ((sp + 248#64) ↦ₛ output d) =
      ((sp + BitVec.ofNat 64 (248+64*i+22)) ↦ₛ leaf d i) ∗
       ((sp + 248#64) ↦ₛ (output d).take (64*i+22)) ∗
       (((sp + 248#64) + BitVec.ofNat 64 (64*i+22+32)) ↦ₛ (output d).drop (64*i+22+32)) := by
  rw [pointsToBytes_focus _ _ (64*i+22) 32 (by rw [output_length];omega),extract_leaf d i hi]
  rw [show (sp + BitVec.ofNat 64 (248+64*i+22)) = (sp + 248#64) + BitVec.ofNat 64 (64*i+22) by
    rw [BitVec.add_assoc,← BitVec.ofNat_add];congr 2]

theorem appendLeaf (sp : BitVec 64) (d : Args) (i : Nat) :
    ((sp + 2768#64) ↦ₛ leaves d (i+1)) = ((sp + 2768#64) ↦ₛ leaves d i) ∗ ((sp + BitVec.ofNat 64 (2768+32*i)) ↦ₛ leaf d i) := by
  have hl := leaves_len d i
  unfold leaves at hl ⊢
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,pointsToBytes_append,hl,
    BitVec.add_assoc,← BitVec.ofNat_add]

theorem splitLeaves (sp : BitVec 64) (i : Nat) (hi : i < 35) :
    memRegion (sp + BitVec.ofNat 64 (2768+32*i)) (32*(35-i)) = memRegion (sp + BitVec.ofNat 64 (2768+32*i)) 32 ∗ memRegion (sp + BitVec.ofNat 64 (2768+32*(i+1))) (32*(35-(i+1))) := by
  refine memRegion_split' (by omega) ?_ (by omega)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  congr 2

end Harness.Sha2.Fpk32

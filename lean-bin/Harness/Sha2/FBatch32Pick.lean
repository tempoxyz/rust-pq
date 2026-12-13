import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Apply
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

theorem extract_leaf (d : Info) (a m i : Nat) (hi : i < m) :
    ProofLib.ByteSlice.slice (rows (hashed d) a m) (64*i+22) 32 = leaf d (a+i) := by
  have h := Chunks.at_block m (fun j => hashed d (a+j)) (fun j _ => hash_len _ _) i hi
  change Spec.SHA256.blockAt (rows (hashed d) a m) i = hashed d (a+i) at h
  have ha := adrs_compress_length (d.addr 3#32 0 (a+i))
  have hl := leaf_len d (a+i)
  have hx := congrArg (fun b : List (BitVec 8) => (b.drop 22).take 32) h
  simp only [Spec.SHA256.blockAt,List.drop_take,List.take_take,List.drop_drop,
    Nat.reduceSub,show min 32 42 = 32 from rfl,hashed,shortBlk,List.append_assoc] at hx
  rw [ProofLib.ByteSlice.slice,hx]
  rw [Kg16.drop_len_append _ _ 22 0 ha,List.drop_zero,← hl,List.take_left]

theorem payload (sp : BitVec 64) (d : Info) (a m i : Nat) (hi : i < m) :
    ((sp + 256#64) ↦ₛ rows (hashed d) a m) =
      ((sp + BitVec.ofNat 64 (256+64*i+22)) ↦ₛ leaf d (a+i)) ∗
      ((sp + 256#64) ↦ₛ (rows (hashed d) a m).take (64*i+22)) ∗
       (((sp + 256#64) + BitVec.ofNat 64 (64*i+22+32)) ↦ₛ (rows (hashed d) a m).drop (64*i+22+32)) := by
  rw [pointsToBytes_focus _ _ (64*i+22) 32 (by rw [lengthRows _ _ (hash_len d)];omega),
    extract_leaf _ _ _ _ hi]
  rw [show (sp + BitVec.ofNat 64 (256+64*i+22)) = (sp + 256#64) + BitVec.ofNat 64 (64*i+22) by
    rw [BitVec.add_assoc,← BitVec.ofNat_add];congr 2]

theorem appendLeaf (sp : BitVec 64) (d : Info) (a i : Nat) :
    ((sp + 9472#64) ↦ₛ rows (leaf d) a (i+1)) = ((sp + 9472#64) ↦ₛ rows (leaf d) a i) ∗
      ((sp + BitVec.ofNat 64 (9472+32*i)) ↦ₛ leaf d (a+i)) := by
  rw [rows_inc,pointsToBytes_append,lengthRows _ _ (leaf_len d),BitVec.add_assoc,← BitVec.ofNat_add]

theorem splitLeaves (sp : BitVec 64) (i : Nat) (hi : i < 128) :
    memRegion (sp + BitVec.ofNat 64 (9472+32*i)) (32*(128-i)) = memRegion (sp + BitVec.ofNat 64 (9472+32*i)) 32 ∗
      memRegion (sp + BitVec.ofNat 64 (9472+32*(i+1))) (32*(128-(i+1))) := by
  refine memRegion_split' (by omega) ?_ (by omega)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  congr 2

def Gather (s : State) (d : Info) (_a m : Nat) (i : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (32*i) ∧
      s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (32*m) ∧
      s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m ∧
      s.readReg64 (.gpr 22#5) = d.seed ∧
      s.readReg64 (.gpr 24#5) = (s.sp + BitVec.ofNat 64 (256+64*i+22)) ∧
      s.readReg64 (.gpr 25#5) = 3#64 ∧
      s.readReg64 (.gpr 28#5) = (s.sp + 9472#64)

end Harness.Sha2.FBatch32

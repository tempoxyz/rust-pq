import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24WotsMath
import Harness.Sha2.Kg24Specs
import Harness.Sha2.Xpk24Spec
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24 Harness.Sha2.Chunks
arm64_proof_prelude

def takeRow (blocks : List (BitVec 8)) (i : Nat) :=
  (blocks.drop (64*i+22)).take 24

def gathered (blocks : List (BitVec 8)) (i : Nat) :=
  (List.range i).flatMap (takeRow blocks)

theorem rowLength (blocks : List (BitVec 8)) (hb : blocks.length = 3264) (i : Nat) (hi : i < 51) :
    (takeRow blocks i).length = 24 := by
  simp only [takeRow,List.length_take,List.length_drop,hb];omega

theorem gathered_succ (blocks : List (BitVec 8)) (i : Nat) :
    gathered blocks (i+1) = gathered blocks i ++ takeRow blocks i := by
  simp only [gathered,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem gathered_len (blocks : List (BitVec 8)) (hb : blocks.length = 3264) (i : Nat) (hi : i ≤ 51) :
    (gathered blocks i).length = 24*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [gathered_succ,List.length_append,ih (by omega),rowLength _ hb _ (by omega)];omega

theorem extractWots (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) :
    gathered (chainSign pk sk msg layer tree kp) 51 = wotsBytes pk sk msg layer tree kp := by
  unfold gathered wotsBytes
  apply flatMap_range_congr
  intro i _
  rw [takeRow,Spec.SHA256.blockAt,List.drop_take,List.take_take,List.drop_drop]
  rfl

theorem wotsLength (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hmsg : msg.length = 24) :
    (wotsBytes pk sk msg layer tree kp).length = 1224 := by
  rw [← extractWots,gathered_len _ (chain_len pk sk msg layer tree kp hmsg) _ (by decide)]

theorem selectRow (p : BitVec 64) (blocks : List (BitVec 8)) (hb : blocks.length = 3264)
    (i : Nat) (hi : i < 51) :
    (p ↦ₛ blocks) =
      ((p + BitVec.ofNat 64 (64*i+22)) ↦ₛ takeRow blocks i) ∗ (p ↦ₛ blocks.take (64*i+22)) ∗
      ((p + BitVec.ofNat 64 (64*i+22) + 24#64) ↦ₛ (blocks.drop (64*i+22)).drop 24) := by
  rw [pointsToBytes_take_drop p (64*i+22) blocks (by omega),
    pointsToBytes_take_drop _ 24 (blocks.drop (64*i+22)) (by rw [List.length_drop];omega),takeRow]
  ac_rfl

end Harness.Sha2.Sign24

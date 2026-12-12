import Harness.Sha2.Kg32Ref
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Sha512FromBase
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.ThashVals32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.SF
arm64_proof_prelude

def val (bs : List (BitVec 8)) (i : Nat) : List (BitVec 8) :=
  ((Spec.SHA256.blockAt bs i).drop 22).take 32

/-- v_0 ‖ … ‖ v_(k-1). -/
def vpre (bs : List (BitVec 8)) (k : Nat) : List (BitVec 8) :=
  (List.range k).flatMap (val bs)

theorem valsMsg_eq (ac bs : List (BitVec 8)) : valsMsg ac bs = ac ++ vpre bs 67 := rfl

theorem vpre_zero (bs : List (BitVec 8)) : vpre bs 0 = [] := rfl

theorem vpre_succ (bs : List (BitVec 8)) (k : Nat) : vpre bs (k + 1) = vpre bs k ++ val bs k := by
  simp [vpre, List.range_succ, List.flatMap_append]

theorem val_eq (bs : List (BitVec 8)) (i : Nat) : val bs i = (bs.drop (64 * i + 22)).take 32 := by
  simp only [val, Spec.SHA256.blockAt, List.drop_take, List.drop_drop, List.take_take]
  rfl

theorem val_length (bs : List (BitVec 8)) (hbs : bs.length = 4288) (i : Nat) (hi : i < 67) :
    (val bs i).length = 32 := by
  rw [val_eq]; simp only [List.length_take, List.length_drop, hbs]; omega

theorem vpre_length (bs : List (BitVec 8)) (hbs : bs.length = 4288) :
    ∀ k, k ≤ 67 → (vpre bs k).length = 32 * k
  | 0, _ => rfl
  | k + 1, h => by
    rw [vpre_succ, List.length_append, vpre_length bs hbs k (by omega), val_length bs hbs k (by omega)]
    omega

/-- The first 2304 bytes of the 2304-byte workspace are hashed. -/
def buf (ac bs : List (BitVec 8)) : List (BitVec 8) :=
  ac ++ vpre bs 67 ++ [0x80#8] ++ List.replicate 135 0#8 ++ [0x47#8, 0xb0#8]

theorem padFrom_vals (ac bs : List (BitVec 8)) (hac : ac.length = 22) (hbs : bs.length = 4288) :
    SF.padFrom 128 (valsMsg ac bs) = buf ac bs := by
  have hv := vpre_length bs hbs 67 (Nat.le_refl _)
  simp only [SF.padFrom,buf,valsMsg_eq,List.length_append,hac,hv,Nat.reduceMul,Nat.reduceAdd,
    Nat.reduceMod,Nat.reduceSub]
  rw [show Spec.toByte 18352 16 = List.replicate 14 0#8 ++ [0x47#8, 0xb0#8] by decide,
    show List.replicate 135 (0#8) = List.replicate 121 0#8 ++ List.replicate 14 0#8
      by decide]
  simp only [List.append_assoc]

theorem buf_length (ac bs : List (BitVec 8)) (hac : ac.length = 22) (hbs : bs.length = 4288) :
    (buf ac bs).length = 2304 := by
  have hv := vpre_length bs hbs 67 (Nat.le_refl _)
  simp [buf,hac,hv]

def workspace (ac bs : List (BitVec 8)) := buf ac bs ++ List.replicate 0 0#8

theorem ws_length (ac bs : List (BitVec 8)) (hac : ac.length = 22) (hbs : bs.length = 4288) :
    (workspace ac bs).length = 2304 := by
  rw [workspace,List.length_append,List.length_replicate,buf_length _ _ hac hbs]

theorem initial_blocks (st : List (BitVec 64)) (u rest : List (BitVec 8)) :
    ∀ i, 128 * i ≤ u.length → SF.foldB st (u ++ rest) i = SF.foldB st u i := by
  intro i
  induction i with
  | zero => intro; simp only [SF.foldB,List.range_zero,List.foldl_nil]
  | succ i ih =>
    intro h
    rw [SF.foldB_succ, SF.foldB_succ, ih (by omega)]
    have he : Spec.SHA512.blockAt (u ++ rest) i = Spec.SHA512.blockAt u i := by
      simp only [Spec.SHA512.blockAt,List.drop_append,List.take_append,List.length_drop]
      rw [Nat.sub_eq_zero_of_le (by omega : 128 ≤ u.length - 128 * i),List.take_zero,List.append_nil]
    rw [he]

theorem result_eq (st : List (BitVec 64)) (ac bs : List (BitVec 8)) (hac : ac.length = 22)
    (hbs : bs.length = 4288) :
    SF.sha512From st 128 (valsMsg ac bs) =
      SF.digest (SF.foldB st (workspace ac bs) 18) := by
  rw [SF.sha512From,padFrom_vals _ _ hac hbs,buf_length _ _ hac hbs, workspace,
    initial_blocks _ _ _ _ (by rw [buf_length _ _ hac hbs]; decide)]

end Harness.Sha2.ThashVals32

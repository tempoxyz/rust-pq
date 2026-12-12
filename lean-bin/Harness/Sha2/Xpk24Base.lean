import Harness.Sha2.Kg24Ref
import Harness.Sha2.Chunks
import Harness.Shake.Xpk24Spec
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Chunks
arm64_proof_prelude

abbrev chunk := Harness.Shake.Xpk24.chunk
abbrev digits := Harness.Shake.WDig24.wdig

theorem chunk_length (sig : List (BitVec 8)) (h : 1224 ≤ sig.length)
    (c : Nat) (hc : c < 51) : (chunk sig c).length = 24 := by
  simp only [chunk, Harness.Shake.Xpk24.chunk, ProofLib.ByteSlice.slice, List.length_take, List.length_drop]
  omega

def sigBlock (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (sig : List (BitVec 8)) (i : Nat) : List (BitVec 8) :=
  (shortBlk (adc layer tree 0#32 kp (BitVec.ofNat 32 i) 0#32) (chunk sig i))

def sigBlocks (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (sig : List (BitVec 8)) (k : Nat) : List (BitVec 8) :=
  (List.range k).flatMap (sigBlock layer tree kp sig)

theorem block_len (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (sig : List (BitVec 8))
    (hs : 1224 ≤ sig.length) (i : Nat) (hi : i < 51) :
    (sigBlock layer tree kp sig i).length = 64 :=
  shortBlk_length _ _ (adc_length ..) (chunk_length sig hs i hi)

theorem blocks_len (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (sig : List (BitVec 8))
    (hs : 1224 ≤ sig.length) (k : Nat) (hk : k ≤ 51) :
    (sigBlocks layer tree kp sig k).length = 64 * k :=
  total _ _ (fun j hj => block_len _ _ _ _ hs _ (by omega))

def pkBlocks (pk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (sig msg : List (BitVec 8)) : List (BitVec 8) :=
  chainOut (seedSt pk) (sigBlocks layer tree kp sig 51) (words (digits msg)) fifteensL 51

def node (pk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (sig msg : List (BitVec 8)) : List (BitVec 8) :=
  (SF.sha512From (seedSt512 pk) 128 (valsMsg (adc layer tree 1#32 kp 0#32 0#32)
    (pkBlocks pk layer tree kp sig msg))).take 24

theorem node_length (pk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (sig msg : List (BitVec 8)) :
    (node pk layer tree kp sig msg).length = 24 :=
  sha512From_take_length _ _ _ (seedSt512_length pk)

theorem chain_val (st : List (BitVec 32)) (a : Spec.Adrs) (msg : List (BitVec 8)) (hm : msg.length = 24)
    (start stop : Nat) :
    let B := citer st (shortBlk a.compress msg) start stop
    B.length = 64 ∧
    (B.drop 22).take 24 = (List.range (stop-start)).foldl (fun v j =>
      trunc24 (Spec.SHA256.compress st (shortBlk { a with word3 := start+j }.compress v))) msg := by
  dsimp only
  unfold citer
  cases stop-start with
  | zero =>
    simp only [List.range_zero,List.foldl_nil]
    refine ⟨shortBlk_length _ _ (adrs_compress_length _) hm,?_⟩
    simp only [shortBlk,List.append_assoc]
    rw [show (22 : Nat) = 22+0 from rfl,Kg16.drop_len_append _ _ _ _ (adrs_compress_length _),
      List.drop_zero,List.take_left' hm]
  | succ k =>
    rw [citer_short st a start k msg hm]
    refine ⟨shortBlk_length _ _ (adrs_compress_length _) (fold24 _ _ _ _ hm),?_⟩
    simp only [shortBlk,List.append_assoc]
    rw [show (22 : Nat) = 22+0 from rfl,Kg16.drop_len_append _ _ _ _ (adrs_compress_length _),
      List.drop_zero,List.take_left' (fold24 _ _ _ _ hm)]

end Harness.Sha2.Xpk24

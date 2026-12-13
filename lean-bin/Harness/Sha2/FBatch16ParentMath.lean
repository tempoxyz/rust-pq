import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16Math
import Harness.Sha2.FBatch16TagMath
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
import Harness.Sha2.Fpk16ParentMath
import Harness.Sha2.SchedOk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

namespace Reduce

def msg (d : Info) (h i : Nat) :=
  pairBlk (d.addr 3#32 (h+1) i).compress (node d h (2*i)) (node d h (2*i+1))

def reduced (d : Info) (h i : Nat) :=
  pairBlk (d.addr 3#32 (h+1) i).compress (node d (h+1) i) (node d h (2*i+1))

theorem msgLen (d : Info) (h i : Nat) : (msg d h i).length = 64 :=
  pairBlk_length _ _ _ (adrs_compress_length _) (node_len ..) (node_len ..)

theorem reducedLen (d : Info) (h i : Nat) : (reduced d h i).length = 64 :=
  pairBlk_length _ _ _ (adrs_compress_length _) (node_len ..) (node_len ..)

/-- Only the active prefix of each 128-element array is overwritten. -/
def patched (xs : List (BitVec 32)) (a t m : Nat) := counters a t m ++ xs.drop m

theorem patchLen {xs : List (BitVec 32)} (hx : xs.length = 128) (a t m : Nat) (hm : m ≤ 128) :
    (patched xs a t m).length = 128 := by
  rw [patched,List.length_append,lenC,List.length_drop,hx];omega

theorem patchAt (xs : List (BitVec 32)) (a t m j : Nat)
    (hj : j < m) (ht : t ≤ 1) (lim : a+m < 2^32) :
    ((patched xs a t m).getD j 0#32).toNat = a+j+t := by
  rw [patched,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [lenC];exact hj),counters,
    List.getElem?_map,List.getElem?_range hj]
  simp only [Option.map_some,Option.getD_some,BitVec.toNat_ofNat];exact Nat.mod_eq_of_lt (by omega)

theorem combine (d : Info) (h a m : Nat) (lim : a+m < 2^32) (xs ys : List (BitVec 32)) :
    chainOut (seedSt d.pk) (rows (msg d h) a m) (patched xs a 0 m) (patched ys a 1 m) m =
      rows (reduced d h) a m := by
  unfold chainOut rows
  apply flatMap_range_congr
  intro j hj
  rw [Chunks.at_block _ _ (fun k _ => msgLen d h (a+k)) j hj,
    patchAt _ _ _ _ _ hj (by decide) lim,patchAt _ _ _ _ _ hj (by decide) lim]
  simp only [citer,Nat.add_zero,Nat.add_sub_cancel_left,List.range_one,List.foldl_cons,List.foldl_nil]
  have idx : (d.addr 3#32 (h+1) (a+j)).word3 = a+j := norm _ (by omega)
  have f := Fpk16.Path.step_pair (seedSt d.pk) (d.addr 3#32 (h+1) (a+j))
    (node d h (2*(a+j))) (node d h (2*(a+j)+1)) (node_len ..)
  rw [idx] at f
  exact f

def Held (p : BitVec 64) (xs : List (BitVec 32)) (a t j : Nat) :=
  (p ↦ₛ enc32 (counters a t j)) ∗
    ((p + BitVec.ofNat 64 (4*(j+1))) ↦ₛ enc32 (xs.drop (j+1)))

def Slots (p : BitVec 64) (xs : List (BitVec 32)) (a t j : Nat) :=
  (p ↦ₛ enc32 (patched xs a t j))

theorem before (p : BitVec 64) (xs : List (BitVec 32)) (a t j : Nat) (hj : j < xs.length) :
    Slots p xs a t j =
      ((p + BitVec.ofNat 64 (4*j)) ↦₃₂ xs[j]) ∗ Held p xs a t j := by
  rw [Slots,patched,enc32_append,pointsToBytes_append,enc32_length,lenC,List.drop_eq_getElem_cons hj,
    pointsTo32_eq_pointsToBytes,Held]
  rw [show enc32 (xs[j] :: xs.drop (j+1)) = unpack32 xs[j] ++ enc32 (xs.drop (j+1)) from rfl,
    pointsToBytes_append,unpack32_length,BitVec.add_assoc p,← BitVec.ofNat_add,Nat.mul_succ,sepConj_left_comm]

theorem after (p : BitVec 64) (xs : List (BitVec 32)) (a t j : Nat) :
    Slots p xs a t (j+1) =
      ((p + BitVec.ofNat 64 (4*j)) ↦₃₂ BitVec.ofNat 32 (a+j+t)) ∗ Held p xs a t j := by
  rw [Slots,patched,enc32_append,pointsToBytes_append,enc32_length,lenC,snocC,
    enc32_append,pointsToBytes_append,enc32_length,lenC,
    pointsTo32_eq_pointsToBytes,Held,sepConj_assoc,sepConj_left_comm (p ↦ₛ enc32 (counters a t j))]
  simp only [enc32,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem start (p : BitVec 64) (xs : List (BitVec 32)) (a t : Nat) :
    Slots p xs a t 0 = (p ↦ₛ enc32 xs) := by simp only [Slots,patched,counters,
      List.range_zero,List.map_nil,List.nil_append,List.drop_zero]

end Reduce

end Harness.Sha2.FBatch16

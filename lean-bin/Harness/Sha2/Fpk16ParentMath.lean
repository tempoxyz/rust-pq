import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Rows
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


namespace Path

/-- The first 22 bytes encode the parent address. At this width H fits
in one SHA-256 block. The batch engine changes the left 16-byte field to
the new hash and leaves the right 16-byte field unchanged. -/
def addr (d : Args) (j i : Nat) :=
  toSpec d.layer d.tree d.typ d.kp (BitVec.ofNat 32 (j+1))
    (BitVec.ofNat 32 (atIndex d i (j+1)))
def lhs (d : Args) (j i : Nat) := if atIndex d i j % 2 = 1 then auth d i j else atNode d i j
def rhs (d : Args) (j i : Nat) := if atIndex d i j % 2 = 1 then atNode d i j else auth d i j
def msg (d : Args) (j i : Nat) := pairBlk (addr d j i).compress (lhs d j i) (rhs d j i)
def hashed (d : Args) (j i : Nat) := pairBlk (addr d j i).compress (atNode d i (j+1)) (rhs d j i)
def stripe (d : Args) (j k : Nat) := (List.range k).flatMap (msg d j)
def processed (d : Args) (j : Nat) := (List.range d.k).flatMap (hashed d j)
def cnt (d : Args) (j z i : Nat) := BitVec.ofNat 32 (atIndex d i j + z)
def lanes (d : Args) (j z : Nat) := (List.range d.k).map (cnt d j z) ++ List.replicate (35-d.k) 0#32

variable {d : Args} {i j : Nat}
theorem lanes0 (d : Args) (z : Nat) : lanes d 0 z = d.padded z := rfl

theorem length35 (g : Good d 16) (j z : Nat) : (lanes d j z).length = 35 := by
  have := g.km
  simp only [lanes,List.length_append,List.length_map,List.length_range,List.length_replicate];omega

theorem value (g : Good d 16) (hi : i < d.k) (j z : Nat) (hz : z ≤ 1) :
    ((lanes d j z).getD i 0#32).toNat = atIndex d i j + z := by
  have := atIndex_bound d i j g hi
  rw [lanes,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hi),
    List.getElem?_map,List.getElem?_range hi]
  simp only [Option.map_some,Option.getD_some,cnt,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem authLength (g : Good d 16) (hi : i < d.k) (hj : j < d.a) :
    (auth d i j).length = 16 :=
  ProofLib.ByteSlice.slice_length _ _ _ (auth_range d i j g hi hj (by decide))

theorem lenPair (g : Good d 16) (hj : j < d.a) (i : Nat) (hi : i < d.k) :
    (lhs d j i).length = 16 ∧ (rhs d j i).length = 16 := by
  unfold lhs rhs
  split <;> simp only [authLength g hi hj,atNode_len,and_self]

theorem msgLen (g : Good d 16) (hj : j < d.a) (i : Nat) (hi : i < d.k) :
    (msg d j i).length = 64 :=
  pairBlk_length _ _ _ (adrs_compress_length _) (lenPair g hj i hi).1 (lenPair g hj i hi).2

theorem hashLen (g : Good d 16) (hj : j < d.a) (i : Nat) (hi : i < d.k) :
    (hashed d j i).length = 64 :=
  pairBlk_length _ _ _ (adrs_compress_length _) (atNode_len ..) (lenPair g hj i hi).2

theorem stripeLen (g : Good d 16) (hj : j < d.a) (k : Nat) (hk : k ≤ d.k) :
    (stripe d j k).length = 64*k :=
  Chunks.total k _ (fun i h => msgLen g hj i (Nat.lt_of_lt_of_le h hk))

theorem procLen (g : Good d 16) (hj : j < d.a) : (processed d j).length = 64*d.k :=
  Chunks.total d.k _ (hashLen g hj)

theorem node (d : Args) (j i : Nat) :
    atNode d i (j+1) = trunc16 (Spec.SHA256.compress (seedSt d.pk) (msg d j i)) := by
  rw [nextNode,msg,addr,nextIndex]
  unfold Xpk16.up adc lhs rhs
  split <;> rfl

theorem step_pair (st : List (BitVec 32)) (a : Spec.Adrs) (l r : List (BitVec 8)) (hl : l.length = 16) :
    cstep st (pairBlk a.compress l r) a.word3 =
      pairBlk a.compress (trunc16 (Spec.SHA256.compress st (pairBlk a.compress l r))) r := by
  have h18 := ac18_length a
  have h4 := toByte_length a.word3 4
  have hb : (pairBlk a.compress l r).take 18 ++ Spec.toByte a.word3 4 ++ (pairBlk a.compress l r).drop 22 =
      pairBlk a.compress l r := by
    simp only [pairBlk,compress_eq,List.append_assoc]
    rw [List.take_left' h18, show (22 : Nat) = 18 + 4 from rfl, drop_len_append _ _ _ _ h18,
      show (4 : Nat) = 4 + 0 from rfl, drop_len_append _ _ _ _ h4, List.drop_zero]
  simp only [cstep]
  rw [hb]
  have hac := adrs_compress_length a
  simp only [pairBlk,List.append_assoc]
  rw [List.take_left' hac, show (38 : Nat) = 22 + 16 from rfl, drop_len_append _ _ _ _ hac,
    show (16 : Nat) = 16 + 0 from rfl, drop_len_append _ _ _ _ hl, List.drop_zero]

theorem batchStep (g : Good d 16) (hj : j < d.a) :
    chainOut (seedSt d.pk) (stripe d j d.k) (lanes d (j+1) 0) (lanes d (j+1) 1) d.k =
      processed d j := by
  unfold chainOut processed stripe
  apply flatMap_range_congr
  intro i hi
  rw [Chunks.at_block _ _ (msgLen g hj) i hi,value g hi _ 0 (by decide),value g hi _ 1 (by decide)]
  have h : (addr d j i).word3 = atIndex d i (j+1) := by
    have := atIndex_bound d i (j+1) g hi
    simp only [addr,toSpec,BitVec.toNat_ofNat];omega
  simp only [citer,Nat.add_zero,Nat.add_sub_cancel_left,List.range_one,List.foldl_cons,List.foldl_nil]
  rw [hashed,node,msg,← h,step_pair _ _ _ _ (lenPair g hj i hi).1]

end Path

end Harness.Sha2.Fpk16

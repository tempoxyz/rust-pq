import Harness.Sha2.Fpk24Code
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xpk24Math
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

/- The vectorized FORS code prepares one SHA-256 block per tree.
   Lane i runs from index i to index i+1, hence performs exactly one F. -/

def raw (d : Args) (i : Nat) : List (BitVec 8) :=
  shortBlk (d.address i).compress (d.sk 24 i)

def leaf (d : Args) (i : Nat) : List (BitVec 8) :=
  trunc24 (Spec.SHA256.compress (seedSt d.pk) (raw d i))

def cooked (d : Args) (i : Nat) : List (BitVec 8) :=
  shortBlk (d.address i).compress (leaf d i)

def batch (d : Args) (k : Nat) := (List.range k).flatMap (raw d)
def output (d : Args) := (List.range d.k).flatMap (cooked d)
def leaves (d : Args) (k : Nat) := (List.range k).flatMap (leaf d)
def node (d : Args) (i : Nat) :=
  (Xpk24.climbR d.pk d.layer d.tree d.typ d.kp d.sig
    (d.start 24 i + 24) 0 d.a (leaf d i) (d.index i)).1
def roots (d : Args) (k : Nat) := (List.range k).flatMap (node d)
def result (d : Args) : List (BitVec 8) := (SF.sha512From (seedSt512 d.pk) 128 (d.rootAddress.compress ++ roots d d.k)).take 24

variable {d : Args} {i : Nat}

theorem raw_length (g : Good d 24) (i : Nat) (hi : i < d.k) : (raw d i).length = 64 :=
  shortBlk_length _ _ (adrs_compress_length _) (g.sk_length hi)

theorem leaf_length (d : Args) (i : Nat) : (leaf d i).length = 24 :=
  trunc24_length _ (SF256.compress_length _ _)

theorem cooked_length (d : Args) (i : Nat) : (cooked d i).length = 64 :=
  shortBlk_length _ _ (adrs_compress_length _) (leaf_length _ _)

theorem batch_length (g : Good d 24) (k : Nat) (hk : k ≤ d.k) : (batch d k).length = 64*k :=
  Chunks.total k _ (fun j h => raw_length g j (Nat.lt_of_lt_of_le h hk))

theorem output_length (d : Args) : (output d).length = 64*d.k :=
  Chunks.total _ _ (fun j _ => cooked_length d j)

theorem leaf_at (d : Args) (hi : i < d.k) :
    Spec.SHA256.blockAt (output d) i = cooked d i :=
  Chunks.at_block _ _ (fun j _ => cooked_length d j) _ hi

theorem apply_batch (g : Good d 24) :
    chainOut (seedSt d.pk) (batch d d.k) (d.padded 0) (d.padded 1) d.k = output d := by
  unfold chainOut output batch
  apply flatMap_range_congr
  intro j hj
  rw [Chunks.at_block _ _ (raw_length g) j hj,g.get_count hj 0 (by decide),g.get_count hj 1 (by decide)]
  have step : {d.address j with word3 := d.index j} = d.address j := by
    have b := g.index_bound hj
    simp [Args.address,toSpec,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show d.index j < 2^32 by omega)]
  simp only [citer, Nat.add_zero,Nat.add_sub_cancel_left,List.range_one,List.foldl_cons,List.foldl_nil]
  rw [raw, cstep_short _ _ _ _ (g.sk_length hj), step]
  rfl

theorem node_length (d : Args) (i : Nat) : (node d i).length = 24 :=
  Xpk24.climbF_length _ _ _ _ _ _ _ _ _ (leaf_length d i)

theorem leaves_len (d : Args) (k : Nat) : (leaves d k).length = 24*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [leaves,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
      leaf_length,← leaves,ih];omega

theorem roots_len (d : Args) (k : Nat) : (roots d k).length = 24*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [roots,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
      node_length,← roots,ih];omega

theorem reference (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 24) (g : Good d 24)
    (ha : p.a = d.a) (hk : p.k = d.k) (addr : Spec.Adrs) (hl : addr.layer = d.layer.toNat)
    (ht : addr.tree = d.tree.toNat) (hy : addr.typ = d.typ.toNat) (hp : addr.keypair = d.kp.toNat) :
    result d = Spec.forsPkFromSig p d.sig d.md d.pk addr := by
  rw [result,← T_eq p hf hn _ _ _ g.pk,Args.rootAddress, Shake.Fpk16.adrs_roots addr _ _ _ hl ht hp,
    Spec.forsPkFromSig]
  simp only [hk,ha,hn]
  refine congrArg (Spec.T p _ _) ?_
  unfold roots
  apply flatMap_range_congr
  intro j hj
  have hsig := g.range hj
  have hi : d.index j < 2^32 := by have := g.index_bound hj;omega
  have e : leaf d j = Spec.F p d.pk {addr with word2 := 0,word3 := d.index j}
      (Spec.block p d.sig (j*(d.a+1))) := by
    have h : Spec.block p d.sig (j*(d.a+1)) = d.sk 24 j := by
      simp only [Spec.block, hn,Args.sk,Args.start,ProofLib.ByteSlice.slice,Nat.mul_comm _ 24]
    rw [leaf,raw,Args.address,h,
      ← Shake.Climb16.adrs_eq addr d.layer d.tree d.typ d.kp hl ht hy hp 0 (d.index j) (by decide) hi,
      F_eq p hf hn _ _ _ g.pk (g.sk_length hj)]
  refine Eq.trans (Xpk24.climb_eq p hf hn d.pk d.sig (leaf d j) d.layer d.tree d.typ d.kp
    addr hl ht hy hp j d.digits[j]! d.a (j*(d.a+1)) g.pk (leaf_length ..)
    hsig (by have := g.am;omega) hi) ?_
  rw [e];rfl

end Harness.Sha2.Fpk24

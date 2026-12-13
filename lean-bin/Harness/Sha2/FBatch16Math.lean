import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

/- The intermediate blocks are kept, rather than replacing the block
loop by the output of a reference implementation. -/
def secret (d : Info) (i : Nat) : List (BitVec 8) :=
  trunc16 (Spec.SHA256.compress (seedSt d.pk) (shortBlk (d.addr 6#32 0 i).compress d.sk))

def leaf (d : Info) (i : Nat) : List (BitVec 8) :=
  trunc16 (Spec.SHA256.compress (seedSt d.pk) (shortBlk (d.addr 3#32 0 i).compress (secret d i)))

def parent (d : Info) (h i : Nat) (a b : List (BitVec 8)) : List (BitVec 8) :=
  trunc16 (Spec.SHA256.compress (seedSt d.pk) (pairBlk (d.addr 3#32 h i).compress a b))

def node (d : Info) : Nat → Nat → List (BitVec 8)
  | 0, i => leaf d i
  | h+1, i => parent d (h+1) i (node d h (2*i)) (node d h (2*i+1))

variable {d : Info} {i z : Nat}

theorem secret_len (d : Info) (i : Nat) : (secret d i).length = 16 :=
  trunc16_length _ (SF256.compress_length _ _)

theorem leaf_len (d : Info) (i : Nat) : (leaf d i).length = 16 :=
  trunc16_length _ (SF256.compress_length _ _)

theorem node_len (d : Info) (h i : Nat) : (node d h i).length = 16 := by
  cases h with
  | zero => exact leaf_len d i
  | succ h => exact trunc16_length _ (SF256.compress_length _ _)

theorem sk_ref (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16) (g : Valid d 16)
    (i : Nat) (hi : i < 2^32) (ad : Spec.Adrs) (hl : ad.layer = 0)
    (ht : ad.tree = d.tree.toNat) (hk : ad.keypair = d.kp.toNat) :
    secret d i = Spec.forsSkGen p d.sk d.pk ad i := by
  rw [Spec.forsSkGen,PRF_eq p hf hn _ _ _ g.pk g.sk,secret,addr_eq _ _ _ _ hi (by decide)]
  simp only [Spec.Adrs.setTypeAndClear,hl,ht,hk];rfl

theorem reference (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16) (g : Valid d 16)
    (ad : Spec.Adrs) (hl : ad.layer = 0) (ht : ad.tree = d.tree.toNat) (hy : ad.typ = 3)
    (hk : ad.keypair = d.kp.toNat) (f : Fits i z) (hz : z < 2^32) :
    node d z i = Spec.forsNode p d.sk i z d.pk ad := by
  induction z generalizing i with
  | zero =>
    have hi := f.bound
    rw [node,Spec.forsNode,← sk_ref p hf hn g i (by omega) ad hl ht hk,
      F_eq _ hf hn _ _ _ g.pk (secret_len d i),leaf,addr_eq _ _ _ _ (by omega) (by decide)]
    simp only [hl,ht,hy,hk];rfl
  | succ z ih =>
    have hi := f.bound
    rw [node,Spec.forsNode,← ih f.children.1 (by omega),← ih f.children.2 (by omega),
      H_eq _ hf hn _ _ _ _ g.pk (node_len _ _ _) (node_len _ _ _),parent,
      addr_eq _ _ _ _ (by omega) hz]
    simp only [hl,ht,hy,hk];rfl

def raw (d : Info) (i : Nat) := shortBlk (d.addr 6#32 0 i).compress d.sk
def stage (d : Info) (t : BitVec 32) (i : Nat) := shortBlk (d.addr t 0 i).compress (secret d i)
def hashed (d : Info) (i : Nat) := shortBlk (d.addr 3#32 0 i).compress (leaf d i)

def rows (f : Nat → List (BitVec 8)) (a k : Nat) :=
  (List.range k).flatMap fun j => f (a+j)

theorem raw_len (g : Valid d 16) (i : Nat) : (raw d i).length = 64 :=
  shortBlk_length _ _ (adrs_compress_length _) g.sk

theorem stage_len (d : Info) (t : BitVec 32) (i : Nat) : (stage d t i).length = 64 :=
  shortBlk_length _ _ (adrs_compress_length _) (secret_len _ _)

theorem hash_len (d : Info) (i : Nat) : (hashed d i).length = 64 :=
  shortBlk_length _ _ (adrs_compress_length _) (leaf_len _ _)

theorem lengthRows (f : Nat → List (BitVec 8)) (m : Nat) (hf : ∀ j, (f j).length = m) (a k : Nat) :
    (rows f a k).length = m*k :=
  flat_length _ (fun i => hf (a+i)) k

theorem rows_inc (f : Nat → List (BitVec 8)) (a k : Nat) :
    rows f a (k+1) = rows f a k ++ f (a+k) := by
  simp [rows,List.range_succ]

theorem batch (d : Info) (a count : Nat) (lim : a+count < 2^32)
    (src dst : Nat → List (BitVec 8)) (hlen : ∀ i,(src i).length = 64)
    (step : ∀ j, j < 2^32 → cstep (seedSt d.pk) (src j) j = dst j) :
    chainOut (seedSt d.pk) (rows src a count) (lanes a 0 count) (lanes a 1 count) count =
      rows dst a count := by
  unfold chainOut rows
  apply flatMap_range_congr
  intro j hj
  rw [Chunks.at_block _ _ (fun k _ => hlen (a+k)) j hj,getL _ _ _ _ hj lim (by decide),getL _ _ _ _ hj lim (by decide)]
  simp only [citer,Nat.add_zero,Nat.add_sub_cancel_left,List.range_one,List.foldl_cons,List.foldl_nil]
  exact step _ (by omega)

theorem firstPass (g : Valid d 16) (a k : Nat) (lim : a+k < 2^32) :
    chainOut (seedSt d.pk) (rows (raw d) a k) (lanes a 0 k) (lanes a 1 k) k =
      rows (stage d 6#32) a k := by
  apply batch d a k lim _ _ (raw_len g)
  intro j hj
  rw [raw, cstep_short _ _ _ _ g.sk, stage, secret,addr_eq _ _ _ _ hj (by decide)]

theorem secondPass (d : Info) (a k : Nat) (lim : a+k < 2^32) :
    chainOut (seedSt d.pk) (rows (stage d 3#32) a k) (lanes a 0 k) (lanes a 1 k) k =
      rows (hashed d) a k := by
  apply batch d a k lim _ _ (stage_len d _)
  intro j hj
  rw [stage, cstep_short _ _ _ _ (secret_len _ _),hashed,leaf,addr_eq _ _ _ _ hj (by decide)]

end Harness.Sha2.FBatch16

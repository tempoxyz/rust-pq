/- Index arithmetic shared by the three SHA-2 FORS recovery routines. -/
import Harness.Shake.Fpk16Spec
import Harness.Shake.Fpk24Push
import Harness.Sha2.Chunks

open Arm64 ProofLib Harness.Adrs

namespace Harness.Sha2.Forest
arm64_proof_prelude

/-- Fields of the call, including the address passed on the stack. The
last two address words are writable only by the caller. -/
structure Args where
  out : BitVec 64
  sigp : BitVec 64
  mdp : BitVec 64
  ctx : BitVec 64
  ap : BitVec 64
  layer : BitVec 32
  tree : BitVec 64
  typ : BitVec 32
  kp : BitVec 32
  pk : List (BitVec 8)
  sig : List (BitVec 8)
  md : List (BitVec 8)
  a : Nat
  k : Nat

structure Good (d : Args) (n : Nat) : Prop where
  pk : d.pk.length = n
  sig : n * (d.k * (d.a+1)) ≤ d.sig.length
  md : (d.a*d.k+7)/8 ≤ d.md.length
  sl : d.sig.length < 2^32
  ml : d.md.length < 2^32
  ap : 0 < d.a
  am : d.a ≤ 14
  kp : 2 ≤ d.k
  km : d.k ≤ 35

def Args.digits (d : Args) := Spec.base2b d.md d.a d.k
def Args.index (d : Args) (i : Nat) := i * 2^d.a + d.digits[i]!
def Args.start (d : Args) (n i : Nat) := n * (i * (d.a+1))
def Args.sk (d : Args) (n i : Nat) := ProofLib.ByteSlice.slice d.sig (d.start n i) n
def Args.address (d : Args) (i : Nat) :=
  toSpec d.layer d.tree d.typ d.kp 0#32 (BitVec.ofNat 32 (d.index i))
def Args.rootAddress (d : Args) := toSpec d.layer d.tree 4#32 d.kp 0#32 0#32
def Args.counters (d : Args) (j k : Nat) :=
  (List.range k).map fun i => BitVec.ofNat 32 (d.index i + j)
def Args.padded (d : Args) (j : Nat) := d.counters j d.k ++ List.replicate (35-d.k) 0#32

variable {d : Args} {n i : Nat}

theorem Args.dl (d : Args) : d.digits.length = d.k := Shake.Fpk16.b2bGo_length ..

theorem Args.lt (d : Args) (hi : i < d.k) : d.digits[i]! < 2^d.a := by
  have h : i < d.digits.length := by rw [d.dl];exact hi
  rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  exact Shake.Fpk16.b2bGo_lt d.md d.a d.k 0 0 0 _ (List.getElem_mem h)

theorem Good.index_bound (g : Good d n) (hi : i < d.k) : d.index i + 1 < 2^32 := by
  have pow : 2^d.a ≤ 2^14 := Nat.pow_le_pow_right (by decide) g.am
  have h := Nat.mul_le_mul (Nat.le_trans (Nat.succ_le_of_lt hi) g.km) pow
  rw [Nat.succ_mul] at h
  unfold Args.index
  have := d.lt hi
  omega

theorem Good.range (g : Good d n) (hi : i < d.k) :
    d.start n i + n + n*d.a ≤ d.sig.length := by
  have h := Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_right (d.a+1) hi)) g.sig
  unfold Args.start
  rw [Nat.succ_mul,Nat.mul_add n,Nat.mul_add n d.a,Nat.mul_one] at h
  omega

theorem Good.sk_length (g : Good d n) (hi : i < d.k) : (d.sk n i).length = n := by
  have := g.range hi
  simp only [Args.sk,ProofLib.ByteSlice.slice,List.length_take,List.length_drop]
  omega

theorem Args.start_inc (d : Args) (n i : Nat) :
    d.start n (i+1) = d.start n i + n * (d.a + 1) := by
  rw [Args.start,Args.start,Nat.succ_mul, Nat.mul_add n]

theorem Args.count_len (d : Args) (j k : Nat) : (d.counters j k).length = k := by
  simp [counters]

theorem Good.padded_length (g : Good d n) (j : Nat) : (d.padded j).length = 35 := by
  rw [Args.padded,List.length_append,d.count_len,List.length_replicate]
  have := g.km;omega

theorem Good.get_count (g : Good d n) (hi : i < d.k) (j : Nat) (hj : j ≤ 1) :
    ((d.padded j).getD i 0#32).toNat = d.index i + j := by
  have h := g.index_bound hi
  rw [Args.padded,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [Args.count_len];exact hi),Args.counters,
    List.getElem?_map,List.getElem?_range hi]
  simp only [Option.map_some,Option.getD_some,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

end Harness.Sha2.Forest

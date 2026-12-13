/- Indices and lane counters for the batched SHA-2 FORS trees.
The checked end counter is one past the leaf index, hence a strict bound. -/
import Harness.Sha2.Forest
import Harness.Perm
import Harness.MemOps
open Arm64 ProofLib Harness.MemOps Harness.Adrs

namespace Harness.Sha2.FTree
arm64_proof_prelude

/-- The signer invokes FORS at layer zero with domain FORS_TREE. Its two
scratch address words are never consumed by the tree calculation. -/
structure Info where
  skp : BitVec 64
  seed : BitVec 64
  ap : BitVec 64
  tree : BitVec 64
  kp : BitVec 32
  pk : List (BitVec 8)
  sk : List (BitVec 8)

structure Valid (d : Info) (n : Nat) : Prop where
  pk : d.pk.length = n
  sk : d.sk.length = n

def Info.addr (d : Info) (t : BitVec 32) (h i : Nat) :=
  toSpec 0#32 d.tree t d.kp (BitVec.ofNat 32 h) (BitVec.ofNat 32 i)

def Info.A (d : Info) : SepProp :=
  (d.ap ↦₆₄ d.tree) ∗ ((d.ap + 8#64) ↦₃₂ 0#32) ∗
  ((d.ap + 12#64) ↦₃₂ 3#32) ∗ ((d.ap + 16#64) ↦₃₂ d.kp)

def Info.Reg (d : Info) (out : BitVec 64) (i z : Nat) (s : State) : Prop :=
  s.readReg64 .x0 = out ∧ s.readReg64 .x1 = d.skp ∧
  s.readReg64 .x2 = BitVec.ofNat 64 i ∧ s.readReg64 .x3 = BitVec.ofNat 64 z ∧
  s.readReg64 .x4 = d.seed ∧ s.readReg64 .x5 = d.ap

def Fits (i z : Nat) := (i+1)*2^z < 2^32

variable {d : Info} {i j z h k t : Nat}

theorem Fits.bound (f : Fits i z) : i+1 < 2^32 :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) f

theorem Fits.children (f : Fits i (z+1)) : Fits (2*i) z ∧ Fits (2*i+1) z := by
  have h : Fits (2*i+1) z := by
    unfold Fits at *
    rw [show 2*i+1+1 = (i+1)*2 by omega,Nat.mul_assoc,← Nat.pow_succ']
    exact f
  exact ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) h, h⟩

theorem Fits.level (f : Fits i z) (hj : j ≤ z) :
    (i*2^(z-j)+2^(z-j))*2^j < 2^32 := by
  rw [← Nat.succ_mul,Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel hj]
  exact f

theorem Fits.range (f : Fits i z) (hj : j ≤ z) :
    i*2^(z-j)+2^(z-j) < 2^32 :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) (f.level hj)

theorem Fits.atLevel (f : Fits i z) (hj : j ≤ z) (hk : k < 2^(z-j)) :
    Fits (i*2^(z-j)+k) j := by
  have l := f.level hj
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2^j) (by omega)) l

theorem wide (h : z ≤ 7) : 2^z ≤ 128 := Nat.pow_le_pow_right (by decide) h

theorem norm (v : Nat) (hm : v < 2^32) : (BitVec.ofNat 32 v).toNat = v :=
  Nat.mod_eq_of_lt hm

theorem addr_eq (d : Info) (t : BitVec 32) (h i : Nat) (hi : i < 2^32) (hh : h < 2^32) :
    d.addr t h i = ⟨0,d.tree.toNat,t.toNat,d.kp.toNat,h,i⟩ := by
  simp only [Info.addr,toSpec,norm i hi,norm h hh];rfl

def counters (start shift count : Nat) : List (BitVec 32) :=
  (List.range count).map fun j => BitVec.ofNat 32 (start+j+shift)

def lanes (start shift count : Nat) :=
  counters start shift count ++ List.replicate (128-count) 0#32

theorem lenC (start shift count : Nat) : (counters start shift count).length = count := by
  simp [counters]

theorem lenL (start shift count : Nat) (hc : count ≤ 128) :
    (lanes start shift count).length = 128 := by
  rw [lanes,List.length_append,lenC,List.length_replicate];omega

theorem getL (start shift count j : Nat) (hj : j < count) (hb : start+count < 2^32) (hs : shift ≤ 1) :
    ((lanes start shift count).getD j 0#32).toNat = start+j+shift := by
  rw [lanes,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [lenC];exact hj),counters,
    List.getElem?_map,List.getElem?_range hj]
  simp only [Option.map_some,Option.getD_some,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem snocC (start shift m : Nat) :
    counters start shift (m+1) =
      counters start shift m ++ [BitVec.ofNat 32 (start+m+shift)] := by
  simp [counters,List.range_succ]

theorem flat_length {a : Nat} (f : Nat → List (BitVec 8)) (hf : ∀ i, (f i).length = a)
    (k : Nat) : ((List.range k).flatMap f).length = a*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,hf,ih,Nat.mul_succ]

end Harness.Sha2.FTree

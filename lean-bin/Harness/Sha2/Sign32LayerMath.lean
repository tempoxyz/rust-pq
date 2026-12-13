import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32LayerJoin
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Vfy32LayerTail
import Harness.Sha2.Vfy32LayerCall
import Harness.Shake.Sign16Layer
import Harness.Shake.Sig16HMath
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude


open Harness.Shake.Sign16 (VJ VJg vj_empty vjg_full vjg_put vjg_grow vj_room vj_put ult_nat)
/-- The final root is not consumed. The final layer takes the copy branch;
every other layer runs the linked XMSS public-key routine. -/
abbrev HtState := List (BitVec 8) × List (BitVec 8) × Nat × Nat

def hypertreeStep (pk sk : List (BitVec 8)) (hp d : Nat) (x : HtState) (L : Nat) : HtState :=
  let (data,msg,T,i) := x
  let sig := (pathSig pk sk msg (BitVec.ofNat 32 L) (BitVec.ofNat 64 T) (BitVec.ofNat 32 i) hp)
  (data ++ sig, stepRoot pk msg sig L d (BitVec.ofNat 64 T) (BitVec.ofNat 32 i) hp,
    T >>> hp, T % 2^hp)

def inBounds (x : HtState) (hp L : Nat) : Prop :=
  x.1.length = L*(2144+32*hp) ∧ x.2.1.length = 32 ∧ x.2.2.1 < 2^64 ∧ x.2.2.2 < 2^hp

theorem boundsStep (pk sk : List (BitVec 8)) (hp d L : Nat) (x : HtState) (v : inBounds x hp L) :
    inBounds (hypertreeStep pk sk hp d x L) hp (L+1) := by
  rcases x with ⟨data,msg,T,i⟩
  obtain ⟨sigL,hm,ht,_⟩ := v
  dsimp only at sigL hm ht
  refine ⟨?_,stepRoot_length _ _ _ _ _ _ _ _ hm, Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ht,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  simp only [hypertreeStep,List.length_append, sigL,pathLength _ _ _ _ _ _ _ hm, Nat.succ_mul]

theorem sliceBound (L hp : Nat) (hL : L < 22) (hh : hp ≤ 9) : L*(2144+32*hp)+(2144+32*hp) ≤ 54000 := by
  rw [← Nat.succ_mul]
  exact Nat.le_trans (Nat.mul_le_mul (show L+1 ≤ 22 by omega) (show (2144+32*hp) ≤ 2432 by omega)) (by decide)

theorem htAgreement (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 32) (hl : p.lgw = 4)
    (pk sk : List (BitVec 8)) (hpk : pk.length = 32) (hsk : sk.length = 32)
    (hd : p.d ≤ 22) (hh : p.hp ≤ 9) (r : Nat) :
    ∀ (L : Nat) (x : HtState), L+r=p.d → inBounds x p.hp L →
    ((List.range' L r).foldl (hypertreeStep pk sk p.hp p.d) x).1 =
      ((List.range' L r).foldl (Shake.Sig16.htLayerS p sk pk) x).1 := by
  induction r with
  | zero => intros;rfl
  | succ r ih =>
    rintro L ⟨data,msg,T,i⟩ lr ok
    have ok' := boundsStep pk sk p.hp p.d L _ ok
    obtain ⟨_,hm,ht,hi⟩ := ok
    dsimp only at hm ht hi
    have hi32 : i < 2^32 := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
    have si := ofNat_toNat32 i hi32
    let ad := { Spec.Adrs.zero with layer := L,tree := T }
    have la : ad.layer = (BitVec.ofNat 32 L).toNat := by
      simp only [ad,BitVec.toNat_ofNat];omega
    have tr : ad.tree = (BitVec.ofNat 64 T).toNat := by
      simp only [ad,BitVec.toNat_ofNat];omega
    have eq := pathAgrees p hf hn hl pk sk msg (BitVec.ofNat 32 L) (BitVec.ofNat 64 T)
      (BitVec.ofNat 32 i) hpk hsk hm ad la tr (by rw [si];exact hi) hh
    simp only [List.range'_succ,List.foldl_cons]
    rw [ih (L+1) _ (by omega) ok']
    cases r with
    | zero =>
      simp only [List.range'_zero,List.foldl_nil,hypertreeStep,Shake.Sig16.htLayerS,eq,si,ad]
    | succ r =>
      congr 2
      simp only [hypertreeStep,Shake.Sig16.htLayerS,stepRoot,ite_eq_left (by omega : L+1<p.d)]
      rw [Xpk32.root_eq p hf hn hl p.hp rfl (by omega) pk _ msg hm hpk
        (by rw [pathLength _ _ _ _ _ _ _ hm];exact Nat.le_refl _) _ _ _ ad la tr]
      rw [eq,si]

def htBytes (pk sk msg : List (BitVec 8)) (T i hp d : Nat) :=
  ((List.range' 0 d).foldl (hypertreeStep pk sk hp d) ([],msg,T,i)).1

theorem htAgrees (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 32) (hl : p.lgw = 4)
    (pk sk msg : List (BitVec 8)) (hpk : pk.length = 32) (hsk : sk.length = 32) (hmsg : msg.length = 32)
    (hd : p.d ≤ 22) (hh : p.hp ≤ 9) (T i : Nat) (ht : T < 2^64) (hi : i < 2^p.hp) :
    htBytes pk sk msg T i p.hp p.d = Spec.htSign p msg sk pk T i := by
  rw [htBytes,Shake.Sig16.htSign_fold,List.range_eq_range']
  exact htAgreement p hf hn hl pk sk hpk hsk hd hh p.d 0 _ (Nat.zero_add _) ⟨by simp,hmsg,ht,hi⟩

end Harness.Sha2.Sign32

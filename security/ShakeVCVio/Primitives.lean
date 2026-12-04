import ShakeVCVio.Sponge
import MLink.ShakePrimitives
import HashSig.SLHDSA.Security.ByteConformance

/-! rust-pq's SHAKE primitive bundle is VCVio's. -/
namespace ShakeVCVio
open SLHDSA SLHDSA.Concrete MLink

theorem cv_shake256 (P : ByteArray) (n : Nat) :
    cv (Spec.shake256 (spA P) n) = (VCVio.Algorithms.Keccak.shake256 P n).data.toList := by
  rw [spA, sp, ← shake256_eq, cv, List.map_map]
  conv_rhs => rw [← List.map_id (VCVio.Algorithms.Keccak.shake256 P n).data.toList]
  apply List.map_congr_left
  intro b _
  simp

theorem hash_eq (P : ByteArray) (n : Nat) :
    ShakeSecurity.hash (spA P) n = byteArrayPrefixOrZero (VCVio.Algorithms.Keccak.shake256 P n) n := by
  apply Vector.toList_inj.mp
  rw [toList_byteArrayPrefixOrZero_shake256, ← cv_shake256]
  rfl

theorem sp_flatten {n : Nat} (xs : List (Bytes n)) : sp (xs.map Vector.toList).flatten = nds xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change sp (x.toList ++ (xs.map Vector.toList).flatten) = nd x ++ nds xs
    rw [sp_append, ih]
    rfl

theorem spA_append (a b : ByteArray) : spA (a ++ b) = spA a ++ spA b := by
  simp [spA, ByteArray.data_append]

@[simp] theorem spA_bytes {n : Nat} (v : Bytes n) : spA (bytesToByteArray v) = nd v := rfl

@[simp] theorem spA_concat {n : Nat} (ys : List (Bytes n)) : spA (concatBytes ys) = nds ys := by
  rw [spA, toList_data_concatBytes, sp_flatten]

@[simp] theorem spA_address (a : Adrs) : spA (shakeAddress a) = nd a.toVector := rfl

@[simp] theorem spA_list (l : List UInt8) : spA (ByteArray.mk l.toArray) = sp l := rfl

/-- **The primitive bundles agree.** -/
theorem primitives_eq (p : Params) : ShakeSecurity.primitives p = shakePrimitives p := by
  unfold ShakeSecurity.primitives shakePrimitives
  congr 1
  · congr 1
    · funext pk sk a
      rw [shakePRF, ← hash_eq]
      simp only [spA_append, spA_bytes, spA_address]
    · funext sk rand msg
      rw [shakePRFmsg, ← hash_eq]
      simp only [spA_append, spA_bytes, spA_list]
  · funext pk key ys
    rw [shakeThash, ← hash_eq]
    simp only [spA_append, spA_bytes, spA_concat, shakeAddressKey]
  · funext r pk root msg
    rw [shakeHmsg, ← hash_eq]
    simp only [spA_append, spA_bytes, spA_list]

theorem prims_eq (S : Sha2Set) : ShakeSecurity.prims S = shakePrimitives S.vp.params :=
  primitives_eq _

end ShakeVCVio


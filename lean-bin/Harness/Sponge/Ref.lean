/-
List-level reference for `Sponge::finish` (pad, permute, squeeze), in the form the machine-code
proof uses, and `finishRef_eq_spec`: it equals the repository's FIPS 202 sponge
(`Spec.Keccak.finalize` then `Spec.Keccak.squeeze`).
-/
import KeccakBin.SpecLink
import KeccakBin.Proof
import Spec.Shake256

namespace Harness.Sponge
open KeccakBin

abbrev Lanes := Ref.Lanes

/-- XOR `v` into lane `i`. -/
def xorLane (L : Lanes) (i : Nat) (v : BitVec 64) : Lanes := L.set i (L.getD i 0 ^^^ v)

/-- SHAKE padding at rate position `pos`: domain bits and first pad bit `0x1f`, last pad bit at
the top of byte 135 (lane 16). -/
def pad (L : Lanes) (pos : Nat) : Lanes :=
  xorLane (xorLane L (pos / 8) (0x1f#64 <<< (8 * (pos % 8)))) 16 (1#64 <<< 63)

/-- Byte `k` of the rate, little-endian within lanes. -/
def byteAt (A : Lanes) (k : Nat) : BitVec 8 := (A.getD (k / 8) 0 >>> (8 * (k % 8))).setWidth 8

/-- `m` output bytes from block `A` at rate position `k`, permuting when the block is used up. -/
def sqz : Lanes → Nat → Nat → List (BitVec 8)
  | _, _, 0 => []
  | A, k, m + 1 =>
    if k = 136 then byteAt (Ref.keccakF A) 0 :: sqz (Ref.keccakF A) 1 m
    else byteAt A k :: sqz A (k + 1) m

/-- What `Sponge::finish` writes to `out[..n]` for lanes `L` and absorbed position `pos`. -/
def finishRef (L : Lanes) (pos n : Nat) : List (BitVec 8) := sqz (Ref.keccakF (pad L pos)) 0 n

theorem xorLane_length (L : Lanes) (i : Nat) (v : BitVec 64) :
    (xorLane L i v).length = L.length := by simp [xorLane]

theorem pad_length (L : Lanes) (pos : Nat) : (pad L pos).length = L.length := by
  simp [pad, xorLane_length]

theorem keccakF_toArray (L : Lanes) (hL : L.length = 25) :
    Spec.Keccak.permute L.toArray = (Ref.keccakF L).toArray := by
  rw [SpecLink.keccakF_eq_spec L hL]

theorem keccakF_length (L : Lanes) (hL : L.length = 25) : (Ref.keccakF L).length = 25 :=
  KeccakBin.Proof.foldl_round_length _ _ hL

theorem getElem!_toArray (L : Lanes) (i : Nat) : L.toArray[i]! = L.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, getElem!_def]
  cases L[i]? <;> rfl

theorem xorByte_toArray (L : Lanes) (pos : Nat) (b : BitVec 8) :
    Spec.Keccak.xorByte L.toArray pos b =
      (xorLane L (pos / 8) (b.zeroExtend 64 <<< (8 * (pos % 8)))).toArray := by
  unfold Spec.Keccak.xorByte xorLane
  rw [getElem!_toArray]
  apply Array.ext'; simp

theorem extractByte_toArray (A : Lanes) (k : Nat) :
    Spec.Keccak.extractByte A.toArray k = byteAt A k := by
  unfold Spec.Keccak.extractByte byteAt; rw [getElem!_toArray]

theorem squeeze_toArray (A : Lanes) (hA : A.length = 25) (k m : Nat) :
    Spec.Keccak.squeeze A.toArray k m = sqz A k m := by
  induction m generalizing A k with
  | zero => rfl
  | succ m ih =>
    unfold Spec.Keccak.squeeze sqz
    by_cases hk : k = 136
    · simp only [hk, ite_true, keccakF_toArray A hA, extractByte_toArray,
        ih _ (keccakF_length A hA)]
    · simp only [hk, ite_false, extractByte_toArray, ih A hA]

theorem finishRef_eq_spec (L : Lanes) (hL : L.length = 25) (pos n : Nat) :
    finishRef L pos n = Spec.Keccak.squeeze (Spec.Keccak.finalize (L.toArray, pos)) 0 n := by
  unfold finishRef Spec.Keccak.finalize
  rw [xorByte_toArray, xorByte_toArray, keccakF_toArray _ (by simp [xorLane_length, hL]),
    squeeze_toArray _ (keccakF_length _ (by simp [xorLane_length, hL]))]
  have h80 : (128 : BitVec 8).zeroExtend 64 <<< (8 * (135 % 8)) = 1#64 <<< 63 := by decide
  have h1f : (31 : BitVec 8).zeroExtend 64 = 0x1f#64 := by decide
  have h16 : 135 / 8 = 16 := rfl
  dsimp only
  rw [h80, h1f, h16]; rfl

end Harness.Sponge

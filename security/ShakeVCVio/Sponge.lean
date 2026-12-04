import Spec.Shake256
import VCVio.Algorithms.Keccak
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# rust-pq's SHAKE256 is VCVio's SHAKE256

'Spec.shake256' (rust-pq, 'lean/Spec/Shake256.lean') absorbs byte by byte into an
'Array (BitVec 64)' state, pads with '0x1f … 0x80' in 'finalize', and squeezes byte by byte.
'VCVio.Algorithms.Keccak.shake256' pads the 'ByteArray' input first, absorbs whole 136-byte blocks
into an 'Array UInt64' state and squeezes whole blocks. 'shake256_eq' proves they agree on every
input and output length, with bytes and lanes related by 'UInt8.toBitVec' and 'UInt64.toBitVec':

1. 'round_L', 'f1600_L': one round, and the 24-round permutation, commute with 'L = map toBitVec'.
2. 'SpecSponge.absorb_spec': rust-pq's 'finalize' equals feeding VCVio's padding bytes.
3. 'blocks_L', 'absorb_L': byte-wise absorption of a padded input is VCVio's block absorption.
4. 'SpecSponge.sq_blocks', 'sfb_V', 'squeeze_V': the byte-wise squeeze is VCVio's block squeeze.
-/

namespace ShakeVCVio
open VCVio.Algorithms

/-- VCVio's lanes as rust-pq's lanes. -/
def L (s : Array UInt64) : Spec.Keccak.State := s.map UInt64.toBitVec

@[simp] theorem L_getElem! (s : Array UInt64) (i : Nat) : (L s)[i]! = s[i]!.toBitVec := by
  unfold L
  by_cases h : i < s.size
  · simp [h]
  · simp [h]; rfl

@[simp] theorem L_size (s : Array UInt64) : (L s).size = s.size := by simp [L]

theorem rotl64_toBitVec (x : UInt64) (n : Nat) (h : n < 64) :
    (Keccak.rotl64 x n).toBitVec = x.toBitVec.rotateLeft n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Keccak.rotl64, BitVec.rotateLeft_def, BitVec.ushiftRight_eq_zero]
  · simp [Keccak.rotl64, BitVec.rotateLeft_def, Nat.mod_eq_of_lt h,
      Nat.mod_eq_of_lt (show 64 - n < 64 by omega)]

theorem piLUT_eq : Keccak.piLUT = #[0, 10, 20, 5, 15, 16, 1, 11, 21, 6, 7, 17, 2, 12, 22, 23, 8, 18, 3, 13, 14, 24, 9, 19, 4] := by
  decide

def srcIdx (j : Nat) : Nat := (j % 5 + 3 * (j / 5)) % 5 + 5 * (j % 5)

theorem B_eq (f : Nat → UInt64) :
    (List.range 25).foldl (fun B' i => B'.set! Keccak.piLUT[i]! (f i)) (Array.replicate 25 0) =
      Array.ofFn (n := 25) (fun j => f (srcIdx j.val)) := by
  rw [piLUT_eq]
  simp [List.range_succ]
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.size_setIfInBounds, Array.size_replicate] at h1
    simp only [Array.getElem_ofFn]
    interval_cases j <;> simp [srcIdx]

theorem range_map {α} (n : Nat) (f : Nat → α) :
    (List.range n).toArray.map f = Array.ofFn (n := n) (fun i => f i.val) := by
  apply Array.ext
  · simp
  · intro i h1 h2; simp

theorem ofFn_set!_zero {α} {n : Nat} (f : Fin (n+1) → α) (v : α) :
    (Array.ofFn f).set! 0 v = Array.ofFn (fun i => if i.val = 0 then v else f i) := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.set!_eq_setIfInBounds, Array.getElem_ofFn]
    by_cases hi : i = 0
    · subst hi; simp
    · have h3 : i < (Array.ofFn f).size := by simpa using h2
      rw [Array.getElem_setIfInBounds_ne h3 (fun h => hi h.symm)]
      simp only [Array.getElem_ofFn, hi, ite_false]

theorem L_ofFn {n : Nat} (f : Fin n → UInt64) : L (Array.ofFn f) = Array.ofFn (fun i => (f i).toBitVec) := by
  apply Array.ext
  · simp
  · intro i h1 h2; simp [L]

set_option maxHeartbeats 2000000 in
theorem round_L (s : Array UInt64) (c : UInt64) :
    L (Keccak.round s c) = Spec.Keccak.round (L s) c.toBitVec := by
  unfold Keccak.round
  simp only [B_eq, range_map, ofFn_set!_zero, L_ofFn, Spec.Keccak.round, Id.run]
  congr 1
  funext i
  fin_cases i <;>
    simp [Spec.Keccak.chi, Spec.Keccak.rhoPi, Spec.Keccak.theta,
        Spec.Keccak.delta, Spec.Keccak.parity, Spec.Keccak.rotations, Keccak.rhoLUT, srcIdx,
        rotl64_toBitVec]


/-! ## The permutation -/

theorem rc_toList :
    Spec.Keccak.rc.toList = (List.range 24).map (fun r => (Keccak.roundConstants[r]!).toBitVec) := by
  decide

theorem foldl_round_L (l : List Nat) (s : Array UInt64) :
    L (l.foldl (fun s r => Keccak.round s Keccak.roundConstants[r]!) s) =
      l.foldl (fun a r => Spec.Keccak.round a (Keccak.roundConstants[r]!).toBitVec) (L s) := by
  induction l generalizing s with
  | nil => rfl
  | cons r l ih => simp only [List.foldl_cons, ih, round_L]

theorem f1600_L (s : Array UInt64) : L (Keccak.f1600 s) = Spec.Keccak.permute (L s) := by
  rw [Keccak.f1600, foldl_round_L, Spec.Keccak.permute, ← Array.foldl_toList, rc_toList,
    List.foldl_map]


/-! ## rust-pq's byte-at-a-time sponge -/

namespace SpecSponge
open Spec Spec.Keccak

def xorFrom (a : State) (pos : Nat) : List Byte → State
  | [] => a
  | b :: l => xorFrom (xorByte a pos b) (pos + 1) l

theorem feed_partial (a : State) (pos : Nat) (l : List Byte) (h : pos + l.length < 136) :
    l.foldl feed (a, pos) = (xorFrom a pos l, pos + l.length) := by
  induction l generalizing a pos with
  | nil => rfl
  | cons b l ih =>
    simp only [List.length_cons] at h
    have h1 : pos + 1 ≠ 136 := by omega
    simp only [List.foldl_cons, feed, h1, ite_false, xorFrom, List.length_cons]
    rw [ih _ _ (by omega)]
    congr 1; omega

theorem feed_full (a : State) (pos : Nat) (l : List Byte) (h : pos + l.length = 136) (hl : l ≠ []) :
    l.foldl feed (a, pos) = (permute (xorFrom a pos l), 0) := by
  induction l generalizing a pos with
  | nil => exact absurd rfl hl
  | cons b l ih =>
    simp only [List.length_cons] at h
    rcases l with _ | ⟨c, l⟩
    · have h1 : pos + 1 = 136 := by omega
      simp [feed, h1, xorFrom]
    · have h1 : pos + 1 ≠ 136 := by simp at h; omega
      have hf : feed (a, pos) b = (xorByte a pos b, pos + 1) := by simp [feed, h1]
      rw [List.foldl_cons, hf, ih _ _ (by simp at h ⊢; omega) (by simp)]
      rfl

theorem feed_snd (a : State) (pos : Nat) (l : List Byte) (h : pos < 136) :
    (l.foldl feed (a, pos)).2 = (pos + l.length) % 136 := by
  induction l generalizing a pos with
  | nil => simp [Nat.mod_eq_of_lt h]
  | cons b l ih =>
    simp only [List.foldl_cons, feed, List.length_cons]
    split
    · rw [ih _ _ (by omega)]; omega
    · rw [ih _ _ (by omega)]; congr 1; omega

theorem xorByte_zero (a : State) (p : Nat) : xorByte a p 0 = a := by
  unfold xorByte
  have h0 : ((0 : Byte).zeroExtend 64 <<< (8 * (p % 8))) = 0 := by simp
  rw [h0]
  by_cases h : p / 8 < a.size
  · apply Array.ext
    · simp
    · intro j _ _
      rw [Array.getElem_setIfInBounds]
      split
      · subst_vars
        rw [getElem!_pos a (p / 8) h]
        exact BitVec.xor_zero
      · rfl
  · exact Array.setIfInBounds_eq_of_size_le (by omega)

theorem feed_zeros (a : State) (p m : Nat) (h : p + m < 136) :
    (List.replicate m (0 : Byte)).foldl feed (a, p) = (a, p + m) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    have h1 : p + 1 ≠ 136 := by omega
    simp only [List.replicate_succ, List.foldl_cons, feed, h1, ite_false, xorByte_zero]
    rw [ih _ (by omega)]; congr 1; omega

theorem xorByte_135 (a : State) :
    xorByte (xorByte a 135 0x1f) 135 0x80 = xorByte a 135 0x9f := by
  unfold xorByte
  by_cases h : 135 / 8 < a.size
  · have hg : ∀ v : Lane, (a.setIfInBounds (135 / 8) v)[135 / 8]! = v := by
      intro v; rw [getElem!_pos _ _ (by simpa using h)]; simp
    rw [hg, Array.setIfInBounds_setIfInBounds, BitVec.xor_assoc]
    congr 2
  · have hs : a.size ≤ 135 / 8 := by omega
    simp only [Array.setIfInBounds_eq_of_size_le hs]

/-- The padding bytes VCVio appends at rate 136 with domain byte 0x1f, as rust-pq bytes. -/
def padList (pos : Nat) : Bytes :=
  (if 136 - pos = 1 then [(0x1f : UInt8) ||| 0x80]
   else (0x1f : UInt8) :: (List.replicate (136 - pos - 2) 0 ++ [0x80])).map UInt8.toBitVec

theorem feed_pad (a : State) (pos : Nat) (h : pos < 136) :
    (padList pos).foldl feed (a, pos) = (finalize (a, pos), 0) := by
  unfold padList finalize
  by_cases hp : pos = 135
  · subst hp
    simp [feed]
    exact congrArg permute (xorByte_135 a).symm
  · have h1 : ¬ 136 - pos = 1 := by omega
    simp only [h1, ite_false, List.map_cons, List.map_append, List.map_replicate, List.map_nil,
      List.foldl_cons, List.foldl_append]
    have e0 : UInt8.toBitVec 0 = (0 : Byte) := rfl
    have hf : feed (a, pos) (UInt8.toBitVec 31) = (xorByte a pos (UInt8.toBitVec 31), pos + 1) := by
      simp [feed, show pos + 1 ≠ 136 by omega]
    rw [e0, hf, feed_zeros _ _ _ (by omega), show pos + 1 + (136 - pos - 2) = 135 by omega]
    simp [feed]

theorem absorb_spec (xs : Bytes) :
    finalize (xs.foldl feed initial) = ((xs ++ padList (xs.length % 136)).foldl feed initial).1 := by
  rw [List.foldl_append]
  have h2 : (xs.foldl feed initial).2 = xs.length % 136 := by
    rw [initial, feed_snd _ _ _ (by omega)]; simp
  conv_rhs => rw [← Prod.mk.eta (p := xs.foldl feed initial), h2]
  rw [← h2, Prod.mk.eta, feed_pad _ _ (by rw [h2]; omega)]

end SpecSponge


/-! ## VCVio's block sponge -/

/-- VCVio's absorb loop body for one rate block. -/
def innerV (s : Array UInt64) (g : Nat → UInt8) : Array UInt64 :=
  (List.range 136).foldl
    (fun s i => s.set! (i / 8) (s[i / 8]! ^^^ ((g i).toNat.toUInt64 <<< ((i % 8) * 8).toUInt64))) s

def absorbV (P : ByteArray) : Array UInt64 :=
  (List.range (P.size / 136)).foldl (fun s b => Keccak.f1600 (innerV s (fun i => P[b * 136 + i]!)))
    (Array.replicate 25 0)

theorem absorb_eq (x : ByteArray) :
    Keccak.absorb x 136 0x1f =
      absorbV (x ++ ByteArray.mk (if 136 - x.size % 136 = 1 then [(0x1f : UInt8) ||| 0x80]
        else (0x1f : UInt8) :: (List.replicate (136 - x.size % 136 - 2) 0 ++ [0x80])).toArray) := by
  simp [Keccak.absorb, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', ← List.range_eq_range',
    absorbV, innerV]
  rfl


theorem shift_toBitVec (u : UInt8) (i : Nat) :
    (u.toNat.toUInt64 <<< ((i % 8) * 8).toUInt64).toBitVec = u.toBitVec.zeroExtend 64 <<< (8 * (i % 8)) := by
  simp [Nat.mul_comm]
  rw [Nat.mod_eq_of_lt (show 8 * (i % 8) < 64 by omega)]

theorem step_L (s : Array UInt64) (i : Nat) (u : UInt8) :
    L (s.set! (i / 8) (s[i / 8]! ^^^ (u.toNat.toUInt64 <<< ((i % 8) * 8).toUInt64))) =
      Spec.Keccak.xorByte (L s) i u.toBitVec := by
  rw [Spec.Keccak.xorByte, Array.set!_eq_setIfInBounds, L, Array.map_setIfInBounds, ← L, L_getElem!,
    UInt64.toBitVec_xor, shift_toBitVec]

theorem foldl_step_L (l : List Nat) (s : Array UInt64) (g : Nat → UInt8) :
    L (l.foldl (fun s i => s.set! (i / 8) (s[i / 8]! ^^^ ((g i).toNat.toUInt64 <<< ((i % 8) * 8).toUInt64))) s) =
      l.foldl (fun a i => Spec.Keccak.xorByte a i (g i).toBitVec) (L s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons, ih, step_L]

theorem xorFrom_range' (a : Spec.Keccak.State) (p n : Nat) (h : Nat → Spec.Byte) :
    SpecSponge.xorFrom a p ((List.range' p n).map h) =
      (List.range' p n).foldl (fun a i => Spec.Keccak.xorByte a i (h i)) a := by
  induction n generalizing p a with
  | zero => rfl
  | succ n ih => simp only [List.range'_succ, List.map_cons, List.foldl_cons, SpecSponge.xorFrom, ih]

theorem innerV_L (s : Array UInt64) (g : Nat → UInt8) :
    L (innerV s g) = SpecSponge.xorFrom (L s) 0 ((List.range 136).map (fun i => (g i).toBitVec)) := by
  rw [innerV, foldl_step_L, List.range_eq_range', xorFrom_range']

theorem blocks_L (k : Nat) : ∀ (Q : Spec.Bytes) (g : Nat → UInt8) (s : Array UInt64),
    Q.length = 136 * k → (∀ j (h : j < Q.length), Q[j] = (g j).toBitVec) →
    Q.foldl Spec.Keccak.feed (L s, 0) =
      (L ((List.range k).foldl (fun s b => Keccak.f1600 (innerV s (fun i => g (b * 136 + i)))) s), 0) := by
  induction k with
  | zero =>
    intro Q g s hl _
    have hQ : Q = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst hQ
    rfl
  | succ k ih =>
    intro Q g s hl hg
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    rw [← List.take_append_drop 136 Q, List.foldl_append,
      SpecSponge.feed_full (L s) 0 (Q.take 136) (by rw [List.length_take, hl]; omega)
        (by intro h; have := congrArg List.length h; rw [List.length_take, hl] at this; simp at this)]
    have htake : Q.take 136 = (List.range 136).map (fun i => (g (0 * 136 + i)).toBitVec) := by
      apply List.ext_getElem
      · rw [List.length_take, List.length_map, List.length_range, hl]; omega
      · intro j h1 h2
        simp only [List.getElem_take, List.getElem_map, List.getElem_range, Nat.zero_mul, Nat.zero_add]
        exact hg j (by simp at h1; omega)
    rw [htake, ← innerV_L, ← f1600_L]
    rw [ih (Q.drop 136) (fun j => g (136 + j)) _ (by simp; omega)
      (fun j hj => by simp only [List.getElem_drop]; exact hg _ _)]
    have hfun : (fun x y => Keccak.f1600 (innerV x fun i => g (y.succ * 136 + i))) =
        (fun s b => Keccak.f1600 (innerV s fun i => g (136 + (b * 136 + i)))) := by
      funext s b; congr 3; funext i; congr 1; rw [Nat.succ_mul]; omega
    rw [hfun]


/-! ## Squeezing -/

namespace SpecSponge
open Spec Spec.Keccak

theorem sq_short (a : State) : ∀ k p, p + k ≤ 136 →
    squeeze a p k = (List.range' p k).map (extractByte a) := by
  intro k
  induction k with
  | zero => intro p _; rfl
  | succ k ih =>
    intro p hp
    have h1 : p ≠ 136 := by omega
    simp only [squeeze, h1, ite_false, List.range'_succ, List.map_cons]
    rw [ih (p + 1) (by omega)]

theorem sq_136 (a : State) (m : Nat) : squeeze a 136 m = squeeze (permute a) 0 m := by
  cases m with
  | zero => simp only [squeeze]
  | succ m => simp only [squeeze, ite_true, ite_false, show ((0:Nat) = 136) = False by decide]

theorem sq_block (a : State) : ∀ k p m, p + k = 136 →
    squeeze a p (k + m) = (List.range' p k).map (extractByte a) ++ squeeze a 136 m := by
  intro k
  induction k with
  | zero => intro p m hp; simp at hp; subst hp; simp
  | succ k ih =>
    intro p m hp
    have h1 : p ≠ 136 := by omega
    rw [show k + 1 + m = (k + m) + 1 by omega]
    simp only [squeeze, h1, ite_false, List.range'_succ, List.map_cons, List.cons_append]
    rw [ih (p + 1) m (by omega)]

def SF (a : State) : Nat → State × Bytes
  | 0 => (a, [])
  | k + 1 => (permute (SF a k).1, (SF a k).2 ++ (List.range' 0 136).map (extractByte (SF a k).1))

theorem sq_blocks (a : State) : ∀ k r, squeeze a 0 (136 * k + r) = (SF a k).2 ++ squeeze (SF a k).1 0 r := by
  intro k
  induction k with
  | zero => intro r; simp [SF]
  | succ k ih =>
    intro r
    rw [show 136 * (k + 1) + r = 136 * k + (136 + r) by omega, ih, sq_block _ 136 0 r (by omega), sq_136]
    simp [SF]

end SpecSponge

theorem setWidth_and (y : BitVec 64) (k : Nat) (hk : k < 64) :
    BitVec.setWidth 8 (y >>> (k % 64)) &&& 255#8 = BitVec.setWidth 8 (y >>> k) := by
  rw [Nat.mod_eq_of_lt hk, show (255#8) = BitVec.allOnes 8 by decide, BitVec.and_allOnes]

theorem squeeze_V (s : Array UInt64) (m : Nat) :
    (Keccak.squeeze s m).data.toList.map UInt8.toBitVec =
      (List.range' 0 m).map (Spec.Keccak.extractByte (L s)) := by
  apply List.ext_getElem
  · simp [Keccak.squeeze]
  · intro j h1 h2
    simp [Keccak.squeeze, Spec.Keccak.extractByte]
    rw [setWidth_and _ _ (by omega), Nat.mul_comm]


theorem sfb_V (s : Array UInt64) (k : Nat) :
    L (Keccak.squeezeFullBlocks s 136 k).1 = (SpecSponge.SF (L s) k).1 ∧
      (Keccak.squeezeFullBlocks s 136 k).2.data.toList.map UInt8.toBitVec = (SpecSponge.SF (L s) k).2 := by
  induction k with
  | zero => simp [Keccak.squeezeFullBlocks, SpecSponge.SF]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [Keccak.squeezeFullBlocks, SpecSponge.SF, f1600_L, h1]
    · simp only [Keccak.squeezeFullBlocks, SpecSponge.SF, ByteArray.data_append, Array.toList_append,
        List.map_append, h2, squeeze_V, h1]

theorem absorb_L (x : ByteArray) :
    Spec.Keccak.finalize ((x.data.toList.map UInt8.toBitVec).foldl Spec.Keccak.feed Spec.Keccak.initial) =
      L (Keccak.absorb x 136 0x1f) := by
  rw [SpecSponge.absorb_spec, absorb_eq, absorbV]
  generalize hpad : (if 136 - x.size % 136 = 1 then [(0x1f : UInt8) ||| 0x80]
        else (0x1f : UInt8) :: (List.replicate (136 - x.size % 136 - 2) 0 ++ [0x80])) = pad
  have hpl : pad.length = 136 - x.size % 136 := by
    rw [← hpad]; split
    · simp only [List.length_cons, List.length_nil]; omega
    · simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]; omega
  have hQ : (x.data.toList.map UInt8.toBitVec) ++ SpecSponge.padList ((x.data.toList.map UInt8.toBitVec).length % 136) =
      (x ++ ByteArray.mk pad.toArray).data.toList.map UInt8.toBitVec := by
    simp only [SpecSponge.padList, List.length_map, Array.length_toList, ByteArray.size_data,
      ByteArray.data_append, Array.toList_append, List.map_append, ← hpad]
  have hsize : (x ++ ByteArray.mk pad.toArray).size = x.size + (136 - x.size % 136) := by
    rw [ByteArray.size_append]
    change x.size + pad.toArray.size = _
    rw [List.size_toArray, hpl]
  have hinit : Spec.Keccak.initial = (L (Array.replicate 25 0), 0) := by
    simp [Spec.Keccak.initial, L]
  rw [hQ, hinit, blocks_L ((x ++ ByteArray.mk pad.toArray).size / 136) _ (fun j => (x ++ ByteArray.mk pad.toArray)[j]!)]
  · rw [List.length_map, Array.length_toList, ByteArray.size_data, hsize]
    omega
  · intro j h
    rw [List.length_map, Array.length_toList, ByteArray.size_data] at h
    rw [List.getElem_map, getElem!_pos (x ++ ByteArray.mk pad.toArray) j h, ByteArray.getElem_eq_getElem_data,
      Array.getElem_toList]

/-- **SHAKE256 agreement.** rust-pq's byte-at-a-time FIPS 202 SHAKE256 and VCVio's block sponge give
the same output bytes on the same input bytes, for every input and every output length. -/
theorem shake256_eq (x : ByteArray) (n : Nat) :
    (Keccak.shake256 x n).data.toList.map UInt8.toBitVec =
      Spec.shake256 (x.data.toList.map UInt8.toBitVec) n := by
  rw [Spec.shake256, absorb_L, Keccak.shake256, Keccak.squeezeXof, if_neg (by decide)]
  conv_rhs => rw [← Nat.div_add_mod n 136, SpecSponge.sq_blocks,
    SpecSponge.sq_short _ _ _ (by have := Nat.mod_lt n (show 136 > 0 by decide); omega)]
  obtain ⟨h1, h2⟩ := sfb_V (Keccak.absorb x 136 0x1f) (n / 136)
  rw [ByteArray.data_append, Array.toList_append, List.map_append, h2, squeeze_V, h1]

end ShakeVCVio




/-
`wots_digits::<32>` against FIPS 205: the 64 nibbles of the message and the three checksum digits
are `Spec.wotsDigits` for `n = 32`, `lg w = 4`.
-/
import Harness.Shake.WDig16Spec
open Harness.Shake.Fpk16
open Harness.Shake.WDig16 (digs digs_length go_digs sum_le foldl_csum csum_digits digs_le)

namespace Harness.Shake.WDig32

/-- The checksum word the binary computes: `16·(960 − Σ digits)`. -/
def csumX (ds : List Nat) : Nat := 16 * (960 - ds.sum)

/-- The 67 digits `wots_digits::<32>` returns. -/
def wdig (msg : List (BitVec 8)) : List Nat :=
  digs msg ++ [(csumX (digs msg) >>> 12) % 16, (csumX (digs msg) >>> 8) % 16,
    (csumX (digs msg) >>> 4) % 16]

theorem base2b_digs (msg : List (BitVec 8)) (hl : msg.length = 32) :
    Spec.base2b msg 4 64 = digs msg := by
  rw [Spec.base2b, show (64 : Nat) = 2 * 32 from rfl, go_digs msg 32 0 0 (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

/-- `wots_digits::<32>` computes FIPS 205's base-`w` digits with checksum (Algorithm 7, lines 1–7). -/
theorem wotsDigits_eq (p : Spec.Params) (hn : p.n = 32) (hl : p.lgw = 4) (msg : List (BitVec 8))
    (hm : msg.length = 32) : Spec.wotsDigits p msg = wdig msg := by
  have h1 : p.len1 = 64 := by simp only [Spec.Params.len1, hn, hl]
  have h2 : p.len2 = 3 := by
    simp only [Spec.Params.len2, Spec.Params.len1, Spec.Params.w, hn, hl]; decide
  have hw : p.w = 16 := by simp only [Spec.Params.w, hl]
  simp only [Spec.wotsDigits, h1, h2, hw, hl, base2b_digs msg hm]
  rw [foldl_csum _ (digs_le msg) 0]
  have hlen : (digs msg).length = 64 := by rw [digs_length, hm]
  have hs := sum_le _ (digs_le msg)
  rw [hlen] at hs
  have hX : (0 + (15 * 64 - (digs msg).sum)) <<< ((8 - 3 * 4 % 8) % 8) = csumX (digs msg) := by
    rw [Nat.shiftLeft_eq]; simp only [csumX, Nat.reduceMul, Nat.reduceMod, Nat.reduceSub, Nat.reducePow]; omega
  rw [hlen]
  rw [show (3 * 4 + 7) / 8 = 2 from rfl, hX, csum_digits _ (by simp only [csumX]; omega)]
  rfl

/-- The digits: 67 of them, each below 16. -/
theorem wdig_length (msg : List (BitVec 8)) (hm : msg.length = 32) : (wdig msg).length = 67 := by
  simp [wdig, digs_length, hm]

theorem wdig_lt (msg : List (BitVec 8)) : ∀ j (hj : j < (wdig msg).length),
    (wdig msg)[j] < 16 := by
  intro j hj
  have hm : (wdig msg)[j] ∈ wdig msg := List.getElem_mem hj
  generalize (wdig msg)[j] = x at hm ⊢
  simp only [wdig, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm
  · have := digs_le msg _ hm; omega
  all_goals (subst hm; exact Nat.mod_lt _ (by decide))

end Harness.Shake.WDig32

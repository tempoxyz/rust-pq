/-
`wots_digits::<16>` against FIPS 205: the 32 nibbles of the message and the three checksum digits
are `Spec.wotsDigits` for `n = 16`, `lg w = 4`.
-/
import Harness.Shake.WDig16Loop
open Harness.Shake.Fpk16

namespace Harness.Shake.WDig16

/-- The checksum word the binary computes: `16·(480 − Σ digits)`. -/
def csumX (ds : List Nat) : Nat := 16 * (480 - ds.sum)

/-- The 35 digits `wots_digits::<16>` returns. -/
def wdig (msg : List (BitVec 8)) : List Nat :=
  digs msg ++ [(csumX (digs msg) >>> 12) % 16, (csumX (digs msg) >>> 8) % 16,
    (csumX (digs msg) >>> 4) % 16]

theorem go_digs (msg : List (BitVec 8)) (m : Nat) :
    ∀ i T, i + m ≤ msg.length →
      Spec.base2bGo msg 4 (2 * m) i 0 T = digs ((msg.drop i).take m) := by
  induction m with
  | zero => intro i T _; simp [Spec.base2bGo, digs]
  | succ m ih =>
    intro i T hi
    have hi' : i < msg.length := by omega
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Spec.base2bGo]
    rw [fill_eq msg 4 i 0 T (by omega), fill_done msg 4 (i + 1) 8 _ (by omega)]
    simp only
    rw [Spec.base2bGo, fill_done msg 4 (i + 1) (8 - 4) _ (by omega)]
    simp only
    rw [ih (i + 1) _ (by omega)]
    rw [List.drop_eq_getElem_cons hi', List.take_succ_cons]
    simp only [digs, List.flatMap_cons, List.cons_append, List.nil_append]
    have hb := msg[i].isLt
    have he : msg[i]! = msg[i] := by simp [hi']
    rw [he]
    congr 1
    · rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.reduceSub, Nat.reducePow]; omega
    congr 1
    · simp only [Nat.reduceSub, Nat.shiftRight_zero, Nat.reducePow]; omega

theorem base2b_digs (msg : List (BitVec 8)) (hl : msg.length = 16) :
    Spec.base2b msg 4 32 = digs msg := by
  rw [Spec.base2b, show (32 : Nat) = 2 * 16 from rfl, go_digs msg 16 0 0 (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

theorem sum_le (l : List Nat) (hl : ∀ x ∈ l, x ≤ 15) : l.sum ≤ 15 * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := hl x (by simp)
    have := ih (fun z hz => hl z (by simp [hz]))
    simp only [List.sum_cons, List.length_cons]; omega

theorem foldl_csum (l : List Nat) (hl : ∀ x ∈ l, x ≤ 15) :
    ∀ c, l.foldl (fun c x => c + (16 - 1 - x)) c = c + (15 * l.length - l.sum) := by
  induction l with
  | nil => intro c; simp
  | cons x l ih =>
    intro c
    have hx := hl x (by simp)
    have hsum := sum_le l (fun z hz => hl z (by simp [hz]))
    rw [List.foldl_cons, ih (fun z hz => hl z (by simp [hz])), List.sum_cons, List.length_cons]
    omega

theorem csum_digits (X : Nat) (hX : X < 2 ^ 16) :
    Spec.base2b (Spec.toByte X 2) 4 3 = [(X >>> 12) % 16, (X >>> 8) % 16, (X >>> 4) % 16] := by
  have h1 : Spec.toByte X 2 = [BitVec.ofNat 8 (X >>> 8), BitVec.ofNat 8 X] := by
    simp [Spec.toByte, List.range_succ]
  rw [Spec.base2b, h1, Spec.base2bGo, fill_eq _ 4 0 0 0 (by omega), fill_done _ 4 1 8 _ (by omega)]
  simp only
  rw [Spec.base2bGo, fill_done _ 4 1 (8 - 4) _ (by omega)]
  simp only
  rw [Spec.base2bGo, fill_eq _ 4 1 (8 - 4 - 4) _ (by omega), fill_done _ 4 2 _ _ (by omega)]
  simp only [Spec.base2bGo, List.getElem!_cons_zero, List.getElem!_cons_succ, BitVec.toNat_ofNat,
    Nat.reduceSub, Nat.reduceAdd, Nat.shiftRight_zero]
  simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow, List.cons.injEq, and_true]
  refine ⟨by omega, by omega, by omega⟩

theorem digs_le (msg : List (BitVec 8)) : ∀ x ∈ digs msg, x ≤ 15 := by
  intro x hx
  simp only [digs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨b, _, hb⟩ := hx
  have := b.isLt
  rcases hb with rfl | rfl <;> omega

/-- `wots_digits::<16>` computes FIPS 205's base-`w` digits with checksum (Algorithm 7, lines 1–7). -/
theorem wotsDigits_eq (p : Spec.Params) (hn : p.n = 16) (hl : p.lgw = 4) (msg : List (BitVec 8))
    (hm : msg.length = 16) : Spec.wotsDigits p msg = wdig msg := by
  have h1 : p.len1 = 32 := by simp only [Spec.Params.len1, hn, hl]
  have h2 : p.len2 = 3 := by
    simp only [Spec.Params.len2, Spec.Params.len1, Spec.Params.w, hn, hl]; decide
  have hw : p.w = 16 := by simp only [Spec.Params.w, hl]
  simp only [Spec.wotsDigits, h1, h2, hw, hl, base2b_digs msg hm]
  rw [foldl_csum _ (digs_le msg) 0]
  have hlen : (digs msg).length = 32 := by rw [digs_length, hm]
  have hs := sum_le _ (digs_le msg)
  rw [hlen] at hs
  have hX : (0 + (15 * 32 - (digs msg).sum)) <<< ((8 - 3 * 4 % 8) % 8) = csumX (digs msg) := by
    rw [Nat.shiftLeft_eq]; simp only [csumX, Nat.reduceMul, Nat.reduceMod, Nat.reduceSub, Nat.reducePow]; omega
  rw [hlen]
  rw [show (3 * 4 + 7) / 8 = 2 from rfl, hX, csum_digits _ (by simp only [csumX]; omega)]
  rfl

end Harness.Shake.WDig16

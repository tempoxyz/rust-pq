import MReduction.Shake
import Reduction.NonResignability128s

/-!
# Non-resignability at SLH-DSA-SHAKE-128s

The SHAKE-128s instance of `Reduction.Ceo.nonResignability_real_128s`. SHAKE-128s has the same
`n = 16`, `m = 30`, `k`, `a`, `h`, `h'` as SHA2-128s, so the numbers are the same:
`verifyUnpredictability ≥ 2^{-128}` for the SHAKE bundle, and under `RootRegular` for the
SHAKE `Thash` with constant `L · 2^{-128}` (`L ≥ 1` necessarily) the `NR^{H,⊥}` advantage is at
most `q · 2^{-H̃∞(m | aux)} + (q + 2) · L · 2^{-128} + Adv^{PRF_msg}`.
-/

namespace ShakeSecurity
open OracleComp OracleSpec SLHDSA SLHDSA.Security MLink Reduction.Ceo
open scoped ENNReal

/-- Finiteness of the SHAKE-128s node type (needed only to count roots). -/
@[reducible] def fintypeYShake128s : Fintype (prims .s128s).Y :=
  inferInstanceAs (Fintype (Vector UInt8 16))

attribute [local instance] fintypeYShake128s

theorem card_y_shake128s : (Fintype.card (prims .s128s).Y : ℝ≥0∞) = 2 ^ 128 := by
  have h : Nat.card (Vector UInt8 16) = 256 ^ 16 := by
    rw [Nat.card_congr (arrayVectorEquivFin UInt8 16), Nat.card_fun, Nat.card_eq_fintype_card,
      ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    norm_num
  have h' : Nat.card (prims .s128s).Y = 256 ^ 16 := h
  rw [Nat.card_eq_fintype_card] at h'
  rw [h']
  norm_num

/-- At SLH-DSA-SHAKE-128s the term is at least `2^{-128}`, whatever `Thash` does. -/
theorem inv_two_pow_128_le_verifyUnpredictability_shake128s
    (sig : GeneralScheme.SignatureCore (Sha2Set.s128s).vp (prims .s128s).core)
    (pkSeed : (prims .s128s).PkSeed) :
    ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ verifyUnpredictability (prims .s128s) := by
  rw [← card_y_shake128s]
  exact inv_card_le_verifyUnpredictability (prims .s128s) sig pkSeed

/-- **Non-resignability (`NR^{H,⊥}`) at SLH-DSA-SHAKE-128s**, under `L`-regular root recovery
for the SHAKE `Thash`. -/
theorem nonResignability_real_shake128s {Aux : Type} (L : ℝ≥0∞)
    (hreg : RootRegular (prims .s128s) (L * ((2 : ℝ≥0∞) ^ 128)⁻¹))
    (sk : SecretKeyCore (prims .s128s).core) (D : ProbComp (List Byte × (prims .s128s).Y × Aux))
    (A : Aux → GeneralScheme.SignatureCore (Sha2Set.s128s).vp (prims .s128s).core →
      OracleComp (hSpec (prims .s128s)) (NrOut (prims .s128s)))
    (q : ℕ) (hA : ∀ x σ, IsTotalQueryBound (A x σ) q) :
    Pr{let k ← $ᵗ (prims .s128s).SkPrf; let x ← D; let r ← (simulateQ randomOracle (nrExp (prims .s128s) (withPrf (prims .s128s) sk k) x.1 x.2.1 (A x.2.2))).run' ∅}[nrWin (prims .s128s) sk r] ≤
      q * nrGuessAux (prims .s128s) D + (q + 2 : ℕ) * L * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        (Reduction.msgPrf (Sha2Set.s128s).vp (prims .s128s)).prfAdvantage
          (nrPrfAdv (prims .s128s) sk D A) := by
  rw [mul_assoc]
  exact nonResignability_real_of_rootRegular (prims .s128s) _ hreg sk D A q hA

end ShakeSecurity

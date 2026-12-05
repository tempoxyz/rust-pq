import Reduction.NonResignabilityPrf
import Link.Basic
import VCVio.OracleComp.EvalDist.Sum

/-!
# What `verifyUnpredictability` is, and non-resignability at SLH-DSA-SHA2-128s

`Reduction.Ceo.nonResignability_real` bounds the `NR^{H,⊥}` advantage by
`q · nrGuessAux D + (q + 2) · verifyUnpredictability prims + Adv^{PRF_msg}`. This file pins down
the middle term.

**It is not an `H_msg` quantity.** `verifyUnpredictability prims` is
`⨆ pk σ, Pr_d[verD σ pk d]` with `d` a uniform `m`-byte digest. Verification recomputes a root
from `σ`, `PK.seed` and `d` alone, and compares it with `PK.root` (`verD_eq_decide_verRoot`,
with the recovered root `verRoot`). The forger chooses `PK.root` freely, so
(`verifyUnpredictability_eq`)

  `verifyUnpredictability prims = ⨆ σ seed r, Pr_d[verRoot σ seed d = r]`,

the largest fibre of the root-recovery map `d ↦ verRoot σ seed d`. That map is built from `Thash`
only; `H_msg` does not occur in it. Modelling `H_msg` as a random oracle (as `nrExp` does) is
what makes `d` uniform; it says nothing about the fibres.

**Consequences.**

* *Lower bound, every bundle* (`inv_card_le_verifyUnpredictability`). The fibres of a map into
  `Y` partition the digests, so one of them has mass at least `1/|Y|`:
  `|Y|⁻¹ ≤ verifyUnpredictability prims`. At SLH-DSA-SHA2-128s, `|Y| = 2^128`, so the term is
  at least `2^{-128}` (`inv_two_pow_128_le_verifyUnpredictability_128s`), not `2^{-8m} = 2^{-240}`.
  The `(q + 2) · verifyUnpredictability` term of the NR bound is therefore never below
  `(q + 2) · 2^{-128}`.
* *No bound from the parameters alone* (`verifyUnpredictability_constThash`). Replace `Thash` of
  any bundle by a constant: every recovered root is that constant, and
  `verifyUnpredictability = 1`. So the term cannot be bounded in the standard model without an
  assumption on `Thash`.
* *Upper bound under the weakest hypothesis* (`verifyUnpredictability_le_iff_rootRegular`). The
  exact hypothesis needed is `RootRegular prims ε`: every fibre of the root-recovery map has mass
  at most `ε`. It is equivalent to `verifyUnpredictability prims ≤ ε`, so nothing weaker
  suffices. For the fixed SHA-2 (or SHAKE) `Thash` it is an assumption, and it is not proved
  here. Even for a random `Thash` we have no sharp value. For one fixed `σ` the map depends on
  `k·a + (h - h') + h' = 168 + 54 + 9 = 231` digest bits and lands in `2^{128}` roots, and the
  largest of `2^{128}` bins holding `2^{231}` balls exceeds the mean `2^{103}` by a factor
  `1 + O(2^{-47})`. But the supremum is also over `σ`, which the forger picks with unbounded
  computation against the fixed `Thash`. It can pick `σ` so that root recovery collides on purpose,
  e.g. several FORS leaf indices of one tree recovering the same tree root. So `ε` may exceed
  `2^{-128}` by a factor we have not estimated.

**128s** (`nonResignability_real_128s`). Under `RootRegular Link.prims (L · 2^{-128})`,

  `Pr[A wins] ≤ q · nrGuessAux D + (q + 2) · L · 2^{-128} + Adv^{PRF_msg}(nrPrfAdv sk D A)`,

and `L ≥ 1` necessarily (`one_le_of_rootRegular_128s`). For example, with `q = 2^64` `H_msg`
queries and `m` uniform over `2^{128}` values (no side information), the first two terms total
about `(L + 1) · 2^{-64}`, that is `2^{-63}` at the floor `L = 1`. SHAKE-128s has the same
`n = 16`, `m = 30`, `k`, `a`, `h`, `h'`, so the same numbers apply to it, with `RootRegular`
taken for the SHAKE `Thash` (`ShakeSecurity.nonResignability_real_shake128s`).
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security
open scoped ENNReal

namespace Reduction.Ceo

variable {vp : ValidatedParams} (prims : Primitives vp.params)

/-! ## The recovered root -/

/-- The root that verification recovers from `sig` under seed `pkSeed` at digest `d`: the FORS
key from `sig`'s FORS part, then the hypertree root from `sig`'s hypertree part. It does not
depend on `PK.root`, and uses `Thash` only. -/
def verRoot (sig : GeneralScheme.SignatureCore vp prims.core) (pkSeed : prims.PkSeed)
    (d : Bytes vp.params.m) : prims.Y :=
  simulateQ (PublicHash.impl prims) (do
    let parts := splitDigest vp.params d
    let forsPk ← forsPkFromSigM prims.core sig.fors parts.md.toList pkSeed parts.forsAdrs
    GeneralHypertree.pkFromSigM vp prims.core forsPk sig.hypertree pkSeed parts :
      OracleComp (publicHashSpec prims.core) prims.Y)

/-- `verRoot` as the pure FORS and hypertree recovery functions. -/
theorem verRoot_eq (sig : GeneralScheme.SignatureCore vp prims.core) (pkSeed : prims.PkSeed)
    (d : Bytes vp.params.m) :
    verRoot prims sig pkSeed d =
      GeneralHypertree.pkFromSig vp prims
        (forsPkFromSig prims sig.fors (splitDigest vp.params d).md.toList pkSeed
          (splitDigest vp.params d).forsAdrs)
        sig.hypertree pkSeed (splitDigest vp.params d) := by
  unfold verRoot
  rw [simulateQ_bind]
  rfl

section Dec

variable [DecidableEq prims.Y]

/-- Verification after the digest accepts exactly when the recovered root is `PK.root`. -/
theorem verD_eq_decide_verRoot (sig : GeneralScheme.SignatureCore vp prims.core)
    (pk : PublicKeyCore prims.core) (d : Bytes vp.params.m) :
    verD prims sig pk d = decide (verRoot prims sig pk.pkSeed d = pk.pkRoot) := by
  unfold verD verRest verRoot GeneralHypertree.verifyM
  simp only [simulateQ_bind, simulateQ_pure]
  rfl

variable [SampleableType (Bytes vp.params.m)]

/-- **`verifyUnpredictability` is the largest fibre of root recovery.** -/
theorem verifyUnpredictability_eq :
    verifyUnpredictability prims =
      ⨆ (sig : GeneralScheme.SignatureCore vp prims.core) (pkSeed : prims.PkSeed) (r : prims.Y),
        Pr{let d ← $ᵗ (Bytes vp.params.m)}[verRoot prims sig pkSeed d = r] := by
  unfold verifyUnpredictability
  refine le_antisymm (iSup₂_le fun pk sig => ?_) (iSup₂_le fun sig s => iSup_le fun r => ?_)
  · refine le_iSup_of_le sig (le_iSup_of_le pk.pkSeed (le_iSup_of_le pk.pkRoot (le_of_eq ?_)))
    simp only [verD_eq_decide_verRoot, decide_eq_true_eq]
  · refine le_iSup_of_le (⟨s, r⟩ : PublicKeyCore prims.core) (le_iSup_of_le sig (le_of_eq ?_))
    simp only [verD_eq_decide_verRoot, decide_eq_true_eq]

/-- Each fibre of root recovery is below `verifyUnpredictability`. -/
theorem rootFibre_le (sig : GeneralScheme.SignatureCore vp prims.core) (pkSeed : prims.PkSeed)
    (r : prims.Y) :
    Pr{let d ← $ᵗ (Bytes vp.params.m)}[verRoot prims sig pkSeed d = r] ≤
      verifyUnpredictability prims := by
  unfold verifyUnpredictability
  refine le_iSup_of_le (⟨pkSeed, r⟩ : PublicKeyCore prims.core) (le_iSup_of_le sig (le_of_eq ?_))
  simp only [verD_eq_decide_verRoot, decide_eq_true_eq]

/-- The hypothesis that bounds `verifyUnpredictability`: every fibre of the root-recovery map
`d ↦ verRoot sig seed d` has mass at most `ε` under a uniform digest. A property of `Thash`
alone. -/
def RootRegular (ε : ℝ≥0∞) : Prop :=
  ∀ (sig : GeneralScheme.SignatureCore vp prims.core) (pkSeed : prims.PkSeed) (r : prims.Y),
    Pr{let d ← $ᵗ (Bytes vp.params.m)}[verRoot prims sig pkSeed d = r] ≤ ε

/-- `RootRegular` is exactly the bound on `verifyUnpredictability`: no weaker hypothesis on the
bundle gives `verifyUnpredictability ≤ ε`. -/
theorem verifyUnpredictability_le_iff_rootRegular (ε : ℝ≥0∞) :
    verifyUnpredictability prims ≤ ε ↔ RootRegular prims ε := by
  refine ⟨fun h sig s r => le_trans (rootFibre_le prims sig s r) h, fun h => ?_⟩
  rw [verifyUnpredictability_eq]
  exact iSup_le fun sig => iSup_le fun s => iSup_le fun r => h sig s r

/-- **Lower bound for every bundle.** Some fibre of root recovery has mass at least `1/|Y|`. -/
theorem inv_card_le_verifyUnpredictability [Fintype prims.Y]
    (sig : GeneralScheme.SignatureCore vp prims.core) (pkSeed : prims.PkSeed) :
    (Fintype.card prims.Y : ℝ≥0∞)⁻¹ ≤ verifyUnpredictability prims := by
  set p : prims.Y → ℝ≥0∞ := fun r =>
    Pr{let d ← $ᵗ (Bytes vp.params.m)}[verRoot prims sig pkSeed d = r] with hp
  have hsum : ∑ r, p r = 1 := by
    have h := tsum_prEvent_eq_one (verRoot prims sig pkSeed <$> ($ᵗ (Bytes vp.params.m)))
    rw [tsum_fintype] at h
    rw [← h]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hp]
    exact (prEvent_map ($ᵗ (Bytes vp.params.m)) (verRoot prims sig pkSeed) (· = r)).symm
  have hne : (Finset.univ : Finset prims.Y).Nonempty :=
    ⟨verRoot prims sig pkSeed (Vector.replicate _ 0), Finset.mem_univ _⟩
  have hc0 : (Fintype.card prims.Y : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨verRoot prims sig pkSeed (Vector.replicate _ 0)⟩).ne'
  have hconst : ∑ _r : prims.Y, (Fintype.card prims.Y : ℝ≥0∞)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _)
  by_contra hlt
  have hall : ∀ r ∈ (Finset.univ : Finset prims.Y), p r < (Fintype.card prims.Y : ℝ≥0∞)⁻¹ :=
    fun r _ => lt_of_le_of_lt (rootFibre_le prims sig pkSeed r) (not_le.1 hlt)
  have := ENNReal.sum_lt_sum_of_nonempty hne hall
  rw [hsum, hconst] at this
  exact lt_irrefl _ this

end Dec

/-! ## A constant `Thash` makes the term `1` -/

/-- `prims` with `Thash` replaced by the constant `c`. Every other field is unchanged. -/
abbrev constThash (c : prims.Y) : Primitives vp.params :=
  { prims with Thash := fun _ _ _ => c }

/-- A Merkle climb whose node hash is constantly `c`, started from `c`, ends at `c`. -/
theorem getPutativeRoot_const {α : Type} (c : α) :
    ∀ {s : BinaryTree.Skeleton} (nh : BinaryTree.SkeletonInternalIndex s → α → α → α)
      (_ : ∀ a x y, nh a x y = c) (idx : BinaryTree.SkeletonLeafIndex s)
      (proof : List.Vector α idx.depth),
      AddressedMerkleTree.getPutativeRootAddressedWithHash nh idx c proof = c
  | _, _, _, .ofLeaf, _ => rfl
  | _, _, h, .ofLeft _, _ => h _ _ _
  | _, _, h, .ofRight _, _ => h _ _ _

theorem xmssPkFromSig_constThash (c : prims.Y) (idx : ℕ)
    (sig : XmssSig vp.params (constThash prims c).core) (msg : prims.Y) (pk : prims.PkSeed)
    (adrs : Adrs) :
    xmssPkFromSig (constThash prims c) idx sig msg pk adrs = c := by
  rw [xmssPkFromSig_eq_climb, wotsPkFromSig_eq_tl]
  exact getPutativeRoot_const c _ (fun _ _ _ => rfl) _ _

theorem recoverFromPosition_constThash (c : prims.Y) (pk : prims.PkSeed) :
    ∀ (layers : ℕ) (pos : LayerPosition vp)
      (h : pos.layer.val + layers = vp.params.d) (msg : prims.Y)
      (sigs : Vector (XmssSig vp.params (constThash prims c).core) layers),
      GeneralHypertree.recoverFromPosition vp (constThash prims c) pk pos layers h msg sigs = c
  | 0, pos, h, _, _ => absurd h (by have := pos.layer.isLt; omega)
  | 1, pos, _, msg, sigs => xmssPkFromSig_constThash prims c _ _ _ _ _
  | layers + 2, pos, h, msg, sigs => by
      simp only [GeneralHypertree.recoverFromPosition]
      exact recoverFromPosition_constThash c pk (layers + 1) _ _ _ _

theorem verRoot_constThash (c : prims.Y)
    (sig : GeneralScheme.SignatureCore vp (constThash prims c).core)
    (pkSeed : prims.PkSeed) (d : Bytes vp.params.m) :
    verRoot (constThash prims c) sig pkSeed d = c := by
  rw [verRoot_eq (constThash prims c), GeneralHypertree.pkFromSig_eq_recoverFromPosition]
  exact recoverFromPosition_constThash prims c pkSeed _ _ _ _ _

/-- **No bound from the parameters alone.** With a constant `Thash`, every recovered root is the
constant, so a forger that sets `PK.root` to it is accepted on every digest:
`verifyUnpredictability = 1`. -/
theorem verifyUnpredictability_constThash [DecidableEq prims.Y]
    [SampleableType (Bytes vp.params.m)] (c : prims.Y)
    (sig : GeneralScheme.SignatureCore vp (constThash prims c).core) (pkSeed : prims.PkSeed) :
    verifyUnpredictability (constThash prims c) = 1 := by
  refine le_antisymm (iSup₂_le fun _ _ => prEvent_le_one _) ?_
  rw [verifyUnpredictability_eq]
  refine le_iSup_of_le sig (le_iSup_of_le pkSeed (le_iSup_of_le c (le_of_eq ?_)))
  simp only [verRoot_constThash, prEvent_norm]
  exact (prEvent_true_eq_one _).symm

/-! ## Non-resignability with a concrete middle term -/

section NR

variable [DecidableEq prims.Y] [DecidableEq prims.PkSeed]

/-- `nonResignability_real` with `verifyUnpredictability` replaced by a `RootRegular` bound. -/
theorem nonResignability_real_of_rootRegular [SampleableType prims.SkPrf] [SampleableType prims.Y]
    {Aux : Type} (ε : ℝ≥0∞) (hreg : RootRegular prims ε)
    (sk : SecretKeyCore prims.core) (D : ProbComp (List Byte × prims.Y × Aux))
    (A : Aux → GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims))
    (q : ℕ) (hA : ∀ x σ, IsTotalQueryBound (A x σ) q) :
    Pr{let k ← $ᵗ prims.SkPrf; let x ← D; let r ← (simulateQ randomOracle (nrExp prims (withPrf prims sk k) x.1 x.2.1 (A x.2.2))).run' ∅}[nrWin prims sk r] ≤
      q * nrGuessAux prims D + (q + 2 : ℕ) * ε +
        (msgPrf vp prims).prfAdvantage (nrPrfAdv prims sk D A) := by
  refine le_trans (nonResignability_real prims sk D A q hA) ?_
  gcongr
  exact (verifyUnpredictability_le_iff_rootRegular prims ε).2 hreg

end NR

end Reduction.Ceo

/-! ## SLH-DSA-SHA2-128s -/

namespace Reduction.Ceo

open Reduction.Ceo

/-- Finiteness of the node type at 128s (needed only to count roots). -/
@[reducible] def fintypeYNr128 : Fintype Link.prims.Y :=
  inferInstanceAs (Fintype (Vector UInt8 16))

attribute [local instance] fintypeYNr128

theorem card_y_128s : (Fintype.card Link.prims.Y : ℝ≥0∞) = 2 ^ 128 := by
  have h : Nat.card Link.prims.Y = 256 ^ 16 := SLHDSA.Concrete.natCard_sha2Primitives_y _
  rw [Nat.card_eq_fintype_card] at h
  rw [h]
  norm_num

/-- At SLH-DSA-SHA2-128s the term is at least `2^{-128}`, whatever `Thash` does. -/
theorem inv_two_pow_128_le_verifyUnpredictability_128s
    (sig : GeneralScheme.SignatureCore Link.vp Link.prims.core) (pkSeed : Link.prims.PkSeed) :
    ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ verifyUnpredictability Link.prims := by
  rw [← card_y_128s]
  exact inv_card_le_verifyUnpredictability Link.prims sig pkSeed

/-- A `RootRegular` constant at 128s is at least `2^{-128}`: `L ≥ 1` in `L · 2^{-128}`. -/
theorem one_le_of_rootRegular_128s (L : ℝ≥0∞)
    (hreg : RootRegular Link.prims (L * ((2 : ℝ≥0∞) ^ 128)⁻¹))
    (sig : GeneralScheme.SignatureCore Link.vp Link.prims.core) (pkSeed : Link.prims.PkSeed) :
    1 ≤ L := by
  have h := le_trans (inv_two_pow_128_le_verifyUnpredictability_128s sig pkSeed)
    ((verifyUnpredictability_le_iff_rootRegular Link.prims _).2 hreg)
  have h0 : ((2 : ℝ≥0∞) ^ 128)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have ht : ((2 : ℝ≥0∞) ^ 128)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero)
  nth_rewrite 1 [← one_mul ((2 : ℝ≥0∞) ^ 128)⁻¹] at h
  exact (ENNReal.mul_le_mul_iff_left h0 ht).1 h

/-- **Non-resignability (`NR^{H,⊥}`) at SLH-DSA-SHA2-128s.** If root recovery under the SHA-2
`Thash` is `L`-regular (every fibre has mass at most `L · 2^{-128}`; `L ≥ 1` necessarily),
then for every distribution `D` drawn without `H_msg` and every adversary making at most `q`
`H_msg` queries, `Pr[win] ≤ q · 2^{-H̃∞(m | aux)} + (q + 2) · L · 2^{-128} + Adv^{PRF_msg}`. -/
theorem nonResignability_real_128s {Aux : Type} (L : ℝ≥0∞)
    (hreg : RootRegular Link.prims (L * ((2 : ℝ≥0∞) ^ 128)⁻¹))
    (sk : SecretKeyCore Link.prims.core) (D : ProbComp (List Byte × Link.prims.Y × Aux))
    (A : Aux → GeneralScheme.SignatureCore Link.vp Link.prims.core →
      OracleComp (hSpec Link.prims) (NrOut Link.prims))
    (q : ℕ) (hA : ∀ x σ, IsTotalQueryBound (A x σ) q) :
    Pr{let k ← $ᵗ Link.prims.SkPrf; let x ← D; let r ← (simulateQ randomOracle (nrExp Link.prims (withPrf Link.prims sk k) x.1 x.2.1 (A x.2.2))).run' ∅}[nrWin Link.prims sk r] ≤
      q * nrGuessAux Link.prims D + (q + 2 : ℕ) * L * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        (msgPrf Link.vp Link.prims).prfAdvantage (nrPrfAdv Link.prims sk D A) := by
  rw [mul_assoc]
  exact nonResignability_real_of_rootRegular Link.prims _ hreg sk D A q hA

end Reduction.Ceo

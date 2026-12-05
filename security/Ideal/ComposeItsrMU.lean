import Ideal.ComposeItsr
import Ideal.Realize.ItsrMU
import Reduction.MultiUserItsrLazy

/-!
# The multi-user ITSR term in the ideal model

The tight multi-user bound `Reduction.MultiUser.suf_mu_tight` has the term
`Adv^ITSR(bItsrMU n A) + seedColl n`. `bItsrMU` draws every user's full secret table, so its
query counts say nothing. `Reduction.MultiUser.itsrAdvantage_bItsrMUL` gives the same advantage
for the lazy adversary `bItsrMUL n A`, and `bItsrMUL_queryBound` shows that `bItsrMUL n A` makes
at most `qs` ITSR target queries when the forger makes at most `qs` signing queries **in total
over all `n` users**.

Here that term is evaluated as `itsrSufI_le` / `itsrSufI_le_2_64` evaluate the single-user one:
for a family `A g` of `n`-user forgers indexed by the compression function `g`, a realiser
`RealizesItsr (fun g => bItsrMUL n (A g)) q qs ℓ` (a hypothesis, as in the single-user case)
bounds the `g`-average of `Adv^ITSR(bItsrMU n (A g))`:

* `itsrMU_le`: `≤ reuseSum 63 12 14 (q + 2 (qs + 1)) + (q + (qs + 1) ((ℓ + 56) / 64 + 3))² / 2^256`;
* `itsrMU_le_2_64`: at `q = qs = 2^64` and messages of at most `2^26` bytes, `≤ 2^-50 + 2^-86`.

The budget `qs = 2^64` is the number of signatures of all `n` users together, not per user.
`bItsrMUL` sends every user's signing queries to the one ITSR game, and that game's win condition
pools the FORS leaves opened by all targets: the indices (`itsrProblem`, FORS address and leaf)
do not carry the user's key. This is the honest-signer side of the FORS-reuse attack, whose
success grows with the number of signatures gathered across all keys. Honest signers stay at
`2^-50 + 2^-86` while they make at most `2^64` signatures in total; the bound does not give
`2^64` signatures to each user.

## Forger caps only

`itsrMU_le` / `itsrMU_le_2_64` keep the realiser as a hypothesis, in the coarse form
`RealizesItsr`, whose `q` counts every compression query of the realiser, including the
reduction's own hashing (about `n·2^18 + qs·2^21` evaluations); no realiser meets it at
`q = 2^64`. The closed versions below use the fine game (`RealizesItsrF`, chain queries), as the
single-user closed theorems do, with the realiser proved
(`Ideal.Realize.ItsrMU.realizesItsrMU`, `Ideal/Realize/ItsrMU.lean`). For an ideal-model
`n`-user forger `S : MUForgerI` with at most `qf` compression queries, at most `qs` signing
queries in total over the `n` users, and messages of at most `ℓ` bytes:

* `itsrMU_le_closed`: `≤ epsItsrF qf (2 qs) qf (itsrQcMU n qs) (itsrLc ℓ) qs ℓ`, where
  `itsrQcMU n qs = n·269824 + qs·2007386` chain queries; the users enter only through the `n` key
  generations in the quadratic `2^-256` term, not in the `reuseSum` term;
* `itsrMU_le_closed_2_64`: at `qf ≤ 2^64`, `qs ≤ 2^64` signatures in total, `ℓ ≤ 2^26` bytes and
  `n ≤ 2^64` users: `≤ 2^-45 + 2^-45`. The extra cap is the number of users, `n ≤ 2^64`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal KeyedHash

namespace Ideal

open Ideal.Itsr

section

variable (n : ℕ)
  {optRand : ∀ g : CF St Blk, PublicKeyCore (primsG (liftC g)).core → ProbComp (primsG (liftC g)).Y}
  {pkSeedDist : ProbComp (Bytes 16)}
  (A : ∀ g : CF St Blk,
    Reduction.MultiUser.MUForger Link.vp (primsG (liftC g)) (optRand g) pkSeedDist n)

/-- The multi-user ITSR term from a realiser of the lazy family `bItsrMUL n (A g)` with `q`
compression queries, `qs` ITSR target queries (one per signing query, over all `n` users) and
messages of at most `ℓ` bytes. -/
theorem itsrMU_le {q qs ℓ : ℕ}
    (R : RealizesItsr (fun g => Reduction.MultiUser.bItsrMUL n (A g)) q qs ℓ) :
    (cfAvg fun g => ITSRAdvantage (Reduction.MultiUser.bItsrMU n (A g))) ≤
      reuseSum 63 12 14 (q + 2 * (qs + 1)) +
        (((q + (qs + 1) * ((ℓ + 56) / 64 + 3)) ^ 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  rw [← cfAvg_congr fun g => Reduction.MultiUser.itsrAdvantage_bItsrMUL n (A g)]
  exact cfAvg_itsr_le R

/-- **The multi-user ITSR term at `2^64` signatures in total.** With `q = 2^64` compression
queries, `qs = 2^64` signatures summed over all `n` users, and messages of at most `2^26` bytes:
`≤ 2^-50 + 2^-86`, for every `n`. The `2^64` is a total budget across the users, the
honest-signer counterpart of the FORS-reuse attack, which pools signatures from all keys. -/
theorem itsrMU_le_2_64
    (R : RealizesItsr (fun g => Reduction.MultiUser.bItsrMUL n (A g))
      (2 ^ 64) (2 ^ 64) (2 ^ 26)) :
    (cfAvg fun g => ITSRAdvantage (Reduction.MultiUser.bItsrMU n (A g))) ≤
      ((2 : ℝ≥0∞) ^ 50)⁻¹ + ((2 : ℝ≥0∞) ^ 86)⁻¹ :=
  (itsrMU_le n A R).trans
    (add_le_add reuseSum_q64_qs64 (natMul_inv_pow_le _ _ _ (by norm_num)))

end

/-! ## Forger caps only -/

section Closed

open Ideal.Realize.ItsrMU

variable (S : MUForgerI) (oR : Bytes 16 → Bytes 16 → ProbComp (Bytes 16))
  (d : ProbComp (Bytes 16)) (n : ℕ) {qf qs ℓ : ℕ}

/-- **The multi-user ITSR term, forger caps only**: for an ideal-model `n`-user forger with at
most `qf` compression queries, at most `qs` signing queries in total over the `n` users, no
signing query on and no output message of more than `ℓ` bytes. -/
theorem itsrMU_le_closed
    (hqf : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isPortQMU (S := List Byte) i = true) qf)
    (hqs : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isSignQMU (S := List Byte) i = true) qs)
    (hlong : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isLongQMU (S := List Byte) ℓ i = true) 0)
    (hout : ∀ pks, ∀ z ∈ support (S.main pks), z.1.2.length ≤ ℓ) :
    (cfAvg fun g => ITSRAdvantage
      (Reduction.MultiUser.bItsrMU n (S.typed (optRandU oR) d n g))) ≤
      epsItsrF qf (2 * qs) qf (itsrQcMU n qs) (Realize.Itsr.itsrLc ℓ) qs ℓ := by
  rw [← cfAvg_congr fun g =>
    Reduction.MultiUser.itsrAdvantage_bItsrMUL n (S.typed (optRandU oR) d n g)]
  exact cfAvg_itsr_le_fine (realizesItsrMU S oR d n hqf hqs hlong hout)

/-- **The multi-user ITSR term at `2^64` signatures in total, forger caps only**: at most `2^64`
compression queries, at most `2^64` signing queries over all users together, messages of at
most `2^26` bytes, and at most `2^64` users: `≤ 2^-45 + 2^-45`. -/
theorem itsrMU_le_closed_2_64
    (hqf : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isPortQMU (S := List Byte) i = true) qf)
    (hqs : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isSignQMU (S := List Byte) i = true) qs)
    (hlong : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isLongQMU (S := List Byte) ℓ i = true) 0)
    (hout : ∀ pks, ∀ z ∈ support (S.main pks), z.1.2.length ≤ ℓ)
    (hf : qf ≤ 2 ^ 64) (hs : qs ≤ 2 ^ 64) (hℓ : ℓ ≤ 2 ^ 26) (hn : n ≤ 2 ^ 64) :
    (cfAvg fun g => ITSRAdvantage
      (Reduction.MultiUser.bItsrMU n (S.typed (optRandU oR) d n g))) ≤
      ((2 : ℝ≥0∞) ^ 45)⁻¹ + ((2 : ℝ≥0∞) ^ 45)⁻¹ := by
  rw [← cfAvg_congr fun g =>
    Reduction.MultiUser.itsrAdvantage_bItsrMUL n (S.typed (optRandU oR) d n g)]
  exact (cfAvg_itsr_le_fine
    (realizesItsrMU_2_64 S oR d n hqf hqs hlong hout hf hs hℓ hn)).trans epsItsrF_mu64

end Closed

end Ideal

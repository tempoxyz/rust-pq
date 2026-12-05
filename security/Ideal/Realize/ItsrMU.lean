import Ideal.Realize.ItsrMUCount
import Ideal.Transport.AdvItsrMU
import Ideal.Realize.FinalTight

/-!
# The multi-user ITSR realiser: `RealizesItsrF` for `bItsrMUL`

For every ideal-model `n`-user forger `S : MUForgerI`, every table-independent `opt_rand`
family `optRandU oR` and every public-seed distribution `d`:

* `realizesItsrMU S oR d n hqf hqs hlong hout :
    RealizesItsrF (fun g => bItsrMUL n (S.typed (optRandU oR) d n g))
      qf (2 * qs) qf (itsrQcMU n qs) (itsrLc ℓ) qs ℓ`,
  with the ONE program `itsrMUA S oR d n`. The parameters are those of the single-user realiser
  `Itsr.realizesItsrS` with `qs` the number of signing queries **of all `n` users together**,
  except the number of chain queries, `itsrQcMU n qs = n·keygenHashes + qs·signHashes + qs`
  (`= n·269824 + qs·2007386`): the `n` key generations are the only per-user cost
  (`itsrQcMU 1 qs = itsrQc qs`);
* `itsrMUA_adv_eq`: correctness at every table, from `itsrMUA_main_eq` and the core transport
  `Ideal.Transport.bItsrMUL_setPrf`;
* `realizesItsrMU_2_64`: the realiser at `qf ≤ 2^64`, `qs ≤ 2^64` (total), `ℓ ≤ 2^26` and
  `n ≤ 2^64` users, raised to the parameters of `epsItsrF_mu64`, and `epsItsrF_mu64`:
  `epsItsrF (2^64) (2^65) (2^64) (2277210·2^64) (2^20 + 1) (2^64) (2^26) ≤ 2^-45 + 2^-45`.

Hypotheses: only the four query bounds on the forger (`hqf`, `hqs`, `hlong`, `hout`).
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security KeyedHash ENNReal

namespace Ideal.Realize.ItsrMU

open Reduction Reduction.Lazy Reduction.MultiUser Ideal.Realize Ideal.Realize.Itsr Ideal.Itsr
  Ideal.Transport

/-! ## Correctness -/

/-- The lazy `n`-user ITSR adversary built from the forger at `g` is the one over
`R₀ (thG g) (hmG g)` (transport of `PRF`, `PRF_msg`). -/
theorem transportMU (g : CF St Blk) (S : MUForgerI)
    (oR : Bytes 16 → Bytes 16 → ProbComp (Bytes 16)) (d : ProbComp (Bytes 16)) (n : ℕ) :
    bItsrMUL n (S.typed (optRandU oR) d n g) = bItsrMUL n (forgerMU S oR d n g) :=
  bItsrMUL_setPrf (R₀ (thG g) (hmG g)) (prfG g) (pmG g) n codec₀ (oR₀ oR) (optRandU oR g)
    (fun _ => rfl) d (fun pks => simulateQ (instImpl g) (S.main pks))

/-- **Equal advantages.** -/
theorem itsrMUA_adv_eq (S : MUForgerI) (oR : Bytes 16 → Bytes 16 → ProbComp (Bytes 16))
    (d : ProbComp (Bytes 16)) (n : ℕ) (g : CF St Blk) :
    KeyedHash.ITSRAdvantage (bItsrMUL n (S.typed (optRandU oR) d n g)) =
      KeyedHash.ITSRAdvantage (instItsrF (itsrMUA S oR d n) g) := by
  rw [transportMU]
  show KeyedHash.ITSRAdvantage (⟨(bItsrMUL n (forgerMU S oR d n g)).main⟩ :
    KeyedHash.ITSRAdversary (itsrProblem Link.vp (primsG (liftC g)))) = _
  rw [itsrMUA_main_eq]
  rfl

/-! ## The realiser -/

section Realiser

variable (S : MUForgerI) (oR : Bytes 16 → Bytes 16 → ProbComp (Bytes 16)) (d : ProbComp (Bytes 16))
  (n : ℕ) {qf qs ℓ : ℕ}

/-- **The multi-user ITSR realiser.** `qs` bounds the signing queries of all `n` users
together. -/
noncomputable def realizesItsrMU
    (hqf : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isPortQMU (S := List Byte) i = true) qf)
    (hqs : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isSignQMU (S := List Byte) i = true) qs)
    (hlong : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isLongQMU (S := List Byte) ℓ i = true) 0)
    (hout : ∀ pks, ∀ z ∈ support (S.main pks), z.1.2.length ≤ ℓ) :
    RealizesItsrF (fun g => bItsrMUL n (S.typed (optRandU oR) d n g))
      qf (2 * qs) qf (itsrQcMU n qs) (itsrLc ℓ) qs ℓ where
  A := itsrMUA S oR d n
  eq g := itsrMUA_adv_eq S oR d n g
  hqP := itsrMUA_rawP S oR d n hqf
  hcP := itsrMUA_chainP S oR d n hqs
  hq := itsrMUA_raw S oR d n hqf
  hqc := itsrMUA_chain S oR d n hqs
  hLc := itsrMUA_chainLen S oR d n hlong
  hqs := itsrMUA_tgt S oR d n hqs
  htgt := itsrMUA_tgtOK S oR d n hlong
  hout := itsrMUA_out S oR d n hout

theorem itsrQcMU_le_2_64 (hn : n ≤ 2 ^ 64) (hs : qs ≤ 2 ^ 64) :
    itsrQcMU n qs ≤ 2277210 * 2 ^ 64 := by
  rw [itsrQcMU_eq]
  nlinarith

/-- The realiser at `qf ≤ 2^64` compression queries, `qs ≤ 2^64` signing queries in total,
messages of at most `2^26` bytes and `n ≤ 2^64` users. -/
noncomputable def realizesItsrMU_2_64
    (hqf : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isPortQMU (S := List Byte) i = true) qf)
    (hqs : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isSignQMU (S := List Byte) i = true) qs)
    (hlong : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isLongQMU (S := List Byte) ℓ i = true) 0)
    (hout : ∀ pks, ∀ z ∈ support (S.main pks), z.1.2.length ≤ ℓ)
    (hf : qf ≤ 2 ^ 64) (hs : qs ≤ 2 ^ 64) (hℓ : ℓ ≤ 2 ^ 26) (hn : n ≤ 2 ^ 64) :
    RealizesItsrF (fun g => bItsrMUL n (S.typed (optRandU oR) d n g))
      (2 ^ 64) (2 ^ 65) (2 ^ 64) (2277210 * 2 ^ 64) (2 ^ 20 + 1) (2 ^ 64) (2 ^ 26) :=
  raiseItsr (realizesItsrMU S oR d n hqf hqs hlong hout) hf (by omega) hf
    (itsrQcMU_le_2_64 n hn hs) (itsrLc_le_2_20 hℓ) hs hℓ

end Realiser

/-- The ITSR error term at the parameters of `realizesItsrMU_2_64`. -/
theorem epsItsrF_mu64 :
    epsItsrF (2 ^ 64) (2 ^ 65) (2 ^ 64) (2277210 * 2 ^ 64) (2 ^ 20 + 1) (2 ^ 64) (2 ^ 26) ≤
      ((2 : ℝ≥0∞) ^ 45)⁻¹ + ((2 : ℝ≥0∞) ^ 45)⁻¹ :=
  add_le_add
    (reuseSum_63_12_14_le_frac _ 10241 10 45 (by norm_num) (by norm_num)
      (by norm_num [Finset.prod_range_succ]))
    (natMul_inv_pow_le _ _ _ (by norm_num))

end Ideal.Realize.ItsrMU

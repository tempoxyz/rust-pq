import MReduction.ShakeChosenRand
import HashSig.SLHDSA.Security.BoundCertificates

/-!
# SLH-DSA over one SHAKE256 random oracle with a chosen `opt_rand`: the bound

`MReduction/ShakeChosenRand.lean` states the strong-forgery game in which the forger chooses
`opt_rand` on every signing query (`chosenAdvantage`) and the target `ChosenRandRomBound vp`. This
file proves the target from VCVio's proof, patched to take signing queries of any type `Q` that
names a message and possibly an `opt_rand` (`SignQuery`, `security/vcvio-patches/`).

* `toQuery A`: a chosen forger is an adversary against `shakeRomScheme vp optRand pkSeedDist Q` at
  `Q = List Byte × Y`, whose signer signs `(M, r)` at `opt_rand = r` (`chosenScheme_eq`). Its
  forgery carries an `opt_rand` that nothing reads.
* `chosenAdvantage_eq_shakeQueryStrongAdvantage`: the chosen-`opt_rand` advantage is VCVio's
  strong advantage read on internal messages (`shakeQueryStrongAdvantage`): a valid `(M, σ)` such
  that no signing query on `M` returned `σ`, whatever `opt_rand` it asked for.
* `chosenRandRomBound`: for `16 ≤ n ≤ 32`, `n ≤ m` and address fields within their FIPS 205
  widths, `ChosenRandRomBound vp`: every chosen forger has advantage at most
  `byteBound vp qh qs + |A_hon| / 2^256 · weakSeedFactor vp (everySeedBound vp qh qs)`, VCVio's
  deterministic averaged bound (VCVio's `shakeQueryStrongAdvantage_le_securityBound`, through the
  linked redirect at `n = 32`). `chosenRandRomBound_validatedParams`: the target at every FIPS 205
  parameter set (the six SHAKE sets; a SHA-2 set contributes only its parameters).
* `chosenAdvantage_le_securityBound_add`: the same with the weak seeds' factor replaced by one.
* `chosenAdvantage_le_shake128s`: at SHAKE-128s the bound is the exact rational
  `averagedByteBoundEval` of VCVio's certificate table; at `qh = qs = 2^64`, divided by `2^64`, it
  is within `0.005` bits of `2^-126.41` (`shake128s_coefficient`, from `boundTable_certified`), as
  for VCVio's deterministic byte bound.
-/

namespace ShakeChosenRand

open OracleComp OracleSpec SignatureAlg SLHDSA SLHDSA.Security
open scoped ENNReal
open KeyedHash.Covering (rationalValue)

variable {vp : ValidatedParams}

/-- SLH-DSA over one SHAKE256 oracle with signing queries `(M, r)`, signed at `opt_rand = r`: VCVio's
`shakeRomScheme` at `Q = List Byte × Y`. `optRand` is never read. -/
noncomputable abbrev queryScheme (vp : ValidatedParams)
    (pkSeedDist : ProbComp (shakeCore vp).PkSeed) :=
  shakeRomScheme vp (fun _ => $ᵗ (shakeCore vp).Y) pkSeedDist (List Byte × (shakeCore vp).Y)

/-- The chosen-`opt_rand` scheme is VCVio's scheme at queries `(M, r)`. -/
theorem chosenScheme_eq (pkSeedDist : ProbComp (shakeCore vp).PkSeed) :
    chosenScheme vp pkSeedDist = queryScheme vp pkSeedDist := rfl

/-- A chosen forger as an adversary against `queryScheme`: its forgery `(M, σ)` is output as
`((M, PK.root), σ)`; the game reads the forgery only through `M`. -/
def toQuery {pkSeedDist : ProbComp (shakeCore vp).PkSeed} (A : CForger vp) :
    StrongUnforgeableAdversary (queryScheme vp pkSeedDist) where
  main pk := (fun out => ((out.1, pk.pkRoot), out.2)) <$> A.main pk

/-- The chosen-`opt_rand` experiment is VCVio's transcript experiment against `toQuery A`, read on
internal messages. -/
theorem chosenExp_eq (pkSeedDist : ProbComp (shakeCore vp).PkSeed) (A : CForger vp) :
    chosenExp pkSeedDist A =
      (fun z => (SignQuery.transcript (shakeCore vp).Y z).strongWins) <$>
        unforgeableTranscriptExperiment (toQuery (pkSeedDist := pkSeedDist) A).toUnforgeableAdversary := by
  rw [unforgeableTranscriptExperiment_def]
  unfold chosenExp
  rw [chosenScheme_eq]
  simp only [map_bind, map_pure]
  apply bind_congr; rintro ⟨pk, sk⟩
  simp only [StrongUnforgeableAdversary.toUnforgeableAdversary, toQuery, runWithSigningOracle_def,
    simulateQ_map, WriterT.run_map, bind_map_left]
  refine bind_congr fun a => ?_
  congr 1
  funext v
  congr 1
  rw [Bool.eq_iff_iff, UnforgeableTranscript.strongWins_eq_true_iff]
  simp only [SignQuery.transcript_log, SignQuery.transcript_msg, SignQuery.transcript_sig,
    SignQuery.transcript_verified, SignQuery.msg_prod, signingLogContains, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  exact Iff.rfl

/-- **The chosen-`opt_rand` advantage is VCVio's strong advantage read on internal messages.** -/
theorem chosenAdvantage_eq_shakeQueryStrongAdvantage (pkSeedDist : ProbComp (shakeCore vp).PkSeed)
    (A : CForger vp) :
    chosenAdvantage pkSeedDist A = shakeQueryStrongAdvantage vp (toQuery (pkSeedDist := pkSeedDist) A) := by
  rw [chosenAdvantage, shakeQueryStrongAdvantage_def, chosenExp_eq]

/-- `toQuery` keeps the query budget. -/
theorem toQuery_romQueryBound {pkSeedDist : ProbComp (shakeCore vp).PkSeed} {A : CForger vp}
    {qh qs : ℕ} (hA : A.RomQueryBound qh qs) :
    (toQuery (pkSeedDist := pkSeedDist) A).RomQueryBound qh qs := by
  intro pk
  exact ⟨(isQueryBoundP_map_iff _ _ _).2 (hA pk).1, (isQueryBoundP_map_iff _ _ _).2 (hA pk).2⟩

/-- **SLH-DSA over one SHAKE256 oracle with a chosen `opt_rand`: the target.** For
`16 ≤ n ≤ 32`, `n ≤ m` and address fields within their FIPS 205 widths, a forger that chooses
`opt_rand` on every signing query, making at most `qh` queries of the single oracle and `qs`
signing queries, with the public seed drawn uniformly, outputs a valid `(M, σ)` that no signing
query returned with probability at most
`byteBound vp qh qs + |A_hon| / 2^256 · weakSeedFactor vp (everySeedBound vp qh qs)`. -/
theorem chosenRandRomBound (hb : CanonicalAddressBounds vp.params) (hn16 : 16 ≤ vp.params.n)
    (hn : vp.params.n ≤ 32) (hnm : vp.params.n ≤ vp.params.m) : ChosenRandRomBound vp :=
  fun A _ _ hA => by
    rw [chosenAdvantage_eq_shakeQueryStrongAdvantage]
    exact shakeQueryStrongAdvantage_le_securityBound hb hn16 hn hnm _ (toQuery_romQueryBound hA)

/-- The chosen-`opt_rand` bound with the weak seeds' factor replaced by one. -/
theorem chosenAdvantage_le_securityBound_add (hb : CanonicalAddressBounds vp.params)
    (hn16 : 16 ≤ vp.params.n) (hn : vp.params.n ≤ 32) (hnm : vp.params.n ≤ vp.params.m)
    (A : CForger vp) {qh qs : ℕ} (hA : A.RomQueryBound qh qs) :
    chosenAdvantage ($ᵗ (shakeCore vp).PkSeed) A ≤
      byteBound vp qh qs + honestAdrsCount vp / 2 ^ 256 := by
  rw [chosenAdvantage_eq_shakeQueryStrongAdvantage]
  exact shakeQueryStrongAdvantage_le_securityBound_add hb hn16 hn hnm _ (toQuery_romQueryBound hA)

/-- **The target at every FIPS 205 parameter set.** -/
theorem chosenRandRomBound_validatedParams (set : FipsParameterSet) :
    ChosenRandRomBound set.validatedParams :=
  chosenRandRomBound (fipsApprovedAddressBounds set).toCanonicalAddressBounds
    set.sixteen_le_n set.n_le_32 set.n_le_m

/-- **SLH-DSA-SHAKE-128s with a chosen `opt_rand`, as a number.** Every chosen forger against
SHAKE-128s with at most `qh` oracle and `qs` signing queries has advantage at most the exact
rational `averagedByteBoundEval` of VCVio's certificate table, VCVio's deterministic averaged
bound; at `qh = qs = 2^64` it is `2^64 · c` with `c` within `0.005` bits of `2^-126.41`
(`boundTable_certified`). -/
theorem chosenAdvantage_le_shake128s (A : CForger FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams)
    {qh qs : ℕ} (hA : A.RomQueryBound qh qs) :
    chosenAdvantage ($ᵗ (shakeCore FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams).PkSeed) A ≤
      rationalValue (averagedByteBoundEval
        FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams.params qh qs) := by
  rw [rationalValue_averagedByteBoundEval]
  exact chosenRandRomBound_validatedParams _ A qh qs hA

/-- The SHAKE-128s entry of VCVio's certificate table: at `qh = qs = 2^64` the deterministic
averaged bound divided by `2^64` is within `0.005` bits of `2^-126.41`. -/
theorem shake128s_coefficient :
    RoundedCoefficient (averagedByteBoundEval
      FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams.params (2 ^ 64) (2 ^ 64) /
        ((2 ^ 64 : ℕ) : ℚ≥0))
      12641 :=
  (boundTable_certified _ (List.mem_cons_self ..)).2.1

end ShakeChosenRand

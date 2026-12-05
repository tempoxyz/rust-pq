import HashSig.SLHDSA.Security.ByteBound

/-!
# SLH-DSA over one SHAKE256 random oracle with a chosen `opt_rand`: the game and its embedding

VCVio's single-oracle bounds (`shakeStrongAdvantage_le_securityBound(_hedged)`, specialized in
`MReduction/ShakeIdeal.lean`) are for `shakeRomScheme vp optRand pkSeedDist`, whose signer draws
`opt_rand ← optRand pk` itself on every query. This file states the strong-forgery game in which
the **forger chooses `opt_rand` on every signing query** and relates it to VCVio's game.

* `chosenScheme`, `CForger`, `chosenExp`, `chosenAdvantage`: the signing oracle answers `(M, r)` by
  the SHAKE single-oracle signer at the point mass `r` (`R = H(SK.prf ‖ r ‖ M)`, then
  `slh_sign_internal` with every hash a query of the one oracle). Freshness ignores `r`: the forger
  wins with a valid `(M, σ)` that no signing query returned (`retLog`), so the same signature
  returned under two `opt_rand` values, or twice under one, is not fresh.
* `shakeStrongAdvantage_eq_chosenAdvantage_embed`: VCVio's game is the special case. A forger `S`
  against `shakeRomScheme vp optRand pkSeedDist` becomes `embed optRand S`, which draws
  `r ← optRand pk` itself and asks `(M, r)`; the two advantages are **equal**, for every
  `optRand` (fixed, hedged, or any distribution depending on the public key), and `embed` keeps
  the query budget (`embed_romQueryBound`).
* `chosenAdvantage_embed_le_securityBound(_hedged)_validatedParams`: so VCVio's bounds hold for
  every chosen forger of the form `embed optRand S`, i.e. one whose `opt_rand` values are drawn
  fresh from a distribution fixed by the public key.
* `ChosenRandRomBound vp`: the target, VCVio's deterministic bound `byteBound` (not the hedged
  one) for **every** chosen forger. It is proved in `MReduction/ShakeChosenRandBound.lean`
  (`chosenRandRomBound`) from VCVio patched to take signing queries that carry `opt_rand`
  (`security/vcvio-patches/`). `shakeStrongAdvantage_le_of_chosenRandRomBound`: the target
  implies VCVio's averaged bound for every `optRand`.

## Why the target is `byteBound`, and why it needs a patched VCVio

In VCVio's proof `opt_rand` enters at one place: the signer's `PRF_msg` string
`SK.prf ‖ opt_rand ‖ M`. The deterministic bound charges `(qs + 1) / 256^n` for an honest
`PRF_msg` string that is also the string of another query, and holds for every `optRand` source.
The hedged bound replaces this by `1 / 256^n + qs (qh + qs + 1) / 256^(2n)`, using that a clash
needs `opt_rand = PK.seed` (`prEvent_romSchemeRun_strongWins_or_runPrfKeyClash_le`, with
`Pr[optRand pk = PK.seed] ≤ ε`). A chosen forger can set `opt_rand = PK.seed` on every query, so the
hedged improvement does not apply. A repeated pair `(opt_rand, M)` gives the same `R` and the same
signature, which is not a fresh forgery, so it costs nothing. The argument behind the
deterministic bound reads only the logged `(M, σ)` pairs and the honest `PRF_msg` strings, so
`byteBound` is the natural bound with a chosen `opt_rand`.

The obstacle is formal. VCVio's proof (`romSchemeRun`, the lab and deferred-draw experiments,
`JointBound`, `CoverageBound`, `ByteClash`, about thirty files) is stated for `romScheme core e
optRand pkSeedDist`, whose signing oracle takes `M` alone and draws `opt_rand` inside; its
transcript type logs `List Byte`-indexed queries. A chosen-`opt_rand` signer is not an instance:
`opt_rand` is a function of the forger's view, not of `pk`. Using VCVio as a black box needs a
random-oracle coupling between the chosen game and a hedged game (a forger that caches by
`(opt_rand, M)` and asks the hedged signer on each new pair): the two games query the oracle at
different points `SK.prf ‖ r ‖ M` and `SK.prf ‖ u ‖ M`, so they agree only until a query begins with
`SK.prf` (probability about `(qh + qs + 2) / 256^n` in each game, with `SK.prf` unused in the ideal
middle game) or two fresh pairs with the same `M` draw the same `u` (up to `qs² / 2^(8n+1)`, not
small at `n = 16`, `qs = 2^64`). The coupling is not done. Instead the patch in
`security/vcvio-patches/` generalizes VCVio's proof to signing queries of any type `Q` that names a
message and possibly an `opt_rand` (`SignQuery`), with freshness read on the message; at
`Q = List Byte` every existing statement is unchanged.
-/

namespace ShakeChosenRand

open OracleComp OracleSpec SignatureAlg SLHDSA SLHDSA.Security
open scoped ENNReal

variable {vp : ValidatedParams}

/-- SLH-DSA signatures at the SHAKE carriers. -/
abbrev Sig (vp : ValidatedParams) := GeneralScheme.SignatureCore vp (shakeCore vp)

/-- The signing oracle with a chosen `opt_rand`: queries `(M, opt_rand)`. -/
abbrev cSignSpec (vp : ValidatedParams) := (List Byte × (shakeCore vp).Y) →ₒ Sig vp

/-- SLH-DSA over one SHAKE256 oracle, signing `(M, r)` with `opt_rand = r`: key generation and
verification of `shakeRomScheme` (which do not read `optRand`), signing of `shakeRomScheme` at the
point mass `r`. -/
noncomputable def chosenScheme (vp : ValidatedParams) (pkSeedDist : ProbComp (shakeCore vp).PkSeed) :
    SignatureAlg (OracleComp (unifSpec + shakeSpec vp)) (List Byte × (shakeCore vp).Y)
      (PublicKeyCore (shakeCore vp)) (SecretKeyCore (shakeCore vp)) (Sig vp) where
  keygen := (shakeRomScheme vp (fun _ => $ᵗ (shakeCore vp).Y) pkSeedDist).keygen
  sign pk sk q := (shakeRomScheme vp (fun _ => pure q.2) pkSeedDist).sign pk sk q.1
  verify pk q σ := (shakeRomScheme vp (fun _ => $ᵗ (shakeCore vp).Y) pkSeedDist).verify pk q.1 σ

/-- The returned pairs `(M, σ)` of a chosen-`opt_rand` signing log. -/
def retLog (log : QueryLog (cSignSpec vp)) : QueryLog (List Byte →ₒ Sig vp) :=
  log.map fun e => ⟨e.1.1, e.2⟩

theorem simulateQ_ofLift_unif {α : Type} (p : ProbComp α) :
    simulateQ (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + shakeSpec vp))) p =
      (liftM p : OracleComp (unifSpec + shakeSpec vp) α) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih => simp [ih]; rfl

/-- The signer of `shakeRomScheme` draws `opt_rand` and then signs at that point mass. -/
theorem sign_shakeRomScheme_eq_bind
    (optRand : PublicKeyCore (shakeCore vp) → ProbComp (shakeCore vp).Y)
    (pkSeedDist : ProbComp (shakeCore vp).PkSeed) (pk sk) (M : List Byte) :
    (shakeRomScheme vp optRand pkSeedDist).sign pk sk M =
      (liftM (optRand pk) : OracleComp (unifSpec + shakeSpec vp) _) >>= fun r =>
        (shakeRomScheme vp (fun _ => pure r) pkSeedDist).sign pk sk M := by
  simp [shakeRomScheme, romScheme, encImpl, QueryImpl.simulateQ_add_liftM_left,
    simulateQ_ofLift_unif]

/-- A strong forger that chooses `opt_rand` on every signing query. -/
structure CForger (vp : ValidatedParams) where
  main : PublicKeyCore (shakeCore vp) →
    OracleComp ((unifSpec + shakeSpec vp) + cSignSpec vp) (List Byte × Sig vp)

/-- At most `qh` queries of the single oracle and `qs` signing queries on every path, as VCVio's
`RomQueryBound`. -/
def CForger.RomQueryBound (A : CForger vp) (qh qs : ℕ) : Prop :=
  ∀ pk, IsQueryBoundP (A.main pk)
      (IsHashQuery (hs := shakeSpec vp) (M := List Byte × (shakeCore vp).Y) (S := Sig vp)) qh ∧
    IsQueryBoundP (A.main pk)
      (IsSignQuery (hs := shakeSpec vp) (M := List Byte × (shakeCore vp).Y) (S := Sig vp)) qs

open scoped Classical in
/-- The strong unforgeability experiment with a chosen `opt_rand`: the forger wins with a valid
`(M, σ)` not among the returned pairs, whatever `opt_rand` those were asked with. -/
noncomputable def chosenExp (pkSeedDist : ProbComp (shakeCore vp).PkSeed) (A : CForger vp) :
    OracleComp (unifSpec + shakeSpec vp) Bool := do
  let (pk, sk) ← (chosenScheme vp pkSeedDist).keygen
  let ((msg, σ), log) ← (chosenScheme vp pkSeedDist).runWithSigningOracle pk sk (A.main pk)
  let verified ← (shakeRomScheme vp (fun _ => $ᵗ (shakeCore vp).Y) pkSeedDist).verify pk msg σ
  return !signingLogContains (retLog log) msg σ && verified

/-- The chosen-`opt_rand` strong advantage under the lazy random oracle on byte strings. -/
noncomputable def chosenAdvantage (pkSeedDist : ProbComp (shakeCore vp).PkSeed) (A : CForger vp) :
    ℝ≥0∞ :=
  (shakeRuntime vp).evalDist (chosenExp pkSeedDist A) {true}

variable (optRand : PublicKeyCore (shakeCore vp) → ProbComp (shakeCore vp).Y)

/-- The forger's own draw of `opt_rand`, as queries of its uniform oracle. -/
def drawImpl : QueryImpl unifSpec (OracleComp ((unifSpec + shakeSpec vp) + cSignSpec vp)) :=
  fun n => (query (spec := (unifSpec + shakeSpec vp) + cSignSpec vp) (.inl (.inl n)) :
    OracleComp _ _)

/-- How `embed` answers a standard forger: forward oracle queries; on a signing query `M` draw
`r ← optRand pk` and ask `(M, r)`. -/
def embedImpl (pk : PublicKeyCore (shakeCore vp)) :
    QueryImpl ((unifSpec + shakeSpec vp) + (List Byte →ₒ Sig vp))
      (OracleComp ((unifSpec + shakeSpec vp) + cSignSpec vp))
  | .inl t => (query (spec := (unifSpec + shakeSpec vp) + cSignSpec vp) (.inl t) :
      OracleComp _ _)
  | .inr m => do
    let r ← simulateQ (drawImpl (vp := vp)) (optRand pk)
    (query (spec := (unifSpec + shakeSpec vp) + cSignSpec vp) (.inr (m, r)) :
      OracleComp _ (Sig vp))

/-- The chosen-`opt_rand` forger built from a standard strong forger. -/
def embed {pkSeedDist : ProbComp (shakeCore vp).PkSeed}
    (S : StrongUnforgeableAdversary (shakeRomScheme vp optRand pkSeedDist)) : CForger vp where
  main pk := simulateQ (embedImpl optRand pk) (S.main pk)

/-- The forger's draw makes no signing query and logs nothing. -/
theorem run_draw
    (so : QueryImpl (cSignSpec vp) (WriterT (QueryLog (cSignSpec vp))
      (OracleComp (unifSpec + shakeSpec vp))))
    {β : Type} (p : ProbComp β) :
    (simulateQ (QueryImpl.liftTarget (WriterT (QueryLog (cSignSpec vp))
        (OracleComp (unifSpec + shakeSpec vp))) (QueryImpl.id' (unifSpec + shakeSpec vp)) + so)
      (simulateQ (drawImpl (vp := vp)) p)).run =
      (fun x => (x, ([] : QueryLog (cSignSpec vp)))) <$>
        (liftM p : OracleComp (unifSpec + shakeSpec vp) β) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    simp [ih, drawImpl]
    rfl

/-- Running `embed` gives the run of the standard forger, with the returned pairs as log. -/
theorem run_embed (pkSeedDist : ProbComp (shakeCore vp).PkSeed) (pk : PublicKeyCore (shakeCore vp))
    (sk : SecretKeyCore (shakeCore vp)) {α : Type}
    (oa : OracleComp ((unifSpec + shakeSpec vp) + (List Byte →ₒ Sig vp)) α) :
    (fun z => (z.1, retLog z.2)) <$> (chosenScheme vp pkSeedDist).runWithSigningOracle pk sk
        (simulateQ (embedImpl optRand pk) oa) =
      (shakeRomScheme vp optRand pkSeedDist).runWithSigningOracle pk sk oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runWithSigningOracle, retLog]
  | query_bind t k ih =>
    cases t with
    | inl t =>
      simp only [runWithSigningOracle] at ih
      simp [runWithSigningOracle, embedImpl]
      exact bind_congr fun a => ih a
    | inr m =>
      simp only [runWithSigningOracle] at ih
      simp [runWithSigningOracle, embedImpl, signingOracle]
      rw [run_draw]
      rw [sign_shakeRomScheme_eq_bind]
      simp only [bind_assoc, bind_map_left, List.nil_append]
      apply bind_congr; intro r
      apply bind_congr; intro σ
      have h := ih σ
      simp only [QueryImpl.passthrough_add, signingOracle] at h
      rw [← h]
      simp only [Functor.map_map, retLog, List.map_cons]

theorem strongUnforgeableExperiment_eq_chosenExp_embed
    {pkSeedDist : ProbComp (shakeCore vp).PkSeed}
    (S : StrongUnforgeableAdversary (shakeRomScheme vp optRand pkSeedDist)) :
    strongUnforgeableExperiment S = chosenExp pkSeedDist (embed optRand S) := by
  unfold strongUnforgeableExperiment chosenExp embed
  apply bind_congr; rintro ⟨pk, sk⟩
  dsimp only
  rw [← run_embed optRand pkSeedDist]
  simp only [bind_map_left]
  apply bind_congr; intro a
  apply bind_congr; intro v
  congr

/-- **VCVio's game is the special case of the chosen-`opt_rand` game**: equal advantages, for
every `opt_rand` source. -/
theorem shakeStrongAdvantage_eq_chosenAdvantage_embed {pkSeedDist : ProbComp (shakeCore vp).PkSeed}
    (S : StrongUnforgeableAdversary (shakeRomScheme vp optRand pkSeedDist)) :
    shakeStrongAdvantage vp S = chosenAdvantage pkSeedDist (embed optRand S) := by
  unfold shakeStrongAdvantage strongUnforgeableAdvantage chosenAdvantage
  rw [strongUnforgeableExperiment_eq_chosenExp_embed]

/-- `embed` makes the same oracle and signing queries as the forger it wraps. -/
theorem embed_romQueryBound {pkSeedDist : ProbComp (shakeCore vp).PkSeed}
    (S : StrongUnforgeableAdversary (shakeRomScheme vp optRand pkSeedDist)) {qh qs : ℕ}
    (hS : S.RomQueryBound qh qs) : (embed optRand S).RomQueryBound qh qs := by
  intro pk
  have hdraw : ∀ (q : ((unifSpec + shakeSpec vp) + cSignSpec vp).Domain → Prop) [DecidablePred q],
      (∀ n, ¬q (.inl (.inl n))) →
      IsQueryBoundP (simulateQ (drawImpl (vp := vp)) (optRand pk)) q 0 := by
    intro q _ hq
    refine isQueryBoundP_simulateQ_zero _ fun n => ?_
    exact (isQueryBoundP_query_iff _ _ 0).2 fun h => (hq n h).elim
  refine ⟨(hS pk).1.simulateQ_of_step ?_ ?_, (hS pk).2.simulateQ_of_step ?_ ?_⟩
  · rintro ((n | x) | m) ht
    · exact ht.elim
    · exact (isQueryBoundP_query_iff _ _ 1).2 fun _ => Nat.one_pos
    · exact ht.elim
  · rintro ((n | x) | m) ht
    · exact (isQueryBoundP_query_iff _ _ 0).2 fun h => (ht h).elim
    · exact (ht trivial).elim
    · refine (isQueryBoundP_bind (n := 0) (m := 0) (hdraw _ fun _ h => h) fun r _ => ?_)
      exact (isQueryBoundP_query_iff _ _ 0).2 fun h => h.elim
  · rintro ((n | x) | m) ht
    · exact ht.elim
    · exact ht.elim
    · refine (isQueryBoundP_bind (n := 0) (m := 1) (hdraw _ fun _ h => h) fun r _ => ?_)
      exact (isQueryBoundP_query_iff _ _ 1).2 fun _ => Nat.one_pos
  · rintro ((n | x) | m) ht
    · exact (isQueryBoundP_query_iff _ _ 0).2 fun h => h.elim
    · exact (isQueryBoundP_query_iff _ _ 0).2 fun h => h.elim
    · exact (ht trivial).elim

/-- VCVio's averaged single-SHAKE bound for chosen forgers of the form `embed optRand S`, at every
FIPS 205 parameter set. -/
theorem chosenAdvantage_embed_le_securityBound_validatedParams (set : FipsParameterSet)
    (optRand : PublicKeyCore (shakeCore set.validatedParams) →
      ProbComp (shakeCore set.validatedParams).Y)
    (S : StrongUnforgeableAdversary (shakeRomScheme set.validatedParams optRand
      ($ᵗ (shakeCore set.validatedParams).PkSeed)))
    {qh qs : ℕ} (hS : S.RomQueryBound qh qs) :
    chosenAdvantage ($ᵗ (shakeCore set.validatedParams).PkSeed) (embed optRand S) ≤
      byteBound set.validatedParams qh qs + honestAdrsCount set.validatedParams / 2 ^ 256 *
        weakSeedFactor set.validatedParams (everySeedBound set.validatedParams qh qs) := by
  rw [← shakeStrongAdvantage_eq_chosenAdvantage_embed]
  exact shakeStrongAdvantage_le_securityBound_validatedParams set S hS

/-- VCVio's averaged hedged bound for chosen forgers that draw `opt_rand` uniformly. -/
theorem chosenAdvantage_embed_le_securityBound_hedged_validatedParams (set : FipsParameterSet)
    (S : StrongUnforgeableAdversary (shakeRomScheme set.validatedParams
      (fun _ ↦ $ᵗ (shakeCore set.validatedParams).Y) ($ᵗ (shakeCore set.validatedParams).PkSeed)))
    {qh qs : ℕ} (hS : S.RomQueryBound qh qs) :
    chosenAdvantage ($ᵗ (shakeCore set.validatedParams).PkSeed)
        (embed (fun _ ↦ $ᵗ (shakeCore set.validatedParams).Y) S) ≤
      byteBoundHedged set.validatedParams qh qs + honestAdrsCount set.validatedParams / 2 ^ 256 *
        weakSeedFactor set.validatedParams (everySeedBoundHedged set.validatedParams qh qs) := by
  rw [← shakeStrongAdvantage_eq_chosenAdvantage_embed]
  exact shakeStrongAdvantage_le_securityBound_hedged_validatedParams set S hS

/-- **The target**: VCVio's deterministic averaged bound for every chosen-`opt_rand` forger. Proved
for `16 ≤ n ≤ 32`, `n ≤ m` and canonical address widths in `MReduction/ShakeChosenRandBound.lean`
(`chosenRandRomBound`). -/
def ChosenRandRomBound (vp : ValidatedParams) : Prop :=
  ∀ (A : CForger vp) (qh qs : ℕ), A.RomQueryBound qh qs →
    chosenAdvantage ($ᵗ (shakeCore vp).PkSeed) A ≤
      byteBound vp qh qs + honestAdrsCount vp / 2 ^ 256 * weakSeedFactor vp (everySeedBound vp qh qs)

/-- The target implies VCVio's averaged bound for every `opt_rand` source. -/
theorem shakeStrongAdvantage_le_of_chosenRandRomBound (h : ChosenRandRomBound vp)
    (optRand : PublicKeyCore (shakeCore vp) → ProbComp (shakeCore vp).Y)
    (S : StrongUnforgeableAdversary (shakeRomScheme vp optRand ($ᵗ (shakeCore vp).PkSeed)))
    {qh qs : ℕ} (hS : S.RomQueryBound qh qs) :
    shakeStrongAdvantage vp S ≤
      byteBound vp qh qs + honestAdrsCount vp / 2 ^ 256 * weakSeedFactor vp (everySeedBound vp qh qs) := by
  rw [shakeStrongAdvantage_eq_chosenAdvantage_embed]
  exact h _ qh qs (embed_romQueryBound optRand S hS)

end ShakeChosenRand
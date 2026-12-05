import Reduction.NonResignability

/-!
# Non-resignability for the real scheme: the `PRF_msg` hop

`Reduction.Ceo.nonResignability_entropy` bounds the `NR^{H,⊥}` advantage, for a fixed secret
key, by `q · 2^{-H̃∞(m | aux, R)} + (q + 2) · verifyUnpredictability`. The min-entropy there is
conditioned on the randomizer `R = PRF_msg(SK.prf, addrnd, m)` that the signature reveals,
because for a fixed key `R` is a function of `m`.

This file averages over a uniform `SK.prf` and replaces `PRF_msg(SK.prf, ·, ·)` by a random
function, at the cost of one advantage in the repository's `PRF_msg` game `msgPrf vp prims`
(VCVio's `msgPrfScheme`, the game of the SUF-CMA proof's `G1 → G2` hop, `Reduction.PRFMsgHop`).
In the ideal world the signer's single query `(addrnd, m)` gets a fresh uniform answer, so `R`
is independent of `(m, aux)` and the entropy term becomes `H̃∞(m | aux)`.

**Main result** (`nonResignability_real`). For every secret key `sk` (its `SK.prf` field is
replaced by a uniform key), every distribution `D` over `(m, addrnd, aux)` drawn without
`H_msg`, and every adversary `A` making at most `q` queries to `H_msg`,

  `Pr[A wins] ≤ q · nrGuessAux D + (q + 2) · verifyUnpredictability + Adv^{PRF_msg}(nrPrfAdv sk D A)`,

where `nrGuessAux D = 2^{-H̃∞(m | aux)}` (`nrGuessAux`). The reduction `nrPrfAdv` draws
`(m, addrnd, aux) ← D`, asks its function oracle once, at `(addrnd, m)`, for `R`, runs the ideal
`NR` experiment of `Reduction.NonResignability` (`nrIdeal`) on `(aux, R)` with its own lazy
`H_msg`, and outputs whether the adversary queried `H_msg` on `m`. It makes exactly one
`PRF_msg` query (`nrPrfAdv_queryBound`).

The game is `msgPrf` keyed by `SK.prf`, not `skPrf`/`skPrfC` (keyed by `SK.seed`, used for
WOTS+/FORS secrets). `skPrf`'s falsity at 128s (`skPrf_broken_128s`) does not concern it.

**Proof.** (1) Per key, the win event is bounded as in `nonResignability_bound`. (2) The hit
event is bounded, per key and by the identical-until-bad step of `nrHit_le_guess`, by the bad
event of `nrIdeal` run on the real `R`. Averaged over `SK.prf` that is the real world of
`nrPrfAdv` (`nrPrfAdv_real`). (3) The ideal world of `nrPrfAdv` is the same with `R` uniform
(`nrPrfAdv_ideal`). (4) A union bound over the `q` logged queries (`nrIdealBad_le`) bounds
it by `q` times the best guess of `m` from `(aux, R)`, `R` uniform and independent, that is from
`aux` alone.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security
open scoped ENNReal

namespace Reduction.Ceo

variable {vp : ValidatedParams} (prims : Primitives vp.params)
variable [DecidableEq prims.Y] [DecidableEq prims.PkSeed]

/-- The guessing probability of the message from the side information alone: `2^{-H̃∞(m | aux)}`
(average min-entropy), over randomized guessers. -/
noncomputable def nrGuessAux {Aux : Type} (D : ProbComp (List Byte × prims.Y × Aux)) : ℝ≥0∞ :=
  ⨆ G : Aux → ProbComp (List Byte), Pr{let x ← D; let m' ← G x.2.2}[m' = x.1]

/-- The union bound of `nrHit_le_guess`, for any joint law `E` of the message, the randomizer
(the middle component) and the side information. -/
theorem nrIdealBad_le {Aux : Type} (sk : SecretKeyCore prims.core)
    (E : ProbComp (List Byte × prims.Y × Aux))
    (A : Aux → GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims))
    (q : ℕ) (hA : ∀ x σ, IsTotalQueryBound (A x σ) q) :
    Pr{let x ← E; let w ← nrIdeal prims sk A x.2.2 x.2.1}[nrBadLog prims x.1 w.2.2] ≤
      q * ⨆ G : Aux → prims.Y → ProbComp (List Byte),
        Pr{let x ← E; let m' ← G x.2.2 x.2.1}[m' = x.1] := by
  set J := E >>= fun x => (fun w => (x, w)) <$> nrIdeal prims sk A x.2.2 x.2.1 with hJ
  have h1 : Pr{let x ← E; let w ← nrIdeal prims sk A x.2.2 x.2.1}[nrBadLog prims x.1 w.2.2] =
      Pr{let y ← J}[nrBadLog prims y.1.1 y.2.2.2] := by
    rw [hJ]; simp only [prEvent_norm]
  rw [h1]
  have h3 : Pr{let y ← J}[nrBadLog prims y.1.1 y.2.2.2] ≤
      Pr{let y ← J}[∃ i ∈ Finset.range q,
        (y.2.2.2[i]?).map (fun e => e.1.2.2.2) = some y.1.1] := by
    refine prEvent_mono_of_support _ _ _ fun y hy hbad => ?_
    rw [hJ] at hy
    simp only [support_bind, support_map, Set.mem_iUnion, Set.mem_image] at hy
    obtain ⟨x, -, w, hw, rfl⟩ := hy
    unfold nrIdeal at hw
    simp only [support_bind, Set.mem_iUnion] at hw
    obtain ⟨d0, -, hw⟩ := hw
    have hlen := clImpl_length prims _ q (hA _ _) _ w hw
    simp only [List.length_nil, Nat.zero_add] at hlen
    obtain ⟨e, he, hem⟩ := hbad
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le hi hlen), by
      rw [List.getElem?_eq_getElem hi]; simp [hem]⟩
  refine le_trans h3 ?_
  have h4 := prEvent_exists_finset_le_card_mul (Finset.range q) J
    (fun i y => (y.2.2.2[i]?).map (fun e => e.1.2.2.2) = some y.1.1)
    (ε := ⨆ G : Aux → prims.Y → ProbComp (List Byte),
        Pr{let x ← E; let m' ← G x.2.2 x.2.1}[m' = x.1])
    (fun i _ => ?_)
  · simpa using h4
  refine le_trans ?_ (le_iSup _ (nrGuesser prims sk A i))
  have h5 : Pr{let x ← E; let m' ← nrGuesser prims sk A i x.2.2 x.2.1}[m' = x.1] =
      Pr{let y ← E >>= fun x => (fun m' => (x, m')) <$> nrGuesser prims sk A i x.2.2 x.2.1}[
        y.2 = y.1.1] := by
    simp only [prEvent_norm]
  rw [h5, hJ]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun x => ?_
  rw [prEvent_map, prEvent_map]
  unfold nrGuesser
  rw [prEvent_map]
  refine prEvent_mono _ _ _ fun w hw => ?_
  simp only at hw ⊢
  rw [hw]
  rfl

/-- The hit event of the real experiment, at a fixed key, is bounded by the bad event of the
ideal run `nrIdeal` on the signer's randomizer (the identical-until-bad step of
`nrHit_le_guess`). -/
theorem nrHit_le_ideal {Aux : Type} (sk : SecretKeyCore prims.core)
    (D : ProbComp (List Byte × prims.Y × Aux))
    (A : Aux → GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims)) :
    Pr{let x ← D; let r ← (simulateQ randomOracle (nrExp prims sk x.1 x.2.1 (A x.2.2))).run' ∅}[nrHit prims x.1 r] ≤
      Pr{let x ← D; let w ← nrIdeal prims sk A x.2.2 (nrR prims sk x.1 x.2.1)}[
        nrBadLog prims x.1 w.2.2] := by
  have hL : Pr{let x ← D; let r ← (simulateQ randomOracle (nrExp prims sk x.1 x.2.1 (A x.2.2))).run' ∅}[nrHit prims x.1 r] =
      Pr{let y ← D >>= fun x => (fun r => (x, r)) <$>
        (simulateQ randomOracle (nrExp prims sk x.1 x.2.1 (A x.2.2))).run' ∅}[nrHit prims y.1.1 y.2] := by
    simp only [prEvent_norm]
  have hR : Pr{let x ← D; let w ← nrIdeal prims sk A x.2.2 (nrR prims sk x.1 x.2.1)}[
        nrBadLog prims x.1 w.2.2] =
      Pr{let y ← D >>= fun x => (fun w => (x, w)) <$>
        nrIdeal prims sk A x.2.2 (nrR prims sk x.1 x.2.1)}[nrBadLog prims y.1.1 y.2.2.2] := by
    simp only [prEvent_norm]
  rw [hL, hR]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun x => ?_
  rw [prEvent_map, prEvent_map]
  refine le_trans (nrHit_le_cl prims sk x.1 x.2.1 (A x.2.2)) ?_
  unfold nrIdeal
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun d0 => ?_
  exact clImpl_bad_le prims _ x.1 _ rfl d0

instance nrBadLog_decidable (m : List Byte) (l : QueryLog (hSpec prims)) :
    Decidable (nrBadLog prims m l) := by
  unfold nrBadLog; infer_instance

/-- The secret key with its `SK.prf` field replaced. -/
def withPrf (sk : SecretKeyCore prims.core) (k : prims.SkPrf) : SecretKeyCore prims.core :=
  { sk with skPrf := k }

theorem nrIdeal_withPrf {Aux : Type} (sk : SecretKeyCore prims.core) (k : prims.SkPrf)
    (A : Aux → GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims)) :
    nrIdeal prims (withPrf prims sk k) A = nrIdeal prims sk A := rfl

/-- **The `PRF_msg` reduction.** Draw `(m, addrnd, aux) ← D`, ask the function oracle at
`(addrnd, m)` for the randomizer `R`, run the ideal `NR` experiment on `(aux, R)` (with its own
lazy `H_msg`), and output whether the adversary queried `H_msg` on `m`. One `PRF_msg` query. -/
noncomputable def nrPrfAdv {Aux : Type} (sk : SecretKeyCore prims.core)
    (D : ProbComp (List Byte × prims.Y × Aux))
    (A : Aux → GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims)) :
    OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) Bool := do
  let x ← (liftM D : OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) _)
  let R ← PRFScheme.functionQuery (x.2.1, x.1)
  liftM ((fun w => decide (nrBadLog prims x.1 w.2.2)) <$> nrIdeal prims sk A x.2.2 R)

/-- `nrPrfAdv` makes at most one query to its function oracle. -/
theorem nrPrfAdv_queryBound {Aux : Type} (sk : SecretKeyCore prims.core)
    (D : ProbComp (List Byte × prims.Y × Aux))
    (A : Aux → GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims)) :
    IsQueryBoundP (nrPrfAdv prims sk D A) (fun t => t.isRight) 1 := by
  unfold nrPrfAdv
  refine (isQueryBoundP_bind (n := 0) (m := 1) (isQueryBoundP_liftM_isRight _)
    fun x _ => ?_).mono le_rfl
  unfold PRFScheme.functionQuery
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inr Nat.one_pos, fun R => ?_⟩
  simpa using isQueryBoundP_liftM_isRight
    (hs := (prims.Y × List Byte) →ₒ prims.Y)
    ((fun w => decide (nrBadLog prims x.1 w.2.2)) <$> nrIdeal prims sk A x.2.2 R)

theorem nrPrfAdv_real [SampleableType prims.SkPrf] {Aux : Type} (sk : SecretKeyCore prims.core)
    (D : ProbComp (List Byte × prims.Y × Aux))
    (A : Aux → GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims)) :
    (msgPrf vp prims).prfRealExperiment (nrPrfAdv prims sk D A) =
      $ᵗ prims.SkPrf >>= fun k => D >>= fun x =>
        (fun w => decide (nrBadLog prims x.1 w.2.2)) <$>
          nrIdeal prims sk A x.2.2 (nrR prims (withPrf prims sk k) x.1 x.2.1) := by
  unfold PRFScheme.prfRealExperiment nrPrfAdv
  simp only [simulateQ_bind, ← liftComp_eq_liftM, PRFScheme.simulateQ_prfRealQueryImpl_liftComp,
    PRFScheme.simulateQ_prfRealQueryImpl_functionQuery, pure_bind]
  rfl

theorem nrPrfAdv_ideal [SampleableType prims.SkPrf] [SampleableType prims.Y] {Aux : Type}
    (sk : SecretKeyCore prims.core)
    (D : ProbComp (List Byte × prims.Y × Aux))
    (A : Aux → GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims)) :
    PRFScheme.prfIdealExperiment (nrPrfAdv prims sk D A) =
      D >>= fun x => $ᵗ prims.Y >>= fun R =>
        (fun w => decide (nrBadLog prims x.1 w.2.2)) <$> nrIdeal prims sk A x.2.2 R := by
  unfold PRFScheme.prfIdealExperiment nrPrfAdv
  simp only [simulateQ_bind, ← liftComp_eq_liftM, PRFScheme.simulateQ_prfIdealQueryImpl_liftComp,
    PRFScheme.simulateQ_prfIdealQueryImpl_functionQuery, StateT.run'_eq, StateT.run_bind]
  simp only [liftM, StateT.run_monadLift, bind_assoc, pure_bind, map_bind]
  refine bind_congr fun x => ?_
  rw [randomOracle.run_eq, QueryCache.empty_apply]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun R => ?_
  simp only [map_pure, monadLift_self, bind_pure]

/-- **Non-resignability (`NR^{H,⊥}`) for the real scheme.** Let `SK.prf` be uniform (the other
fields of `sk` are fixed and arbitrary, so `D` and `A` may depend on `pk`). For every
distribution `D` over `(m, addrnd, aux)` drawn without access to `H_msg`, and every adversary `A`
making at most `q` queries to `H_msg`, the probability that `A` outputs another key under which
its signature verifies on `m` is at most `q · 2^{-H̃∞(m | aux)} + (q + 2) · verifyUnpredictability`
plus the `PRF_msg` advantage of `nrPrfAdv prims sk D A`, which makes one `PRF_msg` query
(`nrPrfAdv_queryBound`). -/
theorem nonResignability_real [SampleableType prims.SkPrf] [SampleableType prims.Y] {Aux : Type}
    (sk : SecretKeyCore prims.core) (D : ProbComp (List Byte × prims.Y × Aux))
    (A : Aux → GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims))
    (q : ℕ) (hA : ∀ x σ, IsTotalQueryBound (A x σ) q) :
    Pr{let k ← $ᵗ prims.SkPrf; let x ← D; let r ← (simulateQ randomOracle (nrExp prims (withPrf prims sk k) x.1 x.2.1 (A x.2.2))).run' ∅}[nrWin prims sk r] ≤
      q * nrGuessAux prims D + (q + 2 : ℕ) * verifyUnpredictability prims +
        (msgPrf vp prims).prfAdvantage (nrPrfAdv prims sk D A) := by
  set E := $ᵗ prims.SkPrf >>= fun k => D >>= fun x => (fun r => (x, r)) <$>
    (simulateQ randomOracle (nrExp prims (withPrf prims sk k) x.1 x.2.1 (A x.2.2))).run' ∅
    with hE
  have hlift : Pr{let k ← $ᵗ prims.SkPrf; let x ← D; let r ← (simulateQ randomOracle (nrExp prims (withPrf prims sk k) x.1 x.2.1 (A x.2.2))).run' ∅}[nrWin prims sk r] =
      Pr{let y ← E}[nrWin prims sk y.2] := by
    rw [hE]; simp only [prEvent_norm]
  rw [hlift]
  -- (1) the win event, as in `nonResignability_bound`
  have hwin : Pr{let y ← E}[nrWin prims sk y.2] ≤
      Pr{let y ← E}[nrHit prims y.1.1 y.2] + (q + 2 : ℕ) * verifyUnpredictability prims := by
    calc Pr{let y ← E}[nrWin prims sk y.2]
        ≤ Pr{let y ← E}[(nrWin prims sk y.2 ∧ ¬ nrHit prims y.1.1 y.2) ∨
            nrHit prims y.1.1 y.2] :=
          prEvent_mono_of_support _ _ _ fun y _ h => by
            by_cases hh : nrHit prims y.1.1 y.2
            · exact Or.inr hh
            · exact Or.inl ⟨h, hh⟩
      _ ≤ Pr{let y ← E}[nrWin prims sk y.2 ∧ ¬ nrHit prims y.1.1 y.2] +
            Pr{let y ← E}[nrHit prims y.1.1 y.2] := prEvent_or_le _ _ _
      _ ≤ (q + 2 : ℕ) * verifyUnpredictability prims + Pr{let y ← E}[nrHit prims y.1.1 y.2] := by
          gcongr
          rw [hE]
          refine prEvent_bind_le_of_forall_le _ _ _ fun k => ?_
          refine prEvent_bind_le_of_forall_le _ _ _ fun x => ?_
          rw [prEvent_map]
          exact nonResignability_fixed prims (withPrf prims sk k) x.1 x.2.1 (A x.2.2) q (hA x.2.2)
      _ = _ := add_comm _ _
  -- (2) the hit event is bounded by the real world of `nrPrfAdv`
  have hhit : Pr{let y ← E}[nrHit prims y.1.1 y.2] ≤
      𝒟[(msgPrf vp prims).prfRealExperiment (nrPrfAdv prims sk D A)] {true} := by
    have hreal : 𝒟[(msgPrf vp prims).prfRealExperiment (nrPrfAdv prims sk D A)] {true} =
        Pr{let y ← $ᵗ prims.SkPrf >>= fun k => D >>= fun x => (fun w => (x, w)) <$>
          nrIdeal prims sk A x.2.2 (nrR prims (withPrf prims sk k) x.1 x.2.1)}[
          nrBadLog prims y.1.1 y.2.2.2] := by
      rw [prEvent_eq_evalDist_decide, nrPrfAdv_real]
      simp only [bind_assoc, map_eq_bind_pure_comp, pure_bind, Function.comp_def]
    rw [hreal, hE]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun k => ?_
    simpa only [prEvent_norm, nrIdeal_withPrf] using nrHit_le_ideal prims (withPrf prims sk k) D A
  -- (3) the ideal world of `nrPrfAdv` is a guess of `m` from `aux`
  have hideal : 𝒟[PRFScheme.prfIdealExperiment (nrPrfAdv prims sk D A)] {true} ≤
      q * nrGuessAux prims D := by
    set Eid := D >>= fun x => (fun R => (x.1, R, x.2.2)) <$> ($ᵗ prims.Y) with hEid
    have heq : 𝒟[PRFScheme.prfIdealExperiment (nrPrfAdv prims sk D A)] {true} =
        Pr{let x ← Eid; let w ← nrIdeal prims sk A x.2.2 x.2.1}[nrBadLog prims x.1 w.2.2] := by
      rw [show Pr{let x ← Eid; let w ← nrIdeal prims sk A x.2.2 x.2.1}[nrBadLog prims x.1 w.2.2] =
          Pr{let y ← Eid >>= fun x => (fun w => (x, w)) <$> nrIdeal prims sk A x.2.2 x.2.1}[
            nrBadLog prims y.1.1 y.2.2.2] by simp only [prEvent_norm]]
      rw [prEvent_eq_evalDist_decide, nrPrfAdv_ideal, hEid]
      simp only [bind_assoc, map_eq_bind_pure_comp, pure_bind, Function.comp_def]
    rw [heq]
    refine le_trans (nrIdealBad_le prims sk _ A q hA) (mul_le_mul_right ?_ _)
    refine iSup_le fun G => le_iSup_of_le (fun aux => $ᵗ prims.Y >>= G aux) (le_of_eq ?_)
    rw [hEid]
    simp only [prEvent_norm]
  calc Pr{let y ← E}[nrWin prims sk y.2]
      ≤ Pr{let y ← E}[nrHit prims y.1.1 y.2] + (q + 2 : ℕ) * verifyUnpredictability prims := hwin
    _ ≤ ((𝒟[PRFScheme.prfIdealExperiment (nrPrfAdv prims sk D A)] {true}) +
          (msgPrf vp prims).prfAdvantage (nrPrfAdv prims sk D A)) +
          (q + 2 : ℕ) * verifyUnpredictability prims :=
        add_le_add_left (le_trans hhit (MeasureTheory.Measure.apply_true_le_add_boolDist _ _)) _
    _ ≤ (q * nrGuessAux prims D + (msgPrf vp prims).prfAdvantage (nrPrfAdv prims sk D A)) +
          (q + 2 : ℕ) * verifyUnpredictability prims := by gcongr
    _ = _ := by ring

end Reduction.Ceo

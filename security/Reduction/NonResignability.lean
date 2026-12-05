import Reduction.ExclusiveOwnership

/-!
# Non-resignability (BUFF, NR) with `H_msg` as a random oracle

Non-resignability (Cremers et al., S&P 2021) says that an adversary given a signature `σ` under
an honest key `pk` on a message `m` it does not know must not output a key `pk' ≠ pk` and a
signature `σ'` with `Verify(pk', m, σ') = 1`.

**Which formalization.** The original game lets the side information about `m` be computed
with the random oracle. Don, Fehr, Huang and Struck ("On the (in)security of the BUFF
transform", CRYPTO 2024, Thm. 7) show that this game cannot be won against any scheme whose
message keeps entropy given its signature, SLH-DSA included: the side information can simply be
a signature on `m` under a fresh key. Two repaired games are standard:

* `NR^{H,⊥}` (Don et al., Fig. 10): `(m, aux)` is produced **without** access to `H`, and `m`
  must keep min-entropy given `(H, pk, aux)`. Weak NR (Aulbach et al.) is the case without `aux`.
* Düzlü, Fiedler, Fischlin (SAC 2024, Def. 9): `(m, aux) ← D(pk)`, with `m` unpredictable from
  `aux` and `aux` computationally independent of `m`. That excludes Don et al.'s attack by a
  computational condition.

We use the first: it is a statistical game, so it suits this file's unbounded,
query-counted adversaries. Here `D` is any distribution over `(m, a, aux)`, with `a` the signer's
`addrnd`. It is a `ProbComp`, so it cannot query `H_msg`. `sk` is fixed and arbitrary, so `D`
and `A` may depend on `pk`.

**What is proved.** `nonResignability_bound`: for every such `D` and every adversary `A`
making at most `q` queries to `H_msg`,

  `Pr[A wins] ≤ Pr[A queries H_msg at some input whose message is m] + (q + 2) · verifyUnpredictability`.

The adversary's queries are logged by `loggingOracle`, so the first term is an event of the same
experiment. The proof (`nonResignability_fixed`) holds for every fixed `(m, a, aux)`: if `A`
never queries a cell with message `m`, the verifier's cell `(R', pk', m)` is fresh. It differs
from the signer's cell `(R, pk, m)` because `pk' ≠ pk`, and `A` never asked for it, so `A`'s
output does not depend on its answer. A fresh uniform digest makes verification accept with
probability at most `verifyUnpredictability`, the S-CEO quantity of
`Reduction.ExclusiveOwnership`.

**Bounding the first term** (`nrHit_le_guess`, `nonResignability_entropy`):

  `Pr[A wins] ≤ q · nrGuess prims sk D + (q + 2) · verifyUnpredictability`,

where `nrGuess prims sk D` is the probability of guessing `m` from `(aux, R)`, over all
randomized guessers. This is `2^{-H̃∞(m | aux, R)}`, the average conditional min-entropy of Dodis
et al.
1. **Identical until bad** (`clImpl_bad_le`, built on VCVio's
   `QueryImpl.DominatedUntilBad`). `clImpl` is the lazy oracle with the adversary's log in its
   state, and `bad` means the log holds a message-`m` query. The real run starts with the honest
   cell `(R, pk, m) ↦ d0` cached. The ideal run starts from an empty cache. While no
   message-`m` cell has been queried, every step agrees, because the two caches differ only at
   a message-`m` cell. So the real run raises `bad` at most as often as the ideal run.
2. **Union bound and guessing.** In the ideal run the digest `d0` behind `σ` is uniform and
   independent of `m`, so the adversary sees `m` only through `aux` and `R`. At most `q` queries
   are logged (`clImpl_length`). The `i`-th of them is a guess of `m` from `(aux, R)`
   (`nrGuesser`), so the probability of a hit is at most `q · nrGuess`.

**Why condition on `R`.** `σ` contains `R = PRF_msg(SK.prf, addrnd, m)`. For a fixed key, `R`
is a deterministic function of `(m, addrnd)`, so any per-key statistical statement has to count
what `R` reveals about `m`. Conditioning on `(aux, R)` is exact, and needs no assumption on
`PRF_msg`. With `SK.prf` uniform and `PRF_msg` a PRF, `R` is computationally independent of `m`.
The `PRF_msg` hop that replaces `H̃∞(m | aux, R)` by `H̃∞(m | aux)`, at the cost of one
`PRF_msg` advantage, is `Reduction.NonResignabilityPrf` (`nonResignability_real`).
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security
open scoped ENNReal

/-! ## Answer tables: logging and unqueried cells -/

namespace OracleComp

variable {D α : Type} {R : D → Type}

/-- Running `loggingOracle` against an answer table returns the table's output and its query
log. -/
theorem evalWithAnswerFn_run_loggingOracle (oa : OracleComp (OracleSpec.ofFn R) α)
    (g : (d : D) → R d) :
    evalWithAnswerFn (QueryImpl.ofFn g) (simulateQ loggingOracle oa).run =
      (evalWithAnswerFn (QueryImpl.ofFn g) oa, tableQueryLog oa g) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [run_simulateQ_loggingOracle_query_bind]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, evalWithAnswerFn_map,
      QueryImpl.ofFn_apply, tableQueryLog_query_bind, ih]

/-- Changing the table at a cell the computation never queries changes neither its output nor
its log. -/
theorem evalWithAnswerFn_update_of_not_mem [DecidableEq D] (oa : OracleComp (OracleSpec.ofFn R) α)
    (g : (d : D) → R d) (t : D) (u : R t)
    (h : t ∉ (tableQueryLog oa g).map Sigma.fst) :
    evalWithAnswerFn (QueryImpl.ofFn (Function.update g t u)) oa =
        evalWithAnswerFn (QueryImpl.ofFn g) oa ∧
      tableQueryLog oa (Function.update g t u) = tableQueryLog oa g := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨rfl, by simp⟩
  | query_bind t' k ih =>
    rw [tableQueryLog_query_bind] at h
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : t' ≠ t := fun e => h.1 e.symm
    have hu : Function.update g t u t' = g t' := Function.update_of_ne hne u g
    obtain ⟨h1, h2⟩ := ih (g t') h.2
    refine ⟨?_, ?_⟩
    · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply]
      rw [hu, h1]
    · rw [tableQueryLog_query_bind, tableQueryLog_query_bind]
      rw [hu, h2]

end OracleComp

namespace Reduction.Ceo

variable {vp : ValidatedParams} (prims : Primitives vp.params)

section Game

variable [DecidableEq prims.Y]

/-- What the adversary outputs: a key and a signature. -/
abbrev NrOut := PublicKeyCore prims.core × GeneralScheme.SignatureCore vp prims.core

/-- The experiment at a fixed message `m`, signer randomness `a` and adversary `B` (the
adversary with its side information fixed): sign `m` honestly, run `B` on the signature with
its queries logged, and verify its signature on `m` under its key. -/
def nrExp (sk : SecretKeyCore prims.core) (m : List Byte) (a : prims.Y)
    (B : GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims)) :
    OracleComp (hSpec prims) ((NrOut prims × QueryLog (hSpec prims)) × Bool) := do
  let σ ← simulateQ (roImpl prims) (GeneralScheme.signInternalM vp prims.core m sk a :
    OracleComp (publicHashSpec prims.core) (GeneralScheme.SignatureCore vp prims.core))
  let z ← (simulateQ loggingOracle (B σ)).run
  let ok ← simulateQ (roImpl prims) (GeneralScheme.verifyInternalM vp prims.core m z.1.2 z.1.1 :
    OracleComp (publicHashSpec prims.core) Bool)
  pure (z, ok)

/-- The adversary wins: another key, and its signature valid on `m` under that key. -/
def nrWin (sk : SecretKeyCore prims.core)
    (r : (NrOut prims × QueryLog (hSpec prims)) × Bool) : Prop :=
  r.1.1.1 ≠ pkOf prims sk ∧ r.2 = true

/-- The adversary queried `H_msg` at some input whose message is `m`. -/
def nrHit (m : List Byte) (r : (NrOut prims × QueryLog (hSpec prims)) × Bool) : Prop :=
  ∃ e ∈ r.1.2, e.1.2.2.2 = m

/-- The signer's randomizer for `(m, a)`. -/
def nrR (sk : SecretKeyCore prims.core) (m : List Byte) (a : prims.Y) : prims.Y :=
  prims.core.PRFmsg sk.skPrf a m

theorem nrExp_eq (sk : SecretKeyCore prims.core) (m : List Byte) (a : prims.Y)
    (B : GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims)) :
    nrExp prims sk m a B =
      liftM ((hSpec prims).query (nrR prims sk m a, sk.pkSeed, sk.pkRoot, m)) >>= fun d0 =>
        (simulateQ loggingOracle (B (signD prims sk.skSeed sk.pkSeed (nrR prims sk m a) d0))).run
          >>= fun z =>
        liftM ((hSpec prims).query (z.1.2.randomness, z.1.1.pkSeed, z.1.1.pkRoot, m)) >>= fun d =>
          pure (z, verD prims z.1.2 z.1.1 d) := by
  unfold nrExp
  rw [GeneralScheme.signInternalM_eq_signInternalWithRandomizerM]
  simp only [ro_signWR, ro_verify, bind_assoc, pure_bind]
  rfl

theorem nrExp_bound (sk : SecretKeyCore prims.core) (m : List Byte) (a : prims.Y)
    (B : GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims))
    (q : ℕ) (hB : ∀ σ, IsTotalQueryBound (B σ) q) :
    IsTotalQueryBound (nrExp prims sk m a B) (q + 2) := by
  rw [nrExp_eq, isTotalQueryBound_query_bind_iff]
  refine ⟨by omega, fun d0 => ?_⟩
  have h := isTotalQueryBound_bind
    ((isTotalQueryBound_run_simulateQ_loggingOracle_iff _ q).2
      (hB (signD prims sk.skSeed sk.pkSeed (nrR prims sk m a) d0)))
    (fun z => (by
      rw [isTotalQueryBound_query_bind_iff]
      exact ⟨Nat.one_pos, fun _ => trivial⟩ :
        IsTotalQueryBound (liftM ((hSpec prims).query
          (z.1.2.randomness, z.1.1.pkSeed, z.1.1.pkRoot, m)) >>= fun d =>
            (pure (z, verD prims z.1.2 z.1.1 d) : OracleComp (hSpec prims) _)) 1))
  simpa using h

omit [DecidableEq prims.Y] in
theorem pk_eq_pkOf (sk : SecretKeyCore prims.core) (x : PublicKeyCore prims.core)
    (h1 : x.pkSeed = sk.pkSeed) (h2 : x.pkRoot = sk.pkRoot) : x = pkOf prims sk := by
  cases x
  simp only at h1 h2
  rw [h1, h2]
  rfl

/-- The bad cell: a message-`m` cell under a key other than `pk`, never queried by the
adversary, whose answer makes the adversary's signature verify under the adversary's key. -/
def nrBad (sk : SecretKeyCore prims.core) (m : List Byte) (a : prims.Y)
    (B : GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims))
    (t : HIn prims) (g : (x : HIn prims) → Bytes vp.params.m) : Prop :=
  let σ := signD prims sk.skSeed sk.pkSeed (nrR prims sk m a) (g (nrR prims sk m a, sk.pkSeed,
    sk.pkRoot, m))
  t.2.2.2 = m ∧ (t.2.1, t.2.2.1) ≠ (sk.pkSeed, sk.pkRoot) ∧
    t ∉ (tableQueryLog (B σ) g).map Sigma.fst ∧
    verD prims (evalWithAnswerFn (QueryImpl.ofFn g) (B σ)).2
      (evalWithAnswerFn (QueryImpl.ofFn g) (B σ)).1 (g t) = true

/-- **Non-resignability, fixed message.** For every secret key, message `m`, signer randomness
`a` and adversary `B` making at most `q` queries, the probability that `B` wins without ever
querying `H_msg` on `m` is at most `(q + 2) · verifyUnpredictability prims`. -/
theorem nonResignability_fixed [DecidableEq prims.PkSeed] [SampleableType (Bytes vp.params.m)]
    (sk : SecretKeyCore prims.core) (m : List Byte) (a : prims.Y)
    (B : GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims))
    (q : ℕ) (hB : ∀ σ, IsTotalQueryBound (B σ) q) :
    Pr{let r ← (simulateQ randomOracle (nrExp prims sk m a B)).run' ∅}[nrWin prims sk r ∧ ¬ nrHit prims m r] ≤
      (q + 2 : ℕ) * verifyUnpredictability prims := by
  refine prEvent_randomOracle_le_of_bad_queries (nrExp prims sk m a B) (q + 2)
    (nrExp_bound prims sk m a B q hB) _ (nrBad prims sk m a B) _ ?_ ?_
  · intro t g
    by_cases hc : t.2.2.2 = m ∧ (t.2.1, t.2.2.1) ≠ (sk.pkSeed, sk.pkRoot)
    · obtain ⟨hm, hpk⟩ := hc
      have hne : (nrR prims sk m a, sk.pkSeed, sk.pkRoot, m) ≠ t := by
        intro h
        apply hpk
        rw [← h]
      set σ := signD prims sk.skSeed sk.pkSeed (nrR prims sk m a)
        (g (nrR prims sk m a, sk.pkSeed, sk.pkRoot, m))
      set o := evalWithAnswerFn (QueryImpl.ofFn g) (B σ)
      refine le_trans (prEvent_mono_of_support _ _ (fun u => verD prims o.2 o.1 u = true)
        fun u _ h => ?_) ?_
      · simp only [nrBad, Function.update_of_ne hne] at h
        obtain ⟨-, -, hnot, hv⟩ := h
        rw [Function.update_self] at hv
        have hback : Function.update (Function.update g t u) t (g t) = g := by
          simp
        have := (OracleComp.evalWithAnswerFn_update_of_not_mem (B σ) (Function.update g t u) t
          (g t) hnot).1
        rw [hback] at this
        change verD prims (evalWithAnswerFn (QueryImpl.ofFn (Function.update g t u)) (B σ)).2
          (evalWithAnswerFn (QueryImpl.ofFn (Function.update g t u)) (B σ)).1 u = true at hv
        rw [← this] at hv
        exact hv
      · exact le_iSup₂_of_le (f := fun (pk : PublicKeyCore prims.core)
          (σ : GeneralScheme.SignatureCore vp prims.core) =>
            Pr{let d ← $ᵗ (Bytes vp.params.m)}[verD prims σ pk d = true]) o.1 o.2 le_rfl
    · have : ∀ u, ¬ nrBad prims sk m a B t (Function.update g t u) := fun u h =>
        hc ⟨h.1, h.2.1⟩
      simp only [this]
      simp
  · intro g hev
    rw [nrExp_eq] at hev ⊢
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, evalWithAnswerFn_pure,
      QueryImpl.ofFn_apply, OracleComp.evalWithAnswerFn_run_loggingOracle] at hev
    obtain ⟨⟨hpk, hok⟩, hhit⟩ := hev
    rw [tableQueryLog_query_bind, tableQueryLog_bind]
    set σ := signD prims sk.skSeed sk.pkSeed (nrR prims sk m a)
      (g (nrR prims sk m a, sk.pkSeed, sk.pkRoot, m))
    set o := evalWithAnswerFn (QueryImpl.ofFn g) (B σ)
    have hz := OracleComp.evalWithAnswerFn_run_loggingOracle (B σ) g
    rw [hz] at hpk hok hhit
    simp only at hpk hok
    refine ⟨⟨(o.2.randomness, o.1.pkSeed, o.1.pkRoot, m),
      g (o.2.randomness, o.1.pkSeed, o.1.pkRoot, m)⟩, ?_, ?_⟩
    · refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      rw [OracleComp.evalWithAnswerFn_run_loggingOracle, tableQueryLog_query_bind,
        tableQueryLog_pure]
      exact List.mem_singleton_self _
    · refine ⟨rfl, fun h => hpk ?_, fun hmem => hhit ?_, hok⟩
      · simp only [Prod.mk.injEq] at h
        exact pk_eq_pkOf prims sk o.1 h.1 h.2
      · obtain ⟨e, he, he1⟩ := List.mem_map.mp hmem
        exact ⟨e, he, by rw [he1]⟩

/-- **Non-resignability (`NR^{H,⊥}`), reduction to predicting the message.** Let `D` be any
distribution over a message `m`, the signer's `addrnd` `a` and side information `aux`, drawn
without access to `H_msg`. Let `A` be any adversary that, given `aux` and the honest signature
on `m`, makes at most `q` queries to `H_msg`. Then the probability that `A` outputs another key
under which its signature verifies on `m` is at most the probability that `A` queries `H_msg` on
`m`, plus `(q + 2) · verifyUnpredictability prims`. -/
theorem nonResignability_bound [DecidableEq prims.PkSeed] [SampleableType (Bytes vp.params.m)]
    {Aux : Type} (sk : SecretKeyCore prims.core) (D : ProbComp (List Byte × prims.Y × Aux))
    (A : Aux → GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims))
    (q : ℕ) (hA : ∀ x σ, IsTotalQueryBound (A x σ) q) :
    Pr{let x ← D; let r ← (simulateQ randomOracle (nrExp prims sk x.1 x.2.1 (A x.2.2))).run' ∅}[nrWin prims sk r] ≤
      Pr{let x ← D; let r ← (simulateQ randomOracle (nrExp prims sk x.1 x.2.1 (A x.2.2))).run' ∅}[nrHit prims x.1 r] +
        (q + 2 : ℕ) * verifyUnpredictability prims := by
  set E : ProbComp ((List Byte × prims.Y × Aux) × ((NrOut prims × QueryLog (hSpec prims)) × Bool)) :=
    D >>= fun x => (fun r => (x, r)) <$>
      (simulateQ randomOracle (nrExp prims sk x.1 x.2.1 (A x.2.2))).run' ∅ with hE
  have hlift : ∀ (P : List Byte → (NrOut prims × QueryLog (hSpec prims)) × Bool → Prop),
      Pr{let x ← D; let r ← (simulateQ randomOracle (nrExp prims sk x.1 x.2.1 (A x.2.2))).run' ∅}[P x.1 r] = Pr{let y ← E}[P y.1.1 y.2] := by
    intro P
    rw [hE]
    simp only [prEvent_norm]
  rw [hlift (fun _ r => nrWin prims sk r), hlift (fun m r => nrHit prims m r)]
  calc Pr{let y ← E}[nrWin prims sk y.2]
      ≤ Pr{let y ← E}[(nrWin prims sk y.2 ∧ ¬ nrHit prims y.1.1 y.2) ∨ nrHit prims y.1.1 y.2] :=
        prEvent_mono_of_support _ _ _ fun y _ h => by
          by_cases hh : nrHit prims y.1.1 y.2
          · exact Or.inr hh
          · exact Or.inl ⟨h, hh⟩
    _ ≤ Pr{let y ← E}[nrWin prims sk y.2 ∧ ¬ nrHit prims y.1.1 y.2] +
          Pr{let y ← E}[nrHit prims y.1.1 y.2] := prEvent_or_le _ _ _
    _ ≤ (q + 2 : ℕ) * verifyUnpredictability prims + Pr{let y ← E}[nrHit prims y.1.1 y.2] := by
        gcongr
        rw [hE]
        refine prEvent_bind_le_of_forall_le _ _ _ fun x => ?_
        rw [prEvent_map]
        exact nonResignability_fixed prims sk x.1 x.2.1 (A x.2.2) q (hA x.2.2)
    _ = _ := add_comm _ _


/-! ## Bounding the prediction event by the guessing probability -/

section Guess

variable [DecidableEq prims.PkSeed]

/-- The lazy random oracle for `H_msg` with the adversary's queries logged in the state. -/
def clImpl : QueryImpl (hSpec prims)
    (StateT ((hSpec prims).QueryCache × QueryLog (hSpec prims)) ProbComp) := fun t =>
  StateT.mk fun s => (fun p => (p.1, (p.2, s.2 ++ [⟨t, p.1⟩]))) <$>
    ((randomOracle : QueryImpl (hSpec prims) (StateT (hSpec prims).QueryCache ProbComp)) t).run s.1

/-- Running `clImpl` is running `loggingOracle` under the lazy random oracle. -/
theorem clImpl_run {α : Type} (oa : OracleComp (hSpec prims) α)
    (c : (hSpec prims).QueryCache) (l : QueryLog (hSpec prims)) :
    (simulateQ (clImpl prims) oa).run (c, l) =
      (fun x => (x.1.1, (x.2, l ++ x.1.2))) <$>
        (simulateQ randomOracle (simulateQ loggingOracle oa).run).run c := by
  induction oa using OracleComp.inductionOn generalizing c l with
  | pure a => simp
  | query_bind t k ih =>
    rw [run_simulateQ_loggingOracle_query_bind]
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_map,
      StateT.run_map, map_bind]
    change ((fun p => (p.1, (p.2, l ++ [⟨t, p.1⟩]))) <$>
        ((randomOracle : QueryImpl (hSpec prims) (StateT (hSpec prims).QueryCache ProbComp)) t).run
          c) >>= _ = _
    rw [bind_map_left]
    refine bind_congr fun p => ?_
    rw [ih]
    simp only [Functor.map_map, List.append_assoc, List.singleton_append]

/-- The adversary's log contains a query on message `m`. -/
def nrBadLog (m : List Byte) (l : QueryLog (hSpec prims)) : Prop :=
  ∃ e ∈ l, e.1.2.2.2 = m

theorem ro_run_support (t : HIn prims) (c : (hSpec prims).QueryCache)
    (z : Bytes vp.params.m × (hSpec prims).QueryCache)
    (hz : z ∈ support (((randomOracle : QueryImpl (hSpec prims)
      (StateT (hSpec prims).QueryCache ProbComp)) t).run c)) :
    z.2 = c ∨ z.2 = c.cacheQuery t z.1 := by
  rw [randomOracle.run_eq] at hz
  cases h : c t with
  | some u =>
    rw [h] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    exact Or.inl (by rw [hz])
  | none =>
    rw [h] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact Or.inr rfl

theorem clImpl_support (t : HIn prims) (s : (hSpec prims).QueryCache × QueryLog (hSpec prims))
    (z : Bytes vp.params.m × ((hSpec prims).QueryCache × QueryLog (hSpec prims)))
    (hz : z ∈ support (((clImpl prims) t).run s)) :
    (z.2.1 = s.1 ∨ z.2.1 = s.1.cacheQuery t z.1) ∧ z.2.2 = s.2 ++ [⟨t, z.1⟩] := by
  change z ∈ support ((fun p => (p.1, (p.2, s.2 ++ [⟨t, p.1⟩]))) <$>
    ((randomOracle : QueryImpl (hSpec prims) (StateT (hSpec prims).QueryCache ProbComp)) t).run
      s.1) at hz
  rw [support_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  exact ⟨ro_run_support prims t s.1 p hp, rfl⟩

/-- Identical until the adversary queries a message-`m` cell: the run from an empty cache
dominates the run whose cache already holds the honest cell `hc ↦ d0`. -/
theorem clImpl_dominated (m : List Byte) (hc : HIn prims) (hcm : hc.2.2.2 = m)
    (d0 : Bytes vp.params.m) :
    QueryImpl.DominatedUntilBad (clImpl prims) (clImpl prims)
      (fun s => (s.1.cacheQuery hc d0, s.2))
      (fun s => nrBadLog prims m s.2 ∨ s.1 hc = none) (fun s => nrBadLog prims m s.2) := by
  intro t s hinv hbad Q
  have hs : s.1 hc = none := hinv.resolve_left hbad
  by_cases ht : t.2.2.2 = m
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 ⟨⟨t, z.1⟩,
      by rw [(clImpl_support prims t s z hz).2]; exact List.mem_append_right _ (List.mem_singleton_self _),
      ht⟩]
    exact bot_le
  have hne : t ≠ hc := fun h => ht (h ▸ hcm)
  have hmap : (fun z => (z.1, (z.2.1.cacheQuery hc d0, z.2.2))) <$> ((clImpl prims) t).run s =
      ((clImpl prims) t).run (s.1.cacheQuery hc d0, s.2) := by
    change (fun z => (z.1, (z.2.1.cacheQuery hc d0, z.2.2))) <$>
        ((fun p => (p.1, (p.2, s.2 ++ [⟨t, p.1⟩]))) <$>
          ((randomOracle : QueryImpl (hSpec prims) (StateT (hSpec prims).QueryCache ProbComp)) t).run
            s.1) =
      (fun p => (p.1, (p.2, s.2 ++ [⟨t, p.1⟩]))) <$>
          ((randomOracle : QueryImpl (hSpec prims) (StateT (hSpec prims).QueryCache ProbComp)) t).run
            (s.1.cacheQuery hc d0)
    rw [randomOracle.run_eq, randomOracle.run_eq, QueryCache.cacheQuery_of_ne _ _ hne]
    cases h : s.1 t with
    | some u => simp
    | none =>
      simp only [map_bind, map_pure]
      refine bind_congr fun u => ?_
      congr 3
      ext x
      by_cases hx : x = t
      · subst hx
        rw [QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_self,
          QueryCache.cacheQuery_self]
      · by_cases hx' : x = hc
        · subst hx'
          rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_of_ne _ _ hx,
            QueryCache.cacheQuery_self]
        · rw [QueryCache.cacheQuery_of_ne _ _ hx', QueryCache.cacheQuery_of_ne _ _ hx,
            QueryCache.cacheQuery_of_ne _ _ hx, QueryCache.cacheQuery_of_ne _ _ hx']
  rw [← hmap, prEvent_map]
  exact prEvent_mono _ _ _ fun z hz => hz.1

theorem clImpl_preserves_bad (m : List Byte) :
    QueryImpl.PreservesInv (clImpl prims) (fun s => nrBadLog prims m s.2) := by
  intro t s hs z hz
  obtain ⟨e, he, hem⟩ := hs
  exact ⟨e, by rw [(clImpl_support prims t s z hz).2]; exact List.mem_append_left _ he, hem⟩

theorem clImpl_preserves_inv (m : List Byte) (hc : HIn prims) (hcm : hc.2.2.2 = m) :
    QueryImpl.PreservesInv (clImpl prims)
      (fun s => nrBadLog prims m s.2 ∨ s.1 hc = none) := by
  intro t s hs z hz
  obtain ⟨hcache, hlog⟩ := clImpl_support prims t s z hz
  by_cases ht : t.2.2.2 = m
  · exact Or.inl ⟨⟨t, z.1⟩, by rw [hlog]; exact List.mem_append_right _ (List.mem_singleton_self _),
      ht⟩
  rcases hs with ⟨e, he, hem⟩ | hn
  · exact Or.inl ⟨e, by rw [hlog]; exact List.mem_append_left _ he, hem⟩
  · right
    have hne : hc ≠ t := fun h => ht (h ▸ hcm)
    rcases hcache with h | h <;> rw [h]
    · exact hn
    · rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hn

/-- The cache holding only `hc ↦ d0`. -/
def cache1 (hc : HIn prims) (d0 : Bytes vp.params.m) : (hSpec prims).QueryCache :=
  (∅ : (hSpec prims).QueryCache).cacheQuery hc d0

/-- The run with the honest cell cached raises the flag at most as often as the run from an
empty cache. -/
theorem clImpl_bad_le {α : Type} (oa : OracleComp (hSpec prims) α) (m : List Byte)
    (hc : HIn prims) (hcm : hc.2.2.2 = m) (d0 : Bytes vp.params.m) :
    Pr{let w ← (simulateQ (clImpl prims) oa).run (cache1 prims hc d0, [])}[nrBadLog prims m w.2.2] ≤
      Pr{let w ← (simulateQ (clImpl prims) oa).run (∅, [])}[nrBadLog prims m w.2.2] := by
  have hcore := (clImpl_dominated prims m hc hcm d0).prEvent_simulateQ_run_map_and_not_bad_le
    (clImpl_preserves_inv prims m hc hcm) (clImpl_preserves_bad prims m) oa (∅, [])
    (Or.inr rfl) (fun z => ¬ nrBadLog prims m z.2.2)
  change Pr{let z ← (simulateQ (clImpl prims) oa).run (∅, [])}[¬ nrBadLog prims m z.2.2 ∧
      ¬ nrBadLog prims m z.2.2] ≤
    Pr{let z ← (simulateQ (clImpl prims) oa).run (cache1 prims hc d0, [])}[¬ nrBadLog prims m z.2.2]
    at hcore
  have hcore' : Pr{let w ← (simulateQ (clImpl prims) oa).run (∅, [])}[¬ nrBadLog prims m w.2.2] ≤
      Pr{let w ← (simulateQ (clImpl prims) oa).run (cache1 prims hc d0, [])}[¬ nrBadLog prims m w.2.2] :=
    le_trans (prEvent_mono _ _ _ fun z hz => ⟨hz, hz⟩) hcore
  have e₁ := prEvent_add_prEvent_not_eq_prEvent_true
    ((simulateQ (clImpl prims) oa).run (∅, [])) fun w => nrBadLog prims m w.2.2
  have e₂ := prEvent_add_prEvent_not_eq_prEvent_true
    ((simulateQ (clImpl prims) oa).run (cache1 prims hc d0, []))
    fun w => nrBadLog prims m w.2.2
  rw [prEvent_true_eq_one] at e₁ e₂
  refine ENNReal.le_of_add_le_add_right (prEvent_ne_top
    ((fun w => ¬ nrBadLog prims m w.2.2) <$>
      (simulateQ (clImpl prims) oa).run (cache1 prims hc d0, []))) ?_
  rw [e₂]
  calc (1 : ℝ≥0∞) = _ := e₁.symm
    _ ≤ _ := add_le_add le_rfl hcore'

/-- A logged run of a computation with at most `q` queries adds at most `q` log entries. -/
theorem clImpl_length {α : Type} (oa : OracleComp (hSpec prims) α) (q : ℕ)
    (hq : IsTotalQueryBound oa q) (s : (hSpec prims).QueryCache × QueryLog (hSpec prims))
    (w : α × ((hSpec prims).QueryCache × QueryLog (hSpec prims)))
    (hw : w ∈ support ((simulateQ (clImpl prims) oa).run s)) :
    w.2.2.length ≤ s.2.length + q := by
  induction oa using OracleComp.inductionOn generalizing q s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    rw [isTotalQueryBound_query_bind_iff] at hq
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind,
      Set.mem_iUnion] at hw
    obtain ⟨z, hz, hw⟩ := hw
    have h1 := ih z.1 (q - 1) (hq.2 z.1) z.2 hw
    rw [(clImpl_support prims t s z hz).2, List.length_append, List.length_singleton] at h1
    omega

/-- The honest run until `B` returns, with the honest cell cached. -/
theorem nrHit_le_cl (sk : SecretKeyCore prims.core) (m : List Byte) (a : prims.Y)
    (B : GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims)) :
    Pr{let r ← (simulateQ randomOracle (nrExp prims sk m a B)).run' ∅}[nrHit prims m r] ≤
      Pr{let w ← ($ᵗ (Bytes vp.params.m) >>= fun d0 =>
          (simulateQ (clImpl prims) (B (signD prims sk.skSeed sk.pkSeed (nrR prims sk m a) d0))).run
            (cache1 prims (nrR prims sk m a, sk.pkSeed, sk.pkRoot, m) d0, []))}[nrBadLog prims m w.2.2] := by
  rw [nrExp_eq, StateT.run'_eq, prEvent_map]
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rw [randomOracle.run_eq, QueryCache.empty_apply]
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun d0 => ?_
  rw [clImpl_run, prEvent_map]
  simp only [List.nil_append]
  unfold cache1
  conv_rhs => rw [← bind_pure ((simulateQ randomOracle (simulateQ loggingOracle (B (signD prims
    sk.skSeed sk.pkSeed (nrR prims sk m a) d0))).run).run _)]
  refine prEvent_bind_mono_of_forall_le (m := ProbComp) _ _ (fun p => (pure p : ProbComp _)) _ _
    fun p => ?_
  by_cases hz : nrBadLog prims m p.1.2
  · rw [show Pr{let y ← (pure p : ProbComp _)}[nrBadLog prims m y.1.2] = 1 by simp [hz]]
    exact prEvent_le_one _
  · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ ?_)) bot_le
    intro y hy hy'
    apply hz
    simp only [simulateQ_pure, StateT.run_pure, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy
    exact hy'

/-- The guessing probability of the message from the side information and the randomizer:
`2^{-H̃∞(m | aux, R)}` (average min-entropy), over randomized guessers. -/
noncomputable def nrGuess {Aux : Type} (sk : SecretKeyCore prims.core)
    (D : ProbComp (List Byte × prims.Y × Aux)) : ℝ≥0∞ :=
  ⨆ G : Aux → prims.Y → ProbComp (List Byte),
    Pr{let x ← D; let m' ← G x.2.2 (nrR prims sk x.1 x.2.1)}[m' = x.1]


/-- The ideal run: the honest digest is not in the cache, so the adversary's view depends on
the message only through `aux` and the randomizer `R`. -/
def nrIdeal {Aux : Type} (sk : SecretKeyCore prims.core)
    (A : Aux → GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims))
    (aux : Aux) (R : prims.Y) :
    ProbComp (NrOut prims × ((hSpec prims).QueryCache × QueryLog (hSpec prims))) :=
  $ᵗ (Bytes vp.params.m) >>= fun d0 =>
    (simulateQ (clImpl prims) (A aux (signD prims sk.skSeed sk.pkSeed R d0))).run (∅, [])

/-- The `i`-th guesser: run the ideal experiment and output the message of the `i`-th logged
query. -/
def nrGuesser {Aux : Type} (sk : SecretKeyCore prims.core)
    (A : Aux → GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims))
    (i : ℕ) (aux : Aux) (R : prims.Y) : ProbComp (List Byte) :=
  (fun w => ((w.2.2[i]?).map (fun e => e.1.2.2.2)).getD []) <$> nrIdeal prims sk A aux R

/-- **Prediction is bounded by guessing.** For every distribution `D` drawn without `H_msg`
and every adversary with at most `q` queries, the probability that the adversary queries
`H_msg` on the hidden message is at most `q · nrGuess prims sk D`. The proof is an
identical-until-bad step (`clImpl_bad_le`: until such a query the honest digest is
independent of everything the adversary sees), then a union bound over the `q` logged queries,
each of which is a guess of `m` from `(aux, R)` (`nrGuesser`). -/
theorem nrHit_le_guess {Aux : Type} (sk : SecretKeyCore prims.core)
    (D : ProbComp (List Byte × prims.Y × Aux))
    (A : Aux → GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims))
    (q : ℕ) (hA : ∀ x σ, IsTotalQueryBound (A x σ) q) :
    Pr{let x ← D; let r ← (simulateQ randomOracle (nrExp prims sk x.1 x.2.1 (A x.2.2))).run' ∅}[nrHit prims x.1 r] ≤
      q * nrGuess prims sk D := by
  set E := D >>= fun x => (fun r => (x, r)) <$>
    (simulateQ randomOracle (nrExp prims sk x.1 x.2.1 (A x.2.2))).run' ∅ with hE
  set J := D >>= fun x => (fun w => (x, w)) <$> nrIdeal prims sk A x.2.2 (nrR prims sk x.1 x.2.1)
    with hJ
  have h1 : Pr{let x ← D; let r ← (simulateQ randomOracle (nrExp prims sk x.1 x.2.1 (A x.2.2))).run' ∅}[nrHit prims x.1 r] =
      Pr{let y ← E}[nrHit prims y.1.1 y.2] := by
    rw [hE]; simp only [prEvent_norm]
  rw [h1]
  have h2 : Pr{let y ← E}[nrHit prims y.1.1 y.2] ≤ Pr{let y ← J}[nrBadLog prims y.1.1 y.2.2.2] := by
    rw [hE, hJ]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun x => ?_
    rw [prEvent_map, prEvent_map]
    refine le_trans (nrHit_le_cl prims sk x.1 x.2.1 (A x.2.2)) ?_
    unfold nrIdeal
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun d0 => ?_
    exact clImpl_bad_le prims _ x.1 _ rfl d0
  refine le_trans h2 ?_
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
    (fun i y => (y.2.2.2[i]?).map (fun e => e.1.2.2.2) = some y.1.1) (ε := nrGuess prims sk D)
    (fun i _ => ?_)
  · simpa using h4
  refine le_trans ?_ (le_iSup _ (nrGuesser prims sk A i))
  have h5 : Pr{let x ← D; let m' ← nrGuesser prims sk A i x.2.2 (nrR prims sk x.1 x.2.1)}[m' = x.1] =
      Pr{let y ← D >>= fun x => (fun m' => (x, m')) <$>
        nrGuesser prims sk A i x.2.2 (nrR prims sk x.1 x.2.1)}[y.2 = y.1.1] := by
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

/-- **Non-resignability (`NR^{H,⊥}`) with `H_msg` a random oracle.** For every secret key,
every distribution `D` over `(m, addrnd, aux)` drawn without access to `H_msg`, and every
adversary making at most `q` queries to `H_msg`, the probability of outputting another key under
which a signature verifies on `m` is at most `q · nrGuess prims sk D + (q + 2) ·
verifyUnpredictability prims`. Here `nrGuess prims sk D = 2^{-H̃∞(m | aux, R)}` is the guessing
probability of `m` from `aux` and the randomizer `R` that the signature reveals. -/
theorem nonResignability_entropy {Aux : Type}
    (sk : SecretKeyCore prims.core) (D : ProbComp (List Byte × prims.Y × Aux))
    (A : Aux → GeneralScheme.SignatureCore vp prims.core → OracleComp (hSpec prims) (NrOut prims))
    (q : ℕ) (hA : ∀ x σ, IsTotalQueryBound (A x σ) q) :
    Pr{let x ← D; let r ← (simulateQ randomOracle (nrExp prims sk x.1 x.2.1 (A x.2.2))).run' ∅}[nrWin prims sk r] ≤
      q * nrGuess prims sk D + (q + 2 : ℕ) * verifyUnpredictability prims :=
  le_trans (nonResignability_bound prims sk D A q hA)
    (add_le_add (nrHit_le_guess prims sk D A q hA) le_rfl)

end Guess

end Game

end Reduction.Ceo

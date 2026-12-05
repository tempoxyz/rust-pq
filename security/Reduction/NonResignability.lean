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

**Not proved: bounding the first term by min-entropy.** The intended bound is
`q · 2^{-H∞(m | aux, …)}`, which needs two more steps.
1. An identical-until-bad argument: until `A` first queries a message-`m` cell, its view
   (the signature and the oracle answers) is distributed as if the oracle were independent of
   `m`.
2. A model for the randomizer `R = PRF_msg(SK.prf, addrnd, m)`. `R` is part of `σ` and is a
   deterministic function of `m` here, since `PRF_msg` is a fixed function of `prims`. So the
   entropy condition has to be on `m` given `(aux, R)`, or `PRF_msg` has to be modeled as a
   PRF or random oracle.
Both are open and recorded in `security/REDUCTION_STATUS.md`.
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

end Game

end Reduction.Ceo

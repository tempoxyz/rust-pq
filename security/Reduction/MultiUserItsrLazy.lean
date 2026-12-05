import Reduction.MultiUserItsr
import Reduction.MultiUserTight
import Reduction.Lazy.ItsrLazy

/-!
# The lazy multi-user ITSR adversary `bItsrMUL`

`bItsrMU n A` (`MultiUserItsr.lean`) draws every user's `PK.seed` and full `2^256`-cell secret
table before it runs the forger. `bItsrMUL n A` is the same adversary with the secrets drawn on
demand, as `Lazy.bItsrL` does for one user:

* `itsrOpenMU n A` is an open program (`Reduction.Lazy.Core`) whose secret oracle is indexed by
  `Fin n × SecIdx`, a user and a table index. It draws the `n` seeds, computes each user's root
  with the open key generation `Lazy.openKeygen` reindexed to that user's row (`reidx`), and
  answers user `j`'s signing request with the cached randomizer or a fresh ITSR target on
  `(PK.seed_j, PK.root_j, M)`, then signs with `Lazy.openSign` on row `j`.
* `bItsrMUL n A = Lazy.lazyRun (PublicHash.impl prims) (itsrOpenMU n A)`: the secret oracle is
  answered from one association-list cache, with a fresh uniform value drawn on each miss.

Results:

* `itsrOpenMU_tbl`: under a table `g` on `Fin n × SecIdx`, the open program is `bItsrMU`'s body
  for the users whose tables are the rows of `g`.
* `itsrAdvantage_bItsrMUL`: `Adv^ITSR(bItsrMUL n A) = Adv^ITSR(bItsrMU n A)`. Lazy = eager
  (`Lazy.evalDist_lazyRun_eq_table`), then a uniform table on `Fin n × SecIdx` is `n` uniform
  rows (`uniformTable_finProd_bind`), and `n` seeds and `n` independent rows are `n` draws of
  `seedTbl` (`evalDist_genList_zipWith`).
* `itsr_mu_lazy`, `suf_mu_tight_lazy`: `itsr_mu` and `suf_mu_tight` with `bItsrMUL`.
* Resources, for a forger with at most `qs` signing queries in total over all users:
  `bItsrMUL_queryBound` (at most `qs` ITSR targets), `bItsrMUL_draws` (at most
  `n · 2^h'·len + qs · signReads` fresh uniform draws, i.e. cache entries),
  `bItsrMUL_hashes` (at most `n · keygenHashes + qs · signHashes` hash evaluations).
  The `n` key generations are the only per-user cost.
-/

open OracleComp OracleSpec ENNReal SLHDSA SLHDSA.Security TweakableHash
open TweakableHash.SM_DT_OpenPRE_SourceFinalValidity

namespace Reduction

namespace MultiUser

set_option linter.unusedSectionVars false

/-! ## Reindexing the secret oracle -/

section Reindex

variable {ι κ : Type} {gspec : OracleSpec ι} {hspec : OracleSpec κ} {D D' V : Type}

/-- Rename the secret addresses of an open program along `f`; every other query is forwarded. -/
def reidx (f : D → D') :
    QueryImpl (Lazy.RSpec gspec D V hspec) (OracleComp (Lazy.RSpec gspec D' V hspec))
  | .inl k => (liftM ((Lazy.RSpec gspec D' V hspec).query (.inl k)) :
      OracleComp (Lazy.RSpec gspec D' V hspec) _)
  | .inr (.inl t) => (liftM ((Lazy.RSpec gspec D' V hspec).query (.inr (.inl t))) :
      OracleComp (Lazy.RSpec gspec D' V hspec) _)
  | .inr (.inr (.inl d)) => (liftM ((Lazy.RSpec gspec D' V hspec).query (.inr (.inr (.inl (f d))))) :
      OracleComp (Lazy.RSpec gspec D' V hspec) _)
  | .inr (.inr (.inr q)) => (liftM ((Lazy.RSpec gspec D' V hspec).query (.inr (.inr (.inr q)))) :
      OracleComp (Lazy.RSpec gspec D' V hspec) _)

/-- A reindexed program under a table is the program under the table read along `f`. -/
theorem simulateQ_tblImpl_reidx (hI : QueryImpl hspec Id) (f : D → D') (g : D' → V) {α : Type}
    (P : OracleComp (Lazy.RSpec gspec D V hspec) α) :
    simulateQ (Lazy.tblImpl hI g) (simulateQ (reidx f) P) =
      simulateQ (Lazy.tblImpl hI (g ∘ f)) P := by
  induction P using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with k' | t | d | q <;> simp [reidx, Lazy.tblImpl, ih]

theorem reidx_step (f : D → D') (K : Lazy.Kind) (t : ℕ ⊕ (ι ⊕ (D ⊕ κ))) :
    IsQueryBoundP (reidx (V := V) (gspec := gspec) (hspec := hspec) f t)
      (fun t => Lazy.kind t = K) (Lazy.ind K (Lazy.kind t)) := by
  rcases t with k' | t | d | q <;> exact Lazy.query_kindBound K _

/-- Reindexing keeps the number of queries of each kind. -/
theorem reidx_kindBound (f : D → D') (K : Lazy.Kind) {α : Type}
    (P : OracleComp (Lazy.RSpec gspec D V hspec) α) (m : ℕ)
    (h : IsQueryBoundP P (fun t => Lazy.kind t = K) m) :
    IsQueryBoundP (simulateQ (reidx (V := V) (gspec := gspec) (hspec := hspec) f) P)
      (fun t => Lazy.kind t = K) m := by
  refine IsQueryBoundP.simulateQ_of_step h (fun t ht => ?_) (fun t ht => ?_)
  · simpa [Lazy.ind, ht] using reidx_step (V := V) (gspec := gspec) (hspec := hspec) f K t
  · have h0 : Lazy.ind K (Lazy.kind t) = 0 := by
      simp only [Lazy.ind]
      exact ite_eq_right_iff.2 fun h => absurd h.symm ht
    simpa [h0] using reidx_step (V := V) (gspec := gspec) (hspec := hspec) f K t

end Reindex

/-- A `StateT` simulation followed by a stateless one is a `StateT` simulation, step by step. -/
theorem simulateQ_run_simulateQ {ι₀ ι₁ ι₂ : Type} {spec₀ : OracleSpec ι₀}
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {σ α : Type}
    (h : QueryImpl spec₁ (OracleComp spec₂))
    (impl₁ : QueryImpl spec₀ (StateT σ (OracleComp spec₁)))
    (impl₂ : QueryImpl spec₀ (StateT σ (OracleComp spec₂)))
    (hstep : ∀ t s, simulateQ h ((impl₁ t).run s) = (impl₂ t).run s)
    (oa : OracleComp spec₀ α) (s : σ) :
    simulateQ h ((simulateQ impl₁ oa).run s) = (simulateQ impl₂ oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [hstep]
    simp only [ih]

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Inhabited prims.PkSeed]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

/-! ## The open program -/

/-- Secret addresses of `n` users: the user and the table index. -/
abbrev MUSecIdx (n : ℕ) : Type := Fin n × SecIdx

variable (prims) in
/-- Interface of the multi-user open ITSR program: uniform bits, the ITSR target oracle, the
secret oracle on `Fin n × SecIdx`, and the public hash functions. -/
abbrev ItsrMUSpec (n : ℕ) :=
  Lazy.RSpec (Lazy.itsrG prims) (MUSecIdx n) prims.Y (publicHashSpec prims.core)

/-- Open key generation of user `j`: `Lazy.openKeygen` on row `j` of the secret oracle. -/
def openKeygenMU (n : ℕ) (j : Fin n) (pkSeed : prims.PkSeed) :
    OracleComp (ItsrMUSpec prims n) prims.Y :=
  simulateQ (reidx (fun d : SecIdx => (j, d))) (Lazy.openKeygen prims (Lazy.itsrG prims) pkSeed)

/-- Open signing for user `j` at a supplied randomizer: `Lazy.openSign` on row `j`. -/
def openSignMU (n : ℕ) (j : Fin n) (msg : List Byte) (pk : PublicKeyCore prims.core)
    (R : prims.Y) : OracleComp (ItsrMUSpec prims n) (GeneralScheme.SignatureCore vp prims.core) :=
  simulateQ (reidx (fun d : SecIdx => (j, d)))
    (Lazy.openSign prims (Lazy.itsrG prims) msg pk.pkSeed pk.pkRoot R)

/-- User `j`'s seed: entry `j` of the list. -/
def muSeedAt {n : ℕ} (seeds : List prims.PkSeed) (j : Fin n) : prims.PkSeed :=
  seeds[j.val]?.getD default

/-- The `n` public keys, user by user (`js = List.finRange n`). -/
def keysL (n : ℕ) (seeds : List prims.PkSeed) :
    List (Fin n) → OracleComp (ItsrMUSpec prims n) (List (PublicKeyCore prims.core))
  | [] => pure []
  | j :: js => do
    let root ← openKeygenMU n j (muSeedAt seeds j)
    let rest ← keysL n seeds js
    pure (⟨muSeedAt seeds j, root⟩ :: rest)

/-- User `j`'s randomizer at `d = (opt_rand, M)`: the cached value, or a fresh ITSR target on
`(PK.seed_j, PK.root_j, M)`, cached (as `itsrR`). -/
def itsrRL (n j : ℕ) (pk : PublicKeyCore prims.core) (d : prims.Y × List Byte) :
    StateT (MsgCache prims n) (OracleComp (ItsrMUSpec prims n)) prims.Y :=
  if h : j < n then StateT.mk fun c =>
    match c (⟨j, h⟩, d) with
    | some r => pure (r, c)
    | none => do
      let r ← (liftM ((ItsrMUSpec prims n).query (.inr (.inl (pk.pkSeed, pk.pkRoot, d.2)))) :
        OracleComp (ItsrMUSpec prims n) prims.Y)
      pure (r, c.cacheQuery (⟨j, h⟩, d) r)
  else pure default

variable (optRand) in
/-- The signature the open program returns to the request `(j, M)`. -/
noncomputable def sigL (n : ℕ) (pks : List (PublicKeyCore prims.core)) (im : ℕ × List Byte) :
    StateT (MsgCache prims n) (OracleComp (ItsrMUSpec prims n))
      (Option (GeneralScheme.SignatureCore vp prims.core)) :=
  match pks[im.1]? with
  | some pk => if h : im.1 < n then some <$> (do
      let addrnd ← (monadLift (liftM (optRand pk) : OracleComp (ItsrMUSpec prims n) prims.Y) :
        StateT (MsgCache prims n) (OracleComp (ItsrMUSpec prims n)) prims.Y)
      let R ← itsrRL n im.1 pk (addrnd, im.2)
      (monadLift (openSignMU n ⟨im.1, h⟩ im.2 pk R) : StateT (MsgCache prims n)
        (OracleComp (ItsrMUSpec prims n)) (GeneralScheme.SignatureCore vp prims.core)))
    else pure none
  | none => pure none

variable (optRand) in
/-- The oracles the open program runs the forger against. -/
noncomputable def implL (n : ℕ) (pks : List (PublicKeyCore prims.core)) :
    QueryImpl (unifSpec + ((ℕ × List Byte) →ₒ Option (GeneralScheme.SignatureCore vp prims.core)))
      (StateT (MULog vp prims × MsgCache prims n) (OracleComp (ItsrMUSpec prims n))) :=
  (QueryImpl.ofLift unifSpec (OracleComp (ItsrMUSpec prims n))).liftTarget
      (StateT (MULog vp prims × MsgCache prims n) (OracleComp (ItsrMUSpec prims n))) + fun im =>
    StateT.mk fun st : MULog vp prims × MsgCache prims n => do
      let (σ, c) ← (sigL optRand n pks im).run st.2
      pure (σ, (st.1 ++ [(⟨im, σ⟩ : (_ : ℕ × List Byte) ×
        Option (GeneralScheme.SignatureCore vp prims.core))], c))

/-- The ITSR candidate of a forgery, from the public keys (as `candOf`). -/
def candL (pks : List (PublicKeyCore prims.core)) (z : MUOut vp prims) :
    prims.Y × ItsrIn prims :=
  match pks[z.1.1.1]?, z.1.2 with
  | some pk, some s => (s.randomness, (pk.pkSeed, pk.pkRoot, z.1.1.2))
  | _, _ => (default, (default, default, z.1.1.2))

/-- **The open multi-user ITSR program.** -/
noncomputable def itsrOpenMU (n : ℕ) (A : MUForger vp prims optRand pkSeedDist n) :
    OracleComp (ItsrMUSpec prims n) (prims.Y × ItsrIn prims) := do
  let seeds ← (liftM (genList pkSeedDist n) : OracleComp (ItsrMUSpec prims n) (List prims.PkSeed))
  let pks ← keysL n seeds (List.finRange n)
  let z ← (simulateQ (implL optRand n pks) (A.main pks)).run ([], ∅)
  return candL pks (z.1, z.2.1)

/-- **The lazy multi-user ITSR adversary**: `itsrOpenMU n A` with the secret oracle answered
from one association-list cache, a fresh uniform value being drawn on each miss. -/
noncomputable def bItsrMUL (n : ℕ) (A : MUForger vp prims optRand pkSeedDist n) :
    KeyedHash.ITSRAdversary (itsrProblem vp prims) where
  main := Lazy.lazyRun (PublicHash.impl prims) (itsrOpenMU n A)

/-! ## Under a table, the open program is `bItsrMU`'s body -/

section Table

variable (n : ℕ)

/-- Row `j` of a table on `Fin n × SecIdx`. -/
def muRow (g : MUSecIdx n → prims.Y) (j : Fin n) : SecretTable vp prims := fun d => g (j, d)

/-- The users whose seeds are `seeds` and whose tables are the rows of `g`. -/
def muUsers (seeds : List prims.PkSeed) (g : MUSecIdx n → prims.Y) : Users vp prims :=
  (List.finRange n).map fun j => (muSeedAt seeds j, muRow n g j)

theorem length_muUsers (seeds : List prims.PkSeed) (g : MUSecIdx n → prims.Y) :
    (muUsers n seeds g).length = n := by
  simp [muUsers]

theorem muUsers_getElem?_of_lt (seeds : List prims.PkSeed) (g : MUSecIdx n → prims.Y) {j : ℕ}
    (hj : j < n) :
    (muUsers n seeds g)[j]? = some (muSeedAt seeds ⟨j, hj⟩, muRow n g ⟨j, hj⟩) := by
  simp [muUsers, hj]

theorem muUsers_getElem?_of_le (seeds : List prims.PkSeed) (g : MUSecIdx n → prims.Y) {j : ℕ}
    (hj : n ≤ j) : (muUsers n seeds g)[j]? = none :=
  List.getElem?_eq_none (by rw [length_muUsers]; exact hj)

/-- What `bItsrMU n A` does after drawing the users. -/
noncomputable def bodyE (A : MUForger vp prims optRand pkSeedDist n) (users : Users vp prims) :
    OracleComp (itsrSpec prims) (prims.Y × ItsrIn prims) := do
  let z ← (simulateQ (implB optRand n users) (A.main (users.map (pkOfT vp prims)))).run ([], ∅)
  return candOf users (z.1, z.2.1)

theorem bItsrMU_main_eq (A : MUForger vp prims optRand pkSeedDist n) :
    (bItsrMU n A).main = (liftM (genList (seedTbl vp pkSeedDist) n) :
      OracleComp (itsrSpec prims) (Users vp prims)) >>= bodyE n A := rfl

theorem openKeygenMU_tbl (g : MUSecIdx n → prims.Y) (j : Fin n) (pkSeed : prims.PkSeed) :
    simulateQ (Lazy.tblImpl (PublicHash.impl prims) g) (openKeygenMU n j pkSeed) =
      pure (idealRoot vp prims (muRow n g j) pkSeed) := by
  unfold openKeygenMU
  rw [simulateQ_tblImpl_reidx]
  exact Lazy.openKeygen_tbl _ _

theorem openSignMU_tbl (g : MUSecIdx n → prims.Y) (j : Fin n) (msg : List Byte)
    (pk : PublicKeyCore prims.core) (R : prims.Y) :
    simulateQ (Lazy.tblImpl (PublicHash.impl prims) g) (openSignMU n j msg pk R) =
      pure (idealSign vp prims (muRow n g j) msg pk R) := by
  unfold openSignMU
  rw [simulateQ_tblImpl_reidx]
  exact Lazy.openSign_tbl _ _ _ _

theorem keysL_tbl (g : MUSecIdx n → prims.Y) (seeds : List prims.PkSeed) (js : List (Fin n)) :
    simulateQ (Lazy.tblImpl (PublicHash.impl prims) g) (keysL n seeds js) =
      pure ((js.map fun j => (muSeedAt seeds j, muRow n g j)).map (pkOfT vp prims)) := by
  induction js with
  | nil => simp [keysL]
  | cons j js ih =>
    simp only [keysL, simulateQ_bind, simulateQ_pure, openKeygenMU_tbl, ih, pure_bind,
      List.map_cons]
    rfl

theorem itsrRL_tbl (g : MUSecIdx n → prims.Y) (j : ℕ) (u : prims.PkSeed × SecretTable vp prims)
    (d : prims.Y × List Byte) (c : MsgCache prims n) :
    simulateQ (Lazy.tblImpl (PublicHash.impl prims) g) ((itsrRL n j (pkOfT vp prims u) d).run c) =
      (itsrR n j u d).run c := by
  unfold itsrRL itsrR
  split
  · rename_i h
    simp only [StateT.run_mk]
    cases c (⟨j, h⟩, d) with
    | some r => simp
    | none =>
      simp only [simulateQ_bind, simulateQ_pure]
      rw [simulateQ_spec_query]
      rfl
  · simp

theorem sigL_tbl (seeds : List prims.PkSeed) (g : MUSecIdx n → prims.Y) (im : ℕ × List Byte)
    (c : MsgCache prims n) :
    simulateQ (Lazy.tblImpl (PublicHash.impl prims) g)
        ((sigL optRand n ((muUsers n seeds g).map (pkOfT vp prims)) im).run c) =
      (sigB optRand n (muUsers n seeds g) im).run c := by
  unfold sigL sigB
  by_cases hj : im.1 < n
  · rw [List.getElem?_map, muUsers_getElem?_of_lt n seeds g hj]
    simp only [Option.map_some, hj, ↓reduceDIte, StateT.run_map, StateT.run_bind,
      simulateQ_map, simulateQ_bind]
    simp only [StateT.run_monadLift, itsrRL_tbl, StateT.run_pure, monadLift_self, simulateQ_bind,
      simulateQ_pure, Lazy.simulateQ_tblImpl_liftM, openSignMU_tbl, pure_bind, bind_assoc]
  · rw [List.getElem?_map, muUsers_getElem?_of_le n seeds g (Nat.le_of_not_lt hj)]
    simp

theorem implL_tbl (seeds : List prims.PkSeed) (g : MUSecIdx n → prims.Y)
    (t : ℕ ⊕ (ℕ × List Byte)) (st : MULog vp prims × MsgCache prims n) :
    simulateQ (Lazy.tblImpl (PublicHash.impl prims) g)
        ((implL optRand n ((muUsers n seeds g).map (pkOfT vp prims)) t).run st) =
      (implB optRand n (muUsers n seeds g) t).run st := by
  rcases t with k | im
  · simp only [implL, implB]
    erw [QueryImpl.add_apply_inl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply_run,
      QueryImpl.liftTarget_apply_run]
    simp only [QueryImpl.ofLift_apply, simulateQ_map]
    congr 1
  · show simulateQ (Lazy.tblImpl (PublicHash.impl prims) g)
        ((sigL optRand n ((muUsers n seeds g).map (pkOfT vp prims)) im).run st.2 >>= fun x =>
          pure (x.1, (st.1 ++ [(⟨im, x.1⟩ : (_ : ℕ × List Byte) ×
            Option (GeneralScheme.SignatureCore vp prims.core))], x.2))) =
      ((sigB optRand n (muUsers n seeds g) im).run st.2 >>= fun x =>
        pure (x.1, (st.1 ++ [(⟨im, x.1⟩ : (_ : ℕ × List Byte) ×
          Option (GeneralScheme.SignatureCore vp prims.core))], x.2)))
    rw [simulateQ_bind, sigL_tbl]
    simp

theorem candL_map (users : Users vp prims) (z : MUOut vp prims) :
    candL (users.map (pkOfT vp prims)) z = candOf users z := by
  obtain ⟨⟨⟨j, m⟩, σ⟩, log⟩ := z
  unfold candL candOf
  rw [List.getElem?_map]
  cases users[j]? <;> cases σ <;> rfl

/-- **Under a table `g`, the open program is `bItsrMU`'s body** for the users whose tables are
the rows of `g`. -/
theorem itsrOpenMU_tbl (A : MUForger vp prims optRand pkSeedDist n) (g : MUSecIdx n → prims.Y) :
    simulateQ (Lazy.tblImpl (PublicHash.impl prims) g) (itsrOpenMU n A) =
      (liftM (genList pkSeedDist n) : OracleComp (itsrSpec prims) (List prims.PkSeed)) >>=
        fun seeds => bodyE n A (muUsers n seeds g) := by
  unfold itsrOpenMU bodyE
  simp only [simulateQ_bind, simulateQ_pure]
  rw [Lazy.simulateQ_tblImpl_liftM]
  refine bind_congr fun seeds => ?_
  rw [keysL_tbl, pure_bind]
  change simulateQ (Lazy.tblImpl (PublicHash.impl prims) g)
      ((simulateQ (implL optRand n ((muUsers n seeds g).map (pkOfT vp prims)))
        (A.main ((muUsers n seeds g).map (pkOfT vp prims)))).run ([], ∅)) >>= _ = _
  rw [simulateQ_run_simulateQ _ _ _ (implL_tbl n seeds g)]
  simp only [candL_map]
  rfl

end Table

/-! ## Same advantage -/

section Advantage

variable (n : ℕ) (A : MUForger vp prims optRand pkSeedDist n)

theorem muUsers_ofRows (seeds : List prims.PkSeed) (tbls : List (SecretTable vp prims))
    (hs : seeds.length = n) (ht : tbls.length = n) :
    muUsers n seeds (ofRows (n := n) tbls) = List.zipWith Prod.mk seeds tbls := by
  refine List.ext_getElem (by simp [length_muUsers, hs, ht]) fun j h1 h2 => ?_
  have hj : j < n := by rwa [length_muUsers] at h1
  simp only [muUsers, List.getElem_map, List.getElem_finRange, List.getElem_zipWith]
  simp only [muSeedAt, Fin.val_cast, List.getElem?_eq_getElem (hs ▸ hj), Option.getD_some]
  congr 1
  funext d
  simp [muRow, ofRows, List.getElem?_eq_getElem (ht ▸ hj)]

/-- The lazy and the eager multi-user ITSR adversary induce the same law of
(candidate, targets). -/
theorem evalDist_bItsrMUL_run
    [MeasurableSpace ((prims.Y × ItsrIn prims) ×
      KeyedHash.ITSRTranscript prims.Y (ItsrIn prims))] :
    𝒟[(bItsrMUL n A).run] = 𝒟[(bItsrMU n A).run] := by
  unfold KeyedHash.ITSRAdversary.run
  change 𝒟[(simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims))
    (Lazy.lazyRun (PublicHash.impl prims) (itsrOpenMU n A))).run []] = _
  rw [Lazy.evalDist_lazyRun_eq_table (PublicHash.impl prims)
    (KeyedHash.ITSROracles (itsrProblem vp prims))
    (fun s => simulateQ_itsr_liftM_run _ s) (itsrOpenMU n A)]
  simp only [itsrOpenMU_tbl, bItsrMU_main_eq, simulateQ_bind, StateT.run_bind,
    simulateQ_itsr_liftM_run, bind_map_left]
  set F : Users vp prims → ProbComp ((prims.Y × ItsrIn prims) ×
      KeyedHash.ITSRTranscript prims.Y (ItsrIn prims)) := fun users =>
    (simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims)) (bodyE n A users)).run [] with hF
  rw [uniformTable_finProd_bind]
  calc _ = 𝒟[genList (Tables.uniformTable SecIdx prims.Y) n >>= fun tbls =>
        genList pkSeedDist n >>= fun seeds => F (List.zipWith Prod.mk seeds tbls)] := by
        refine evalDist_bind_congr_of_support _ _ _ fun tbls ht => ?_
        refine evalDist_bind_congr_of_support _ _ _ fun seeds hs => ?_
        rw [muUsers_ofRows n seeds tbls (mem_support_genList _ n seeds hs).1
          (mem_support_genList _ n tbls ht).1]
    _ = 𝒟[genList pkSeedDist n >>= fun seeds =>
        genList (Tables.uniformTable SecIdx prims.Y) n >>= fun tbls =>
          F (List.zipWith Prod.mk seeds tbls)] := OracleComp.evalDist_bind_bind_swap _ _ _
    _ = 𝒟[genList (do
          let s ← pkSeedDist
          let t ← Tables.uniformTable SecIdx prims.Y
          pure (s, t)) n >>= F] :=
        evalDist_genList_zipWith pkSeedDist (Tables.uniformTable SecIdx prims.Y) Prod.mk n F
    _ = _ := rfl

/-- **Same advantage**: the lazy multi-user ITSR adversary has the ITSR advantage of
`bItsrMU`. -/
theorem itsrAdvantage_bItsrMUL :
    KeyedHash.ITSRAdvantage (bItsrMUL n A) = KeyedHash.ITSRAdvantage (bItsrMU n A) := by
  rw [KeyedHash.ITSRAdvantage_eq_evalDist_experiment,
    KeyedHash.ITSRAdvantage_eq_evalDist_experiment]
  let _ : MeasurableSpace ((prims.Y × ItsrIn prims) ×
      KeyedHash.ITSRTranscript prims.Y (ItsrIn prims)) := ⊤
  have hE : ∀ B : KeyedHash.ITSRAdversary (itsrProblem vp prims),
      KeyedHash.ITSRExperiment B =
        (fun z : (prims.Y × ItsrIn prims) × KeyedHash.ITSRTranscript prims.Y (ItsrIn prims) =>
          decide ((itsrProblem vp prims).Wins z.2 z.1)) <$> B.run := by
    intro B
    simp [KeyedHash.ITSRExperiment, map_eq_bind_pure_comp]
  rw [hE, hE, evalDist_map _ measurable_from_top, evalDist_map _ measurable_from_top,
    evalDist_bItsrMUL_run]

/-- **Multi-user ITSR branch with the lazy adversary.** -/
theorem itsr_mu_lazy :
    prTrue (g2MUW n A (atUser evItsr)) ≤
      KeyedHash.ITSRAdvantage (bItsrMUL n A) + seedColl pkSeedDist n := by
  rw [itsrAdvantage_bItsrMUL]
  exact itsr_mu n A

/-- **The tight multi-user SUF-CMA bound with the lazy ITSR adversary**: `suf_mu_tight` with
`bItsrMUL n A` in place of `bItsrMU n A`. -/
theorem suf_mu_tight_lazy (hS : Structural vp prims) [NeZero n] :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp A ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n A) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n A) +
        ((KeyedHash.ITSRAdvantage (bItsrMUL n A) + seedColl pkSeedDist n) +
          advantage (bOpenPreMU n A) +
          SM_DT_TCR_Advantage (bTcrMU (pkSeedDist := pkSeedDist) n A) +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU A)) +
            (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU A)) +
              SM_DT_TCR_Advantage (rTcrMU prims n pkSeedDist (bWotsMU A))))) := by
  rw [itsrAdvantage_bItsrMUL]
  exact suf_mu_tight hS n A

end Advantage

/-! ## Resources -/

section Resources

variable (n : ℕ)

theorem openKeygenMU_kindBound (K : Lazy.Kind) (j : Fin n) (pkSeed : prims.PkSeed) :
    IsQueryBoundP (openKeygenMU n j pkSeed) (fun t => Lazy.kind t = K)
      (Lazy.keygenB vp (Lazy.ind K .sec) (Lazy.ind K .hash)) :=
  reidx_kindBound _ K _ _ (Lazy.openKeygen_kindBound K pkSeed)

theorem openSignMU_kindBound (K : Lazy.Kind) (j : Fin n) (msg : List Byte)
    (pk : PublicKeyCore prims.core) (R : prims.Y) :
    IsQueryBoundP (openSignMU n j msg pk R) (fun t => Lazy.kind t = K)
      (Lazy.signB vp (Lazy.ind K .sec) (Lazy.ind K .hash)) :=
  reidx_kindBound _ K _ _ (Lazy.openSign_kindBound K msg pk.pkSeed pk.pkRoot R)

theorem keysL_kindBound (K : Lazy.Kind) (seeds : List prims.PkSeed) (js : List (Fin n)) :
    IsQueryBoundP (keysL n seeds js) (fun t => Lazy.kind t = K)
      (js.length * Lazy.keygenB vp (Lazy.ind K .sec) (Lazy.ind K .hash)) := by
  induction js with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons j js ih =>
    refine (Lazy.qb_bind _ (openKeygenMU_kindBound n K j _) fun root =>
      Lazy.qb_bind _ (m := 0) ih fun rest => isQueryBoundP_pure _ _ _).mono ?_
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem itsrRL_kindBound (K : Lazy.Kind) (j : ℕ) (pk : PublicKeyCore prims.core)
    (d : prims.Y × List Byte) (c : MsgCache prims n) :
    IsQueryBoundP ((itsrRL n j pk d).run c) (fun t => Lazy.kind t = K) (Lazy.ind K .game) := by
  unfold itsrRL
  split
  · rename_i h
    simp only [StateT.run_mk]
    cases c (⟨j, h⟩, d) with
    | some r => exact isQueryBoundP_pure _ _ _
    | none =>
      exact (Lazy.qb_bind _ (m := 0) (Lazy.query_kindBound K _) fun r =>
        isQueryBoundP_pure _ _ _).mono (by simp [Lazy.kind])
  · simp

theorem sigL_kindBound (K : Lazy.Kind) (hK : K ≠ .unif) (pks : List (PublicKeyCore prims.core))
    (im : ℕ × List Byte) (c : MsgCache prims n) :
    IsQueryBoundP ((sigL optRand n pks im).run c) (fun t => Lazy.kind t = K)
      (Lazy.ind K .game + Lazy.signB vp (Lazy.ind K .sec) (Lazy.ind K .hash)) := by
  unfold sigL
  split
  · rename_i pk _
    split
    · rename_i h
      simp only [StateT.run_map, StateT.run_bind, StateT.run_monadLift, monadLift_self]
      rw [isQueryBoundP_map_iff]
      simp only [bind_assoc, pure_bind]
      exact (Lazy.qb_bind _ (Lazy.liftM_kindBound K hK _) fun a =>
        Lazy.qb_bind _ (itsrRL_kindBound n K _ pk _ c) fun p =>
          Lazy.qb_bind _ (m := 0) (openSignMU_kindBound n K _ _ pk _) fun _ =>
            isQueryBoundP_pure _ _ _).mono (by omega)
    · simp
  · simp

theorem runL_kindBound (K : Lazy.Kind) (hK : K ≠ .unif) (pks : List (PublicKeyCore prims.core))
    {α : Type}
    (oa : OracleComp (unifSpec + ((ℕ × List Byte) →ₒ
      Option (GeneralScheme.SignatureCore vp prims.core))) α) (qs : ℕ)
    (hA : IsQueryBoundP oa (fun i => i.isRight = true) qs) :
    IsQueryBoundP ((simulateQ (implL optRand n pks) oa).run ([], ∅)) (fun t => Lazy.kind t = K)
      (qs * (Lazy.ind K .game + Lazy.signB vp (Lazy.ind K .sec) (Lazy.ind K .hash))) := by
  refine IsQueryBoundP.simulateQ_run_of_step_le hA (fun t ht s => ?_) (fun t ht s => ?_) _
  · rcases t with k | im
    · simp at ht
    · change IsQueryBoundP ((sigL optRand n pks im).run s.2 >>= fun x =>
          pure (x.1, (s.1 ++ [(⟨im, x.1⟩ : (_ : ℕ × List Byte) ×
            Option (GeneralScheme.SignatureCore vp prims.core))], x.2))) _ _
      exact (Lazy.qb_bind _ (m := 0) (sigL_kindBound n K hK pks im s.2) fun _ =>
        isQueryBoundP_pure _ _ _).mono (by omega)
  · rcases t with k | im
    · simp only [implL]
      erw [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply_run]
      simp only [QueryImpl.ofLift_apply]
      rw [isQueryBoundP_map_iff]
      exact Lazy.liftM_kindBound K hK (liftM (unifSpec.query k) : ProbComp _)
    · simp at ht

variable (A : MUForger vp prims optRand pkSeedDist n)

/-- Queries of kind `K` (game / secret / hash) of the open program, for a forger with at most
`qs` signing queries in total over all users: `n` key generations and, per signing query, at
most one ITSR target and one signature. -/
theorem itsrOpenMU_kindBound (K : Lazy.Kind) (hK : K ≠ .unif) (qs : ℕ)
    (hA : ∀ pks, IsQueryBoundP (A.main pks) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (itsrOpenMU n A) (fun t => Lazy.kind t = K)
      (n * Lazy.keygenB vp (Lazy.ind K .sec) (Lazy.ind K .hash) +
        qs * (Lazy.ind K .game + Lazy.signB vp (Lazy.ind K .sec) (Lazy.ind K .hash))) := by
  unfold itsrOpenMU
  exact (Lazy.qb_bind _ (Lazy.liftM_kindBound K hK _) fun seeds =>
    Lazy.qb_bind _ ((keysL_kindBound n K seeds _).mono (le_of_eq (by rw [List.length_finRange])))
      fun pks => Lazy.qb_bind _ (m := 0) (runL_kindBound n K hK pks _ qs (hA pks)) fun z =>
        isQueryBoundP_pure _ _ _).mono (by omega)

/-- `(bItsrMUL n A).main` is the interpretation of the resource-explicit program
`lazyRes (itsrOpenMU n A)` (fresh draw ↦ `$ᵗ prims.Y`, hash query ↦ evaluation). -/
theorem bItsrMUL_main_eq :
    (bItsrMUL n A).main =
      simulateQ (Lazy.interp (PublicHash.impl prims)) (Lazy.lazyRes (itsrOpenMU n A)) := rfl

/-- (i) **At most one ITSR target per signing query**, over all users together: a forger with
at most `qs` signing queries in total gives at most `qs` ITSR target queries. -/
theorem bItsrMUL_queryBound (qs : ℕ)
    (hA : ∀ pks, IsQueryBoundP (A.main pks) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (bItsrMUL n A).main (fun i => i.isRight = true) qs :=
  Lazy.lazyRun_gameBound _ _ qs ((itsrOpenMU_kindBound n A .game (by decide) qs hA).mono
    (by simp [Lazy.ind, Lazy.keygenB_game, Lazy.signB_game]))

/-- (ii) Fresh uniform draws (= cache entries): at most `n · 2^h'·len + qs · signReads`. -/
theorem bItsrMUL_draws (qs : ℕ)
    (hA : ∀ pks, IsQueryBoundP (A.main pks) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (Lazy.lazyRes (itsrOpenMU n A)) (fun t => Lazy.kind t = .sec)
      (n * (2 ^ vp.params.hp * vp.params.len) + qs * signReads vp) :=
  Lazy.lazyRes_bound_draws _ _ ((itsrOpenMU_kindBound n A .sec (by decide) qs hA).mono
    (Nat.add_le_add (Nat.mul_le_mul_left _ Lazy.keygenB_sec) (Nat.mul_le_mul_left _ (by
      simpa [Lazy.ind] using Lazy.signB_sec (vp := vp)))))

/-- (iii) Hash evaluations: at most `n · keygenHashes + qs · signHashes`. -/
theorem bItsrMUL_hashes (qs : ℕ)
    (hA : ∀ pks, IsQueryBoundP (A.main pks) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (Lazy.lazyRes (itsrOpenMU n A)) (fun t => Lazy.kind t = .hash)
      (n * Lazy.keygenHashes vp + qs * Lazy.signHashes vp) :=
  Lazy.lazyRes_bound_hash _ _ ((itsrOpenMU_kindBound n A .hash (by decide) qs hA).mono
    (Nat.add_le_add (Nat.mul_le_mul_left _ Lazy.keygenB_hash) (Nat.mul_le_mul_left _ (by
      simpa [Lazy.ind] using Lazy.signB_hash (vp := vp)))))

/-- Game queries of the resource-explicit program. -/
theorem bItsrMUL_gameRes (qs : ℕ)
    (hA : ∀ pks, IsQueryBoundP (A.main pks) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (Lazy.lazyRes (itsrOpenMU n A)) (fun t => Lazy.kind t = .game) qs :=
  Lazy.lazyRes_bound_game _ _ ((itsrOpenMU_kindBound n A .game (by decide) qs hA).mono
    (by simp [Lazy.ind, Lazy.keygenB_game, Lazy.signB_game]))

end Resources

end MultiUser

end Reduction


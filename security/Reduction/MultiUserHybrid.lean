import Reduction.MultiUserProblems

/-!
# The `n`-instance hash problems follow from the single-instance ones

`Reduction.MultiUserProblems` lifts four VCVio tweakable-hash problems to `n` instances
(`tcrN`, `preN`, `udN`, `openPreN`). This file shows that the `n`-instance assumptions follow from
the single-instance ones, by guessing the instance and simulating the others.

The target cap needs care. An `n`-instance adversary may aim all `n · cap` targets at one
instance, more than a single-instance game with cap `cap` accepts. So the reductions attack the
single-instance problem with the `n`-instance cap, `n * p.numTargets` (`tcrWide`, `preWide`,
`udWide`).

* `simulateQ_lens` — the simulation pattern: a reduction keeps a mirror of the `n`-instance
  tweak histories, applies the `n`-instance acceptance test to it, forwards the accepted queries of
  its own instance and answers the others itself; the single-instance state is then the
  instance's projection (`projQ`, `projT`) of the `n`-instance state.
* `genList_set_evalDistEq` — drawing `n` seeds is drawing one seed, drawing `n` more and
  overwriting the `i`-th.
* SM-TCR (`tcrN_le_sum`) and SM-PRE (`preN_le_sum`), winning-event games: the win is split by
  the instance of the winning target. `R_i` embeds its challenge at instance `i`, samples the
  other seeds, and translates the winning index `j` into the number of instance-`i` targets
  before `j`:
  `Adv^{n-X}(B) ≤ Σ_{i < n} Adv^{X'}(R_i B)`.
* SM-UD (`udN_le_sum`), a distinguishing game: a hybrid over instances. Hybrid `k` answers the
  instances below `k` ideally and the others really (`udHyb`, `hybWorld`); `R_k` in the real
  world is hybrid `k` and in the ideal world hybrid `k + 1` (`udRed_experiment`), so
  `Adv^{n-UD}(B) ≤ Σ_{k < n} Adv^{UD'}(R_k B)`.
* `*_le_mul`: the same bounds as `n · ε` when every `R_i` has advantage at most `ε`.

SM-DT-OpenPRE (`openPreN`) is in `Reduction.MultiUserHybridOpen` (`openPreN_le_sum`): its game
commits a target list, samples the target inputs in the challenger, and has a sticky validity
monitor and an opening oracle, so the reduction needs a different simulation.
-/

open OracleComp OracleSpec ENNReal TweakableHash

namespace Reduction

namespace MultiUser

namespace Hybrid

set_option linter.unusedSectionVars false

/-! ## Two-layer simulation through state maps -/

section Lens

variable {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {σ ρ τ : Type}

/-- **Simulation through state maps.** A reduction `red` with state `ρ` runs a computation and
forwards some queries to `impl` with state `τ`. If, per query, starting from the images `f s` and
`g s` of a game state `s`, this is the game's step `game` followed by the two maps, then it is so
for every computation. -/
theorem simulateQ_lens (red : QueryImpl spec₁ (StateT ρ (OracleComp spec₂)))
    (impl : QueryImpl spec₂ (StateT τ ProbComp)) (game : QueryImpl spec₁ (StateT σ ProbComp))
    (f : σ → ρ) (g : σ → τ)
    (bridge : ∀ (q : spec₁.Domain) (s : σ),
      (simulateQ impl ((red q).run (f s))).run (g s) =
        (fun r => ((r.1, f r.2), g r.2)) <$> (game q).run s)
    {α : Type} (oa : OracleComp spec₁ α) (s : σ) :
    (simulateQ impl ((simulateQ red oa).run (f s))).run (g s) =
      (fun r => ((r.1, f r.2), g r.2)) <$> (simulateQ game oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp [StateT.run_pure]
  | query_bind t k ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    rw [bridge t s, bind_map_left, map_bind]
    exact bind_congr fun r => ih r.1 r.2

/-- The outer oracle of a reduction: uniform sampling is forwarded. -/
abbrev outerO {ι : Type} {spec : OracleSpec ι} {S : Type}
    (O : QueryImpl spec (StateT S ProbComp)) : QueryImpl (unifSpec + spec) (StateT S ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT S ProbComp) + O

theorem outerO_lift {ι : Type} {spec : OracleSpec ι} {S : Type}
    (O : QueryImpl spec (StateT S ProbComp)) {α : Type} (oa : ProbComp α) (s : S) :
    (simulateQ (outerO O) (monadLift oa : OracleComp (unifSpec + spec) α)).run s =
      (fun a => (a, s)) <$> oa := by
  have : (monadLift oa : OracleComp (unifSpec + spec) α) = oa.liftComp (unifSpec + spec) := rfl
  rw [this, outerO, QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget]
  simp

theorem id'_lift {ι : Type} {spec : OracleSpec ι} {S : Type}
    (O : QueryImpl spec (StateT S ProbComp)) {α : Type} (oa : ProbComp α) (s : S) :
    (simulateQ (QueryImpl.liftTarget (StateT S ProbComp) (QueryImpl.id' unifSpec) + O)
        (monadLift oa : OracleComp (unifSpec + spec) α)).run s = (fun a => (a, s)) <$> oa :=
  outerO_lift O oa s

end Lens

/-! ## Seeds -/

section Seeds

variable {A : Type}

/-- **Embedding a seed.** Drawing `n` seeds is drawing one seed `s`, drawing `n` more and
overwriting the `i`-th by `s`. -/
theorem genList_set_evalDistEq (d : ProbComp A) :
    ∀ (n i : ℕ) {β : Type} (F : List A → ProbComp β),
      (d >>= fun s => genList d n >>= fun ss => F (ss.set i s)) =ᵈ (genList d n >>= F)
  | 0, i, β, F => by
    simp only [genList, pure_bind, List.set_nil]
    exact EvalDistEq.bind_const _ _
  | k + 1, 0, β, F => by
    simp only [genList, bind_assoc, pure_bind, List.set_cons_zero]
    exact EvalDistEq.bind_right _ fun s => EvalDistEq.bind_const _ _
  | k + 1, i + 1, β, F => by
    simp only [genList, bind_assoc, pure_bind, List.set_cons_succ]
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    exact EvalDistEq.bind_right _ fun x =>
      genList_set_evalDistEq d k i (fun l => F (x :: l))

theorem getElem?_set_self_of_mem_support {d : ProbComp A} {n : ℕ} {ss : List A}
    (hss : ss ∈ support (genList d n)) (i : Fin n) (s : A) : (ss.set i s)[i.val]? = some s := by
  have hlen := (mem_support_genList d n ss hss).1
  simp [hlen, i.isLt]

end Seeds

/-! ## Union bound over instances -/

section Union

variable {α : Type}

theorem prTrue_bind_le_sum {n : ℕ} (oa : ProbComp α) (f : α → ProbComp Bool)
    (g : Fin n → α → ProbComp Bool) (h : ∀ x ∈ support oa, prTrue (f x) ≤ ∑ i, prTrue (g i x)) :
    prTrue (oa >>= f) ≤ ∑ i, prTrue (oa >>= g i) := by
  let : MeasurableSpace α := ⊤
  simp only [prTrue_bind]
  rw [← MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  exact MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support oa _ .of_discrete h)

theorem prTrue_pure_le_sum {n : ℕ} (P : Bool) (Q : Fin n → Bool) (h : P = true → ∃ i, Q i = true) :
    prTrue (pure P) ≤ ∑ i, prTrue (pure (Q i)) := by
  rw [prTrue_pure]
  cases hP : P
  · exact zero_le
  · obtain ⟨i, hi⟩ := h hP
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_univ i))
    rw [prTrue_pure, hi]

end Union

/-! ## Histories of one instance -/

section Proj

variable {n : ℕ} {T A : Type}

/-- The entries of instance `i` of an `n`-instance history, with the instance index dropped. -/
def projQ (i : Fin n) (qs : List ((Fin n × T) × A)) : List (T × A) :=
  qs.filterMap fun e => if e.1.1 = i then some (e.1.2, e.2) else none

/-- The tweaks of instance `i` of an `n`-instance tweak list. -/
def projT (i : Fin n) (ts : List (Fin n × T)) : List T :=
  ts.filterMap fun e => if e.1 = i then some e.2 else none

theorem projQ_append_self (i : Fin n) (qs : List ((Fin n × T) × A)) (t : T) (a : A) :
    projQ i (qs ++ [((i, t), a)]) = projQ i qs ++ [(t, a)] := by
  simp [projQ, List.filterMap_append]

theorem projQ_append_ne {i j : Fin n} (h : j ≠ i) (qs : List ((Fin n × T) × A)) (t : T) (a : A) :
    projQ i (qs ++ [((j, t), a)]) = projQ i qs := by
  simp [projQ, List.filterMap_append, h]

theorem projT_append_self (i : Fin n) (ts : List (Fin n × T)) (t : T) :
    projT i (ts ++ [(i, t)]) = projT i ts ++ [t] := by
  simp [projT, List.filterMap_append]

theorem projT_append_ne {i j : Fin n} (h : j ≠ i) (ts : List (Fin n × T)) (t : T) :
    projT i (ts ++ [(j, t)]) = projT i ts := by
  simp [projT, List.filterMap_append, h]

theorem length_projQ_le (i : Fin n) (qs : List ((Fin n × T) × A)) :
    (projQ i qs).length ≤ qs.length :=
  List.length_filterMap_le _ _

theorem length_projT_le (i : Fin n) (ts : List (Fin n × T)) :
    (projT i ts).length ≤ ts.length :=
  List.length_filterMap_le _ _

theorem mem_projT {i : Fin n} {ts : List (Fin n × T)} {t : T} : t ∈ projT i ts ↔ (i, t) ∈ ts := by
  simp only [projT, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨⟨j, u⟩, h, rfl, rfl⟩
    exact h
  · intro h
    exact ⟨(i, t), h, rfl, rfl⟩

theorem tweakReserved_projQ {i : Fin n} {qs : List ((Fin n × T) × A)} {t : T} :
    TweakReserved Prod.fst (projQ i qs) t ↔ TweakReserved Prod.fst qs (i, t) := by
  simp only [TweakReserved, projQ, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq]
  constructor
  · rintro ⟨_, ⟨⟨⟨j, u⟩, a⟩, h, rfl, rfl⟩, rfl⟩
    exact ⟨_, h, rfl⟩
  · rintro ⟨⟨⟨j, u⟩, a⟩, h, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨_, ⟨_, h, rfl, rfl⟩, rfl⟩

theorem tweakReserved_projT {i : Fin n} {ts : List (Fin n × T)} {t : T} :
    TweakReserved id (projT i ts) t ↔ TweakReserved id ts (i, t) := by
  simp only [TweakReserved, id, exists_eq_right, mem_projT]

theorem tweakFresh_projQ [DecidableEq T] {i : Fin n} {qs : List ((Fin n × T) × A)}
    {ts : List (Fin n × T)} {t : T} :
    TweakFresh Prod.fst (projQ i qs) (projT i ts) t ↔ TweakFresh Prod.fst qs ts (i, t) := by
  simp only [TweakFresh, tweakReserved_projQ, mem_projT]

theorem tweakFresh_projT [DecidableEq T] {i : Fin n} {qs ts : List (Fin n × T)} {t : T} :
    TweakFresh id (projT i qs) (projT i ts) t ↔ TweakFresh id qs ts (i, t) := by
  simp only [TweakFresh, tweakReserved_projT, mem_projT]

theorem tweakReserved_map_fst {Tw : Type} {qs : List (Tw × A)} {t : Tw} :
    TweakReserved id (qs.map Prod.fst) t ↔ TweakReserved Prod.fst qs t := by
  simp [TweakReserved]

theorem tweakFresh_map_fst {Tw : Type} [DecidableEq Tw] {qs : List (Tw × A)} {ts : List Tw}
    {t : Tw} : TweakFresh id (qs.map Prod.fst) ts t ↔ TweakFresh Prod.fst qs ts t := by
  simp only [TweakFresh, tweakReserved_map_fst]

theorem length_projT_map_fst (i : Fin n) :
    ∀ qs : List ((Fin n × T) × A), (projT i (qs.map Prod.fst)).length = (projQ i qs).length
  | [] => rfl
  | e :: qs => by
    have ih := length_projT_map_fst i qs
    by_cases h : e.1.1 = i <;> simpa [projT, projQ, h] using ih

/-- The target of instance `i` at position `j` of the history sits in the instance's own history
at the number of instance-`i` targets before `j`. -/
theorem projQ_getElem? {i : Fin n} {qs : List ((Fin n × T) × A)} {j : ℕ} {t : T} {a : A}
    (h : qs[j]? = some ((i, t), a)) :
    (projQ i qs)[(projT i ((qs.map Prod.fst).take j)).length]? = some (t, a) := by
  obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.1 h
  have hsplit : qs = qs.take j ++ ((i, t), a) :: qs.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j qs, List.drop_eq_getElem_cons hj, he]
  have hq : projQ i qs = projQ i (qs.take j) ++ (t, a) :: projQ i (qs.drop (j + 1)) := by
    conv_lhs => rw [hsplit]
    simp [projQ, List.filterMap_append]
  have hlen : (projT i ((qs.map Prod.fst).take j)).length = (projQ i (qs.take j)).length := by
    rw [← List.map_take, length_projT_map_fst]
  rw [hq, hlen]
  simp

/-- The instance of target `j` of an `n`-instance history. -/
def instAt {Tw : Type} (qs : List ((Fin n × Tw) × A)) (j : ℕ) : Option (Fin n) :=
  (qs[j]?).map fun e => e.1.1

end Proj


/-! ## Instances of the lifted hashes -/

section Lift

variable {ι PkSeed T M Y : Type} [Inhabited Y]

theorem thN_eval_set_ne (th : TweakableHash PkSeed T M Y) {n : ℕ} (ss : List PkSeed) {i j : Fin n}
    (h : j ≠ i) (s : PkSeed) (t : T) (m : M) :
    (thN th n).eval (ss.set i s) (j, t) m = (thN th n).eval ss (j, t) m := by
  simp only [thN, List.getElem?_set_ne (Fin.val_ne_of_ne h.symm)]

theorem collN_eval_set_ne (c : TweakableHashCollection ι PkSeed T Y) {n : ℕ} (k : ι)
    (ss : List PkSeed) {i j : Fin n} (h : j ≠ i) (s : PkSeed) (t : T) (m : c.Msg k) :
    (collN c n).eval k (ss.set i s) (j, t) m = (collN c n).eval k ss (j, t) m := by
  simp only [collN, List.getElem?_set_ne (Fin.val_ne_of_ne h.symm)]

end Lift

/-- The reduction's mirror of the `n`-instance state: the challenge tweaks and the collection
tweaks, in order. -/
abbrev Mirror (n : ℕ) (T : Type) := List (Fin n × T) × List (Fin n × T)

/-! ## SM-DT-TCR -/

section TCR

variable {ι PkSeed T M Y : Type} [DecidableEq T] [DecidableEq M] [DecidableEq Y] [Inhabited Y]

/-- The single-instance SM-TCR problem with the `n`-instance target cap. -/
def tcrWide (p : SM_DT_TCR_Problem ι PkSeed T M Y) (n : ℕ) : SM_DT_TCR_Problem ι PkSeed T M Y :=
  { p with numTargets := n * p.numTargets }

/-- Oracle interface of an SM-TCR adversary. -/
abbrev TcrSpec {Tw : Type} (q : SM_DT_TCR_Problem ι PkSeed Tw M Y) :=
  unifSpec + (SM_DT_TCR_challengeSpec Tw M Y + collectionSpec q.thColl)

variable (p : SM_DT_TCR_Problem ι PkSeed T M Y) (n : ℕ)

/-- `R_i`'s challenge oracle: it applies the `n`-instance acceptance test to its mirror, forwards
an accepted query of instance `i`, and answers one of another instance itself. -/
def tcrSimChal (i : Fin n) (ss : List PkSeed) :
    QueryImpl (SM_DT_TCR_challengeSpec (Fin n × T) M Y)
      (StateT (Mirror n T) (OracleComp (TcrSpec (tcrWide p n)))) := fun q => do
  let st ← get
  if (tcrN p n).numTargets ≤ st.1.length ∨ ¬ TweakFresh id st.1 st.2 q.1 then return none
  else
    set (st.1 ++ [q.1], st.2)
    if q.1.1 = i then
      let r ← ((TcrSpec (tcrWide p n)).query (Sum.inr (Sum.inl (q.1.2, q.2))) :
        OracleComp (TcrSpec (tcrWide p n)) (Option Y))
      return r
    else return some ((thN p.th n).eval ss q.1 q.2)

/-- `R_i`'s collection oracle, in the same way. -/
def tcrSimColl (i : Fin n) (ss : List PkSeed) :
    QueryImpl (collectionSpec (tcrN p n).thColl)
      (StateT (Mirror n T) (OracleComp (TcrSpec (tcrWide p n)))) := fun q => do
  let st ← get
  if TweakReserved id st.1 q.2.1 then return none
  else
    set (st.1, st.2 ++ [q.2.1])
    if q.2.1.1 = i then
      let r ← ((TcrSpec (tcrWide p n)).query (Sum.inr (Sum.inr ⟨q.1, q.2.1.2, q.2.2⟩)) :
        OracleComp (TcrSpec (tcrWide p n)) (Option Y))
      return r
    else return some ((tcrN p n).thColl.eval q.1 ss q.2.1 q.2.2)

/-- `R_i`'s simulation of the `n`-instance oracles. -/
def tcrSim (i : Fin n) (ss : List PkSeed) :
    QueryImpl (TcrSpec (tcrN p n)) (StateT (Mirror n T) (OracleComp (TcrSpec (tcrWide p n)))) :=
  (QueryImpl.ofLift unifSpec (OracleComp (TcrSpec (tcrWide p n)))).liftTarget
      (StateT (Mirror n T) (OracleComp (TcrSpec (tcrWide p n)))) +
    (tcrSimChal p n i ss + tcrSimColl p n i ss)

/-- The mirror of an `n`-instance SM-TCR state. -/
def tcrF (st : SM_DT_TCR_State (Fin n × T) M) : Mirror n T := (st.1.map Prod.fst, st.2)

/-- The instance-`i` part of an `n`-instance SM-TCR state. -/
def tcrG (i : Fin n) (st : SM_DT_TCR_State (Fin n × T) M) : SM_DT_TCR_State T M :=
  (projQ i st.1, projT i st.2)

variable {p n}

theorem tcr_bridge (i : Fin n) (ss : List PkSeed) (s : PkSeed) (hs : (ss.set i s)[i.val]? = some s)
    (q : (TcrSpec (tcrN p n)).Domain) (st : SM_DT_TCR_State (Fin n × T) M) :
    (simulateQ (SM_DT_TCR_oracles (tcrWide p n) s) ((tcrSim p n i ss q).run (tcrF n st))).run
        (tcrG n i st) =
      (fun r => ((r.1, tcrF n r.2), tcrG n i r.2)) <$>
        (SM_DT_TCR_oracles (tcrN p n) (ss.set i s) q).run st := by
  obtain ⟨qs, tws⟩ := st
  rcases q with u | ⟨⟨j, t⟩, m⟩ | ⟨k, ⟨j, t⟩, m⟩
  · simp [tcrSim, SM_DT_TCR_oracles, tcrF, tcrG]
  · by_cases hrej : (tcrN p n).numTargets ≤ qs.length ∨ ¬ TweakFresh Prod.fst qs tws (j, t)
    · simp [tcrSim, tcrSimChal, SM_DT_TCR_oracles, SM_DT_TCR_challengeOracle, tcrF, tcrG, hrej,
        tweakFresh_map_fst]
    · by_cases hj : j = i
      · subst hj
        push Not at hrej
        have hlen1 : (projQ j qs).length < (tcrWide p n).numTargets :=
          lt_of_le_of_lt (length_projQ_le _ _) hrej.1
        have hfresh1 : TweakFresh Prod.fst (projQ j qs) (projT j tws) t :=
          tweakFresh_projQ.2 hrej.2
        simp [tcrSim, tcrSimChal, SM_DT_TCR_oracles, SM_DT_TCR_challengeOracle, tcrF, tcrG, hrej,
          tweakFresh_map_fst, Nat.not_le.mpr hrej.1, Nat.not_le.mpr hlen1, hfresh1,
          projQ_append_self]
        exact (thN_eval p.th n _ j s hs t m).symm
      · simp [tcrSim, tcrSimChal, SM_DT_TCR_oracles, SM_DT_TCR_challengeOracle, tcrF, tcrG, hrej,
          tweakFresh_map_fst, hj]
        exact ⟨(thN_eval_set_ne p.th ss hj s t m).symm, (projQ_append_ne hj qs t m).symm⟩
  · by_cases hres : TweakReserved Prod.fst qs (j, t)
    · simp [tcrSim, tcrSimColl, SM_DT_TCR_oracles, collectionOracle, tcrF, tcrG, hres,
        tweakReserved_map_fst]
    · by_cases hj : j = i
      · subst hj
        have hres1 : ¬ TweakReserved Prod.fst (projQ j qs) t := fun h => hres (tweakReserved_projQ.1 h)
        simp [tcrSim, tcrSimColl, SM_DT_TCR_oracles, collectionOracle, tcrF, tcrG, hres,
          tweakReserved_map_fst, hres1, projT_append_self]
        exact (collN_eval p.thColl n k _ j s hs t m).symm
      · simp [tcrSim, tcrSimColl, SM_DT_TCR_oracles, collectionOracle, tcrF, tcrG, hres,
          tweakReserved_map_fst, hj, projT_append_ne hj]
        exact (collN_eval_set_ne p.thColl k ss hj s t m).symm

variable (p n) in
/-- **The reduction `R_i` for SM-TCR.** It draws `n` seeds, of which it uses all but the `i`-th,
runs `B` against its simulation of the `n`-instance oracles, and puts the challenge seed at
instance `i` for `B`'s second phase. The winning target index `j` becomes the number of
instance-`i` targets before `j`. -/
def tcrRed (i : Fin n) (B : SM_DT_TCR_Adversary (tcrN p n)) :
    SM_DT_TCR_Adversary (tcrWide p n) where
  State := B.State × Mirror n T × List PkSeed
  choose := do
    let ss ← (monadLift (genList p.th.seedGen n) :
      OracleComp (TcrSpec (tcrWide p n)) (List PkSeed))
    let r ← (simulateQ (tcrSim p n i ss) B.choose).run ([], [])
    return (r.1, r.2, ss)
  forge := fun st s => do
    let jm ← B.forge st.1 (st.2.2.set i s)
    return ((projT i (st.2.1.1.take jm.1)).length, jm.2)

/-- The SM-TCR winning condition. -/
def tcrWin {Tw : Type} (th : TweakableHash PkSeed Tw M Y) (pk : PkSeed) (qs : List (Tw × M))
    (j : ℕ) (m : M) : Bool :=
  match qs[j]? with
  | none => false
  | some (t, mj) => decide (m ≠ mj ∧ th.eval pk t m = th.eval pk t mj)

theorem tcr_experiment_eq {Tw : Type} [DecidableEq Tw] {q : SM_DT_TCR_Problem ι PkSeed Tw M Y}
    (A : SM_DT_TCR_Adversary q) :
    SM_DT_TCR_Experiment A = (do
      let pk ← q.th.seedGen
      let r ← (simulateQ (SM_DT_TCR_oracles q pk) A.choose).run ([], [])
      let jm ← A.forge r.1 pk
      pure (tcrWin q.th pk r.2.1 jm.1 jm.2)) := by
  simp only [SM_DT_TCR_Experiment]
  refine bind_congr fun pk => bind_congr fun r => bind_congr fun jm => ?_
  obtain ⟨st, qs, tws⟩ := r
  obtain ⟨j, m⟩ := jm
  simp only [tcrWin]
  cases qs[j]? with
  | none => rfl
  | some e => rfl

theorem tcrRed_choose_run (i : Fin n) (B : SM_DT_TCR_Adversary (tcrN p n)) (s : PkSeed) :
    (simulateQ (SM_DT_TCR_oracles (tcrWide p n) s) (tcrRed p n i B).choose).run ([], []) =
      (genList p.th.seedGen n >>= fun ss =>
        (fun z => ((z.1.1, z.1.2, ss), z.2)) <$>
          (simulateQ (SM_DT_TCR_oracles (tcrWide p n) s)
            ((simulateQ (tcrSim p n i ss) B.choose).run ([], []))).run ([], []) :
        ProbComp ((tcrRed p n i B).State × SM_DT_TCR_State T M)) := by
  simp only [tcrRed, simulateQ_bind, StateT.run_bind]
  rw [show SM_DT_TCR_oracles (tcrWide p n) s = outerO _ from rfl, outerO_lift]
  simp [map_eq_bind_pure_comp]

theorem tcrRed_run (i : Fin n) (B : SM_DT_TCR_Adversary (tcrN p n)) (s : PkSeed)
    (ss : List PkSeed) (hs : (ss.set i s)[i.val]? = some s) :
    (simulateQ (SM_DT_TCR_oracles (tcrWide p n) s)
        ((simulateQ (tcrSim p n i ss) B.choose).run ([], []))).run ([], []) =
      (fun r => ((r.1, tcrF n r.2), tcrG n i r.2)) <$>
        (simulateQ (SM_DT_TCR_oracles (tcrN p n) (ss.set i s)) B.choose).run ([], []) :=
  simulateQ_lens _ _ _ (tcrF n) (tcrG n i) (tcr_bridge i ss s hs) B.choose ([], [])

theorem tcr_point (i : Fin n) (ss : List PkSeed) (s : PkSeed) (hs : (ss.set i s)[i.val]? = some s)
    (qs : List ((Fin n × T) × M)) (j : ℕ) (m : M)
    (h : (decide (instAt qs j = some i) && tcrWin (tcrN p n).th (ss.set i s) qs j m) = true) :
    tcrWin (tcrWide p n).th s (projQ i qs) (projT i ((qs.map Prod.fst).take j)).length m = true := by
  cases hq : qs[j]? with
  | none => simp [instAt, hq] at h
  | some e =>
    obtain ⟨⟨k, t⟩, mj⟩ := e
    simp only [instAt, hq, Option.map_some, Option.some.injEq, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [tcrWin, hq] at h
    simp only [tcrWin, projQ_getElem? hq, decide_eq_true_eq]
    have he := thN_eval p.th n _ k s hs t
    simpa [tcrN, tcrWide, he] using h

/-- One instance's share of the `n`-instance SM-TCR win is at most `R_i`'s advantage. -/
theorem tcrN_inst_le (i : Fin n) (B : SM_DT_TCR_Adversary (tcrN p n)) :
    prTrue (do
      let ss ← genList p.th.seedGen n
      let r ← (simulateQ (SM_DT_TCR_oracles (tcrN p n) ss) B.choose).run ([], [])
      let jm ← B.forge r.1 ss
      pure (decide (instAt r.2.1 jm.1 = some i) && tcrWin (tcrN p n).th ss r.2.1 jm.1 jm.2)) ≤
      SM_DT_TCR_Advantage (tcrRed p n i B) := by
  change _ ≤ prTrue (SM_DT_TCR_Experiment _)
  rw [tcr_experiment_eq]
  refine le_trans (le_of_eq (prTrue_congr
    ((genList_set_evalDistEq p.th.seedGen n i _).symm.evalDist_eq))) ?_
  refine prTrue_bind_mono _ _ _ fun s _ => ?_
  rw [tcrRed_choose_run]
  simp only [bind_assoc]
  refine prTrue_bind_mono _ _ _ fun ss hss => ?_
  rw [tcrRed_run i B s ss (getElem?_set_self_of_mem_support hss i s)]
  simp only [bind_map_left, Functor.map_map]
  refine prTrue_bind_mono _ _ _ fun r _ => ?_
  simp only [tcrRed, bind_assoc, pure_bind]
  refine prTrue_bind_mono _ _ _ fun jm _ => ?_
  rw [prTrue_pure, prTrue_pure]
  cases hb : (decide (instAt r.2.1 jm.1 = some i) &&
      tcrWin (tcrN p n).th (ss.set i s) r.2.1 jm.1 jm.2)
  · simp
  · have h := tcr_point i ss s (getElem?_set_self_of_mem_support hss i s) r.2.1 jm.1 jm.2 hb
    change tcrWin (tcrWide p n).th s (tcrG n i r.2).1
      (projT i ((tcrF n r.2).1.take jm.1)).length jm.2 = true at h
    rw [h]

/-- **`n`-instance SM-TCR from single-instance SM-TCR.** An `n`-instance adversary's advantage is
at most the sum over instances `i` of `R_i`'s advantage against the single-instance problem with
the `n`-instance target cap. -/
theorem tcrN_le_sum (B : SM_DT_TCR_Adversary (tcrN p n)) :
    SM_DT_TCR_Advantage B ≤ ∑ i : Fin n, SM_DT_TCR_Advantage (tcrRed p n i B) := by
  calc SM_DT_TCR_Advantage B = prTrue (do
        let ss ← genList p.th.seedGen n
        let r ← (simulateQ (SM_DT_TCR_oracles (tcrN p n) ss) B.choose).run ([], [])
        let jm ← B.forge r.1 ss
        pure (tcrWin (tcrN p n).th ss r.2.1 jm.1 jm.2)) := by
        change prTrue (SM_DT_TCR_Experiment B) = _
        rw [tcr_experiment_eq]
        rfl
    _ ≤ ∑ i : Fin n, prTrue (do
        let ss ← genList p.th.seedGen n
        let r ← (simulateQ (SM_DT_TCR_oracles (tcrN p n) ss) B.choose).run ([], [])
        let jm ← B.forge r.1 ss
        pure (decide (instAt r.2.1 jm.1 = some i) && tcrWin (tcrN p n).th ss r.2.1 jm.1 jm.2)) :=
        prTrue_bind_le_sum _ _ _ fun ss _ => prTrue_bind_le_sum _ _ _ fun r _ =>
          prTrue_bind_le_sum _ _ _ fun jm _ => prTrue_pure_le_sum _ _ fun hw => by
            cases hq : r.2.1[jm.1]? with
            | none => simp [tcrWin, hq] at hw
            | some e => exact ⟨e.1.1, by simp [instAt, hq, hw]⟩
    _ ≤ ∑ i : Fin n, SM_DT_TCR_Advantage (tcrRed p n i B) :=
        Finset.sum_le_sum fun i _ => tcrN_inst_le i B

/-- The same bound as `n` times the largest single-instance advantage. -/
theorem tcrN_le_mul (B : SM_DT_TCR_Adversary (tcrN p n)) (ε : ℝ≥0∞)
    (hε : ∀ i, SM_DT_TCR_Advantage (tcrRed p n i B) ≤ ε) :
    SM_DT_TCR_Advantage B ≤ n * ε :=
  (tcrN_le_sum B).trans <| (Finset.sum_le_sum fun i _ => hε i).trans (by simp)

end TCR

section PRE

variable {ι PkSeed T M M' Y : Type} [DecidableEq T] [DecidableEq Y] [Inhabited Y] [SampleableType M']

/-- The single-instance SM-PRE problem with the `n`-instance target cap. -/
def preWide (p : SM_DT_PRE_Problem ι PkSeed T M M' Y) (n : ℕ) : SM_DT_PRE_Problem ι PkSeed T M M' Y :=
  { p with numTargets := n * p.numTargets }

/-- Oracle interface of an SM-PRE adversary. -/
abbrev PreSpec {Tw : Type} (q : SM_DT_PRE_Problem ι PkSeed Tw M M' Y) :=
  unifSpec + (SM_DT_PRE_challengeSpec Tw Y + collectionSpec q.thColl)

variable (p : SM_DT_PRE_Problem ι PkSeed T M M' Y) (n : ℕ)

/-- `R_i`'s challenge oracle: it applies the `n`-instance acceptance test to its mirror, forwards
an accepted query of instance `i`, and answers one of another instance itself, drawing the hidden
message. -/
noncomputable def preSimChal (i : Fin n) (ss : List PkSeed) :
    QueryImpl (SM_DT_PRE_challengeSpec (Fin n × T) Y)
      (StateT (Mirror n T) (OracleComp (PreSpec (preWide p n)))) := fun q => do
  let st ← get
  if (preN p n).numTargets ≤ st.1.length ∨ ¬ TweakFresh id st.1 st.2 q then return none
  else if q.1 = i then
    set (st.1 ++ [q], st.2)
    let r ← ((PreSpec (preWide p n)).query (Sum.inr (Sum.inl q.2)) :
      OracleComp (PreSpec (preWide p n)) (Option Y))
    return r
  else
    let x ← (monadLift ($ᵗ M' : ProbComp M') : OracleComp (PreSpec (preWide p n)) M')
    set (st.1 ++ [q], st.2)
    return some ((thN p.th n).eval ss q (p.emb x))

/-- `R_i`'s collection oracle, in the same way. -/
def preSimColl (i : Fin n) (ss : List PkSeed) :
    QueryImpl (collectionSpec (preN p n).thColl)
      (StateT (Mirror n T) (OracleComp (PreSpec (preWide p n)))) := fun q => do
  let st ← get
  if TweakReserved id st.1 q.2.1 then return none
  else
    set (st.1, st.2 ++ [q.2.1])
    if q.2.1.1 = i then
      let r ← ((PreSpec (preWide p n)).query (Sum.inr (Sum.inr ⟨q.1, q.2.1.2, q.2.2⟩)) :
        OracleComp (PreSpec (preWide p n)) (Option Y))
      return r
    else return some ((preN p n).thColl.eval q.1 ss q.2.1 q.2.2)

/-- `R_i`'s simulation of the `n`-instance oracles. -/
noncomputable def preSim (i : Fin n) (ss : List PkSeed) :
    QueryImpl (PreSpec (preN p n)) (StateT (Mirror n T) (OracleComp (PreSpec (preWide p n)))) :=
  (QueryImpl.ofLift unifSpec (OracleComp (PreSpec (preWide p n)))).liftTarget
      (StateT (Mirror n T) (OracleComp (PreSpec (preWide p n)))) +
    (preSimChal p n i ss + preSimColl p n i ss)

/-- The mirror of an `n`-instance SM-PRE state. -/
def preF (st : SM_DT_PRE_State (Fin n × T) M') : Mirror n T := (st.1.map Prod.fst, st.2)

/-- The instance-`i` part of an `n`-instance SM-PRE state. -/
def preG (i : Fin n) (st : SM_DT_PRE_State (Fin n × T) M') : SM_DT_PRE_State T M' :=
  (projQ i st.1, projT i st.2)

variable {p n}

theorem pre_bridge (i : Fin n) (ss : List PkSeed) (s : PkSeed) (hs : (ss.set i s)[i.val]? = some s)
    (q : (PreSpec (preN p n)).Domain) (st : SM_DT_PRE_State (Fin n × T) M') :
    (simulateQ (SM_DT_PRE_oracles (preWide p n) s) ((preSim p n i ss q).run (preF n st))).run
        (preG n i st) =
      (fun r => ((r.1, preF n r.2), preG n i r.2)) <$>
        (SM_DT_PRE_oracles (preN p n) (ss.set i s) q).run st := by
  obtain ⟨qs, tws⟩ := st
  rcases q with u | ⟨j, t⟩ | ⟨k, ⟨j, t⟩, m⟩
  · simp [preSim, SM_DT_PRE_oracles, preF, preG]
  · by_cases hrej : (preN p n).numTargets ≤ qs.length ∨ ¬ TweakFresh Prod.fst qs tws (j, t)
    · simp [preSim, preSimChal, SM_DT_PRE_oracles, SM_DT_PRE_challengeOracle, preF, preG, hrej,
        tweakFresh_map_fst]
    · by_cases hj : j = i
      · subst hj
        push Not at hrej
        have hlen1 : (projQ j qs).length < (preWide p n).numTargets :=
          lt_of_le_of_lt (length_projQ_le _ _) hrej.1
        have hfresh1 : TweakFresh Prod.fst (projQ j qs) (projT j tws) t :=
          tweakFresh_projQ.2 hrej.2
        simp [preSim, preSimChal, SM_DT_PRE_oracles, SM_DT_PRE_challengeOracle, preF, preG, hrej,
          tweakFresh_map_fst, Nat.not_le.mpr hrej.1, Nat.not_le.mpr hlen1, hfresh1,
          projQ_append_self]
        congr 1
        funext x
        rw [show (preN p n).th.eval (ss.set j s) (j, t) _ = _ from thN_eval p.th n _ j s hs t _]
        rfl
      · simp [preSim, preSimChal, SM_DT_PRE_oracles, SM_DT_PRE_challengeOracle, preF, preG, hrej,
          tweakFresh_map_fst, hj, id'_lift, Functor.map_map, projQ_append_ne hj]
        congr 1
        funext x
        rw [show (preN p n).th.eval (ss.set i s) (j, t) _ = _ from thN_eval_set_ne p.th ss hj s t _]
        rfl
  · by_cases hres : TweakReserved Prod.fst qs (j, t)
    · simp [preSim, preSimColl, SM_DT_PRE_oracles, collectionOracle, preF, preG, hres,
        tweakReserved_map_fst]
    · by_cases hj : j = i
      · subst hj
        have hres1 : ¬ TweakReserved Prod.fst (projQ j qs) t := fun h => hres (tweakReserved_projQ.1 h)
        simp [preSim, preSimColl, SM_DT_PRE_oracles, collectionOracle, preF, preG, hres,
          tweakReserved_map_fst, hres1, projT_append_self]
        exact (collN_eval p.thColl n k _ j s hs t m).symm
      · simp [preSim, preSimColl, SM_DT_PRE_oracles, collectionOracle, preF, preG, hres,
          tweakReserved_map_fst, hj, projT_append_ne hj]
        exact (collN_eval_set_ne p.thColl k ss hj s t m).symm

variable (p n) in
/-- **The reduction `R_i` for SM-PRE.** It draws `n` seeds, of which it uses all but the `i`-th,
runs `B` against its simulation of the `n`-instance oracles, and puts the challenge seed at
instance `i` for `B`'s second phase. The winning target index `j` becomes the number of
instance-`i` targets before `j`. -/
noncomputable def preRed (i : Fin n) (B : SM_DT_PRE_Adversary (preN p n)) :
    SM_DT_PRE_Adversary (preWide p n) where
  State := B.State × Mirror n T × List PkSeed
  choose := do
    let ss ← (monadLift (genList p.th.seedGen n) :
      OracleComp (PreSpec (preWide p n)) (List PkSeed))
    let r ← (simulateQ (preSim p n i ss) B.choose).run ([], [])
    return (r.1, r.2, ss)
  invert := fun st s => do
    let jm ← B.invert st.1 (st.2.2.set i s)
    return ((projT i (st.2.1.1.take jm.1)).length, jm.2)

/-- The SM-PRE winning condition. -/
def preWin {Tw : Type} (th : TweakableHash PkSeed Tw M Y) (emb : M' → M) (pk : PkSeed)
    (qs : List (Tw × M')) (j : ℕ) (m : M') : Bool :=
  match qs[j]? with
  | none => false
  | some (t, x) => decide (th.eval pk t (emb m) = th.eval pk t (emb x))

theorem pre_experiment_eq {Tw : Type} [DecidableEq Tw] {q : SM_DT_PRE_Problem ι PkSeed Tw M M' Y}
    (A : SM_DT_PRE_Adversary q) :
    SM_DT_PRE_Experiment A = (do
      let pk ← q.th.seedGen
      let r ← (simulateQ (SM_DT_PRE_oracles q pk) A.choose).run ([], [])
      let jm ← A.invert r.1 pk
      pure (preWin q.th q.emb pk r.2.1 jm.1 jm.2)) := by
  simp only [SM_DT_PRE_Experiment]
  refine bind_congr fun pk => bind_congr fun r => bind_congr fun jm => ?_
  obtain ⟨st, qs, tws⟩ := r
  obtain ⟨j, m⟩ := jm
  simp only [preWin]
  cases qs[j]? with
  | none => rfl
  | some e => rfl

theorem preRed_choose_run (i : Fin n) (B : SM_DT_PRE_Adversary (preN p n)) (s : PkSeed) :
    (simulateQ (SM_DT_PRE_oracles (preWide p n) s) (preRed p n i B).choose).run ([], []) =
      (genList p.th.seedGen n >>= fun ss =>
        (fun z => ((z.1.1, z.1.2, ss), z.2)) <$>
          (simulateQ (SM_DT_PRE_oracles (preWide p n) s)
            ((simulateQ (preSim p n i ss) B.choose).run ([], []))).run ([], []) :
        ProbComp ((preRed p n i B).State × SM_DT_PRE_State T M')) := by
  simp only [preRed, simulateQ_bind, StateT.run_bind]
  rw [show SM_DT_PRE_oracles (preWide p n) s = outerO _ from rfl, outerO_lift]
  simp [map_eq_bind_pure_comp]

theorem preRed_run (i : Fin n) (B : SM_DT_PRE_Adversary (preN p n)) (s : PkSeed)
    (ss : List PkSeed) (hs : (ss.set i s)[i.val]? = some s) :
    (simulateQ (SM_DT_PRE_oracles (preWide p n) s)
        ((simulateQ (preSim p n i ss) B.choose).run ([], []))).run ([], []) =
      (fun r => ((r.1, preF n r.2), preG n i r.2)) <$>
        (simulateQ (SM_DT_PRE_oracles (preN p n) (ss.set i s)) B.choose).run ([], []) :=
  simulateQ_lens _ _ _ (preF n) (preG n i) (pre_bridge i ss s hs) B.choose ([], [])

theorem pre_point (i : Fin n) (ss : List PkSeed) (s : PkSeed) (hs : (ss.set i s)[i.val]? = some s)
    (qs : List ((Fin n × T) × M')) (j : ℕ) (m : M')
    (h : (decide (instAt qs j = some i) && preWin (preN p n).th p.emb (ss.set i s) qs j m) = true) :
    preWin (preWide p n).th p.emb s (projQ i qs) (projT i ((qs.map Prod.fst).take j)).length m = true := by
  cases hq : qs[j]? with
  | none => simp [instAt, hq] at h
  | some e =>
    obtain ⟨⟨k, t⟩, x⟩ := e
    simp only [instAt, hq, Option.map_some, Option.some.injEq, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [preWin, hq] at h
    simp only [preWin, projQ_getElem? hq, decide_eq_true_eq]
    have he := thN_eval p.th n _ k s hs t
    simpa [preN, preWide, he] using h

/-- One instance's share of the `n`-instance SM-PRE win is at most `R_i`'s advantage. -/
theorem preN_inst_le (i : Fin n) (B : SM_DT_PRE_Adversary (preN p n)) :
    prTrue (do
      let ss ← genList p.th.seedGen n
      let r ← (simulateQ (SM_DT_PRE_oracles (preN p n) ss) B.choose).run ([], [])
      let jm ← B.invert r.1 ss
      pure (decide (instAt r.2.1 jm.1 = some i) && preWin (preN p n).th p.emb ss r.2.1 jm.1 jm.2)) ≤
      SM_DT_PRE_Advantage (preRed p n i B) := by
  change _ ≤ prTrue (SM_DT_PRE_Experiment _)
  rw [pre_experiment_eq]
  refine le_trans (le_of_eq (prTrue_congr
    ((genList_set_evalDistEq p.th.seedGen n i _).symm.evalDist_eq))) ?_
  refine prTrue_bind_mono _ _ _ fun s _ => ?_
  rw [preRed_choose_run]
  simp only [bind_assoc]
  refine prTrue_bind_mono _ _ _ fun ss hss => ?_
  rw [preRed_run i B s ss (getElem?_set_self_of_mem_support hss i s)]
  simp only [bind_map_left, Functor.map_map]
  refine prTrue_bind_mono _ _ _ fun r _ => ?_
  simp only [preRed, bind_assoc, pure_bind]
  refine prTrue_bind_mono _ _ _ fun jm _ => ?_
  rw [prTrue_pure, prTrue_pure]
  cases hb : (decide (instAt r.2.1 jm.1 = some i) &&
      preWin (preN p n).th p.emb (ss.set i s) r.2.1 jm.1 jm.2)
  · simp
  · have h := pre_point i ss s (getElem?_set_self_of_mem_support hss i s) r.2.1 jm.1 jm.2 hb
    change preWin (preWide p n).th (preWide p n).emb s (preG n i r.2).1
      (projT i ((preF n r.2).1.take jm.1)).length jm.2 = true at h
    rw [h]

/-- **`n`-instance SM-PRE from single-instance SM-PRE.** An `n`-instance adversary's advantage is
at most the sum over instances `i` of `R_i`'s advantage against the single-instance problem with
the `n`-instance target cap. -/
theorem preN_le_sum (B : SM_DT_PRE_Adversary (preN p n)) :
    SM_DT_PRE_Advantage B ≤ ∑ i : Fin n, SM_DT_PRE_Advantage (preRed p n i B) := by
  calc SM_DT_PRE_Advantage B = prTrue (do
        let ss ← genList p.th.seedGen n
        let r ← (simulateQ (SM_DT_PRE_oracles (preN p n) ss) B.choose).run ([], [])
        let jm ← B.invert r.1 ss
        pure (preWin (preN p n).th p.emb ss r.2.1 jm.1 jm.2)) := by
        change prTrue (SM_DT_PRE_Experiment B) = _
        rw [pre_experiment_eq]
        rfl
    _ ≤ ∑ i : Fin n, prTrue (do
        let ss ← genList p.th.seedGen n
        let r ← (simulateQ (SM_DT_PRE_oracles (preN p n) ss) B.choose).run ([], [])
        let jm ← B.invert r.1 ss
        pure (decide (instAt r.2.1 jm.1 = some i) && preWin (preN p n).th p.emb ss r.2.1 jm.1 jm.2)) :=
        prTrue_bind_le_sum _ _ _ fun ss _ => prTrue_bind_le_sum _ _ _ fun r _ =>
          prTrue_bind_le_sum _ _ _ fun jm _ => prTrue_pure_le_sum _ _ fun hw => by
            cases hq : r.2.1[jm.1]? with
            | none => simp [preWin, hq] at hw
            | some e => exact ⟨e.1.1, by simp [instAt, hq, hw]⟩
    _ ≤ ∑ i : Fin n, SM_DT_PRE_Advantage (preRed p n i B) :=
        Finset.sum_le_sum fun i _ => preN_inst_le i B

/-- The same bound as `n` times the largest single-instance advantage. -/
theorem preN_le_mul (B : SM_DT_PRE_Adversary (preN p n)) (ε : ℝ≥0∞)
    (hε : ∀ i, SM_DT_PRE_Advantage (preRed p n i B) ≤ ε) :
    SM_DT_PRE_Advantage B ≤ n * ε :=
  (preN_le_sum B).trans <| (Finset.sum_le_sum fun i _ => hε i).trans (by simp)

end PRE

/-! ## SM-DT-UD: a hybrid over instances -/

section UD

variable {ι PkSeed T M M' Y : Type} [DecidableEq T] [Inhabited Y]

/-- The single-instance SM-UD problem with the `n`-instance target cap. -/
def udWide (p : SM_DT_UD_Problem ι PkSeed T M M' Y) (n : ℕ) : SM_DT_UD_Problem ι PkSeed T M M' Y :=
  { p with numTargets := n * p.numTargets }

/-- Oracle interface of an SM-UD adversary. -/
abbrev UdSpec {Tw : Type} (q : SM_DT_UD_Problem ι PkSeed Tw M M' Y) :=
  unifSpec + (SM_DT_UD_challengeSpec Tw Y + collectionSpec q.thColl)

/-- The world of instance `j` in hybrid `k`: the first `k` instances are ideal, the rest real. -/
def hybWorld {n : ℕ} (k : ℕ) (j : Fin n) : SM_DT_UD_World := if j.val < k then .ideal else .real

/-- The worlds `R_k` plays when its own challenge oracle is in world `w`. -/
def embWorld {n : ℕ} (k : Fin n) (w : SM_DT_UD_World) (j : Fin n) : SM_DT_UD_World :=
  if j = k then w else hybWorld k.val j

theorem embWorld_real {n : ℕ} (k : Fin n) : embWorld k .real = hybWorld k.val := by
  funext j
  by_cases h : j = k
  · subst h
    simp [embWorld, hybWorld]
  · simp [embWorld, h]

theorem embWorld_ideal {n : ℕ} (k : Fin n) : embWorld k .ideal = hybWorld (k.val + 1) := by
  funext j
  by_cases h : j = k
  · subst h
    simp [embWorld, hybWorld]
  · have : j.val ≠ k.val := Fin.val_ne_of_ne h
    simp only [embWorld, h, hybWorld, ite_false]
    by_cases hj : j.val < k.val
    · simp [hj, show j.val < k.val + 1 by omega]
    · simp [hj, show ¬ j.val < k.val + 1 by omega]

variable (p : SM_DT_UD_Problem ι PkSeed T M M' Y) (n : ℕ)

/-- The `n`-instance SM-UD challenge oracle with a world per instance. -/
noncomputable def udHybChal (wf : Fin n → SM_DT_UD_World) (ss : List PkSeed) :
    QueryImpl (SM_DT_UD_challengeSpec (Fin n × T) Y)
      (StateT (SM_DT_UD_State (Fin n × T)) ProbComp) :=
  fun q => SM_DT_UD_challengeOracle (wf q.1) (udN p n) ss q

/-- The `n`-instance SM-UD oracles with a world per instance. -/
noncomputable def udHybOracles (wf : Fin n → SM_DT_UD_World) (ss : List PkSeed) :
    QueryImpl (UdSpec (udN p n)) (StateT (SM_DT_UD_State (Fin n × T)) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (SM_DT_UD_State (Fin n × T)) ProbComp) +
    (udHybChal p n wf ss + collectionOracle (Q := Fin n × T) id (udN p n).thColl ss)

/-- The `n`-instance SM-UD experiment with a world per instance. -/
noncomputable def udHyb (wf : Fin n → SM_DT_UD_World) (B : SM_DT_UD_Adversary (udN p n)) :
    ProbComp Bool :=
  genList p.th.seedGen n >>= fun ss =>
    (simulateQ (udHybOracles p n wf ss) B.pick).run ([], []) >>= fun r => B.distinguish r.1 ss

/-- With one world for all instances, the hybrid is the `n`-instance experiment. -/
theorem udHyb_const (w : SM_DT_UD_World) (B : SM_DT_UD_Adversary (udN p n)) :
    udHyb p n (fun _ => w) B = SM_DT_UD_Experiment w B := rfl

/-- `R_k`'s challenge oracle: it forwards an accepted query of instance `k`, and answers one of
another instance itself, ideally below `k` and really above. -/
noncomputable def udSimChal (k : Fin n) (ss : List PkSeed) :
    QueryImpl (SM_DT_UD_challengeSpec (Fin n × T) Y)
      (StateT (Mirror n T) (OracleComp (UdSpec (udWide p n)))) := fun q => do
  let st ← get
  if (udN p n).numTargets ≤ st.1.length ∨ ¬ TweakFresh id st.1 st.2 q then return none
  else if q.1 = k then
    set (st.1 ++ [q], st.2)
    let r ← ((UdSpec (udWide p n)).query (Sum.inr (Sum.inl q.2)) :
      OracleComp (UdSpec (udWide p n)) (Option Y))
    return r
  else
    let y ← (monadLift (SM_DT_UD_response (hybWorld k.val q.1) (udN p n) ss q) :
      OracleComp (UdSpec (udWide p n)) Y)
    set (st.1 ++ [q], st.2)
    return some y

/-- `R_k`'s collection oracle. -/
def udSimColl (k : Fin n) (ss : List PkSeed) :
    QueryImpl (collectionSpec (udN p n).thColl)
      (StateT (Mirror n T) (OracleComp (UdSpec (udWide p n)))) := fun q => do
  let st ← get
  if TweakReserved id st.1 q.2.1 then return none
  else
    set (st.1, st.2 ++ [q.2.1])
    if q.2.1.1 = k then
      let r ← ((UdSpec (udWide p n)).query (Sum.inr (Sum.inr ⟨q.1, q.2.1.2, q.2.2⟩)) :
        OracleComp (UdSpec (udWide p n)) (Option Y))
      return r
    else return some ((udN p n).thColl.eval q.1 ss q.2.1 q.2.2)

/-- `R_k`'s simulation of the `n`-instance oracles. -/
noncomputable def udSim (k : Fin n) (ss : List PkSeed) :
    QueryImpl (UdSpec (udN p n)) (StateT (Mirror n T) (OracleComp (UdSpec (udWide p n)))) :=
  (QueryImpl.ofLift unifSpec (OracleComp (UdSpec (udWide p n)))).liftTarget
      (StateT (Mirror n T) (OracleComp (UdSpec (udWide p n)))) +
    (udSimChal p n k ss + udSimColl p n k ss)

/-- The instance-`k` part of an `n`-instance SM-UD state. -/
def udG (k : Fin n) (st : SM_DT_UD_State (Fin n × T)) : SM_DT_UD_State T :=
  (projT k st.1, projT k st.2)

variable {p n}

theorem ud_response_self (w : SM_DT_UD_World) (ss : List PkSeed) (k : Fin n) (s : PkSeed)
    (hs : (ss.set k s)[k.val]? = some s) (t : T) :
    SM_DT_UD_response w (udN p n) (ss.set k s) (k, t) = SM_DT_UD_response w (udWide p n) s t := by
  cases w with
  | real =>
    simp only [SM_DT_UD_response]
    congr 1
    funext x
    rw [show (udN p n).th.eval (ss.set k s) (k, t) _ = _ from thN_eval p.th n _ k s hs t _]
    rfl
  | ideal => rfl

theorem ud_response_ne (w : SM_DT_UD_World) (ss : List PkSeed) {j k : Fin n} (h : j ≠ k)
    (s : PkSeed) (t : T) :
    SM_DT_UD_response w (udN p n) (ss.set k s) (j, t) = SM_DT_UD_response w (udN p n) ss (j, t) := by
  cases w with
  | real =>
    simp only [SM_DT_UD_response]
    congr 1
    funext x
    rw [show (udN p n).th.eval (ss.set k s) (j, t) _ = _ from thN_eval_set_ne p.th ss h s t _]
    rfl
  | ideal => rfl

theorem ud_bridge (w : SM_DT_UD_World) (k : Fin n) (ss : List PkSeed) (s : PkSeed)
    (hs : (ss.set k s)[k.val]? = some s)
    (q : (UdSpec (udN p n)).Domain) (st : SM_DT_UD_State (Fin n × T)) :
    (simulateQ (SM_DT_UD_oracles w (udWide p n) s) ((udSim p n k ss q).run (id st))).run
        (udG n k st) =
      (fun r => ((r.1, id r.2), udG n k r.2)) <$>
        (udHybOracles p n (embWorld k w) (ss.set k s) q).run st := by
  obtain ⟨qs, tws⟩ := st
  rcases q with u | ⟨j, t⟩ | ⟨i, ⟨j, t⟩, m⟩
  · simp [udSim, SM_DT_UD_oracles, udHybOracles, udG]
  · by_cases hrej : (udN p n).numTargets ≤ qs.length ∨ ¬ TweakFresh id qs tws (j, t)
    · simp [udSim, udSimChal, SM_DT_UD_oracles, udHybOracles, udHybChal,
        SM_DT_UD_challengeOracle, udG, hrej]
    · by_cases hj : j = k
      · subst hj
        push Not at hrej
        have hlen1 : (projT j qs).length < (udWide p n).numTargets :=
          lt_of_le_of_lt (length_projT_le _ _) hrej.1
        have hfresh1 : TweakFresh id (projT j qs) (projT j tws) t :=
          tweakFresh_projT.2 hrej.2
        simp [udSim, udSimChal, SM_DT_UD_oracles, udHybOracles, udHybChal,
          SM_DT_UD_challengeOracle, udG, hrej, Nat.not_le.mpr hrej.1, Nat.not_le.mpr hlen1,
          hfresh1, projT_append_self, embWorld, ud_response_self w ss j s hs t]
      · simp [udSim, udSimChal, SM_DT_UD_oracles, udHybOracles, udHybChal,
          SM_DT_UD_challengeOracle, udG, hrej, hj, embWorld, id'_lift, Functor.map_map,
          projT_append_ne hj, ud_response_ne _ ss hj s t]
  · by_cases hres : TweakReserved id qs (j, t)
    · simp [udSim, udSimColl, SM_DT_UD_oracles, udHybOracles, collectionOracle, udG, hres]
    · by_cases hj : j = k
      · subst hj
        have hres1 : ¬ TweakReserved id (projT j qs) t := fun h => hres (tweakReserved_projT.1 h)
        simp [udSim, udSimColl, SM_DT_UD_oracles, udHybOracles, collectionOracle, udG, hres,
          hres1, projT_append_self]
        exact (collN_eval p.thColl n i _ j s hs t m).symm
      · simp [udSim, udSimColl, SM_DT_UD_oracles, udHybOracles, collectionOracle, udG, hres,
          hj, projT_append_ne hj]
        exact (collN_eval_set_ne p.thColl i ss hj s t m).symm

variable (p n) in
/-- **The reduction `R_k` for SM-UD.** It draws `n` seeds, of which it uses all but the `k`-th,
and runs `B` against its simulation of hybrid `k` (instances below `k` ideal, above real) with its
own challenge oracle at instance `k`. In the real world this is hybrid `k`, in the ideal world
hybrid `k + 1`. -/
noncomputable def udRed (k : Fin n) (B : SM_DT_UD_Adversary (udN p n)) :
    SM_DT_UD_Adversary (udWide p n) where
  State := B.State × List PkSeed
  pick := do
    let ss ← (monadLift (genList p.th.seedGen n) :
      OracleComp (UdSpec (udWide p n)) (List PkSeed))
    let r ← (simulateQ (udSim p n k ss) B.pick).run ([], [])
    return (r.1, ss)
  distinguish := fun st s => B.distinguish st.1 (st.2.set k s)

theorem udRed_pick_run (w : SM_DT_UD_World) (k : Fin n) (B : SM_DT_UD_Adversary (udN p n))
    (s : PkSeed) :
    (simulateQ (SM_DT_UD_oracles w (udWide p n) s) (udRed p n k B).pick).run ([], []) =
      (genList p.th.seedGen n >>= fun ss =>
        (fun z => ((z.1.1, ss), z.2)) <$>
          (simulateQ (SM_DT_UD_oracles w (udWide p n) s)
            ((simulateQ (udSim p n k ss) B.pick).run ([], []))).run ([], []) :
        ProbComp ((udRed p n k B).State × SM_DT_UD_State T)) := by
  simp only [udRed, simulateQ_bind, StateT.run_bind]
  rw [show SM_DT_UD_oracles w (udWide p n) s = outerO _ from rfl, outerO_lift]
  simp [map_eq_bind_pure_comp]

theorem udRed_run (w : SM_DT_UD_World) (k : Fin n) (B : SM_DT_UD_Adversary (udN p n))
    (s : PkSeed) (ss : List PkSeed) (hs : (ss.set k s)[k.val]? = some s) :
    (simulateQ (SM_DT_UD_oracles w (udWide p n) s)
        ((simulateQ (udSim p n k ss) B.pick).run ([], []))).run ([], []) =
      (fun r => ((r.1, id r.2), udG n k r.2)) <$>
        (simulateQ (udHybOracles p n (embWorld k w) (ss.set k s)) B.pick).run ([], []) :=
  simulateQ_lens _ _ _ id (udG n k) (ud_bridge w k ss s hs) B.pick ([], [])

/-- `R_k` in world `w` plays the hybrid `embWorld k w`. -/
theorem udRed_experiment (w : SM_DT_UD_World) (k : Fin n) (B : SM_DT_UD_Adversary (udN p n)) :
    SM_DT_UD_Experiment w (udRed p n k B) =ᵈ udHyb p n (embWorld k w) B := by
  calc SM_DT_UD_Experiment w (udRed p n k B)
      = (p.th.seedGen >>= fun s =>
          (simulateQ (SM_DT_UD_oracles w (udWide p n) s) (udRed p n k B).pick).run ([], []) >>=
            fun r => B.distinguish r.1.1 (r.1.2.set k s)) := rfl
    _ =ᵈ (p.th.seedGen >>= fun s => genList p.th.seedGen n >>= fun ss =>
          (fun ss' => (simulateQ (udHybOracles p n (embWorld k w) ss') B.pick).run ([], []) >>=
            fun r => B.distinguish r.1 ss') (ss.set k s)) := by
        refine EvalDistEq.bind_right _ fun s => ?_
        rw [udRed_pick_run]
        simp only [bind_assoc]
        refine OracleComp.EvalDistEq.bind_congr_of_support _ fun ss hss => ?_
        rw [udRed_run w k B s ss (getElem?_set_self_of_mem_support hss k s)]
        simp only [bind_map_left, Functor.map_map]
        exact EvalDistEq.rfl
    _ =ᵈ udHyb p n (embWorld k w) B :=
        genList_set_evalDistEq p.th.seedGen n k (fun ss' =>
          (simulateQ (udHybOracles p n (embWorld k w) ss') B.pick).run ([], []) >>=
            fun r => B.distinguish r.1 ss')

/-- **`n`-instance SM-UD from single-instance SM-UD, by a hybrid over instances.** Hybrid `k`
answers instances below `k` ideally and the rest really; hybrid `0` is the real `n`-instance
world and hybrid `n` the ideal one. `R_k` in the real world is hybrid `k` and in the ideal world
hybrid `k + 1`, so the `n`-instance advantage is at most the sum of the `R_k`'s advantages
against the single-instance problem with the `n`-instance target cap. -/
theorem udN_le_sum (B : SM_DT_UD_Adversary (udN p n)) :
    SM_DT_UD_Advantage B ≤ ∑ k : Fin n, SM_DT_UD_Advantage (udRed p n k B) := by
  have hR : ∀ k : Fin n, SM_DT_UD_Advantage (udRed p n k B) =
      𝒟[udHyb p n (hybWorld k.val) B].boolDist 𝒟[udHyb p n (hybWorld (k.val + 1)) B] := by
    intro k
    rw [SM_DT_UD_Advantage, (udRed_experiment .real k B).evalDist_eq,
      (udRed_experiment .ideal k B).evalDist_eq, embWorld_real, embWorld_ideal]
  have h0 : hybWorld (n := n) 0 = fun _ => .real := by
    funext j
    simp [hybWorld]
  have hn : hybWorld (n := n) n = fun _ => .ideal := by
    funext j
    simp [hybWorld, j.isLt]
  calc SM_DT_UD_Advantage B
      = 𝒟[udHyb p n (hybWorld 0) B].boolDist 𝒟[udHyb p n (hybWorld n) B] := by
        rw [h0, hn, udHyb_const, udHyb_const]
        rfl
    _ ≤ ∑ k ∈ Finset.range n,
          𝒟[udHyb p n (hybWorld k) B].boolDist 𝒟[udHyb p n (hybWorld (k + 1)) B] :=
        MeasureTheory.Measure.boolDist_le_sum_range (fun k => 𝒟[udHyb p n (hybWorld k) B]) n
    _ = ∑ k : Fin n,
          𝒟[udHyb p n (hybWorld k.val) B].boolDist 𝒟[udHyb p n (hybWorld (k.val + 1)) B] :=
        (Fin.sum_univ_eq_sum_range
          (fun k => 𝒟[udHyb p n (hybWorld k) B].boolDist 𝒟[udHyb p n (hybWorld (k + 1)) B]) n).symm
    _ = ∑ k : Fin n, SM_DT_UD_Advantage (udRed p n k B) :=
        Finset.sum_congr rfl fun k _ => (hR k).symm

/-- The same bound as `n` times the largest single-instance advantage. -/
theorem udN_le_mul (B : SM_DT_UD_Adversary (udN p n)) (ε : ℝ≥0∞)
    (hε : ∀ k, SM_DT_UD_Advantage (udRed p n k B) ≤ ε) :
    SM_DT_UD_Advantage B ≤ n * ε :=
  (udN_le_sum B).trans <| (Finset.sum_le_sum fun k _ => hε k).trans (by simp)

end UD

end Hybrid

end MultiUser

end Reduction

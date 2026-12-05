import Reduction.MultiUserHybrid

/-!
# `n`-instance SM-DT-OpenPRE from single-instance SM-DT-OpenPRE

The OpenPRE game (`TweakableHash.SM_DT_OpenPRE_SourceFinalValidity`) has a different shape from
the other three: the adversary commits a list of target tweaks, the challenger keeps its first
`numTargets` entries and draws the target inputs itself, a sticky bit records validity, and after
the seed reveal the adversary may open targets. `R_i` (`openRed`):

* in `pick`, draws `n` seeds, answers the collection queries of the other instances itself and
  forwards those of instance `i`; it commits the instance-`i` tweaks of the kept prefix;
* in `find`, draws the other instances' inputs itself, merges the images in the order of the
  kept prefix, forwards openings of instance-`i` targets and answers the others itself.

The proof uses

* `genList_merge` — drawing a list in order is drawing the instance-`i` entries and the others
  and merging them;
* `simulateQ_lens'` — a stateless simulation; for `pick` the single-instance state is the
  projection `openG` of the `n`-instance one, whose validity bit is recomputed from the projected
  lists (the `n`-instance bit is not a function of the projection);
* `valid_proj` — validity of the `n`-instance monitor implies validity of the projected one;
* `localIdx_inj` — the local index is injective on instance-`i` positions, so a target that `B`
  did not open is one that `R_i` did not open.

The statement is the same as for the other problems: `openPreN_le_sum`. The truncation to the
cap is harmless: the instance-`i` part of the kept prefix has at most `n · numTargets` entries, so
the single-instance game with that cap keeps all of them.
-/

open OracleComp OracleSpec ENNReal TweakableHash

namespace Reduction

namespace MultiUser

namespace Hybrid

set_option linter.unusedSectionVars false

/-! ## Stateless two-layer simulation -/

section Lens

variable {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {σ τ : Type}

/-- `simulateQ_lens` for a reduction without state of its own. -/
theorem simulateQ_lens' (red : QueryImpl spec₁ (OracleComp spec₂))
    (impl : QueryImpl spec₂ (StateT τ ProbComp)) (game : QueryImpl spec₁ (StateT σ ProbComp))
    (g : σ → τ)
    (bridge : ∀ (q : spec₁.Domain) (s : σ),
      (simulateQ impl (red q)).run (g s) = (fun r => (r.1, g r.2)) <$> (game q).run s)
    {α : Type} (oa : OracleComp spec₁ α) (s : σ) :
    (simulateQ impl (simulateQ red oa)).run (g s) =
      (fun r => (r.1, g r.2)) <$> (simulateQ game oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp [StateT.run_pure]
  | query_bind t k ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    rw [bridge t s, bind_map_left, map_bind]
    exact bind_congr fun r => ih r.1 r.2

end Lens

/-! ## Merging two lists along a list of tags -/

section Merge

variable {α : Type}

/-- Merge `a` and `b` along `tags`: a `true` tag takes the next entry of `a`, a `false` tag the
next entry of `b`. -/
def merge : List Bool → List α → List α → List α
  | [], _, _ => []
  | true :: ts, a :: as, bs => a :: merge ts as bs
  | true :: _, [], _ => []
  | false :: ts, as, b :: bs => b :: merge ts as bs
  | false :: _, _, [] => []

/-- **Merging draws.** Drawing a list in order is drawing the `true`-tagged entries and the
`false`-tagged ones independently and merging them. -/
theorem genList_merge {A : Type} (d : ProbComp A) :
    ∀ (tags : List Bool) {β : Type} (F : List A → ProbComp β),
      (genList d tags.length >>= F) =ᵈ
        (genList d (tags.count true) >>= fun a => genList d (tags.count false) >>= fun b =>
          F (merge tags a b))
  | [], β, F => by
    simp only [List.length_nil, List.count_nil, genList, pure_bind, merge]
    exact EvalDistEq.rfl
  | true :: ts, β, F => by
    have h1 : (true :: ts).count true = ts.count true + 1 := by simp
    have h2 : (true :: ts).count false = ts.count false := by simp
    rw [h1, h2, List.length_cons]
    simp only [genList_succ, bind_assoc, pure_bind, merge]
    exact EvalDistEq.bind_right _ fun x => genList_merge d ts (fun l => F (x :: l))
  | false :: ts, β, F => by
    have h1 : (false :: ts).count true = ts.count true := by simp
    have h2 : (false :: ts).count false = ts.count false + 1 := by simp
    rw [h1, h2, List.length_cons]
    simp only [genList_succ, bind_assoc, pure_bind, merge]
    refine (EvalDistEq.bind_right _ fun y => genList_merge d ts (fun l => F (y :: l))).trans ?_
    exact EvalDistEq.bind_bind_swap _ _ _

theorem length_merge :
    ∀ (tags : List Bool) (a b : List α), a.length = tags.count true →
      b.length = tags.count false → (merge tags a b).length = tags.length
  | [], _, _, _, _ => rfl
  | true :: ts, [], _, ha, _ => by simp at ha
  | true :: ts, x :: a, b, ha, hb => by
    simp only [merge, List.length_cons]
    rw [length_merge ts a b (by simpa using ha) (by simpa using hb)]
  | false :: ts, _, [], _, hb => by simp at hb
  | false :: ts, a, y :: b, ha, hb => by
    simp only [merge, List.length_cons]
    rw [length_merge ts a b (by simpa using ha) (by simpa using hb)]

theorem merge_getElem?_false :
    ∀ (tags : List Bool) (a b : List α), a.length = tags.count true →
      b.length = tags.count false → ∀ j, tags[j]? = some false →
        (merge tags a b)[j]? = b[(tags.take j).count false]?
  | [], _, _, _, _, j, h => by simp at h
  | true :: ts, [], _, ha, _, _, _ => by simp at ha
  | true :: ts, x :: a, b, ha, hb, 0, h => by simp at h
  | true :: ts, x :: a, b, ha, hb, j + 1, h => by
    simp only [merge, List.getElem?_cons_succ, List.take_succ_cons, List.count_cons]
    simp only [List.getElem?_cons_succ] at h
    rw [merge_getElem?_false ts a b (by simpa using ha) (by simpa using hb) j h]
    simp
  | false :: ts, _, [], _, hb, _, _ => by simp at hb
  | false :: ts, a, y :: b, ha, hb, 0, h => by simp [merge]
  | false :: ts, a, y :: b, ha, hb, j + 1, h => by
    simp only [merge, List.getElem?_cons_succ, List.take_succ_cons, List.count_cons]
    simp only [List.getElem?_cons_succ] at h
    rw [merge_getElem?_false ts a b (by simpa using ha) (by simpa using hb) j h]
    simp

end Merge

/-! ## Instance-`i` bookkeeping on the kept prefix -/

section Kept

variable {n : ℕ} {T A : Type}

/-- The tags of a tweak list: whether an entry belongs to instance `i`. -/
def tagsOf (i : Fin n) (kept : List (Fin n × T)) : List Bool := kept.map fun e => decide (e.1 = i)

/-- The position of target `j` among the instance-`i` targets. -/
def localIdx (i : Fin n) (kept : List (Fin n × T)) (j : ℕ) : ℕ := (projT i (kept.take j)).length

theorem length_projT_eq_count (i : Fin n) :
    ∀ kept : List (Fin n × T), (projT i kept).length = (tagsOf i kept).count true
  | [] => rfl
  | e :: kept => by
    have ih := length_projT_eq_count i kept
    by_cases h : e.1 = i <;> simp_all [projT, tagsOf]

theorem localIdx_eq_count (i : Fin n) (kept : List (Fin n × T)) (j : ℕ) :
    localIdx i kept j = ((tagsOf i kept).take j).count true := by
  rw [localIdx, length_projT_eq_count, tagsOf, tagsOf, List.map_take]

theorem projQ_zip_merge (i : Fin n) :
    ∀ (kept : List (Fin n × T)) (a b : List A), a.length = (tagsOf i kept).count true →
      b.length = (tagsOf i kept).count false →
      projQ i (kept.zip (merge (tagsOf i kept) a b)) = (projT i kept).zip a
  | [], _, _, _, _ => by simp [projQ, projT, merge, tagsOf]
  | e :: kept, a, b, ha, hb => by
    by_cases h : e.1 = i
    · rcases a with _ | ⟨x, a⟩
      · simp [tagsOf, h] at ha
      · have := projQ_zip_merge i kept a b (by simpa [tagsOf, h] using ha)
          (by simpa [tagsOf, h] using hb)
        simp only [tagsOf, List.map_cons, h, decide_true] at this ⊢
        simp only [merge, List.zip_cons_cons]
        simp [projQ, projT, h] at this ⊢
        exact this
    · rcases b with _ | ⟨y, b⟩
      · simp [tagsOf, h] at hb
      · have := projQ_zip_merge i kept a b (by simpa [tagsOf, h] using ha)
          (by simpa [tagsOf, h] using hb)
        simp only [tagsOf, List.map_cons, h, decide_false] at this ⊢
        simp only [merge, List.zip_cons_cons]
        simp [projQ, projT, h] at this ⊢
        exact this

/-- The local index is strictly monotone on instance-`i` positions. -/
theorem localIdx_lt (i : Fin n) (kept : List (Fin n × T)) {a b : ℕ} (hab : a < b)
    {e : Fin n × T} (ha : kept[a]? = some e) (he : e.1 = i) :
    localIdx i kept a < localIdx i kept b := by
  have h1 : localIdx i kept (a + 1) = localIdx i kept a + 1 := by
    simp [localIdx, List.take_add_one, ha, projT, List.filterMap_append, he]
  have h2 : localIdx i kept (a + 1) ≤ localIdx i kept b := by
    unfold localIdx projT
    refine List.Sublist.length_le (List.Sublist.filterMap _ ?_)
    have : kept.take (a + 1) = (kept.take b).take (a + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [this]
    exact List.take_sublist _ _
  omega

/-- **The local index is injective on instance-`i` positions.** -/
theorem localIdx_inj (i : Fin n) (kept : List (Fin n × T)) {a b : ℕ} {e e' : Fin n × T}
    (ha : kept[a]? = some e) (he : e.1 = i) (hb : kept[b]? = some e') (he' : e'.1 = i)
    (h : localIdx i kept a = localIdx i kept b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (Nat.ne_of_lt (localIdx_lt i kept hab ha he))
  · exact hab
  · exact absurd h.symm (Nat.ne_of_lt (localIdx_lt i kept hab hb he'))

theorem map_projT_projQ (i : Fin n) (qs : List ((Fin n × T) × A)) :
    (projQ i qs).map Prod.fst = projT i (qs.map Prod.fst) := by
  induction qs with
  | nil => rfl
  | cons e qs ih =>
    by_cases h : e.1.1 = i <;> simp_all [projQ, projT]

theorem nodup_projT (i : Fin n) : ∀ {ts : List (Fin n × T)}, ts.Nodup → (projT i ts).Nodup
  | [], _ => List.nodup_nil
  | e :: ts, h => by
    rw [List.nodup_cons] at h
    by_cases he : e.1 = i
    · have : projT i (e :: ts) = e.2 :: projT i ts := by simp [projT, he]
      rw [this, List.nodup_cons]
      refine ⟨fun hm => h.1 ?_, nodup_projT i h.2⟩
      have := mem_projT.1 hm
      rwa [← he] at this
    · have : projT i (e :: ts) = projT i ts := by simp [projT, he]
      rw [this]
      exact nodup_projT i h.2

end Kept

/-! ## The validity monitor -/

section Monitor

open SourceFinalValidity

variable {n : ℕ} {T A : Type} [DecidableEq T]

/-- Record a list of targets. -/
def recordAll {Q Tw : Type} [DecidableEq Tw] (N : ℕ) (tweakOf : Q → Tw) (st : State Q Tw)
    (es : List Q) : State Q Tw :=
  es.foldl (fun st e => st.recordTarget N tweakOf e) st

theorem recordAll_challenges {Q Tw : Type} [DecidableEq Tw] (N : ℕ) (tweakOf : Q → Tw) :
    ∀ (st : State Q Tw) (es : List Q), (recordAll N tweakOf st es).challenges = st.challenges ++ es
  | st, [] => by simp [recordAll]
  | st, e :: es => by
    simp only [recordAll, List.foldl_cons]
    rw [← recordAll, recordAll_challenges]
    simp [State.recordTarget]

theorem recordAll_collectionTweaks {Q Tw : Type} [DecidableEq Tw] (N : ℕ) (tweakOf : Q → Tw) :
    ∀ (st : State Q Tw) (es : List Q),
      (recordAll N tweakOf st es).collectionTweaks = st.collectionTweaks
  | st, [] => by simp [recordAll]
  | st, e :: es => by
    simp only [recordAll, List.foldl_cons]
    rw [← recordAll, recordAll_collectionTweaks]
    simp [State.recordTarget]

theorem invariant_recordAll {Q Tw : Type} [DecidableEq Tw] (N : ℕ) (tweakOf : Q → Tw) :
    ∀ (st : State Q Tw) (es : List Q), Invariant N tweakOf st →
      Invariant N tweakOf (recordAll N tweakOf st es)
  | st, [], h => h
  | st, e :: es, h => by
    simp only [recordAll, List.foldl_cons]
    rw [← recordAll]
    exact invariant_recordAll N tweakOf _ es (h.recordTarget N tweakOf st e)

/-- The instance-`i` part of an `n`-instance monitor state, with its validity bit recomputed
from the projected lists. -/
def openG (N : ℕ) (i : Fin n) (st : State ((Fin n × T) × A) (Fin n × T)) : State (T × A) T :=
  ⟨projQ i st.challenges, projT i st.collectionTweaks,
    validBool N Prod.fst (⟨projQ i st.challenges, projT i st.collectionTweaks, true⟩ :
      State (T × A) T)⟩

theorem openG_challenges_nil (N : ℕ) (i : Fin n) {st : State ((Fin n × T) × A) (Fin n × T)}
    (h : st.challenges = []) : (openG N i st).challenges = [] := by
  simp [openG, h, projQ]

theorem openG_invariant (N : ℕ) (i : Fin n) (st : State ((Fin n × T) × A) (Fin n × T)) :
    Invariant N Prod.fst (openG N i st) := rfl

theorem openG_initial (N : ℕ) (i : Fin n) :
    openG N i (.initial : State ((Fin n × T) × A) (Fin n × T)) = .initial := by
  simp [openG, State.initial, validBool, projQ, projT]

theorem openG_recordCollection_self (N : ℕ) (i : Fin n)
    (st : State ((Fin n × T) × A) (Fin n × T)) (t : T) :
    openG N i (st.recordCollection Prod.fst (i, t)) =
      (openG N i st).recordCollection Prod.fst t := by
  have h := (openG_invariant N i st).recordCollection N Prod.fst _ t
  have e : ∀ s₁ s₂ : State (T × A) T, s₁.challenges = s₂.challenges →
      s₁.collectionTweaks = s₂.collectionTweaks → s₁.valid = s₂.valid → s₁ = s₂ := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h1 h2 h3
    simp_all
  refine e _ _ (by simp [openG, State.recordCollection])
    (by simp [openG, State.recordCollection, projT_append_self]) ?_
  rw [h]
  simp only [openG, State.recordCollection, validBool, projT_append_self]
  congr 1

theorem openG_recordCollection_ne (N : ℕ) {i j : Fin n} (hj : j ≠ i)
    (st : State ((Fin n × T) × A) (Fin n × T)) (t : T) :
    openG N i (st.recordCollection Prod.fst (j, t)) = openG N i st := by
  simp [openG, State.recordCollection, projT_append_ne hj]

/-- **Validity projects.** -/
theorem valid_proj (N : ℕ) (i : Fin n) {st : State ((Fin n × T) × A) (Fin n × T)}
    {st' : State (T × A) T} (h : Valid N Prod.fst st)
    (hc : st'.challenges = projQ i st.challenges)
    (ht : st'.collectionTweaks = projT i st.collectionTweaks) : Valid N Prod.fst st' := by
  obtain ⟨chN, ctN, v⟩ := st
  obtain ⟨ch1, ct1, v1⟩ := st'
  simp only at hc ht
  subst hc ht
  obtain ⟨hlen, hnd, hdis⟩ := h
  refine ⟨(length_projQ_le i chN).trans hlen, ?_, ?_⟩
  · simp only
    rw [map_projT_projQ]
    exact nodup_projT i hnd
  · simp only
    rw [map_projT_projQ]
    intro t h1 h2
    exact hdis (mem_projT.1 h1) (mem_projT.1 h2)

end Monitor

/-! ## The reduction -/

section OpenPRE

open SM_DT_OpenPRE_SourceFinalValidity

variable {ι PkSeed T M Y : Type} [DecidableEq T] [DecidableEq Y] [Inhabited M] [Inhabited Y]

/-- The single-instance OpenPRE problem with the `n`-instance target cap. -/
def openWide (p : Problem ι PkSeed T M Y) (n : ℕ) : Problem ι PkSeed T M Y :=
  { p with numTargets := n * p.numTargets }

/-- Oracle interface of an OpenPRE adversary's commitment phase. -/
abbrev PickSpec {Tw : Type} (q : Problem ι PkSeed Tw M Y) :=
  unifSpec + SourceFinalValidity.collectionSpec q.thColl

/-- Oracle interface of an OpenPRE adversary's inversion phase. -/
abbrev FindSpec (M : Type) := unifSpec + openSpec M

/-- The OpenPRE winning condition, on the final monitor state. -/
def openWin {Tw : Type} (th : TweakableHash PkSeed Tw M Y) (pk : PkSeed)
    (gs : SourceFinalValidity.State (Tw × M) Tw) (j : ℕ) (m : M) (opened : List ℕ) : Bool :=
  match gs.challenges[j]? with
  | none => false
  | some (t, x) => gs.valid && decide (j ∉ opened) && decide (th.eval pk t m = th.eval pk t x)

theorem initializeTargets_run {Tw : Type} [DecidableEq Tw] (q : Problem ι PkSeed Tw M Y)
    (pk : PkSeed) :
    ∀ (ts : List Tw) (st : SourceFinalValidity.State (Tw × M) Tw),
      (initializeTargets q pk ts).run st =
        (genList q.inputGen ts.length >>= fun xs =>
          pure (List.zipWith (q.th.eval pk) ts xs, recordAll q.numTargets Prod.fst st (ts.zip xs)) :
          ProbComp (List Y × SourceFinalValidity.State (Tw × M) Tw))
  | [], st => by simp [initializeTargets, genList, recordAll]
  | t :: ts, st => by
    simp only [initializeTargets, StateT.run_bind, List.length_cons, genList_succ, bind_assoc]
    simp [initializeTargets_run q pk ts, recordAll]

/-- The OpenPRE experiment with the target draws made explicit, ending in an event `E` of the
seed, the final monitor state, the output and the openings. -/
noncomputable def openBody {Tw : Type} [DecidableEq Tw] (q : Problem ι PkSeed Tw M Y)
    (A : Adversary q)
    (E : PkSeed → SourceFinalValidity.State (Tw × M) Tw → ℕ → M → List ℕ → Bool) :
    ProbComp Bool :=
  q.th.seedGen >>= fun pk =>
    (simulateQ (pickOracles q pk) A.pick).run .initial >>= fun z =>
      genList q.inputGen (z.1.2.take q.numTargets).length >>= fun xs =>
        (simulateQ (findOracles
            (recordAll q.numTargets Prod.fst z.2 ((z.1.2.take q.numTargets).zip xs)).challenges)
          (A.find z.1.1 pk (List.zipWith (q.th.eval pk) (z.1.2.take q.numTargets) xs))).run []
          >>= fun f => pure (E pk
            (recordAll q.numTargets Prod.fst z.2 ((z.1.2.take q.numTargets).zip xs))
            f.1.1 f.1.2 f.2)

theorem open_experiment_eq {Tw : Type} [DecidableEq Tw] {q : Problem ι PkSeed Tw M Y}
    (A : Adversary q) :
    experiment A = openBody q A (fun pk gs j m op => openWin q.th pk gs j m op) := by
  simp only [experiment, openBody]
  refine bind_congr fun pk => bind_congr fun z => ?_
  obtain ⟨⟨st, tws⟩, sp⟩ := z
  simp only [initializeTargets_run, bind_assoc, pure_bind]
  refine bind_congr fun xs => bind_congr fun f => ?_
  obtain ⟨⟨j, m⟩, op⟩ := f
  simp only [openWin]
  cases (recordAll q.numTargets Prod.fst sp ((tws.take q.numTargets).zip xs)).challenges[j]? with
  | none => rfl
  | some e => rfl

/-- `R_i`'s inversion-phase oracles: openings of instance-`i` targets are forwarded at their
local index, the others answered from `R_i`'s own draws `bs`. -/
def openFindOpen {n : ℕ} (i : Fin n) (kept : List (Fin n × T)) (bs : List M) :
    QueryImpl (openSpec M) (OracleComp (FindSpec M)) := fun j =>
  match kept[j]? with
  | some e => if e.1 = i then
      ((FindSpec M).query (Sum.inr (localIdx i kept j)) : OracleComp (FindSpec M) M)
    else pure ((bs[((tagsOf i kept).take j).count false]?).getD default)
  | none => pure default

/-- `R_i`'s inversion-phase oracles. -/
def openFindSim {n : ℕ} (i : Fin n) (kept : List (Fin n × T)) (bs : List M) :
    QueryImpl (FindSpec M) (OracleComp (FindSpec M)) :=
  QueryImpl.ofLift unifSpec (OracleComp (FindSpec M)) + openFindOpen i kept bs

/-- What `R_i`'s opening oracle records, in terms of `B`'s openings. -/
def openedProj {n : ℕ} (i : Fin n) (kept : List (Fin n × T)) (opened : List ℕ) : List ℕ :=
  opened.filterMap fun j => match kept[j]? with
    | some e => if e.1 = i then some (localIdx i kept j) else none
    | none => none

variable (p : Problem ι PkSeed T M Y) (n : ℕ)

/-- `R_i`'s commitment-phase oracles: collection queries of instance `i` are forwarded, the others
answered at `R_i`'s own seeds. -/
def openPickColl (i : Fin n) (ss : List PkSeed) :
    QueryImpl (SourceFinalValidity.collectionSpec (openPreN p n).thColl)
      (OracleComp (PickSpec (openWide p n))) := fun q =>
  if q.2.1.1 = i then
    ((PickSpec (openWide p n)).query (Sum.inr ⟨q.1, q.2.1.2, q.2.2⟩) :
      OracleComp (PickSpec (openWide p n)) Y)
  else pure ((openPreN p n).thColl.eval q.1 ss q.2.1 q.2.2)

/-- `R_i`'s commitment-phase oracles. -/
def openPickSim (i : Fin n) (ss : List PkSeed) :
    QueryImpl (PickSpec (openPreN p n)) (OracleComp (PickSpec (openWide p n))) :=
  QueryImpl.ofLift unifSpec (OracleComp (PickSpec (openWide p n))) + openPickColl p n i ss

/-- The images of the other instances' targets, at `R_i`'s own seeds. -/
def otherImgs (i : Fin n) (ss : List PkSeed) : List (Fin n × T) → List M → List Y
  | [], _ => []
  | e :: es, bs => if e.1 = i then otherImgs i ss es bs else
      match bs with
      | b :: bs => (thN p.th n).eval ss e b :: otherImgs i ss es bs
      | [] => []

/-- **The reduction `R_i` for SM-DT-OpenPRE.** -/
noncomputable def openRed (i : Fin n) (B : Adversary (openPreN p n)) :
    Adversary (openWide p n) where
  State := B.State × List PkSeed × List (Fin n × T)
  pick := do
    let ss ← (monadLift (genList p.th.seedGen n) :
      OracleComp (PickSpec (openWide p n)) (List PkSeed))
    let r ← simulateQ (openPickSim p n i ss) B.pick
    return ((r.1, ss, r.2.take (n * p.numTargets)), projT i (r.2.take (n * p.numTargets)))
  find := fun st s ys => do
    let bs ← (monadLift (genList p.inputGen ((tagsOf i st.2.2).count false)) :
      OracleComp (FindSpec M) (List M))
    let r ← simulateQ (openFindSim i st.2.2 bs)
      (B.find st.1 (st.2.1.set i s)
        (merge (tagsOf i st.2.2) ys (otherImgs p n i st.2.1 st.2.2 bs)))
    return (localIdx i st.2.2 r.1, r.2)

variable {p n}

theorem open_pick_bridge (i : Fin n) (ss : List PkSeed) (s : PkSeed)
    (hs : (ss.set i s)[i.val]? = some s) (q : (PickSpec (openPreN p n)).Domain)
    (st : SourceFinalValidity.State ((Fin n × T) × M) (Fin n × T)) :
    (simulateQ (pickOracles (openWide p n) s) (openPickSim p n i ss q)).run
        (openG (n * p.numTargets) i st) =
      (fun r => (r.1, openG (n * p.numTargets) i r.2)) <$>
        (pickOracles (openPreN p n) (ss.set i s) q).run st := by
  rcases q with u | ⟨k, ⟨j, t⟩, m⟩
  · simp only [openPickSim, pickOracles, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply]
    exact id'_lift _ (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) _
  · by_cases hj : j = i
    · subst hj
      simp [openPickSim, openPickColl, pickOracles, SourceFinalValidity.collectionOracle,
        openG_recordCollection_self]
      exact (collN_eval p.thColl n k _ j s hs t m).symm
    · simp [openPickSim, openPickColl, pickOracles, SourceFinalValidity.collectionOracle, hj,
        openG_recordCollection_ne _ hj]
      exact (collN_eval_set_ne p.thColl k ss hj s t m).symm

theorem pickOracles_lift {Tw : Type} [DecidableEq Tw] (q : Problem ι PkSeed Tw M Y) (pk : PkSeed)
    {α : Type} (oa : ProbComp α) (st : SourceFinalValidity.State (Tw × M) Tw) :
    (simulateQ (pickOracles q pk) (monadLift oa : OracleComp (PickSpec q) α)).run st =
      (fun a => (a, st)) <$> oa :=
  outerO_lift _ oa st

theorem findOracles_lift {Tw : Type} (targets : List (Tw × M)) {α : Type} (oa : ProbComp α)
    (op : List ℕ) :
    (simulateQ (findOracles targets) (monadLift oa : OracleComp (FindSpec M) α)).run op =
      (fun a => (a, op)) <$> oa :=
  outerO_lift _ oa op

/-- `B`'s commitment phase never records a target. -/
theorem pick_challenges {Tw : Type} [DecidableEq Tw] (q : Problem ι PkSeed Tw M Y) (pk : PkSeed)
    (A : Adversary q) :
    ∀ z ∈ support ((simulateQ (pickOracles q pk) A.pick).run .initial), z.2.challenges = [] := by
  refine OracleComp.simulateQ_run_preservesInv _
    (fun st : SourceFinalValidity.State (Tw × M) Tw => st.challenges = []) ?_ A.pick
    SourceFinalValidity.State.initial rfl
  refine (SourceFinalValidity.preservesInv_privateRandomness _).add ?_
  intro qq st hst z hz
  rw [SourceFinalValidity.collectionOracle_run, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  simpa [SourceFinalValidity.State.recordCollection] using hst

theorem pick_invariant {Tw : Type} [DecidableEq Tw] (q : Problem ι PkSeed Tw M Y) (pk : PkSeed)
    (A : Adversary q) :
    ∀ z ∈ support ((simulateQ (pickOracles q pk) A.pick).run .initial),
      SourceFinalValidity.Invariant q.numTargets Prod.fst z.2 :=
  OracleComp.simulateQ_run_preservesInv _ _ (pickOracles_preservesInv q pk) A.pick .initial
    (SourceFinalValidity.invariant_initial _ _)

theorem openRed_pick_run (i : Fin n) (B : Adversary (openPreN p n)) (s : PkSeed) :
    (simulateQ (pickOracles (openWide p n) s) (openRed p n i B).pick).run .initial =
      (genList p.th.seedGen n >>= fun ss =>
        (fun w => (((w.1.1, ss, w.1.2.take (n * p.numTargets)),
            projT i (w.1.2.take (n * p.numTargets))), w.2)) <$>
          (simulateQ (pickOracles (openWide p n) s)
            (simulateQ (openPickSim p n i ss) B.pick)).run .initial :
        ProbComp (((openRed p n i B).State × List T) × SourceFinalValidity.State (T × M) T)) := by
  simp only [openRed, simulateQ_bind, StateT.run_bind, pickOracles_lift]
  simp [map_eq_bind_pure_comp]

theorem open_pick_run (i : Fin n) (B : Adversary (openPreN p n)) (s : PkSeed) (ss : List PkSeed)
    (hs : (ss.set i s)[i.val]? = some s) :
    (simulateQ (pickOracles (openWide p n) s) (simulateQ (openPickSim p n i ss) B.pick)).run
        .initial =
      (fun r => (r.1, openG (n * p.numTargets) i r.2)) <$>
        (simulateQ (pickOracles (openPreN p n) (ss.set i s)) B.pick).run .initial := by
  rw [← openG_initial (n * p.numTargets) i]
  exact simulateQ_lens' _ _ _ (openG (n * p.numTargets) i) (open_pick_bridge i ss s hs) B.pick _

theorem zip_merge_getElem? (i : Fin n) {kept : List (Fin n × T)} {a b : List M}
    (ha : a.length = (tagsOf i kept).count true) (hb : b.length = (tagsOf i kept).count false)
    {j : ℕ} {e : Fin n × T} (hk : kept[j]? = some e) :
    ∃ x, (kept.zip (merge (tagsOf i kept) a b))[j]? = some (e, x) := by
  have hlen := length_merge (tagsOf i kept) a b ha hb
  have hj : j < kept.length := (List.getElem?_eq_some_iff.1 hk).1
  have hj' : j < (merge (tagsOf i kept) a b).length := by
    rw [hlen]
    simpa [tagsOf] using hj
  exact ⟨_, List.getElem?_zip_eq_some.2 ⟨hk, List.getElem?_eq_getElem hj'⟩⟩

theorem map_fst_zip_merge (i : Fin n) {kept : List (Fin n × T)} {a b : List M}
    (ha : a.length = (tagsOf i kept).count true) (hb : b.length = (tagsOf i kept).count false) :
    (kept.zip (merge (tagsOf i kept) a b)).map Prod.fst = kept :=
  List.map_fst_zip (by rw [length_merge _ a b ha hb]; simp [tagsOf])

theorem open_find_bridge (i : Fin n) (kept : List (Fin n × T)) (a b : List M)
    (ha : a.length = (tagsOf i kept).count true) (hb : b.length = (tagsOf i kept).count false)
    (q : (FindSpec M).Domain) (op : List ℕ) :
    (simulateQ (findOracles ((projT i kept).zip a)) (openFindSim i kept b q)).run
        (openedProj i kept op) =
      (fun r => (r.1, openedProj i kept r.2)) <$>
        (findOracles (kept.zip (merge (tagsOf i kept) a b)) q).run op := by
  rcases q with u | j
  · simp only [openFindSim, findOracles, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply]
    exact id'_lift _ (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) _
  · have hproj : (projT i kept).zip a = projQ i (kept.zip (merge (tagsOf i kept) a b)) :=
      (projQ_zip_merge i kept a b ha hb).symm
    cases hk : kept[j]? with
    | none =>
      have hz : (kept.zip (merge (tagsOf i kept) a b))[j]? = none := by
        rw [List.getElem?_eq_none_iff] at hk ⊢
        simp only [List.length_zip]
        omega
      simp [openFindSim, openFindOpen, findOracles, openOracle, hk, hz, openedProj]
    | some e =>
      obtain ⟨x, hx⟩ := zip_merge_getElem? i ha hb hk
      by_cases he : e.1 = i
      · obtain ⟨k, t⟩ := e
        simp only at he
        subst k
        have h1 := projQ_getElem? hx
        rw [map_fst_zip_merge i ha hb, ← hproj] at h1
        simp [openFindSim, openFindOpen, findOracles, openOracle, hk, hx, openedProj, localIdx,
          h1]
      · have hm := merge_getElem?_false (tagsOf i kept) a b ha hb j
          (by simp [tagsOf, hk, he])
        have hxm : (merge (tagsOf i kept) a b)[j]? = some x :=
          (List.getElem?_zip_eq_some.1 hx).2
        rw [hxm] at hm
        simp [openFindSim, openFindOpen, findOracles, openOracle, hk, hx, openedProj, he,
          ← hm]

theorem open_find_run (i : Fin n) (kept : List (Fin n × T)) (a b : List M)
    (ha : a.length = (tagsOf i kept).count true) (hb : b.length = (tagsOf i kept).count false)
    {α : Type} (oa : OracleComp (FindSpec M) α) :
    (simulateQ (findOracles ((projT i kept).zip a)) (simulateQ (openFindSim i kept b) oa)).run [] =
      (fun r => (r.1, openedProj i kept r.2)) <$>
        (simulateQ (findOracles (kept.zip (merge (tagsOf i kept) a b))) oa).run [] :=
  simulateQ_lens' _ _ _ (openedProj i kept) (open_find_bridge i kept a b ha hb) oa []

theorem imgs_merge (i : Fin n) (ss : List PkSeed) (s : PkSeed)
    (hs : (ss.set i s)[i.val]? = some s) :
    ∀ (kept : List (Fin n × T)) (a b : List M), a.length = (tagsOf i kept).count true →
      b.length = (tagsOf i kept).count false →
      merge (tagsOf i kept) (List.zipWith ((openWide p n).th.eval s) (projT i kept) a)
          (otherImgs p n i ss kept b) =
        List.zipWith ((openPreN p n).th.eval (ss.set i s)) kept (merge (tagsOf i kept) a b)
  | [], _, _, _, _ => by simp [merge, tagsOf, projT, otherImgs]
  | e :: kept, a, b, ha, hb => by
    obtain ⟨k, t⟩ := e
    by_cases h : k = i
    · subst k
      rcases a with _ | ⟨x, a⟩
      · simp [tagsOf] at ha
      · have ih := imgs_merge i ss s hs kept a b (by simpa [tagsOf] using ha)
          (by simpa [tagsOf] using hb)
        have hp : projT i ((i, t) :: kept) = t :: projT i kept := by simp [projT]
        simp only [tagsOf, List.map_cons, decide_true] at ih ⊢
        rw [hp]
        simp only [List.zipWith_cons_cons, otherImgs, merge, ↓reduceIte, ih]
        congr 1
        exact (thN_eval p.th n _ i s hs t x).symm
    · rcases b with _ | ⟨y, b⟩
      · simp [tagsOf, h] at hb
      · have ih := imgs_merge i ss s hs kept a b (by simpa [tagsOf, h] using ha)
          (by simpa [tagsOf, h] using hb)
        have hp : projT i ((k, t) :: kept) = projT i kept := by simp [projT, h]
        simp only [tagsOf, List.map_cons, h, decide_false] at ih ⊢
        rw [hp]
        simp only [otherImgs, h, ↓reduceIte, merge, List.zipWith_cons_cons, ih]
        congr 1
        exact (thN_eval_set_ne p.th ss h s t y).symm

theorem take_projT_take (i : Fin n) (l : List (Fin n × T)) {N N' : ℕ} (h : N ≤ N') :
    (projT i (l.take N)).take N' = projT i (l.take N) :=
  List.take_of_length_le ((length_projT_le i _).trans ((List.length_take_le _ _).trans h))

/-- The pointwise step: an `n`-instance win at an instance-`i` target is a win of `R_i`. -/
theorem open_point (i : Fin n) (kept : List (Fin n × T)) (a b : List M)
    (ha : a.length = (tagsOf i kept).count true) (hb : b.length = (tagsOf i kept).count false)
    (ss : List PkSeed) (s : PkSeed) (hs : (ss.set i s)[i.val]? = some s)
    (zN : SourceFinalValidity.State ((Fin n × T) × M) (Fin n × T)) (hzc : zN.challenges = [])
    (hzi : SourceFinalValidity.Invariant (n * p.numTargets) Prod.fst zN)
    (j : ℕ) (m : M) (op : List ℕ)
    (h : (decide (instAt (kept.zip (merge (tagsOf i kept) a b)) j = some i) &&
        openWin (openPreN p n).th (ss.set i s)
          (recordAll (n * p.numTargets) Prod.fst zN
            (kept.zip (merge (tagsOf i kept) a b))) j m op) = true) :
    openWin (openWide p n).th s
      (recordAll (n * p.numTargets) Prod.fst (openG (n * p.numTargets) i zN)
        ((projT i kept).zip a)) (localIdx i kept j) m (openedProj i kept op) = true := by
  set xs := merge (tagsOf i kept) a b
  set gsN := recordAll (n * p.numTargets) Prod.fst zN (kept.zip xs)
  set gs1 := recordAll (n * p.numTargets) Prod.fst (openG (n * p.numTargets) i zN)
    ((projT i kept).zip a)
  have hcN : gsN.challenges = kept.zip xs := by
    simp only [gsN, recordAll_challenges, hzc, List.nil_append]
  have hc1 : gs1.challenges = projQ i gsN.challenges := by
    rw [hcN, projQ_zip_merge i kept a b ha hb]
    simp only [gs1, recordAll_challenges, openG, hzc]
    simp [projQ]
  have ht1 : gs1.collectionTweaks = projT i gsN.collectionTweaks := by
    simp only [gs1, gsN, recordAll_collectionTweaks, openG]
  cases hq : (kept.zip xs)[j]? with
  | none => simp [instAt, hq] at h
  | some e =>
    obtain ⟨⟨k, t⟩, x⟩ := e
    simp only [instAt, hq, Option.map_some, Option.some.injEq, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨hki, h⟩ := h
    subst k
    simp only [openWin, hcN, hq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hv, hop⟩, heq⟩ := h
    have hk : kept[j]? = some (i, t) := by
      have := (List.getElem?_zip_eq_some.1 hq).1
      exact this
    have h1 := projQ_getElem? hq
    rw [map_fst_zip_merge i ha hb, ← hcN, ← hc1] at h1
    have hloc : localIdx i kept j = (projT i (kept.take j)).length := rfl
    rw [← hloc] at h1
    simp only [openWin, h1, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hVN : SourceFinalValidity.Valid (n * p.numTargets) Prod.fst gsN := by
        have := (invariant_recordAll _ _ _ (kept.zip xs) hzi).eq_decide
        rw [this] at hv
        exact of_decide_eq_true hv
      have hV1 := valid_proj (n * p.numTargets) i hVN hc1 ht1
      rw [((invariant_recordAll _ _ _ ((projT i kept).zip a) (openG_invariant _ i zN)).eq_decide)]
      exact decide_eq_true hV1
    · intro hm
      obtain ⟨j', hj', hmap⟩ := List.mem_filterMap.1 hm
      cases hk' : kept[j']? with
      | none => simp [hk'] at hmap
      | some e' =>
        by_cases he' : e'.1 = i
        · simp only [hk', he', ↓reduceIte, Option.some.injEq] at hmap
          have := localIdx_inj i kept hk' he' hk rfl hmap
          subst this
          exact hop hj'
        · simp [hk', he'] at hmap
    · have he := thN_eval p.th n _ i s hs t
      simpa [openPreN, openWide, he] using heq

/-- One instance's share of the `n`-instance OpenPRE win is at most `R_i`'s advantage. -/
theorem openPreN_inst_le (i : Fin n) (B : Adversary (openPreN p n)) :
    prTrue (openBody (openPreN p n) B fun pk gs j m op =>
      decide (instAt gs.challenges j = some i) && openWin (openPreN p n).th pk gs j m op) ≤
      advantage (openRed p n i B) := by
  change _ ≤ prTrue (experiment _)
  rw [open_experiment_eq]
  unfold openBody
  refine le_trans (le_of_eq (prTrue_congr
    ((genList_set_evalDistEq p.th.seedGen n i _).symm.evalDist_eq))) ?_
  refine prTrue_bind_mono _ _ _ fun s _ => ?_
  rw [openRed_pick_run]
  simp only [bind_assoc]
  refine prTrue_bind_mono _ _ _ fun ss hss => ?_
  have hs := getElem?_set_self_of_mem_support hss i s
  rw [open_pick_run i B s ss hs]
  simp only [bind_map_left]
  refine prTrue_bind_mono _ _ _ fun z hz => ?_
  have hzc := pick_challenges _ _ B z hz
  have hzi : SourceFinalValidity.Invariant (n * p.numTargets) Prod.fst z.2 :=
    pick_invariant _ _ B z hz
  simp only [show (openPreN p n).numTargets = n * p.numTargets from rfl,
    show (openWide p n).numTargets = n * p.numTargets from rfl,
    show (openPreN p n).inputGen = p.inputGen from rfl,
    show (openWide p n).inputGen = p.inputGen from rfl]
  rw [take_projT_take i z.1.2 (le_refl (n * p.numTargets)), length_projT_eq_count]
  generalize z.1.2.take (n * p.numTargets) = kept
  rw [show kept.length = (tagsOf i kept).length by simp [tagsOf]]
  refine le_trans (le_of_eq (prTrue_congr
    ((genList_merge p.inputGen (tagsOf i kept) _).evalDist_eq))) ?_
  refine prTrue_bind_mono _ _ _ fun a ha => ?_
  have ha' := (mem_support_genList _ _ a ha).1
  simp only [openRed, simulateQ_bind, StateT.run_bind, findOracles_lift, bind_map_left,
    bind_assoc]
  refine prTrue_bind_mono _ _ _ fun b hb => ?_
  have hb' := (mem_support_genList _ _ b hb).1
  rw [recordAll_challenges, recordAll_challenges, hzc, openG_challenges_nil _ i hzc,
    List.nil_append, List.nil_append, imgs_merge i ss s hs kept a b ha' hb',
    open_find_run i kept a b ha' hb']
  simp only [bind_map_left, pure_bind, simulateQ_pure, StateT.run_pure]
  refine prTrue_bind_mono _ _ _ fun f _ => ?_
  rw [prTrue_pure, prTrue_pure]
  cases hE : (decide (instAt (kept.zip (merge (tagsOf i kept) a b)) f.1.1 = some i) &&
      openWin (openPreN p n).th (ss.set i s)
        (recordAll (n * p.numTargets) Prod.fst z.2 (kept.zip (merge (tagsOf i kept) a b)))
        f.1.1 f.1.2 f.2)
  · simp
  · rw [open_point i kept a b ha' hb' ss s hs z.2 hzc hzi _ _ _ hE]

/-- **`n`-instance SM-DT-OpenPRE from single-instance SM-DT-OpenPRE.** -/
theorem openPreN_le_sum (B : Adversary (openPreN p n)) :
    advantage B ≤ ∑ i : Fin n, advantage (openRed p n i B) := by
  calc advantage B = prTrue (openBody (openPreN p n) B fun pk gs j m op =>
        openWin (openPreN p n).th pk gs j m op) := by
        change prTrue (experiment B) = _
        rw [open_experiment_eq]
    _ ≤ ∑ i : Fin n, prTrue (openBody (openPreN p n) B fun pk gs j m op =>
        decide (instAt gs.challenges j = some i) && openWin (openPreN p n).th pk gs j m op) :=
        prTrue_bind_le_sum _ _ _ fun ss _ => prTrue_bind_le_sum _ _ _ fun z _ =>
          prTrue_bind_le_sum _ _ _ fun xs _ => prTrue_bind_le_sum _ _ _ fun f _ =>
            prTrue_pure_le_sum _ _ fun hw => by
              revert hw
              generalize (recordAll (openPreN p n).numTargets Prod.fst z.2
                ((z.1.2.take (openPreN p n).numTargets).zip xs)) = gs
              intro hw
              cases hq : gs.challenges[f.1.1]? with
              | none => simp [openWin, hq] at hw
              | some e => exact ⟨e.1.1, by simp [instAt, hq, hw]⟩
    _ ≤ ∑ i : Fin n, advantage (openRed p n i B) :=
        Finset.sum_le_sum fun i _ => openPreN_inst_le i B

/-- The same bound as `n` times the largest single-instance advantage. -/
theorem openPreN_le_mul (B : Adversary (openPreN p n)) (ε : ℝ≥0∞)
    (hε : ∀ i, advantage (openRed p n i B) ≤ ε) :
    advantage B ≤ n * ε :=
  (openPreN_le_sum B).trans <| (Finset.sum_le_sum fun i _ => hε i).trans (by simp)

end OpenPRE

end Hybrid

end MultiUser

end Reduction

/-!
# Batched kernels: any lane schedule computes each job's own result

A batched kernel runs several independent jobs side by side in SIMD lanes. Each job is a
sequential machine (`Machine`): a state, a step, and a test for being finished. A scheduler
loads jobs into free lanes, advances some of the loaded lanes by one step, and retires
finished lanes, in any order it likes.

`batch_correct` says that whatever the scheduler does, once every job has been loaded and
every lane is empty again, the value stored for job `i` is the state job `i` reaches when run
alone. So a new kernel needs only two facts: its wide step advances each selected lane by one
machine step (`LaneCorrect`), and its control flow is some sequence of `Move`s.

The same statement covers lanes that start and finish at different times (chain refill),
several message blocks per lane (multi-block hashing), and whole signature verifications run
in lockstep, by choosing the machine.
-/

namespace Lanes

/-- One job as a sequential machine. -/
structure Machine (σ : Type) where
  step : σ → σ
  done : σ → Bool

variable {σ : Type} (m : Machine σ)

/-- `Runs m s t`: stepping from `s`, never stepping a finished state, arrives at `t`. -/
inductive Runs : σ → σ → Prop
  | here (s : σ) : Runs s s
  | next {s t : σ} : m.done s = false → Runs (m.step s) t → Runs s t

theorem Runs.snoc {s t : σ} (h : Runs m s t) (ht : m.done t = false) :
    Runs m s (m.step t) := by
  induction h with
  | here s => exact .next ht (.here _)
  | next hd _ ih => exact .next hd (ih ht)

/-- `t` is the finished state reached from `s`. -/
def Finishes (s t : σ) : Prop := Runs m s t ∧ m.done t = true

theorem Runs.unique : ∀ {s t t' : σ}, Runs m s t → m.done t = true →
    Runs m s t' → m.done t' = true → t = t'
  | _, _, _, .here _, _, .here _, _ => rfl
  | _, _, _, .here _, d, .next hn _, _ => by rw [d] at hn; cases hn
  | _, _, _, .next hn _, _, .here _, d' => by rw [d'] at hn; cases hn
  | _, _, _, .next _ r, d, .next _ r', d' => Runs.unique r d r' d'

/-- A job has at most one result. -/
theorem Finishes.unique {s t t' : σ} (h : Finishes m s t) (h' : Finishes m s t') : t = t' :=
  Runs.unique m h.1 h.2 h'.1 h'.2

/-- `n` jobs over `L` lanes: which jobs still wait, what each lane holds, and the results
stored so far. -/
structure Config (σ : Type) (n L : Nat) where
  pending : Fin n → Bool
  lanes : Fin L → Option (Fin n × σ)
  out : Fin n → Option σ

/-- Every job waiting, every lane empty, nothing stored. -/
def start (σ : Type) (n L : Nat) : Config σ n L :=
  ⟨fun _ => true, fun _ => none, fun _ => none⟩

variable {n L : Nat}

/-- One scheduler action. -/
inductive Move (init : Fin n → σ) : Config σ n L → Config σ n L → Prop
  /-- Put a waiting job into an empty lane. -/
  | load (c : Config σ n L) (i : Fin n) (l : Fin L) :
      c.pending i = true → c.lanes l = none →
      Move init c { c with
        pending := fun j => if j = i then false else c.pending j
        lanes := fun k => if k = l then some (i, init i) else c.lanes k }
  /-- Advance the selected, unfinished lanes by one step. -/
  | tick (c : Config σ n L) (mask : Fin L → Bool) :
      Move init c { c with
        lanes := fun k => (c.lanes k).map fun js =>
          if mask k && !m.done js.2 then (js.1, m.step js.2) else js }
  /-- Store a finished lane's state as its job's result and free the lane. -/
  | retire (c : Config σ n L) (l : Fin L) (i : Fin n) (s : σ) :
      c.lanes l = some (i, s) → m.done s = true →
      Move init c { c with
        lanes := fun k => if k = l then none else c.lanes k
        out := fun j => if j = i then some s else c.out j }

/-- Any finite sequence of scheduler actions. -/
inductive Moves (init : Fin n → σ) : Config σ n L → Config σ n L → Prop
  | nil (c : Config σ n L) : Moves init c c
  | cons {a b c : Config σ n L} : Move m init a b → Moves init b c → Moves init a c

/-- What every reachable configuration satisfies. -/
structure Inv (init : Fin n → σ) (c : Config σ n L) : Prop where
  lane : ∀ l i s, c.lanes l = some (i, s) → Runs m (init i) s
  out : ∀ i t, c.out i = some t → Finishes m (init i) t
  held : ∀ i, c.pending i = true ∨ (∃ l s, c.lanes l = some (i, s)) ∨ ∃ t, c.out i = some t

theorem Inv.start (init : Fin n → σ) : Inv m init (start σ n L) where
  lane := by intro l i s h; cases h
  out := by intro i t h; cases h
  held := fun _ => .inl rfl

theorem Inv.move {init : Fin n → σ} {a b : Config σ n L} (h : Inv m init a)
    (mv : Move m init a b) : Inv m init b := by
  cases mv with
  | load i l hp hl =>
    refine ⟨?_, h.out, ?_⟩
    · intro k j s hk
      simp only at hk
      by_cases e : k = l
      · rw [ite_eq_left e] at hk
        cases hk
        exact .here _
      · rw [ite_eq_right e] at hk
        exact h.lane k j s hk
    · intro j
      by_cases e : j = i
      · exact .inr (.inl ⟨l, init i, by simp [e]⟩)
      · rcases h.held j with hj | ⟨k, s, hk⟩ | hj
        · exact .inl (by simp [e, hj])
        · have ne : k ≠ l := by
            intro eq
            rw [eq, hl] at hk
            cases hk
          exact .inr (.inl ⟨k, s, by simp [ne, hk]⟩)
        · exact .inr (.inr hj)
  | tick mask =>
    refine ⟨?_, h.out, ?_⟩
    · intro k j s hk
      simp only at hk
      cases hl : a.lanes k with
      | none => rw [hl] at hk; cases hk
      | some js =>
        obtain ⟨j', s'⟩ := js
        rw [hl] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        have old := h.lane k j' s' hl
        by_cases go : (mask k && !m.done s') = true
        · rw [ite_eq_left go] at hk
          cases hk
          have nd : m.done s' = false := by
            cases hd : m.done s' with
            | false => rfl
            | true => simp [hd] at go
          exact old.snoc m nd
        · rw [ite_eq_right go] at hk
          cases hk
          exact old
    · intro j
      rcases h.held j with hj | ⟨k, s, hk⟩ | hj
      · exact .inl hj
      · refine .inr (.inl ⟨k, ?_⟩)
        by_cases go : (mask k && !m.done s) = true
        · refine ⟨m.step s, ?_⟩
          show (a.lanes k).map _ = _
          rw [hk, Option.map_some, ite_eq_left go]
        · refine ⟨s, ?_⟩
          show (a.lanes k).map _ = _
          rw [hk, Option.map_some, ite_eq_right go]
      · exact .inr (.inr hj)
  | retire l i s hl hd =>
    refine ⟨?_, ?_, ?_⟩
    · intro k j t hk
      simp only at hk
      by_cases e : k = l
      · rw [ite_eq_left e] at hk; cases hk
      · rw [ite_eq_right e] at hk
        exact h.lane k j t hk
    · intro j t hj
      simp only at hj
      by_cases e : j = i
      · rw [ite_eq_left e] at hj
        cases hj
        exact e ▸ ⟨h.lane l i s hl, hd⟩
      · rw [ite_eq_right e] at hj
        exact h.out j t hj
    · intro j
      by_cases e : j = i
      · exact .inr (.inr ⟨s, by simp [e]⟩)
      · rcases h.held j with hj | ⟨k, t, hk⟩ | ⟨t, hj⟩
        · exact .inl hj
        · have ne : k ≠ l := by
            intro eq
            rw [eq, hl] at hk
            cases hk
            exact e rfl
          exact .inr (.inl ⟨k, t, by simp [ne, hk]⟩)
        · exact .inr (.inr ⟨t, by simp [e, hj]⟩)

theorem Inv.moves {init : Fin n → σ} {a b : Config σ n L} (h : Inv m init a)
    (mv : Moves m init a b) : Inv m init b := by
  induction mv with
  | nil => exact h
  | cons step _ ih => exact ih (h.move m step)

/-- **Batched kernels are correct under any schedule.** After any sequence of loads, ticks
and retires that leaves no job waiting and no lane occupied, every job has a stored result,
and it is the finished state that job reaches on its own. -/
theorem batch_correct (init : Fin n → σ) {c : Config σ n L}
    (run : Moves m init (start σ n L) c)
    (drained : ∀ i, c.pending i = false) (idle : ∀ l, c.lanes l = none) :
    ∀ i, ∃ t, c.out i = some t ∧ Finishes m (init i) t := by
  have inv := (Inv.start m init).moves m run
  intro i
  rcases inv.held i with hp | ⟨l, s, hl⟩ | ⟨t, ht⟩
  · rw [drained i] at hp; cases hp
  · rw [idle l] at hl; cases hl
  · exact ⟨t, ht, inv.out i t ht⟩

/-- The same, against a function giving each job's result. -/
theorem batch_eq_spec (init spec : Fin n → σ) (hspec : ∀ i, Finishes m (init i) (spec i))
    {c : Config σ n L} (run : Moves m init (start σ n L) c)
    (drained : ∀ i, c.pending i = false) (idle : ∀ l, c.lanes l = none) :
    ∀ i, c.out i = some (spec i) := by
  intro i
  obtain ⟨t, ht, fin⟩ := batch_correct m init run drained idle i
  rw [ht, fin.unique m (hspec i)]

/-- The obligation on a wide kernel: each selected lane takes one machine step and the other
lanes are unchanged. -/
def LaneCorrect (wide : (Fin L → σ) → (Fin L → Bool) → Fin L → σ) : Prop :=
  ∀ v mask l, wide v mask l = if mask l then m.step (v l) else v l

/-- A lane-correct kernel applied to the loaded lanes, selecting only unfinished ones, is a
`tick`. -/
theorem Move.of_wide {wide : (Fin L → σ) → (Fin L → Bool) → Fin L → σ}
    (hw : LaneCorrect m wide) (init : Fin n → σ) (c : Config σ n L)
    (v : Fin L → σ) (mask : Fin L → Bool)
    (hv : ∀ k js, c.lanes k = some js → v k = js.2)
    (hmask : ∀ k, mask k = true → ∃ js, c.lanes k = some js ∧ m.done js.2 = false) :
    Move m init c { c with
      lanes := fun k => (c.lanes k).map fun js => (js.1, wide v mask k) } := by
  have same : (fun k => (c.lanes k).map fun js => (js.1, wide v mask k)) =
      fun k => (c.lanes k).map fun js =>
        if mask k && !m.done js.2 then (js.1, m.step js.2) else js := by
    funext k
    cases hl : c.lanes k with
    | none => rfl
    | some js =>
      simp only [Option.map_some, Option.some.injEq]
      rw [hw v mask k, hv k js hl]
      cases hm : mask k with
      | false => simp
      | true =>
        obtain ⟨js', hl', nd⟩ := hmask k hm
        rw [hl] at hl'
        cases hl'
        simp [nd]
  rw [same]
  exact .tick c mask

end Lanes

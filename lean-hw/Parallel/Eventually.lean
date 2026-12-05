import Parallel.WorkerInterleave

/-! An outcome judgment over the interleaving relation, in the style of
omnisemantics. `Eventually P c` holds when the configuration `c` reaches
`P` whichever running worker the scheduler picks at each step. A
configuration with no enabled step must already satisfy `P`, so a failed
or diverging worker blocking the others is excluded. -/

open Aeneas Aeneas.Std

namespace ParallelWorkerInterleave

abbrev Config (H A : Type) := H × List (Program H A)

def Next {H A : Type} (a b : Config H A) : Prop := Step a.1 a.2 b.1 b.2

inductive Eventually {H A : Type} (P : Config H A → Prop) : Config H A → Prop
  | done {c : Config H A} : P c → Eventually P c
  | step {c : Config H A} : (∃ c', Next c c') → (∀ c', Next c c' → Eventually P c') →
      Eventually P c

variable {H A : Type} {P Q : Config H A → Prop} {c : Config H A}

/-- Sequencing: continue from any intermediate postcondition. -/
theorem Eventually.seq (first : Eventually P c) (rest : ∀ c, P c → Eventually Q c) :
    Eventually Q c := by
  induction first with
  | done here => exact rest _ here
  | step enabled _ ih => exact .step enabled ih

/-- Weakening of the postcondition. -/
theorem Eventually.mono (first : Eventually P c) (weaker : ∀ c, P c → Q c) :
    Eventually Q c := first.seq fun c here => .done (weaker c here)

theorem Eventually.trans (nested : Eventually (Eventually Q) c) : Eventually Q c :=
  nested.seq fun _ inner => inner

/-- A decreasing measure on an invariant gives the judgment: every
enabled step preserves the invariant and lowers the measure, and a
configuration with no enabled step satisfies the postcondition. -/
theorem Eventually.of_measure (inv : Config H A → Prop) (measure : Config H A → Nat)
    (preserved : ∀ a b, inv a → Next a b → inv b ∧ measure b < measure a)
    (stopped : ∀ a, inv a → (¬∃ b, Next a b) → P a) (start : inv c) : Eventually P c := by
  induction size : measure c using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases enabled : ∃ b, Next c b
    · refine .step enabled fun b moved => ?_
      obtain ⟨kept, less⟩ := preserved c b start moved
      exact ih _ (size ▸ less) kept rfl
    · exact .done (stopped c start enabled)

/-- A schedule that may stutter but eventually runs some enabled worker. -/
def Fair (trace : Nat → Config H A) : Prop :=
  (∀ t, trace (t+1) = trace t ∨ Next (trace t) (trace (t+1))) ∧
    (∀ t, (∃ next, Next (trace t) next) → ∃ u ≥ t, Next (trace u) (trace (u+1)))

theorem Fair.shift {trace : Nat → Config H A} (fair : Fair trace) (k : Nat) :
    Fair fun t => trace (t+k) := by
  refine ⟨fun t => ?_, fun t enabled => ?_⟩
  · simpa [Nat.add_right_comm] using fair.1 (t+k)
  · obtain ⟨u, above, moved⟩ := fair.2 (t+k) enabled
    refine ⟨u-k, by omega, ?_⟩
    have back : u-k+k = u := by omega
    have back' : u-k+1+k = u+1 := by omega
    simpa [back, back'] using moved

theorem Fair.first_move {trace : Nat → Config H A} (fair : Fair trace)
    (enabled : ∃ next, Next (trace 0) next) : ∃ u, Next (trace 0) (trace (u+1)) := by
  classical
  obtain ⟨u, _, moved⟩ := fair.2 0 enabled
  have later : ∃ d, Next (trace d) (trace (d+1)) := ⟨u, moved⟩
  have before (k : Nat) (bound : k ≤ Nat.find later) : trace k = trace 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rcases fair.1 k with same | acted
      · exact same.trans (ih (by omega))
      · exact False.elim (Nat.find_min later (show k < Nat.find later by omega) acted)
  exact ⟨Nat.find later, before _ (Nat.le_refl _) ▸ Nat.find_spec later⟩

/-- Soundness against traces: the judgment bounds every fair schedule. -/
theorem Eventually.on_fair (holds : Eventually P c) (trace : Nat → Config H A)
    (starts : trace 0 = c) (fair : Fair trace) : ∃ t, P (trace t) := by
  induction holds generalizing trace with
  | done here => exact ⟨0, starts ▸ here⟩
  | step enabled _ ih =>
    subst starts
    obtain ⟨u, moved⟩ := fair.first_move enabled
    obtain ⟨t, here⟩ := ih _ moved (fun t => trace (t+(u+1))) (by simp) (fair.shift (u+1))
    exact ⟨_, here⟩

private noncomputable def chase (pick : Config H A → Config H A) (c : Config H A) :
    Nat → Config H A
  | 0 => c
  | t+1 => pick (chase pick c t)

open Classical in
private noncomputable def pick (P : Config H A → Prop) (a : Config H A) : Config H A :=
  if bad : ∃ b, Next a b ∧ ¬Eventually P b then bad.choose else a

private theorem pick_bad {a : Config H A} (bad : ∃ b, Next a b ∧ ¬Eventually P b) :
    Next a (pick P a) ∧ ¬Eventually P (pick P a) := by
  have eq : pick P a = bad.choose := by simp [pick, bad]
  rw [eq]
  exact bad.choose_spec

private theorem pick_none {a : Config H A} (none : ¬∃ b, Next a b ∧ ¬Eventually P b) :
    pick P a = a := by simp [pick, none]

/-- Completeness against traces. If the judgment failed, always stepping
to a successor where it still fails would give a fair schedule that never
reaches the postcondition. -/
theorem Eventually.of_fair
    (all : ∀ trace : Nat → Config H A, trace 0 = c → Fair trace → ∃ t, P (trace t)) :
    Eventually P c := by
  classical
  by_contra failed
  have escape (a : Config H A) (open_ : ¬Eventually P a) (enabled : ∃ b, Next a b) :
      ∃ b, Next a b ∧ ¬Eventually P b := by
    by_contra none
    exact open_ (.step enabled fun b moved => by
      by_contra still
      exact none ⟨b, moved, still⟩)
  have stays (t : Nat) : ¬Eventually P (chase (pick P) c t) := by
    induction t with
    | zero => exact failed
    | succ t ih =>
      change ¬Eventually P (pick P (chase (pick P) c t))
      by_cases bad : ∃ b, Next (chase (pick P) c t) b ∧ ¬Eventually P b
      · exact (pick_bad bad).2
      · rw [pick_none bad]; exact ih
  have fair : Fair (chase (pick P) c) := by
    refine ⟨fun t => ?_, fun t enabled => ?_⟩
    · change pick P (chase (pick P) c t) = _ ∨ Next _ (pick P (chase (pick P) c t))
      by_cases bad : ∃ b, Next (chase (pick P) c t) b ∧ ¬Eventually P b
      · exact .inr (pick_bad bad).1
      · exact .inl (pick_none bad)
    · exact ⟨t, Nat.le_refl _, (pick_bad (escape _ (stays t) enabled)).1⟩
  obtain ⟨t, here⟩ := all (chase (pick P) c) rfl fair
  exact stays t (.done here)

/-- The judgment says exactly that every fair schedule reaches `P`. -/
theorem eventually_iff_fair :
    Eventually P c ↔ ∀ trace : Nat → Config H A, trace 0 = c → Fair trace → ∃ t, P (trace t) :=
  ⟨fun holds trace starts fair => holds.on_fair trace starts fair, Eventually.of_fair⟩

end ParallelWorkerInterleave

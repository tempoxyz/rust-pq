import Slhdsa.ClaimCheck

/-! # `#check_claims` rejects what it should

Each of the first three namespaces below holds a claim that `#check_claims` must reject, the
others claims it must accept; `#guard_msgs` fails the build if a message changes. The axiom
`assumed` exists only to be rejected; `scripts/check.sh` skips this file when it searches the
proofs for axioms. -/

open Aeneas Aeneas.Std Result

namespace claim_check_test

def missing.yes : Result Bool := ok true

/-- error: claim claim_check_test.missing.yes has no theorem claim_check_test.missing.yes.holds -/
#guard_msgs in
#check_claims claim_check_test.missing

def weaker.yes (b : Bool) : Result Bool := ok (b || true)
theorem weaker.yes.holds : weaker.yes true = ok true := rfl

/-- error: claim_check_test.weaker.yes.holds does not state `claim% claim_check_test.weaker.yes` -/
#guard_msgs in
#check_claims claim_check_test.weaker

axiom assumed : True
def axiomatic.yes (_ : Bool) : Result Bool := ok true
theorem axiomatic.yes.holds : claim% axiomatic.yes := fun _ => (fun _ => rfl) assumed

/-- error: claim_check_test.axiomatic.yes.holds depends on the axiom claim_check_test.assumed -/
#guard_msgs in
#check_claims claim_check_test.axiomatic

/-- A trait with one method, as Aeneas translates it. -/
structure Trait (Self : Type) where
  get : Self → Result Bool

def traits.calls (inst : Trait Bool) (x : Bool) : Result Bool := do
  let b ← inst.get x
  ok (b || true)

/-- The statement has the hypothesis that `get` returns, and no other. -/
theorem traits.calls.holds : claim% traits.calls := by
  intro inst x h
  have h' : ∀ a, ∃ v, inst.get a = ok v := h
  obtain ⟨v, hv⟩ := h' x
  simp [traits.calls, hv]

/-- info: checked 1 claims of claim_check_test.traits:
[calls] -/
#guard_msgs in
#check_claims claim_check_test.traits

/-- A claim in a submodule is found, and its auxiliary definitions are not claims. -/
def nested.sub.choose (b : Bool) : Result Bool :=
  match b with
  | true => ok true
  | false => ok true
theorem nested.sub.choose.holds : claim% nested.sub.choose := by
  intro b; cases b <;> rfl

/-- info: checked 1 claims of claim_check_test.nested:
[sub.choose] -/
#guard_msgs in
#check_claims claim_check_test.nested

end claim_check_test

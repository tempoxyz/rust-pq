import Lean

/-!
# `krfl`

`krfl` closes `a = b` by `Eq.refl a` and leaves the definitional equality to the kernel. The
elaborator's check can be far slower or fail: it does not unfold stuck `match` auxiliaries whose
parameters differ, and on equalities between adversary structures whose state and oracle types
must be unified it times out in `whnf`. No axiom; the kernel still checks the equality.
-/

/-- Close a goal `a = b` by `Eq.refl a`, checked by the kernel only. -/
elab "krfl" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  let some (_, a, _) := t.eq? | throwError "krfl: not an equality"
  let pf ← Lean.Meta.mkEqRefl a
  g.assign pf
  Lean.Elab.Tactic.replaceMainGoal []

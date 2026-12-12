/-
Prove only that two separating conjunctions are permutations of one another.
In particular, do not normalize the arithmetic *inside* an atom, or unfold a
cryptographic function just to swap two pieces of the frame. ProofLib's
SepTree certificate is rechecked by the Lean kernel.
-/
import ProofLib

namespace Harness
open Lean Meta Elab Tactic ProofLib

elab "frame_perm" : tactic => withMainContext do
  let g ← getMainGoal
  let some (α, a, b) := (← instantiateMVars (← g.getType)).eq?
    | throwError "frame_perm: expected an equality"
  unless α.isConstOf ``Arm64.SepProp do
    throwError "frame_perm: expected a SepProp equality"
  let pf ← withReducibleAndInstances (SepSolver.eqAC a b)
  g.assign pf
  replaceMainGoal []

end Harness

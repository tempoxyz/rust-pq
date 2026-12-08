/-
The satisfiability goal speclock checks for a theorem's hypotheses, and `speclock_goal% T`, which
elaborates to that goal so a witness can be stated without copying it by hand:

  theorem Witness.T : speclock_goal% T := by ...

The elaborator is a convenience only. speclock recomputes the goal from T's kernel statement and
has the kernel check Witness.T against it, so a witness whose type came from anywhere else, or
that no longer matches T, is rejected.
-/
import Lean

open Lean Meta Elab Term

namespace Trust

/-- The satisfiability goal of a theorem, in the form a person writes it: every data binder up to
the last hypothesis becomes an existential, every hypothesis a conjunct (an existential when a
later binder depends on its proof), so `forall a b, H1 a -> H2 a b -> C` gives `exists a b, H1 a /\ H2 a b`.
Binders after the last hypothesis are dropped. Definitions that reduce to a binder are unfolded
(reducible transparency). None when no binder is a proposition. A witness proving this goal shows
the hypotheses can hold together, so the theorem is not vacuously true. -/
def satGoal (type : Expr) : MetaM (Option (Expr × Nat) × Bool) := withReducible do
  forallTelescopeReducing type fun xs concl => do
    let mut isP : Array Bool := #[]
    for x in xs do isP := isP.push (← isProp (← inferType x))
    -- A refutation (conclusion False) says its hypotheses cannot all hold; then the last
    -- hypothesis is the refuted one and the others must still be satisfiable together.
    let refutes := concl.isConstOf ``False
    if refutes then
      if let some i := (List.range xs.size).reverse.find? (isP[·]!) then isP := isP.set! i false
    let hyps := (isP.filter id).size
    if hyps == 0 then return (none, refutes)
    let last := (List.range xs.size).foldl (fun acc i => if isP[i]! then i else acc) 0
    let mut body : Option Expr := none
    for j in [0:last+1] do
      let i := last - j
      let x := xs[i]!
      let ty ← inferType x
      match body with
      | none => body := some ty
      | some g =>
        if isP[i]! && !g.containsFVar x.fvarId! then
          body := some (mkApp2 (mkConst ``And) ty g)
        else
          let u ← getLevel ty
          body := some (mkApp2 (mkConst ``Exists [u]) ty (← mkLambdaFVars #[x] g))
    return (some (body.get!, hyps), refutes)


/-- The goal `g` with each listed opaque constant it mentions turned into an existential:
`exists x, g[c := x]`. The kernel never unfolds an opaque constant, so a theorem cannot fix its
value without an axiom; a hypothesis about one (a CPU feature flag, say) is satisfiable exactly
when it is for some value. speclock accepts a witness of this goal only for constants the config
lists as `opaque_premises` and only after checking each is opaque. -/
def generalizeOver (g : Expr) (cs : Array Name) : MetaM Expr := do
  let mut g := g
  for c in cs.reverse do
    unless (g.find? (·.isConstOf c)).isSome do continue
    let ci ← getConstInfo c
    unless ci.levelParams.isEmpty do throwError "opaque premise {c} has universe parameters"
    let ty := ci.type
    let u ← getLevel ty
    g ← withLocalDeclD `x ty fun x => do
      let body := g.replace fun e => if e.isConstOf c then some x else none
      return mkApp2 (mkConst ``Exists [u]) ty (← mkLambdaFVars #[x] body)
  return g

/-- `speclock_goal% T`: the satisfiability goal of theorem T (see `satGoal`);
`speclock_goal% T over% c₁ c₂`: that goal over the opaque premises cᵢ (see `generalizeOver`). -/
elab "speclock_goal% " t:ident cs:((" over% " ident+)?) : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo t
  let ci ← getConstInfo n
  unless ci.levelParams.isEmpty do
    throwError "speclock_goal%: {n} has universe parameters; state its witness by hand"
  let (some (g, _), _) ← satGoal ci.type
    | throwError "speclock_goal%: {n} has no hypotheses, so it needs no witness"
  let ids : Array Syntax := match cs.raw.getArgs with
    | #[_, idents] => idents.getArgs
    | _ => #[]
  let names ← ids.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  generalizeOver g names

end Trust

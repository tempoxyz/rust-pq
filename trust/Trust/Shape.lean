/-
Theorem shape (V4): a top-level theorem must state what the code returns on every input it
covers, "the spec value, or a panic/abort", and never assume the run it is about succeeds.
A hypothesis that pins a computation to a success constructor (Except.ok, Aeneas Result.ok,
a MiniRust run stopped with Fault.normal, ...) or rules out a failure constructor turns a
total-correctness statement into a partial one: it holds vacuously of code that always fails.
This module finds such hypotheses in a theorem's kernel statement.
-/
import Lean

open Lean Meta

namespace Trust

/-- A success constructor, optionally with one explicit argument (counted after the inductive's
parameters) required to be a given constant, e.g. RunResult.stopped with reason Fault.normal. -/
structure SuccessPat where
  ctor : Name
  arg : Option (Nat × Name) := none
  deriving Inhabited

def SuccessPat.toString (p : SuccessPat) : String :=
  match p.arg with
  | none => p.ctor.toString (escape := false)
  | some (i, c) => s!"{p.ctor.toString (escape := false)}#{i}={c.toString (escape := false)}"

/-- Parses "Ctor" or "Ctor#i=Const". -/
def SuccessPat.parse (s : String) : SuccessPat :=
  match s.splitOn "#" with
  | [c, rest] =>
    match rest.splitOn "=" with
    | [i, v] => { ctor := c.toName, arg := some (i.toNat!, v.toName) }
    | _ => { ctor := s.toName }
  | _ => { ctor := s.toName }

def defaultSuccessPats : Array SuccessPat :=
  #[{ ctor := ``Except.ok }, { ctor := `Aeneas.Std.Result.ok }, { ctor := ``EStateM.Result.ok }]

def defaultFailureCtors : Array Name :=
  #[``Except.error, `Aeneas.Std.Result.fail, `Aeneas.Std.Result.div, ``EStateM.Result.error]

/-- Which success pattern the term's head matches, if any. -/
def matchSuccess (pats : Array SuccessPat) (e : Expr) : MetaM (Option SuccessPat) := do
  let e := e.consumeMData
  let some c := e.getAppFn.constName? | return none
  for p in pats do
    if p.ctor != c then continue
    match p.arg with
    | none => return some p
    | some (i, v) =>
      let some (.ctorInfo ci) := (← getEnv).find? c | continue
      let args := e.getAppArgs
      if h : ci.numParams + i < args.size then
        if (args[ci.numParams + i]).consumeMData.isConstOf v then return some p
  return none

/-- Why a proposition assumes success, if it does: an equation with a success constructor on
either side, a disequation with a failure constructor, under any ∀, →, ∃ or ∧. -/
partial def successPremise (pats : Array SuccessPat) (fails : Array Name) (t : Expr) :
    MetaM (Option String) := withReducible do
  let t ← whnfR t
  if t.isForall then
    return ← forallTelescopeReducing t fun _ b => successPremise pats fails b
  if let some (_, p) := t.app2? ``Exists then
    match p.consumeMData with
    | .lam n ty b bi =>
      return ← withLocalDecl n bi ty fun x => successPremise pats fails (b.instantiate1 x)
    | _ => return none
  if let some (p, q) := t.and? then
    if let some r ← successPremise pats fails p then return some r
    return ← successPremise pats fails q
  if let some (_, a, b) := t.eq? then
    for s in [a, b] do
      if let some p ← matchSuccess pats s then return some s!"= {p.toString}"
    return none
  let failSide (e : Expr) : Option Name :=
    match e.consumeMData.getAppFn.constName? with
    | some c => if fails.contains c then some c else none
    | none => none
  let neq : Option (Expr × Expr) :=
    if t.isAppOfArity ``Ne 3 then some (t.appFn!.appArg!, t.appArg!)
    else if t.isAppOfArity ``Not 1 then
      match t.appArg!.consumeMData.eq? with
      | some (_, a, b) => some (a, b)
      | none => none
    else none
  if let some (a, b) := neq then
    for s in [a, b] do
      if let some c := failSide s then return some s!"≠ {c.toString (escape := false)}"
  return none

/-- The hypotheses of a theorem statement that assume success: (binder index, binder name, why). -/
def successPremises (pats : Array SuccessPat) (fails : Array Name) (type : Expr) :
    MetaM (Array (Nat × String × String)) := withReducible do
  forallTelescopeReducing type fun xs _ => do
    let mut out := #[]
    for i in [0:xs.size] do
      let x := xs[i]!
      let ty ← inferType x
      unless ← isProp ty do continue
      if let some why ← successPremise pats fails ty then
        out := out.push (i, (← x.fvarId!.getUserName).toString (escape := false), why)
    return out

end Trust

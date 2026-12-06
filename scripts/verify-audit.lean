/-! What a theorem about a translated Rust function rests on, read off the
theorem itself. `scripts/check-verify.sh` puts this text after the imports of a
generated file and calls `VerifyAudit.report`.

The walk starts at the translated function (`entry`) and follows every constant
a definition mentions, in its type and in its body. It does not enter proofs: a
proof cannot change what a definition computes. It stops at Lean, its libraries
and the Aeneas model of the Rust core library. Each constant it reaches in this
project falls in one of four groups, by the file that declares it:

  extracted   `*/Funs.lean` and `*/Types.lean`, written by Aeneas. The theorem is
              about the shipped Rust only if these are what Aeneas writes for the
              current source, so the check must re-translate every one.
  model       `*/FunsExternal.lean` and `*/TypesExternal.lean`, written by hand:
              what the theorem assumes about processor instructions and about
              code Aeneas does not translate. A definition that only renames a
              constant of this project is a link and is not listed.
  support     any other file: definitions the models are written with.
  opaque      constants with no body (which processor features are present).

A definition rebuilt from a translated one with a platform's functions put in
(`Armplatform/Replay.lean`) counts as the translated one. `translated` lines
name every translated definition reached, so that the check can compare the ones
shared between targets with a translation for the target at hand.

A second walk starts at the statement and reports the files it reaches that the
first did not: the specification the function is proved equal to. -/
namespace VerifyAudit
open Lean

def library (m : Name) : Bool :=
  [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets,
   `ImportGraph, `LeanSearchClient, `Aeneas].any (·.isPrefixOf m)

/-- The module that declares `n`; `none` for a declaration of the file being checked. -/
def home (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

def project (env : Environment) (n : Name) : Bool :=
  match home env n with
  | none => true
  | some m => !library m

partial def reach (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless project env n do continue
    let some info := env.find? n | continue
    let mut used := info.type.getUsedConstants
    match info with
    | .thmInfo _ => used := #[]
    | .defnInfo d => used := used ++ d.value.getUsedConstants
    | .opaqueInfo d => used := used ++ d.value.getUsedConstants
    | .inductInfo d => used := used ++ d.ctors.toArray
    | _ => pure ()
    for u in used do
      unless seen.contains u do todo := todo.push u
  return seen

/-- `f` or `fun x y => f x y` for a constant `f` of this project. -/
def link (env : Environment) (value : Expr) : Bool :=
  let rec peel (depth : Nat) : Expr → Nat × Expr
    | .lam _ _ b _ => peel (depth + 1) b
    | e => (depth, e)
  let (depth, b) := peel 0 value
  let args := b.getAppArgs
  match b.getAppFn with
  | .const f _ =>
    project env f && args.size == depth &&
      (List.range depth).all fun i => args[i]! == .bvar (depth - 1 - i)
  | _ => false

inductive Kind | fresh | extracted | model | support
  deriving BEq

/-- Extracted native SHAKE verifier modules checked by
`scripts/check-native-verify-active.py`, `scripts/check-native-verify-fors.py`,
and `scripts/check-native-wots-recovery.py`. -/
def nativeVerifyExtracted (m : Name) (n : Name) : Bool :=
  let s := n.toString
  match m with
  | `Cachepath.NativeVerify.ForsProgram =>
    s.startsWith "slhdsa.NativeVerify.Fors.recover"
  | `Cachepath.NativeVerify.ForsRecovery =>
    n == `slhdsa.NativeVerify.Fors.dispatched
  | `Cachepath.NativeVerify.WotsProgram =>
    s.startsWith "slhdsa.NativeVerify.Wots.recover" ||
      s.startsWith "slhdsa.NativeVerify.Wots.extract_lane"
  | `Cachepath.NativeVerify.WotsDispatch =>
    n == `slhdsa.NativeVerify.Wots.dispatch
  | `Cachepath.NativeVerify.Active =>
    n == `slhdsa.NativeVerify.fullActive
  | `Cachepath.NativeVerify.WordsProgram =>
    s.startsWith "slhdsa.NativeVerify.seed_words" ||
      s.startsWith "slhdsa.NativeVerify.adrs_words"
  | `Shakebatch.Available =>
    n == `slhdsa.ShakeBatch.shake.batch.available
  | `Shakebatch.Program =>
    n == `slhdsa.ShakeBatch.shake.batch.word
  | _ => false

def kind (m : Option Name) (n : Name) : Kind :=
  match m with
  | none => .fresh
  | some m =>
    match m with
    | .str _ "Funs" | .str _ "Types" => .extracted
    | .str _ "FunsExternal" | .str _ "TypesExternal" => .model
    | _ =>
      if nativeVerifyExtracted m n then
        .extracted
      else
        .support

def sorted (xs : Array String) : Array String := xs.qsort (· < ·)

/-- Declarations a reader would not look for by name: proofs, constructors,
recursors, projections and the pieces Lean generates for a definition. -/
def minor (env : Environment) (n : Name) (info : ConstantInfo) : Bool :=
  n.isInternalDetail || env.isProjectionFn n || isAuxRecursor env n || isNoConfusion env n ||
    match info with
    | .thmInfo _ | .ctorInfo _ | .recInfo _ => true
    | _ => false

/-- Check that `dst` matches `src` under a consistent renaming of project constants
(matching `PlatformProof.substitute` in `Armplatform/Replay.lean`). -/
partial def matchExpr (env : Environment) (map : Std.HashMap Name Name) (src dst : Expr) :
    Option (Std.HashMap Name Name) :=
  match src.consumeMData, dst.consumeMData with
  | .bvar i, .bvar j => if i == j then some map else none
  | .fvar i, .fvar j => if i == j then some map else none
  | .mvar i, .mvar j => if i == j then some map else none
  | .sort u, .sort v => if u == v then some map else none
  | .lit l1, .lit l2 => if l1 == l2 then some map else none
  | .const s us, .const d vs =>
    if us != vs then none
    else match map.get? s with
      | some prev => if prev == d then some map else none
      | none => if s == d || (project env s && project env d) then some (map.insert s d) else none
  | .app f1 a1, .app f2 a2 => do
    let map ← matchExpr env map f1 f2
    matchExpr env map a1 a2
  | .lam _ t1 b1 _, .lam _ t2 b2 _ => do
    let map ← matchExpr env map t1 t2
    matchExpr env map b1 b2
  | .forallE _ t1 b1 _, .forallE _ t2 b2 _ => do
    let map ← matchExpr env map t1 t2
    matchExpr env map b1 b2
  | .letE _ t1 v1 b1 _, .letE _ t2 v2 b2 _ => do
    let map ← matchExpr env map t1 t2
    let map ← matchExpr env map v1 v2
    matchExpr env map b1 b2
  | .proj s i1 e1, .proj d i2 e2 => do
    if i1 != i2 then none
    let map ← match map.get? s with
      | some prev => if prev == d then some map else none
      | none => if s == d || (project env s && project env d) then some (map.insert s d) else none
    matchExpr env map e1 e2
  | _, _ => none

def sameReplaySkeleton (env : Environment) (srcInfo dstInfo : ConstantInfo) : Bool :=
  match srcInfo, dstInfo with
  | .defnInfo s, .defnInfo d =>
    s.levelParams == d.levelParams &&
      match matchExpr env {} s.type d.type with
      | some map => (matchExpr env map s.value d.value).isSome
      | none => false
  | _, _ => false

/-- The translated definition that `n` was rebuilt from, if `n` is such a copy:
`Armplatform/Replay.lean` names the copy of `a.b` under `D` as `D.a.b` and only
renames project constants inside its type and body. -/
partial def origin (env : Environment) (n : Name) : Option Name := do
  let dstInfo ← env.find? n
  let rec go : List Name → Option Name
    | _ :: rest@(_ :: _) =>
      let candidate := rest.foldl (· ++ ·) Name.anonymous
      match env.find? candidate with
      | some srcInfo =>
        if project env candidate && (home env candidate).isSome && sameReplaySkeleton env srcInfo dstInfo then
          some ((origin env candidate).getD candidate)
        else
          go rest
      | none => go rest
    | _ => none
  go n.components

def report (entries statements : Array Name) : CoreM Unit := do
  let env ← getEnv
  for n in entries ++ statements do
    unless env.contains n do throwError "no declaration {n}"
  let program := reach env entries
  let mut statement : Array Name := #[]
  for s in statements do
    statement := statement ++ (← getConstInfo s).type.getUsedConstants
  let whole := reach env statement
  let mut lines : Array String := #[]
  let mut fresh := 0
  for n in whole do
    unless project env n do continue
    let some info := env.find? n | continue
    if let .axiomInfo _ := info then throwError "axiom {n}"
    let m := home env n
    if let .opaqueInfo _ := info then lines := lines.push s!"opaque {n}"
    unless program.contains n do
      if let some m := m then lines := lines.push s!"specification {m}"
      continue
    match kind m n with
    | .fresh => fresh := fresh + 1
    | .extracted =>
      lines := lines.push s!"extracted {m.get!}"
      unless minor env n info do lines := lines.push s!"translated {m.get!} {n}"
    | .support =>
      if minor env n info || info matches .opaqueInfo _ then continue
      let from? := origin env n
      match from?.map (fun source => kind (home env source) source) with
      | some .extracted =>
        lines := lines.push s!"extracted {(home env from?.get!).get!}"
        lines := lines.push s!"translated {(home env from?.get!).get!} {from?.get!}"
      | some .model =>
        -- A copy of a link is a link to the platform's function.
        if let .defnInfo d := info then
          unless link env d.value do lines := lines.push s!"model {(home env from?.get!).get!} {n}"
      | _ => lines := lines.push s!"support {m.get!} {n}"
    | .model =>
      if minor env n info then continue
      match info with
      | .defnInfo d => unless link env d.value do lines := lines.push s!"model {m.get!} {n}"
      | .opaqueInfo _ => pure ()
      | _ => lines := lines.push s!"model {m.get!} {n}"
  IO.println s!"fresh {fresh}"
  let mut last := ""
  for line in sorted lines do
    unless line == last do IO.println line
    last := line

end VerifyAudit

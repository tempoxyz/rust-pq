/-
speclock: the spec-surface lock, the axiom and attribute check and the vacuity check, over an
imported Lean environment (.olean files). See trust/TRUST.md.

Usage: speclock CONFIG.json OUT.json

CONFIG.json:
  imports          modules to import (the environment to check)
  project_prefixes module-name prefixes whose declarations are the project's own
  roots            "auto" (every project theorem that no other project declaration uses) or a
                   list of theorem names
  extra_roots      optional list of theorem names added to the auto roots
  opaque_premises  optional opaque constants (CPU feature flags) a witness may existentially
                   generalize over: `speclock_goal% T over% c` (see Trust.generalizeOver)
  root_modules     optional modules whose unused theorems are roots too, on top of a root list
                   (a theorem added to a claim module cannot stay outside the lock)
  exclude_prefixes optional name prefixes never treated as auto roots
  witness_prefix   namespace of satisfiability witnesses (default "Witness")
  proof_closure    true to hash the proof-only closure of every root (default true)
-/
import Lean
import Trust.Hash
import Trust.SatGoal
import Trust.Shape

open Lean Meta

namespace Trust

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure Config where
  imports : Array Name
  projectPrefixes : Array Name
  autoRoots : Bool
  roots : Array Name
  excludePrefixes : Array Name
  witnessPrefix : Name
  proofClosure : Bool
  /-- Flagged declarations a reviewer accepted by name (`flag_allow`). -/
  flagAllow : Array Name := #[]
  /-- Roots held to a smaller axiom set than `allowedAxioms` (`axiom_bounds`: name -> axioms). -/
  axiomBounds : Array (Name × Array Name) := #[]
  /-- Modules whose unused user-written theorems are roots on top of `roots` (`root_modules`). -/
  rootModules : Array Name := #[]
  /-- Opaque constants a witness may generalize over (`opaque_premises`). -/
  opaquePremises : Array Name := #[]
  /-- Success constructors a top-level theorem may not assume (`success_patterns`, added to the defaults). -/
  successPats : Array SuccessPat := defaultSuccessPats
  /-- Failure constructors a top-level theorem may not rule out by hypothesis (`failure_ctors`, added to the defaults). -/
  failureCtors : Array Name := defaultFailureCtors
  /-- Roots a reviewer accepted as conditional on success, with the reason (`shape_allow`: name -> reason). -/
  shapeAllow : Array (Name × String) := #[]
  /-- For a reviewed conditional root, the theorems that discharge its success premises
  (`shape_allow`: name -> {reason, discharged_by}). Each must exist, assume no success itself and
  stay inside `allowedAxioms`; speclock checks all three, so the review cannot point at nothing. -/
  shapeDischarge : Array (Name × Array Name) := #[]
  /-- Fail the run when a root assumes success without a `shape_allow` entry (`shape_enforce`). -/
  shapeEnforce : Bool := false

def parseName (s : String) : Name := s.toName

def getStrArr (j : Json) (k : String) : Except String (Array String) := do
  match j.getObjVal? k with
  | .error _ => return #[]
  | .ok v => (← v.getArr?).mapM (·.getStr?)

def readConfig (path : System.FilePath) : IO Config := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let imports ← IO.ofExcept (getStrArr j "imports")
  let pfx ← IO.ofExcept (getStrArr j "project_prefixes")
  let excl ← IO.ofExcept (getStrArr j "exclude_prefixes")
  let extra ← IO.ofExcept (getStrArr j "extra_roots")
  let (auto, roots) ← match j.getObjVal? "roots" with
    | .ok (.str "auto") => pure (true, #[])
    | .ok v => do let a ← IO.ofExcept (v.getArr? >>= (·.mapM (·.getStr?))); pure (false, a)
    | .error _ => pure (true, #[])
  let roots := (roots ++ extra).map parseName
  let wp := match j.getObjVal? "witness_prefix" with | .ok (.str s) => s | _ => "Witness"
  let pc := match j.getObjVal? "proof_closure" with | .ok (.bool b) => b | _ => true
  let allow ← IO.ofExcept (getStrArr j "flag_allow")
  let rmods ← IO.ofExcept (getStrArr j "root_modules")
  let opq ← IO.ofExcept (getStrArr j "opaque_premises")
  let spats ← IO.ofExcept (getStrArr j "success_patterns")
  let fctors ← IO.ofExcept (getStrArr j "failure_ctors")
  let sallowFull ← match j.getObjVal? "shape_allow" with
    | .ok (.obj kvs) => kvs.toArray.mapM fun (k, v) => do
        match v with
        | .str s => pure (parseName k, s, (#[] : Array Name))
        | .obj _ =>
          let s ← IO.ofExcept (v.getObjValAs? String "reason")
          let ds ← IO.ofExcept (getStrArr v "discharged_by")
          if ds.isEmpty then
            throw (IO.userError s!"shape_allow {k}: discharged_by, when given, must name at least one theorem")
          pure (parseName k, s, ds.map parseName)
        | _ => throw (IO.userError s!"shape_allow {k}: expected a reason or {"{"}reason, discharged_by}")
    | .ok _ => throw (IO.userError "shape_allow must be an object of name -> reason")
    | .error _ => pure #[]
  let sallow := sallowFull.map fun (n, s, _) => (n, s)
  let sdis := (sallowFull.filter (!·.2.2.isEmpty)).map fun (n, _, ds) => (n, ds)
  let bounds ← match j.getObjVal? "axiom_bounds" with
    | .ok (.obj kvs) => kvs.toArray.mapM fun (k, v) => do
        let a ← IO.ofExcept (v.getArr? >>= (·.mapM (·.getStr?)))
        pure (parseName k, a.map parseName)
    | .ok _ => throw (IO.userError "axiom_bounds must be an object of name -> [axiom]")
    | .error _ => pure #[]
  for (n, _) in sallow do
    unless roots.contains n || auto do
      throw (IO.userError s!"shape_allow names {n}, which is not a root")
  for (n, _) in bounds do
    unless roots.contains n || auto do
      throw (IO.userError s!"axiom_bounds names {n}, which is not a root")
  return { opaquePremises := opq.map parseName, rootModules := rmods.map parseName, axiomBounds := bounds, imports := imports.map parseName, projectPrefixes := pfx.map parseName,
           autoRoots := auto, roots, excludePrefixes := excl.map parseName,
           witnessPrefix := parseName wp, proofClosure := pc,
           flagAllow := allow.map parseName,
           successPats := defaultSuccessPats ++ spats.map SuccessPat.parse,
           failureCtors := defaultFailureCtors ++ fctors.map parseName,
           shapeAllow := sallow, shapeDischarge := sdis,
           shapeEnforce := match j.getObjVal? "shape_enforce" with | .ok (.bool b) => b | _ => false }

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def isProjectModule (cfg : Config) (m : Name) : Bool :=
  cfg.projectPrefixes.any (·.isPrefixOf m)

def nameStr (n : Name) : String := n.toString (escape := false)

def sortNames (s : NameSet) : Array Name :=
  (s.toArray.map fun n => (nameStr n, n)).qsort (fun a b => a.1 < b.1) |>.map (·.2)

/-- A declaration a person wrote: it has a source range and is not an internal detail.
Generated lemmas (injEq, sizeOf_spec, congr_simp, brecOn, match and equation lemmas) are not. -/
def isUserWritten (env : Environment) (n : Name) : Bool :=
  let ranged := (declRangeExt.find? (level := .exported) env n).isSome
    || (declRangeExt.find? (level := .server) env n).isSome
  ranged && !n.isInternalDetail && !isAuxRecursor env n && !isNoConfusion env n
    && !isMatcherCore env n

/-- Run a MetaM computation over the imported environment. -/
def runMeta (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "<speclock>", fileMap := default, maxHeartbeats := 0 }
  let (a, _, _) ← x.toIO ctx { env }
  return a

/-- Try to build a witness without help: Inhabited defaults for data, Decidable for propositions,
decided by whnf (no native code). The resulting term is then checked by the kernel. -/
partial def autoWitness (goal : Expr) : MetaM (Option Expr) := do
  let goal ← whnfR goal
  let decideProp (p : Expr) : MetaM (Option Expr) := do
    try
      let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
      let r ← withDefault (whnf (mkApp2 (mkConst ``Decidable.decide) p inst))
      if r.isConstOf ``Bool.true then
        return some (mkApp3 (mkConst ``of_decide_eq_true) p inst (← mkEqRefl (mkConst ``Bool.true)))
      else return none
    catch _ => return none
  if goal.isConstOf ``True then return some (mkConst ``True.intro)
  if let some (p, q) := goal.and? then
    let some hp ← autoWitness p | return none
    let some hq ← autoWitness q | return none
    return some (mkApp4 (mkConst ``And.intro) p q hp hq)
  if let some (α, p) := goal.app2? ``Exists then
    let u ← getLevel α
    let w? ← if ← isProp α then decideProp α
      else
        try
          let inst ← synthInstance (mkApp (mkConst ``Inhabited [u]) α)
          pure (some (mkApp2 (mkConst ``Inhabited.default [u]) α inst))
        catch _ => pure none
    let some w := w? | return none
    let some rest ← autoWitness (Expr.headBeta (mkApp p w)) | return none
    return some (mkApp4 (mkConst ``Exists.intro [u]) α p w rest)
  if ← isProp goal then decideProp goal else return none

structure Vacuity where
  status : String   -- "no-hypotheses" | "witness" | "auto" | "missing" | "mismatch"
  hyps : Nat
  witness : Option Name := none
  detail : String := ""
  /-- The theorem concludes False: its last hypothesis is refuted by the others. -/
  refutation : Bool := false

def checkVacuityCore (env : Environment) (cfg : Config) (root : ConstantInfo) : IO Vacuity := do
  runMeta env do
    let (some (goal, hyps), _) ← satGoal root.type | return { status := "no-hypotheses", hyps := 0 }
    let wname := cfg.witnessPrefix ++ root.name
    -- the goal over the opaque premises it mentions, if any (Trust.generalizeOver)
    let used := cfg.opaquePremises.filter fun c => (goal.find? (·.isConstOf c)).isSome
    let over : Option (Expr × Array Name) ←
      if used.isEmpty then pure none else pure (some (← generalizeOver goal used, used))
    if let some wci := (← getEnv).find? wname then
      unless wci.isTheorem do
        return { status := "mismatch", hyps, witness := some wname, detail := "witness is not a theorem" }
      -- The kernel, not the elaborator, decides whether the witness proves the goal: it must
      -- accept a theorem of the goal whose value is the witness constant.
      unless wci.levelParams.length == root.levelParams.length do
        return { status := "mismatch", hyps, witness := some wname,
                 detail := "witness has different universe parameters" }
      let check (ty : Expr) : MetaM (Option String) := do
        let decl := Declaration.thmDecl {
          name := Name.mkSimple "_speclock_witness_check"
          levelParams := root.levelParams
          type := ty
          value := mkConst wname (root.levelParams.map Level.param) }
        -- every check runs on the same starting environment, kept whether the kernel accepts or not
        let env0 ← getEnv
        try
          addDecl decl
          setEnv env0
          return none
        catch e =>
          setEnv env0
          return some (← e.toMessageData.toString)
      let some err ← check goal | return { status := "witness", hyps, witness := some wname }
      let mut err := err
      if let some (g', used) := over then
        match ← check g' with
        | none => return { status := "witness", hyps, witness := some wname,
                           detail := s!"over opaque premises {used.toList}" }
        | some e2 => err := err ++ s!"\nand the goal over opaque premises {used.toList}: {e2}"
      return { status := "mismatch", hyps, witness := some wname,
               detail := s!"kernel rejects the witness: {err}" }
    let tryAuto (ty : Expr) : MetaM Bool := do
      match ← (try autoWitness ty catch _ => pure none) with
      | some pf =>
        -- Kernel-check the constructed witness before accepting it.
        let decl := Declaration.thmDecl { name := Name.mkSimple "_speclock_auto_witness",
                                          levelParams := root.levelParams, type := ty, value := pf }
        let env0 ← getEnv
        try
          addDecl decl
          setEnv env0
          return true
        catch _ =>
          setEnv env0
          return false
      | none => return false
    if ← tryAuto goal then return { status := "auto", hyps }
    if let some (g', used) := over then
      if ← tryAuto g' then return { status := "auto", hyps, detail := s!"over opaque premises {used.toList}" }
    return { status := "missing", hyps, detail := s!"needs a witness of: {← ppExpr goal}" }

def checkVacuity (env : Environment) (cfg : Config) (root : ConstantInfo) : IO Vacuity := do
  let refutes ← runMeta env do return (← satGoal root.type).2
  let v ← checkVacuityCore env cfg root
  return { v with refutation := refutes }

/-- Why a flagged declaration is compiler-generated rather than written, if it is: the compiled
helpers Lean adds for recursive definitions and constructor indices. None of them is used by the
kernel when it checks a proof; they matter only to compiled code, which no accepted proof runs
(native_decide and Lean.ofReduceBool are refused). -/
def generatedFlagReason (env : Environment) (n : Name) : Option String :=
  match n with
  | .str base "_unsafe_rec" =>
    match env.find? base with
    | some (.defnInfo v) =>
      if v.safety == .safe && (Compiler.getImplementedBy? env n).isNone then
        some "compiled body of a safe recursive definition" else none
    | some (.opaqueInfo v) =>
      -- partial def (also what deriving Repr/BEq emits for nested inductives): the kernel only
      -- has the opaque constant, which no proof can unfold, so it cannot make a false theorem.
      if !v.isUnsafe && (Compiler.getImplementedBy? env base).isNone then
        some "compiled body of a partial definition, opaque to the kernel" else none
    | _ => none
  | .str (.str ind "ctorIdx") "_impl" =>
    if (env.find? ind).any (·.isInductive) && (env.find? n).any (·.isUnsafe) then
      some "compiled constructor index of an inductive" else none
  | .str ind "ctorIdx" =>
    if (env.find? ind).any (·.isInductive)
        && Compiler.getImplementedBy? env n == some (n ++ `_impl) then
      some "constructor index implemented by its compiled form" else none
  | _ => none

def hexD (d : Digest) : String := Sha256.toHex d

def closureDigest (names : Array Name) (dig : Name → Digest) : Digest := Id.run do
  let mut b := ByteArray.empty
  for n in names do b := nameBytes b n ++ dig n
  return digestOf b

def ppType (env : Environment) (ci : ConstantInfo) : IO String := do
  try
    runMeta env do
      let fmt ← ppExpr ci.type
      return toString fmt
  catch e => return s!"<pp failed: {e}>"

unsafe def run (args : List String) : IO UInt32 := do
  let [cfgPath, outPath] := args | do
    IO.eprintln "usage: speclock CONFIG.json OUT.json"; return 2
  let cfg ← readConfig cfgPath
  initSearchPath (← findSysroot)
  let env ← importModules (cfg.imports.map fun m => { module := m }) {} (loadExts := false)
  let mut project : Array ConstantInfo := #[]
  let mut total := 0
  for (n, ci) in env.constants.toList do
    total := total + 1
    if isProjectModule cfg (moduleOf env n) then project := project.push ci
  IO.eprintln s!"speclock: {total} constants, {project.size} in project modules"
  let mut selected : Array Name := cfg.roots
  if cfg.autoRoots || !cfg.rootModules.isEmpty then
    -- Declarations Lean or an attribute generates from another one are not claims of their own:
    -- structure field projections, and the `mvcgen_spec` copies `@[spec]` makes of a theorem.
    let generated : Name → Bool := fun n =>
      (match n with | .str _ "mvcgen_spec" => true | _ => false) ||
      (isStructure env n.getPrefix && (getStructureFields env n.getPrefix).contains (n.componentsRev.headD .anonymous))
    let inScope : Name → Bool := fun n =>
      (cfg.autoRoots || cfg.rootModules.contains (moduleOf env n)) && !generated n
    let mut used : NameSet := {}
    let mut slowest : Nat × Name := (0, .anonymous)
    for ci in project do
      if ci.isTheorem && cfg.witnessPrefix.isPrefixOf ci.name then continue
      let a ← IO.monoMsNow
      for m in fullDeps ci do
        if m != ci.name then used := used.insert m
      let b ← IO.monoMsNow
      if b - a > slowest.1 then slowest := (b - a, ci.name)
    IO.eprintln s!"speclock: usage scan done; slowest {slowest.2} {slowest.1} ms"
    let mut unranged := 0
    for ci in project do
      if ci.isTheorem && inScope ci.name && !used.contains ci.name && !ci.name.isInternalDetail && !isUserWritten env ci.name then
        unranged := unranged + 1
        if unranged ≤ 40 then IO.eprintln s!"speclock: not user-written: {ci.name}"
    IO.eprintln s!"speclock: {unranged} unused theorems without a source range"
    for ci in project do
      if ci.isTheorem && inScope ci.name && isUserWritten env ci.name && !used.contains ci.name
          && !selected.contains ci.name && !cfg.witnessPrefix.isPrefixOf ci.name
          && !cfg.excludePrefixes.any (·.isPrefixOf ci.name) then
        selected := selected.push ci.name
  IO.eprintln s!"speclock: {selected.size} roots selected"
  let rootSet : NameSet := selected.foldl (·.insert ·) {}
  let roots := sortNames rootSet
  let missingRoots := roots.filter fun n => (env.find? n).isNone
  let digests ← IO.mkRef ({} : Std.HashMap Name Digest)
  let proofDigests ← IO.mkRef ({} : Std.HashMap Name Digest)
  let hstate ← IO.mkRef ({} : HashState)
  let digest (ci : ConstantInfo) : IO Digest := do
    if let some d := (← digests.get)[ci.name]? then return d
    let (d, st) := (hashConst ci).run (← hstate.get)
    hstate.set st
    digests.modify (·.insert ci.name d)
    return d
  let proofDigest (ci : ConstantInfo) : IO Digest := do
    if let some d := (← proofDigests.get)[ci.name]? then return d
    let (d, st) := (do
        let a ← hashConst ci
        match ← hashProof ci with
        | some p => pure (digestOf (a ++ p))
        | none => pure a).run (← hstate.get)
    hstate.set st
    proofDigests.modify (·.insert ci.name d)
    return d
  -- Dependency sets are memoized: proof terms are large and shared by many roots.
  let mDepsMemo ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let fDepsMemo ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let mDeps (c : ConstantInfo) : IO (Array Name) := do
    if let some d := (← mDepsMemo.get)[c.name]? then return d
    let d := (meaningDeps c).toArray
    mDepsMemo.modify (·.insert c.name d); return d
  let fDeps (c : ConstantInfo) : IO (Array Name) := do
    if let some d := (← fDepsMemo.get)[c.name]? then return d
    let d := (fullDeps c).toArray
    fDepsMemo.modify (·.insert c.name d); return d
  let closureIO (start : Array Name) (step : ConstantInfo → IO (Array Name)) :
      IO (NameSet × NameSet) := do
    let mut seen : NameSet := {}
    let mut missing : NameSet := {}
    let mut todo : Array Name := start
    while true do
      match todo.back? with
      | none => break
      | some n =>
        todo := todo.pop
        if seen.contains n then continue
        match env.find? n with
        | none => missing := missing.insert n
        | some c =>
          seen := seen.insert n
          for m in (← step c) do
            unless seen.contains m do todo := todo.push m
    return (seen, missing)
  let mut rootsJson : Array (String × Json) := #[]
  let mut meaningUnion : NameSet := {}
  let mut failures : Array String := missingRoots.map fun n => s!"root {n} not found"
  for c in cfg.opaquePremises do
    match env.find? c with
    | some (.opaqueInfo _) => pure ()
    | _ => failures := failures.push s!"opaque_premises names {c}, which is not an opaque constant"
  let mut vacuityMissing := 0
  let mut shapeConditional := 0
  let mut shapeUnreviewed := 0
  -- Axioms reached by statement or proof, transitively through every library, memoized.
  let axMemo ← IO.mkRef ({} : Std.HashMap Name NameSet)
  let axiomsOf (root : Name) : IO NameSet := do
    -- iterative post-order DFS; nodes on the stack count as contributing nothing (only
    -- inductive blocks form cycles, and they contain no axioms)
    let mut stack : Array (Name × Bool) := #[(root, false)]
    let mut onStack : NameSet := {}
    let mut fuel := 1000000000
    while fuel > 0 do
      fuel := fuel - 1
      let some (n, done) := stack.back? | break
      stack := stack.pop
      if (← axMemo.get).contains n then continue
      let some c := env.find? n | axMemo.modify (·.insert n {}); continue
      if done then
        let mut s : NameSet := if c matches .axiomInfo _ then ({} : NameSet).insert n else {}
        for m in (← fDeps c) do
          if let some t := (← axMemo.get)[m]? then s := s.append t
        axMemo.modify (·.insert n s)
        onStack := onStack.erase n
      else
        if onStack.contains n then continue
        onStack := onStack.insert n
        stack := stack.push (n, true)
        for m in (← fDeps c) do
          unless (← axMemo.get).contains m || onStack.contains m do stack := stack.push (m, false)
    return (← axMemo.get)[root]?.getD {}
  let tMeaning ← IO.mkRef 0
  let tProof ← IO.mkRef 0
  let tVac ← IO.mkRef 0
  let tPp ← IO.mkRef 0
  let clock := IO.monoMsNow
  let verbose := (← IO.getEnv "SPECLOCK_VERBOSE").isSome
  for r in roots do
    let some ci := env.find? r | continue
    let t0 ← clock
    if verbose then IO.eprintln s!"speclock: root {r}"
    unless ci.isTheorem do failures := failures.push s!"root {r} is not a theorem"
    let (mc, missing) ← closureIO #[r] mDeps
    for m in missing do failures := failures.push s!"root {r}: meaning closure names missing constant {m}"
    let mcs := sortNames mc
    let mut table : Std.HashMap Name Digest := {}
    for n in mcs do
      table := table.insert n (← digest (env.find? n).get!)
    let mh := closureDigest mcs (table[·]!)
    meaningUnion := meaningUnion.append mc
    let t1 ← clock
    tMeaning.modify (· + (t1 - t0))
    -- Proof-only closure: project declarations reached through proofs, expanded fully, plus the
    -- library declarations they name (as leaves, by statement).
    let projStep (c : ConstantInfo) : IO (Array Name) :=
      if isProjectModule cfg (moduleOf env c.name) then fDeps c else pure #[]
    let (pc, pmissing) ← if cfg.proofClosure then
        closureIO ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]) projStep
      else pure ({}, {})
    let t1a ← clock
    for m in pmissing do failures := failures.push s!"root {r}: proof closure names missing constant {m}"
    let proofOnly := sortNames (pc.filter (!mc.contains ·))
    let mut ptable : Std.HashMap Name Digest := {}
    for n in proofOnly do
      let c := (env.find? n).get!
      ptable := ptable.insert n (← if isProjectModule cfg (moduleOf env n) then proofDigest c else digest c)
    let ph := closureDigest proofOnly (ptable[·]!)
    let t1b ← clock
    let rootProof ← proofDigest ci
    let t1c ← clock
    let axioms := sortNames (← axiomsOf ci.name)
    let badAxioms := axioms.filter (!allowedAxioms.contains ·)
    for a in badAxioms do failures := failures.push s!"root {r} depends on axiom {a}"
    if let some (_, bound) := cfg.axiomBounds.find? (·.1 == r) then
      for a in axioms do
        unless bound.contains a do failures := failures.push s!"root {r} depends on axiom {a}, outside its bound {bound.toList}"
    let t2 ← clock
    tProof.modify (· + (t2 - t1))
    let vac ← checkVacuity env cfg ci
    if vac.status == "missing" || vac.status == "mismatch" then vacuityMissing := vacuityMissing + 1
    if let some w := vac.witness then
      for a in sortNames (← axiomsOf w) do
        unless allowedAxioms.contains a do failures := failures.push s!"witness {w} depends on axiom {a}"
    let t3 ← clock
    tVac.modify (· + (t3 - t2))
    let prem ← runMeta env (successPremises cfg.successPats cfg.failureCtors ci.type)
    let allowReason := (cfg.shapeAllow.find? (·.1 == r)).map (·.2)
    unless prem.isEmpty do
      shapeConditional := shapeConditional + 1
      if allowReason.isNone then
        shapeUnreviewed := shapeUnreviewed + 1
        if cfg.shapeEnforce then
          let why := ", ".intercalate (prem.toList.map fun (_, n, w) => s!"{n} {w}")
          failures := failures.push s!"theorem {r} assumes success ({why}) without a shape_allow entry"
    let discharges := ((cfg.shapeDischarge.find? (·.1 == r)).map (·.2)).getD #[]
    if !discharges.isEmpty && prem.isEmpty then
      failures := failures.push s!"shape_allow gives discharged_by for {r}, which assumes no success"
    let mut dischargeJson : Array Json := #[]
    for d in discharges do
      match env.find? d with
      | none => failures := failures.push s!"shape_allow: {r} is discharged_by {d}, which does not exist"
      | some dc =>
        let dprem ← runMeta env (successPremises cfg.successPats cfg.failureCtors dc.type)
        unless dprem.isEmpty do
          failures := failures.push s!"shape_allow: {r} is discharged_by {d}, which itself assumes success"
        let dax := sortNames (← axiomsOf d)
        for a in dax do
          unless allowedAxioms.contains a do
            failures := failures.push s!"shape_allow: discharging theorem {d} depends on axiom {a}"
        dischargeJson := dischargeJson.push (Json.mkObj [("name", toJson (nameStr d)),
          ("statement_hash", toJson (hexD (← digest dc))), ("total", toJson dprem.isEmpty)])
    let shapeJson := Json.mkObj [
      ("total", toJson prem.isEmpty),
      ("discharged_by", Json.arr dischargeJson),
      ("success_premises", toJson (prem.map fun (i, n, w) =>
        Json.mkObj [("binder", toJson i), ("name", toJson n), ("assumes", toJson w)])),
      ("reviewed", toJson allowReason)]
    let stmt ← ppType env ci
    let t4 ← clock
    tPp.modify (· + (t4 - t3))
    if t4 - t0 > 2000 then
      IO.eprintln s!"speclock: slow root {r}: meaning={t1-t0} proofclosure={t1a-t1} proofhash={t1b-t1a} rootproof={t1c-t1b} axioms={t2-t1c} vacuity={t3-t2} pp={t4-t3} ms"
    rootsJson := rootsJson.push (nameStr r, Json.mkObj [
      ("module", toJson (nameStr (moduleOf env r))),
      ("statement", toJson stmt),
      ("statement_hash", toJson (hexD (← digest ci))),
      ("meaning_closure_hash", toJson (hexD mh)),
      ("meaning_closure_size", toJson mcs.size),
      ("proof_hash", toJson (hexD rootProof)),
      ("proof_closure_hash", toJson (hexD ph)),
      ("proof_closure_size", toJson proofOnly.size),
      ("axioms", toJson (axioms.map nameStr)),
      ("vacuity", Json.mkObj [("status", toJson vac.status), ("hypotheses", toJson vac.hyps),
         ("witness", toJson (vac.witness.map nameStr)), ("detail", toJson vac.detail),
         ("refutation", toJson vac.refutation)]),
      ("shape", shapeJson)])
  IO.eprintln s!"speclock: ms meaning={← tMeaning.get} proof={← tProof.get} vacuity={← tVac.get} pp={← tPp.get}"
  let mut declsJson : Array (String × Json) := #[]
  for n in sortNames meaningUnion do
    let ci := (env.find? n).get!
    let isProj := isProjectModule cfg (moduleOf env n)
    let base := [("kind", toJson (kindOf ci)), ("module", toJson (nameStr (moduleOf env n))),
      ("hash", toJson (hexD (← digest ci)))]
    -- Project declarations also list what their meaning names, so a drift report can say which
    -- theorem reaches a changed declaration and through what.
    let extra := if isProj then [("deps", toJson ((sortNames (meaningDeps ci)).map nameStr))] else []
    declsJson := declsJson.push (nameStr n, Json.mkObj (base ++ extra))
  let mut flagged : Array Json := #[]
  for ci in project do
    let n := ci.name
    let mut flags : Array String := #[]
    if ci.isUnsafe then flags := flags.push "unsafe"
    if ci.isPartial then flags := flags.push "partial"
    if (Compiler.getImplementedBy? env n).isSome then flags := flags.push "implemented_by"
    if isExtern env n then flags := flags.push "extern"
    if let .axiomInfo _ := ci then flags := flags.push "axiom"
    unless flags.isEmpty do
      let gen := generatedFlagReason env n
      if gen.isNone && !cfg.flagAllow.contains n then
        failures := failures.push s!"{n} in {moduleOf env n} is {flags.toList}, which the trust policy does not allow"
      flagged := flagged.push (Json.mkObj [("name", toJson (nameStr n)),
        ("module", toJson (nameStr (moduleOf env n))), ("flags", toJson flags),
        ("generated", toJson gen), ("allowed", toJson (cfg.flagAllow.contains n))])
  let mut compiled : Array String := #[]
  for n in sortNames meaningUnion do
    if (Compiler.getImplementedBy? env n).isSome || isExtern env n then compiled := compiled.push (nameStr n)
  let out := Json.mkObj [
    ("schema", toJson "speclock/1"),
    ("lean_version", toJson Lean.versionString),
    ("lean_githash", toJson Lean.githash),
    ("imports", toJson (cfg.imports.map nameStr)),
    ("project_prefixes", toJson (cfg.projectPrefixes.map nameStr)),
    ("root_count", toJson roots.size),
    ("roots", Json.mkObj (rootsJson.toList)),
    ("decls", Json.mkObj (declsJson.toList)),
    ("flagged_decls", toJson flagged),
    ("meaning_closure_compiled_overrides", toJson compiled),
    ("failures", toJson failures),
    ("vacuity_missing", toJson vacuityMissing),
    ("shape_conditional", toJson shapeConditional),
    ("shape_unreviewed", toJson shapeUnreviewed),
    ("success_patterns", toJson (cfg.successPats.map (·.toString))),
    ("failure_ctors", toJson (cfg.failureCtors.map nameStr))]
  IO.FS.writeFile outPath out.compress
  IO.eprintln s!"speclock: {roots.size} roots, {declsJson.size} meaning-closure declarations, {failures.size} failures, {vacuityMissing} roots without a satisfiability witness, {shapeConditional} roots assuming success ({shapeUnreviewed} unreviewed)"
  return if failures.isEmpty then 0 else 1

end Trust

unsafe def main (args : List String) : IO UInt32 := Trust.run args

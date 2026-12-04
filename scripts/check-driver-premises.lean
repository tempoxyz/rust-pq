import Lean

open Lean Meta

/-- Top-level driver theorems in lean/ (Spec.*). -/
def leanDriverModules : Array Name := #[
  `Spec.ArmKeygen,
  `Spec.ArmPublicKeygen,
  `Spec.ArmParallelKeygen,
  `Spec.ArmInternalSigner,
  `Spec.ArmSha2InternalSigner,
  `Spec.ArmSegmentedSigner,
  `Spec.ArmVerifyBody,
  `Spec.ArmSha2PublicVerify,
  `Spec.ArmPureWrapper,
  `Spec.AppleNativeSession,
  `Spec.ApplePureNativeSession,
  `Spec.AppleSha2PureNativeSession,
  `Spec.AppleSha2PublicSession,
  `Spec.AppleSignatureRoundTrip,
  `Spec.AppleSha2Composition,
  `Spec.AppleEndToEnd,
  `Spec.AppleShakeDigest,
  `Spec.ArmRateBlocks,
  `Spec.AppleChainScheduler
]

def leanDriverTheorems : Array Name := #[
  -- Apple arm64 keygen drivers
  `Spec.ArmKeygen.concreteKeyGeneration,
  `Spec.ArmPublicKeygen.keyBytes,
  `Spec.ArmPublicKeygen.execute_fips,
  `Spec.ArmParallelKeygen.fips,
  -- Apple arm64 SHAKE internal & pure wrapper drivers
  `Spec.ArmInternalSigner.trace,
  `Spec.ArmPureWrapper.sign_eq,
  `Spec.ArmPureWrapper.verify_eq,
  -- Apple arm64 SHA-2 internal, segmented & public verifier drivers
  `Spec.ArmInternalSigner.Sha2.trace,
  `Spec.ArmSegmentedSigner.signature,
  `Spec.ArmSegmentedSigner.referenceResult,
  `Spec.ArmVerifyBody.trace,
  `Spec.ArmSha2PublicVerify.valid_eq,
  -- Apple arm64 session & trace-composition drivers
  `LinkedArm.NativeSession.internal,
  `LinkedArm.PureNativeSession.run_eq,
  `LinkedArm.Sha2PureNativeSession.sign_eq,
  `LinkedArm.Sha2PureNativeSession.run_eq,
  `LinkedArm.Sha2PureNativeSession.public_run_eq,
  `LinkedArm.Signer.successful_roundtrip,
  `LinkedArm.Signer.Sha2.successful_roundtrip,
  `LinkedArm.Signer.session_iff,
  -- Apple arm64 SHAKE digest, rate-block & SHA-256 batch-scheduler drivers
  `LinkedArm.Digest.hashFields_eq,
  `LinkedArm.Digest.hmsg_eq,
  `Spec.Keccak.ArmRateBlocks.foldWords,
  `Spec.AppleChainScheduler.every_sha256_result,
  `Spec.AppleChainScheduler.termination_and_outputs
]

/-- Top-level driver theorems in lean-hw/ (hardware SHA-2 instruction-model drivers). -/
def hwDriverModules : Array Name := #[
  `Slhdsa.Proofs.CompressTop,
  `Slhdsa.Proofs.ChainTop,
  `Slhdsa.Proofs.Compress512Top
]

def hwDriverTheorems : Array Name := #[
  `slhdsa.hw_compress_spec,
  `slhdsa.compress_spec,
  `slhdsa.hw_compress_block_spec,
  `slhdsa.chain_blocks_spec,
  `slhdsa.hw_chain_all_spec,
  `slhdsa.hw_compress512_spec,
  `slhdsa.S512.compress_spec,
  `slhdsa.hw_compress_block512_spec
]

/-- Contract-carrying structures whose Prop fields (and nested contract structures)
    are unpacked so every individual contract premise is audited. -/
def contractStructures : Array Name := #[
  `Spec.ArmInternalSigner.Callees,
  `Spec.ArmInternalSigner.Sha2.Callees,
  `Spec.ArmVerifyBody.Callees,
  `LinkedArm.Signer.Sha2.HashCalls,
  `LinkedArm.Signer.LayerCalls,
  `LinkedArm.Signer.LayerSignature,
  `LinkedArm.Signer.LayerRoot,
  `LinkedArm.Signer.Path,
  `LinkedArm.Signer.KeyGeneration,
  `LinkedArm.Signer.Signature,
  `LinkedArm.Signer.Sha2.Signature,
  `LinkedArm.Signer.VerificationLayers,
  `LinkedArm.Signer.VerifyBody,
  `LinkedArm.Sha2PureNativeSession.OuterCalls,
  `Spec.ArmPureWrapper.Frame,
  `LinkedArm.NativeSession.Entries
]

def normalizeWs (s : String) : String :=
  " ".intercalate ((s.replace "\n" " ").splitOn " " |>.filter (· != ""))

def ppCanon (e : Expr) : MetaM String := do
  withOptions (fun o =>
    let o := o.setBool `pp.unicode.fun true
    o) do
    let fmt ← ppExpr e
    return normalizeWs (fmt.pretty (width := 10000))

/-- Recursively collect Prop fields and nested contract-structure fields from a structure. -/
partial def expandStruct (env : Environment) (structName : Name) (pfx : String)
    (visited : Array Name) : MetaM (Array (String × String)) := do
  if visited.contains structName then
    return #[]
  let visited := visited.push structName
  let fields := getStructureFieldsFlattened env structName (includeSubobjectFields := false)
  let mut out : Array (String × String) := #[]
  for field in fields do
    let projName := structName ++ field
    if let some info := env.find? projName then
      let fieldEntries ← forallTelescope info.type fun _fvars body => do
        let body ← instantiateMVars body
        if ← isProp body then
          let s ← ppCanon body
          return #[(s!"{pfx}.{field}", s)]
        else
          forallTelescope body fun _bfvars inner => do
            let inner ← instantiateMVars inner
            let innerW ← whnf inner
            let fn := innerW.getAppFn
            if let .const cname _ := fn then
              if contractStructures.contains cname then
                expandStruct env cname s!"{pfx}.{field}" visited
              else if cname == `LinkedArm.Signer.VerifyTrace then
                let s ← ppCanon body
                let sub ← expandStruct env `LinkedArm.Signer.VerifyBody s!"{pfx}.{field}.body" visited
                return (#[(s!"{pfx}.{field}", s)] ++ sub)
              else
                return #[]
            else
              return #[]
      out := out ++ fieldEntries
  return out

def collectPremisesFor (env : Environment) (declName : Name) : MetaM (Array (String × String)) := do
  let some info := env.find? declName
    | throwError "driver theorem not found: {declName}"
  forallTelescope info.type fun fvars _ => do
    let mut out : Array (String × String) := #[]
    for fv in fvars do
      let ldecl ← fv.fvarId!.getDecl
      let ty ← instantiateMVars ldecl.type
      let bname := ldecl.userName.toString
      if ← isProp ty then
        let s ← ppCanon ty
        out := out.push (bname, s)
      else
        let rawFn := ty.getAppFn
        let tyW ← whnf ty
        let fn := match rawFn with
          | .const cname _ =>
            if cname == `LinkedArm.NativeSession.SigningModel.Calls then rawFn else tyW.getAppFn
          | _ => tyW.getAppFn
        match fn with
        | .const cname _ =>
          if contractStructures.contains cname then
            let sub ← expandStruct env cname bname #[]
            out := out ++ sub
          else if cname == `LinkedArm.Signer.VerifyTrace then
            let s ← ppCanon ty
            out := out.push (bname, s)
            let sub ← expandStruct env `LinkedArm.Signer.VerifyBody s!"{bname}.body" #[]
            out := out ++ sub
          else if cname == `LinkedArm.NativeSession.SigningModel.Calls then
            let s ← ppCanon ty
            out := out.push (bname, s)
        | _ => pure ()
    return out

def parseAllowlist (content : String) : Std.HashSet String := Id.run do
  let mut set : Std.HashSet String := {}
  for rawLine in content.splitOn "\n" do
    let trimmed := rawLine.trimAscii.toString
    let line :=
      if trimmed.startsWith "#" then ""
      else
        match trimmed.splitOn " # " with
        | head :: _ => head.trimAscii.toString
        | [] => ""
    if !line.isEmpty then
      set := set.insert line
  return set

def runScope (modules theorems : Array Name) (dumpMode : Bool) (allowlistPath : String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let imports := modules.map fun m => { module := m : Import }
  let env ← importModules imports {} (trustLevel := 1024)
  let ctx : Core.Context := { fileName := "<check-driver-premises>", fileMap := default }
  let state : Core.State := { env := env }

  let action : MetaM (Array (Name × Array (String × String))) := do
    let mut results := #[]
    for thm in theorems do
      let prems ← collectPremisesFor env thm
      results := results.push (thm, prems)
    return results

  let (results, _) ← (Meta.MetaM.run' action).toIO ctx state

  if dumpMode then
    for (thm, prems) in results do
      IO.println s!"# {thm} ({prems.size} premises)"
      for (pname, pty) in prems do
        IO.println s!"{thm} :: {pname} : {pty}"
    return 0

  let content ← IO.FS.readFile allowlistPath
  let allowed := parseAllowlist content
  let mut missing : Array String := #[]
  let mut total := 0

  for (thm, prems) in results do
    IO.println s!"{thm}: {prems.size} premises"
    for (pname, pty) in prems do
      let entry := s!"{thm} :: {pname} : {pty}"
      total := total + 1
      if !allowed.contains entry then
        missing := missing.push entry

  if !missing.isEmpty then
    IO.eprintln s!"FAIL: {missing.size} driver premise(s) missing from {allowlistPath}:"
    for m in missing do
      IO.eprintln s!"  MISSING: {m}"
    return 1

  IO.println s!"Driver premise allowlist OK: {total} premises across {results.size} driver theorems."
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--scope", "lean", "--dump"] =>
    runScope leanDriverModules leanDriverTheorems true ""
  | ["--scope", "lean-hw", "--dump"] =>
    runScope hwDriverModules hwDriverTheorems true ""
  | ["--scope", "lean", allowlistPath] =>
    runScope leanDriverModules leanDriverTheorems false allowlistPath
  | ["--scope", "lean-hw", allowlistPath] =>
    runScope hwDriverModules hwDriverTheorems false allowlistPath
  | _ =>
    IO.eprintln "usage: lake env lean --run ../scripts/check-driver-premises.lean --scope <lean|lean-hw> [--dump | ALLOWLIST_FILE]"
    return 2

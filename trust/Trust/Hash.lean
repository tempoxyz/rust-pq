/-
Kernel-level hashing of declarations.

Every hash is a SHA-256 Merkle digest of the elaborated kernel term, taken from the imported
environment (the .olean files), never from source text. What is hashed is what the kernel checks:
binder names, binder annotations and mdata are erased (the kernel ignores them), while constants,
universe levels, literals, projections and the shape of every term are kept. Notation, macros,
coercions and instance resolution have all been expanded by the time a term reaches the
environment, so they are visible here as the constants they produced.

References to other constants are by name; a declaration's digest covers its own type and value,
and a closure digest covers the sorted list of (name, digest) pairs of every declaration in the
closure. Changing any declaration therefore changes the closure digest of every root that reaches it.
-/
import Lean
import Trust.Sha256

open Lean

namespace Trust

abbrev Digest := ByteArray

structure HashState where
  /-- Digest of each distinct subterm already hashed (structural equality, so pointer sharing
  never changes a digest). -/
  exprCache : Std.HashMap Expr Digest := {}
  levelCache : Std.HashMap Level Digest := {}

abbrev HashM := StateM HashState

def natFixed (b : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut b := b
  for i in [0:8] do
    b := b.push (UInt8.ofNat ((n >>> (8 * (7 - i))) % 256))
  return b

/-- Decimal with a length prefix keeps big literals exact and unambiguous. -/
def natBytes (b : ByteArray) (n : Nat) : ByteArray :=
  let s := (toString n).toUTF8
  natFixed b s.size ++ s

def strBytes (b : ByteArray) (s : String) : ByteArray :=
  let u := s.toUTF8
  natFixed b u.size ++ u

def nameBytes (b : ByteArray) : Name → ByteArray
  | .anonymous => b.push 0
  | .str p s => strBytes ((nameBytes b p).push 1) s
  | .num p n => natBytes ((nameBytes b p).push 2) n

def digestOf (b : ByteArray) : Digest := Sha256.hash b

def tagged (t : UInt8) : ByteArray := ByteArray.empty.push t

partial def hashLevel (l : Level) : HashM Digest := do
  if let some d := (← get).levelCache[l]? then return d
  let d ← match l with
    | .zero => pure (digestOf (tagged 0x10))
    | .succ l => do return digestOf (tagged 0x11 ++ (← hashLevel l))
    | .max a b => do return digestOf (tagged 0x12 ++ (← hashLevel a) ++ (← hashLevel b))
    | .imax a b => do return digestOf (tagged 0x13 ++ (← hashLevel a) ++ (← hashLevel b))
    | .param n => pure (digestOf (nameBytes (tagged 0x14) n))
    | .mvar _ => pure (digestOf (tagged 0x1f))
  modify fun s => { s with levelCache := s.levelCache.insert l d }
  return d

/-- Kernel-term serialization used for hashing. Small subterms (no more than `inlineLimit` nodes)
are written inline, and larger ones are replaced by their own SHA-256 digest (tag 0x2d), so a
digest is a Merkle hash over large shared subterms without paying one SHA-256 call per node.
The encoding is prefix-free: every node starts with a tag byte and has a fixed arity, names,
literals and digests are length-prefixed or fixed-size. Structurally equal terms always serialize
the same way because the choice between inline and digest depends only on the term's node count. -/
def inlineLimit : Nat := 64

/-- Node count, capped so it never walks a whole large term. -/
partial def sizeUpTo (e : Expr) (cap : Nat) : Nat :=
  if cap == 0 then 0 else
  match e with
  | .app f a => let n := sizeUpTo f (cap - 1); if n + 1 ≥ cap then cap else 1 + n + sizeUpTo a (cap - 1 - n)
  | .lam _ t b _ | .forallE _ t b _ =>
      let n := sizeUpTo t (cap - 1); if n + 1 ≥ cap then cap else 1 + n + sizeUpTo b (cap - 1 - n)
  | .letE _ t v b _ =>
      let n := sizeUpTo t (cap - 1)
      if n + 1 ≥ cap then cap else
      let m := sizeUpTo v (cap - 1 - n)
      if n + m + 1 ≥ cap then cap else 1 + n + m + sizeUpTo b (cap - 1 - n - m)
  | .mdata _ e => sizeUpTo e cap
  | .proj _ _ e => 1 + sizeUpTo e (cap - 1)
  | _ => 1

mutual
partial def hashExpr (e : Expr) : HashM Digest := do
  if let .mdata _ e := e then return ← hashExpr e
  if let some d := (← get).exprCache[e]? then return d
  let d := digestOf (← serExpr ByteArray.empty e true)
  modify fun s => { s with exprCache := s.exprCache.insert e d }
  return d

/-- Append the encoding of e. At the top (`top`) the term is always written out; below it, a
subterm larger than inlineLimit is written as its digest. -/
partial def serExpr (b : ByteArray) (e : Expr) (top : Bool) : HashM ByteArray := do
  match e with
  | .mdata _ e => serExpr b e top
  | _ =>
  if !top && sizeUpTo e (inlineLimit + 1) > inlineLimit then
    return (b.push 0x2d) ++ (← hashExpr e)
  match e with
  | .bvar i => return natBytes (b.push 0x20) i
  | .fvar id => return nameBytes (b.push 0x2e) id.name
  | .mvar id => return nameBytes (b.push 0x2f) id.name
  | .sort l => return (b.push 0x21) ++ (← hashLevel l)
  | .const n ls => do
      let mut b := natBytes (nameBytes (b.push 0x22) n) ls.length
      for l in ls do b := b ++ (← hashLevel l)
      return b
  | .app f a => do
      let b ← serExpr (b.push 0x23) f false
      serExpr b a false
  | .lam _ t body _ => do
      let b ← serExpr (b.push 0x24) t false
      serExpr b body false
  | .forallE _ t body _ => do
      let b ← serExpr (b.push 0x25) t false
      serExpr b body false
  | .letE _ t v body _ => do
      let b ← serExpr (b.push 0x26) t false
      let b ← serExpr b v false
      serExpr b body false
  | .lit (.natVal n) => return natBytes (b.push 0x27) n
  | .lit (.strVal s) => return strBytes (b.push 0x28) s
  | .proj s i e => do serExpr (natBytes (nameBytes (b.push 0x29) s) i) e false
  | .mdata _ e => serExpr b e top
end

def boolByte (b : ByteArray) (x : Bool) : ByteArray := b.push (if x then 1 else 0)

def safetyByte : DefinitionSafety → UInt8
  | .unsafe => 0 | .safe => 1 | .partial => 2

def namesBytes (b : ByteArray) (ns : List Name) : ByteArray :=
  ns.foldl nameBytes (natBytes b ns.length)

/-- Digest of what a declaration means: kind, name, universe parameters, type and (for
definitions, opaques and recursors) value. For a theorem this is its statement only; its proof
is hashed separately by hashProof. -/
def hashConst (ci : ConstantInfo) : HashM Digest := do
  let hdr (tag : UInt8) := namesBytes (nameBytes (tagged tag) ci.name) ci.levelParams
  let ty ← hashExpr ci.type
  match ci with
  | .axiomInfo v => return digestOf (boolByte (hdr 0x40 ++ ty) v.isUnsafe)
  | .defnInfo v =>
      return digestOf ((hdr 0x41 ++ ty ++ (← hashExpr v.value)).push (safetyByte v.safety))
  | .thmInfo _ => return digestOf (hdr 0x42 ++ ty)
  | .opaqueInfo v => return digestOf (boolByte (hdr 0x43 ++ ty ++ (← hashExpr v.value)) v.isUnsafe)
  | .quotInfo v =>
      let k : UInt8 := match v.kind with | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3
      return digestOf ((hdr 0x44 ++ ty).push k)
  | .inductInfo v =>
      let b := natBytes (natBytes (natBytes (hdr 0x45 ++ ty) v.numParams) v.numIndices) v.numNested
      let b := namesBytes (namesBytes b v.all) v.ctors
      return digestOf (boolByte (boolByte (boolByte b v.isRec) v.isUnsafe) v.isReflexive)
  | .ctorInfo v =>
      let b := natBytes (natBytes (natBytes (nameBytes (hdr 0x46 ++ ty) v.induct) v.cidx) v.numParams) v.numFields
      return digestOf (boolByte b v.isUnsafe)
  | .recInfo v =>
      let mut b := namesBytes (hdr 0x47 ++ ty) v.all
      b := natBytes (natBytes (natBytes (natBytes b v.numParams) v.numIndices) v.numMotives) v.numMinors
      b := natBytes b v.rules.length
      for r in v.rules do
        b := natBytes (nameBytes b r.ctor) r.nfields ++ (← hashExpr r.rhs)
      return digestOf (boolByte (boolByte b v.k) v.isUnsafe)

def hashProof (ci : ConstantInfo) : HashM (Option Digest) := do
  match ci with
  | .thmInfo v => return some (← hashExpr v.value)
  | _ => return none

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- Constants a declaration's meaning depends on. A theorem contributes only its statement (proof
irrelevance); a definition, opaque or recursor also contributes its value; an inductive contributes
its constructors and mutual block, and a constructor its inductive. -/
def meaningDeps (ci : ConstantInfo) : NameSet := Id.run do
  let mut s : NameSet := ci.type.getUsedConstantsAsSet
  match ci with
  | .defnInfo v => s := s.append v.value.getUsedConstantsAsSet
  | .opaqueInfo v => s := s.append v.value.getUsedConstantsAsSet
  | .inductInfo v => for n in v.all ++ v.ctors do s := s.insert n
  | .ctorInfo v => s := s.insert v.induct
  | .recInfo v =>
      for n in v.all do s := s.insert n
      for r in v.rules do s := s.append r.rhs.getUsedConstantsAsSet
  | _ => pure ()
  return s

/-- Constants a declaration depends on including proofs. -/
def fullDeps (ci : ConstantInfo) : NameSet :=
  match ci with
  | .thmInfo v => (meaningDeps ci).append v.value.getUsedConstantsAsSet
  | _ => meaningDeps ci

/-- Transitive closure of step from start over the environment, never entering stop. Names that
are not in the environment are returned separately (a closure with missing names is refused). -/
def closure (env : Environment) (start : Array Name) (step : ConstantInfo → NameSet)
    (stop : NameSet := {}) : NameSet × NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut missing : NameSet := {}
  let mut todo : Array Name := start
  let mut fuel := 100000000
  while fuel > 0 do
    fuel := fuel - 1
    match todo.back? with
    | none => break
    | some n =>
      todo := todo.pop
      if seen.contains n || stop.contains n then continue
      match env.find? n with
      | none => missing := missing.insert n
      | some ci =>
        seen := seen.insert n
        for m in step ci do
          unless seen.contains m || stop.contains m do todo := todo.push m
  return (seen, missing)

end Trust

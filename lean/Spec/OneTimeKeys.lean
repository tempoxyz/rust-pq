import Spec.Correctness

/-! # One-time keys under fault injection

Every hypertree signature carries one WOTS+ signature per layer. A WOTS+ key is one-time:
two signatures of different messages under the same key expose enough chain values to
forge. Honest SLH-DSA never does this, because the message a WOTS+ key signs (the FORS
public key below it, or the root of the XMSS tree below it) is a function of the secret
key and the key's position alone. A single fault during signing breaks the invariant: if a
lower root or the FORS public key is computed wrongly, the WOTS+ key above it signs a
second message ("grafting trees", Castelnovi, Martinelli and Prest, PQCrypto 2018).

The top-level claims, as a trace-level safety property:

* `honest_safe`: across any sequence of honest signatures under one key, no WOTS+ key
  exposes two different one-time signatures.
* `single_fault_breaks`: one faulted signing run, released unchecked, violates it.
* `checked_safe`: a device that computes each signature twice and releases it only if both
  runs agree satisfies it, even when every request may perturb one of the two runs
  arbitrarily.
* `checked_simulated`: each release of the checked device is the honest signature or
  nothing. Beyond the honest signature it reveals one bit: whether the faulted run happened
  to produce it. When the attacker knows the faulted output, that bit is computable from the
  honest signature, so an attacker against the faulted device is an attacker against the
  honest signer and the existing unforgeability bounds apply. A fault whose output depends
  on the key leaks that bit; this is the residual leakage of any detect-and-abort
  countermeasure.

The property is stated over public data only: the one-time keys a released signature uses
are located from its randomizer, the message and the public key, exactly as a verifier or
an attacker would locate them. -/
namespace Spec.OneTime

/-- A WOTS+ one-time key of the hypertree: its layer, its tree on that layer, and its leaf
in that tree. -/
structure OtsKey where
  layer : Nat
  tree : Nat
  leaf : Nat
deriving DecidableEq, Repr

/-- The address under which `xmssSign` uses the one-time key. -/
def otsAdrs (k : OtsKey) : Adrs :=
  { ({ Adrs.zero with layer := k.layer, tree := k.tree } : Adrs).setTypeAndClear WOTS_HASH with
    keypair := k.leaf }

/-- The one-time keys a hypertree signature at `(tree, leaf)` uses, bottom layer first
(the tree and leaf updates of Algorithm 12). -/
def otsKeys (p : Params) (tree leaf : Nat) : List OtsKey :=
  ((List.range p.d).foldl (fun (st : List OtsKey × Nat × Nat) j =>
    let (keys, tree, leaf) := st
    (keys ++ [⟨j, tree, leaf⟩], tree >>> p.hp, tree % 2 ^ p.hp)) ([], tree, leaf)).1

/-- The one-time keys a signature of `msg` uses, located from public data: the randomizer
`R` at the start of the signature, the message and the public key `PK.seed ‖ PK.root`. -/
def keysOf (p : Params) (pk msg sig : Bytes) : List OtsKey :=
  let digest := Hmsg p (sig.take p.n) (block p pk 0) (block p pk 1) msg
  otsKeys p (digestTree p digest) (digestLeaf p digest)

/-- The WOTS+ signature in the hypertree signature's layer `j`. -/
def otsSlot (p : Params) (sig : Bytes) (j : Nat) : Bytes :=
  (sig.drop (p.n + p.forsSigBytes + j * p.xmssSigBytes)).take (p.len * p.n)

/-- What a released signature of `msg` exposes: each one-time key it uses, with the
one-time signature it carries for that key. -/
def exposures (p : Params) (pk msg sig : Bytes) : List (OtsKey × Bytes) :=
  (keysOf p pk msg sig).map fun k => (k, otsSlot p sig k.layer)

/-- The safety property, over a trace of released `(message, signature)` pairs: no one-time
key ever exposes two different one-time signatures. As a temporal property of the
signing device this is `□ (exposed k s ∧ exposed k s' → s = s')`; for a finite trace it is
a condition on all pairs of its events. -/
def OneTimeSafe (p : Params) (pk : Bytes) (trace : List (Bytes × Bytes)) : Prop :=
  ∀ e ∈ trace, ∀ e' ∈ trace, ∀ k s s',
    (k, s) ∈ exposures p pk e.1 e.2 → (k, s') ∈ exposures p pk e'.1 e'.2 → s = s'

/-! ## Honest signing -/

/-- The message the one-time key signs in every honest signature: on layer 0 the FORS
public key at the key's position, above it the root of the XMSS tree below the key. -/
def otsTarget (p : Params) (sk : Bytes) (k : OtsKey) : Bytes :=
  let skSeed := block p sk 0
  let pkSeed := block p sk 2
  if k.layer = 0 then
    let adrs := { ({ Adrs.zero with tree := k.tree } : Adrs).setTypeAndClear FORS_TREE with
      keypair := k.leaf }
    T p pkSeed { adrs.setTypeAndClear FORS_ROOTS with keypair := adrs.keypair }
      ((List.range p.k).flatMap fun i => forsNode p skSeed i p.a pkSeed adrs)
  else
    xmssNode p skSeed 0 p.hp pkSeed
      { Adrs.zero with layer := k.layer - 1, tree := k.tree * 2 ^ p.hp + k.leaf }

/-- The one-time signature an honest signer releases for the key. -/
def otsSig (p : Params) (sk : Bytes) (k : OtsKey) : Bytes :=
  wotsSign p (otsTarget p sk k) (block p sk 0) (block p sk 2) (otsAdrs k)

/-- Every one-time signature in an honest signature is the key's own: it signs the key's
target, whatever the message and randomness. -/
theorem honest_exposures (p : Params) (hv : p.Valid) (msg sk addrnd : Bytes) :
    ∀ e ∈ exposures p (skPk p sk) msg (slhSignInternal p msg sk addrnd), e.2 = otsSig p sk e.1 := by
  sorry

/-- Honest signing is one-time safe: across any messages and randomness under one key. -/
theorem honest_safe (p : Params) (hv : p.Valid) (sk : Bytes) (requests : List (Bytes × Bytes)) :
    OneTimeSafe p (skPk p sk)
      (requests.map fun (msg, addrnd) => (msg, slhSignInternal p msg sk addrnd)) := by
  sorry

/-! ## Faults and the compute-twice countermeasure -/

/-- A signing request: the message, the randomness and an optional fault. A fault picks one
of the two computations of the signature and replaces its result by an arbitrary function
of the secret key. This covers any deterministic perturbation of that run, at any step. -/
structure Request where
  msg : Bytes
  addrnd : Bytes
  fault : Option (Bool × (Bytes → Bytes)) := none

/-- One of the two computations of a request's signature. -/
def run (p : Params) (sk : Bytes) (q : Request) (second : Bool) : Bytes :=
  match q.fault with
  | some (which, out) => if which = second then out sk else slhSignInternal p q.msg sk q.addrnd
  | none => slhSignInternal p q.msg sk q.addrnd

/-- An unprotected device releases its first computation. -/
def unchecked (p : Params) (sk : Bytes) (q : Request) : Bytes := run p sk q false

/-- The countermeasure: compute twice, release only if both computations agree. -/
def checked (p : Params) (sk : Bytes) (q : Request) : Option Bytes :=
  let a := run p sk q false
  if a = run p sk q true then some a else none

/-- What the checked device releases over a sequence of requests. -/
def released (p : Params) (sk : Bytes) (qs : List Request) : List (Bytes × Bytes) :=
  qs.filterMap fun q => (checked p sk q).map (q.msg, ·)

/-- Without the countermeasure, one fault breaks the invariant: an honest signature and one
faulted signature of the same message expose two one-time signatures under one key. -/
theorem single_fault_breaks (p : Params) (hv : p.Valid) (sk msg addrnd : Bytes) :
    ∃ q : Request, ¬ OneTimeSafe p (skPk p sk)
      [(msg, slhSignInternal p msg sk addrnd), (q.msg, unchecked p sk q)] := by
  sorry

/-- The checked device releases the honest signature or nothing. -/
theorem checked_honest (p : Params) (sk : Bytes) (q : Request) :
    checked p sk q = none ∨ checked p sk q = some (slhSignInternal p q.msg sk q.addrnd) := by
  sorry

/-- The countermeasure keeps the device one-time safe, whatever single fault each request
carries. -/
theorem checked_safe (p : Params) (hv : p.Valid) (sk : Bytes) (qs : List Request) :
    OneTimeSafe p (skPk p sk) (released p sk qs) := by
  sorry

/-- The checked device's answer is the honest signature `σ`, or nothing, according to
whether the faulted run's output equals `σ`. -/
theorem checked_simulated (p : Params) (sk : Bytes) (q : Request) :
    checked p sk q =
      let σ := slhSignInternal p q.msg sk q.addrnd
      match q.fault with
      | none => some σ
      | some (_, out) => if out sk = σ then some σ else none := by
  sorry

/-- For a fault with an output the attacker fixes, the checked device is simulated by the
honest signing oracle: its answer is a function of the honest signature and the request. -/
theorem checked_simulated_known (p : Params) (sk : Bytes) (q : Request) (which : Bool) (out : Bytes)
    (h : q.fault = some (which, fun _ => out)) :
    checked p sk q =
      let σ := slhSignInternal p q.msg sk q.addrnd
      if out = σ then some σ else none := by
  sorry

end Spec.OneTime

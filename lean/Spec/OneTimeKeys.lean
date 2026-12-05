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

/-- The tree on layer `j` of a hypertree signature at tree `t`. -/
def treeAt (p : Params) (t j : Nat) : Nat := t >>> (p.hp * j)

/-- The leaf on layer `j` of a hypertree signature at `(t, l)`. -/
def leafAt (p : Params) (t l : Nat) : Nat → Nat
  | 0 => l
  | j + 1 => treeAt p t j % 2 ^ p.hp

/-- The message the layer-`j` key signs in `htSign p m`. -/
def rootAt (p : Params) (m sk pk : Bytes) (t : Nat) : Nat → Bytes
  | 0 => m
  | j + 1 => xmssNode p sk 0 p.hp pk { Adrs.zero with layer := j, tree := treeAt p t j }

theorem treeAt_succ (p : Params) (t j : Nat) : treeAt p t (j + 1) = treeAt p t j >>> p.hp := by
  simp [treeAt, Nat.mul_succ, Nat.shiftRight_add]

theorem otsKeys_eq (p : Params) (t l : Nat) :
    otsKeys p t l = (List.range p.d).map fun j => ⟨j, treeAt p t j, leafAt p t l j⟩ := by
  suffices H : ∀ c, (List.range c).foldl (fun (st : List OtsKey × Nat × Nat) j =>
      let (keys, tree, leaf) := st
      (keys ++ [⟨j, tree, leaf⟩], tree >>> p.hp, tree % 2 ^ p.hp)) ([], t, l) =
      ((List.range c).map fun j => ⟨j, treeAt p t j, leafAt p t l j⟩, treeAt p t c, leafAt p t l c) by
    unfold otsKeys; rw [H]
  intro c
  induction c with
  | zero => simp [treeAt, leafAt]
  | succ c ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp [treeAt_succ, leafAt]

/-- The state of `htSign` after `c` layers, apart from the signature so far. -/
theorem htState (p : Params) (hv : p.Valid) (m sk pk : Bytes) (t l : Nat) (hl : l < 2 ^ p.hp) :
    ∀ c, ((List.range c).foldl (htLayer p sk pk) ([], m, t, l)).2 =
      (rootAt p m sk pk t c, treeAt p t c, leafAt p t l c) := by
  intro c
  induction c with
  | zero => simp [rootAt, treeAt, leafAt]
  | succ c ih =>
    rw [List.range_succ, List.foldl_append]
    revert ih
    generalize List.foldl (htLayer p sk pk) ([], m, t, l) (List.range c) = S
    obtain ⟨sig, r, tree, leaf⟩ := S
    intro ih
    obtain ⟨rfl, rfl, rfl⟩ : r = _ ∧ tree = _ ∧ leaf = _ := by simpa using ih
    have hlt : leafAt p t l c < 2 ^ p.hp := by
      cases c <;> simp [leafAt, hl, Nat.mod_lt]
    simp only [List.foldl_cons, List.foldl_nil, htLayer]
    rw [xmss_correct p hv _ _ _ _ _ hlt]
    simp [rootAt, treeAt_succ, leafAt]

/-- Layer `j` of a hypertree signature is the XMSS signature that layer of the fold makes. -/
theorem htSign_slice (p : Params) (hv : p.Valid) (m sk pk : Bytes) (t l j : Nat) (hj : j < p.d) :
    ((htSign p m sk pk t l).drop (j * p.xmssSigBytes)).take p.xmssSigBytes =
      xmssSign p ((List.range j).foldl (htLayer p sk pk) ([], m, t, l)).2.1 sk
        ((List.range j).foldl (htLayer p sk pk) ([], m, t, l)).2.2.2 pk
        { Adrs.zero with layer := j, tree := ((List.range j).foldl (htLayer p sk pk) ([], m, t, l)).2.2.1 } := by
  rw [htSign_eq, show p.d = (j + 1) + (p.d - (j + 1)) by omega, List.range_add, List.foldl_append]
  obtain ⟨rest, h⟩ := htLayer_grows p sk pk
    (List.map (fun x => j + 1 + x) (List.range (p.d - (j + 1))))
    ((List.range (j + 1)).foldl (htLayer p sk pk) ([], m, t, l))
  rw [h, List.range_succ, List.foldl_append]
  have hlen := htLayer_length p hv sk pk m t l j
  revert hlen
  generalize List.foldl (htLayer p sk pk) ([], m, t, l) (List.range j) = st
  obtain ⟨sig, root, tree, leaf⟩ := st
  intro hlen
  simp only [List.foldl_cons, List.foldl_nil, htLayer] at hlen ⊢
  rw [← hlen, List.append_assoc, List.drop_left, List.take_left' (xmssSign_length p hv _ _ _ _ _)]

/-- Every one-time signature in an honest signature is the key's own: it signs the key's
target, whatever the message and randomness. -/
theorem honest_exposures (p : Params) (hv : p.Valid) (msg sk addrnd : Bytes) :
    ∀ e ∈ exposures p (skPk p sk) msg (slhSignInternal p msg sk addrnd), e.2 = otsSig p sk e.1 := by
  have hr := PRFmsg_length p hv (block p sk 1) addrnd msg
  unfold exposures keysOf slhSignInternal
  simp only [block_skPk, show (0 + 2 : Nat) = 2 from rfl, show (1 + 2 : Nat) = 3 from rfl]
  generalize PRFmsg p (block p sk 1) addrnd msg = r at hr ⊢
  simp only [List.append_assoc, List.take_left' hr]
  generalize Hmsg p r (block p sk 2) (block p sk 3) msg = D
  rw [fors_correct p hv]
  have hF := forsSign_length p hv (D.take p.mdBytes) (block p sk 0) (block p sk 2)
    { { Adrs.zero with tree := digestTree p D }.setTypeAndClear FORS_TREE with keypair := digestLeaf p D }
  generalize forsSign p (D.take p.mdBytes) (block p sk 0) (block p sk 2) _ = sF at hF ⊢
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
  rw [otsKeys_eq] at hk
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
  rw [List.mem_range] at hj
  have hX : p.len * p.n ≤ p.xmssSigBytes := by
    simp only [Params.xmssSigBytes, Nat.add_mul]; omega
  have skip_left : ∀ (a b : Bytes) (i : Nat), (a ++ b).drop (a.length + i) = b.drop i := by
    intro a b i; simp [List.drop_append]
  simp only [otsSlot]
  rw [show p.n + p.forsSigBytes + j * p.xmssSigBytes = r.length + (sF.length + j * p.xmssSigBytes) by omega,
    skip_left, skip_left, show p.len * p.n = min (p.len * p.n) p.xmssSigBytes by omega,
    ← List.take_take, htSign_slice p hv _ _ _ _ _ _ hj, htState p hv _ _ _ _ _ (digestLeaf_lt p hv D),
    xmssSign, List.take_left' (wotsSign_length p hv _ _ _ _)]
  unfold otsSig otsAdrs
  congr 1
  cases j with
  | zero => simp [otsTarget, rootAt, treeAt, leafAt]
  | succ j =>
    simp only [otsTarget, rootAt, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [treeAt_succ, leafAt, Nat.shiftRight_eq_div_pow, Nat.div_add_mod']

/-- Honest signing is one-time safe: across any messages and randomness under one key. -/
theorem honest_safe (p : Params) (hv : p.Valid) (sk : Bytes) (requests : List (Bytes × Bytes)) :
    OneTimeSafe p (skPk p sk)
      (requests.map fun (msg, addrnd) => (msg, slhSignInternal p msg sk addrnd)) := by
  intro e he e' he' k s s' hs hs'
  obtain ⟨⟨m, r⟩, -, rfl⟩ := List.mem_map.1 he
  obtain ⟨⟨m', r'⟩, -, rfl⟩ := List.mem_map.1 he'
  exact (honest_exposures p hv m sk r _ hs).trans (honest_exposures p hv m' sk r' _ hs').symm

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
  generalize hσ : slhSignInternal p msg sk addrnd = σ
  have hlen : σ.length = p.sigBytes := hσ ▸ slhSignInternal_length p hv msg sk addrnd
  obtain ⟨o, ho⟩ : ∃ o, p.n + p.forsSigBytes = o := ⟨_, rfl⟩
  obtain ⟨σ', hσ'⟩ : ∃ x, σ.set o (σ[o]! + 1) = x := ⟨_, rfl⟩
  refine ⟨{ msg, addrnd, fault := some (false, fun _ => σ') }, fun safe => ?_⟩
  have hL : 0 < p.len * p.n := by
    have := hv.n_cases
    exact Nat.mul_pos (by simp [Params.len, Params.len2]) (by omega)
  have hoσ : o < σ.length := by
    have := hv.d_ge
    have : p.xmssSigBytes ≤ p.d * p.xmssSigBytes := Nat.le_mul_of_pos_left _ (by omega)
    have : p.len * p.n ≤ p.xmssSigBytes := by simp only [Params.xmssSigBytes, Nat.add_mul]; omega
    rw [hlen, ← sigBytes_parts p hv]; omega
  have hR : σ'.take p.n = σ.take p.n := by
    rw [← hσ', List.take_set]; exact List.set_eq_of_length_le (by simp; omega)
  have hkeys : keysOf p (skPk p sk) msg σ' = keysOf p (skPk p sk) msg σ := by simp only [keysOf, hR]
  obtain ⟨k, hk, hk0⟩ : ∃ k ∈ keysOf p (skPk p sk) msg σ, k.layer = 0 := by
    simp only [keysOf, otsKeys_eq, List.mem_map, List.mem_range]
    exact ⟨_, ⟨0, by have := hv.d_ge; omega, rfl⟩, rfl⟩
  have expose : ∀ sig, keysOf p (skPk p sk) msg sig = keysOf p (skPk p sk) msg σ →
      (k, otsSlot p sig 0) ∈ exposures p (skPk p sk) msg sig := by
    intro sig h
    unfold exposures
    rw [h]
    exact List.mem_map.2 ⟨k, hk, by rw [hk0]⟩
  have hu : unchecked p sk { msg, addrnd, fault := some (false, fun _ => σ') } = σ' := rfl
  rw [hu] at safe
  have same : otsSlot p σ 0 = otsSlot p σ' 0 :=
    safe (msg, σ) (by simp) (msg, σ') (by simp) k _ _ (expose σ rfl) (expose σ' hkeys)
  have first : ∀ sig : Bytes, (otsSlot p sig 0)[0]? = sig[o]? := by
    intro sig; simp [otsSlot, hL, ho]
  have := congrArg (·[0]?) same
  simp only [first, ← hσ', List.getElem?_set_self hoσ, List.getElem?_eq_getElem hoσ,
    getElem!_pos σ o hoσ, Option.some.injEq] at this
  have hb := congrArg BitVec.toNat this
  have := (σ[o]).isLt
  simp at hb
  omega

/-- The checked device releases the honest signature or nothing. -/
theorem checked_honest (p : Params) (sk : Bytes) (q : Request) :
    checked p sk q = none ∨ checked p sk q = some (slhSignInternal p q.msg sk q.addrnd) := by
  unfold checked run
  rcases q.fault with _ | ⟨_ | _, out⟩ <;> simp [em, or_comm]

/-- The countermeasure keeps the device one-time safe, whatever single fault each request
carries. -/
theorem checked_safe (p : Params) (hv : p.Valid) (sk : Bytes) (qs : List Request) :
    OneTimeSafe p (skPk p sk) (released p sk qs) := by
  have honest : ∀ e ∈ released p sk qs, ∃ r, e.2 = slhSignInternal p e.1 sk r := by
    intro e he
    obtain ⟨q, -, hq⟩ := List.mem_filterMap.1 he
    rcases checked_honest p sk q with h | h <;> rw [h] at hq
    · simp at hq
    · cases hq; exact ⟨q.addrnd, rfl⟩
  intro e he e' he' k s s' hs hs'
  obtain ⟨r, hr⟩ := honest e he
  obtain ⟨r', hr'⟩ := honest e' he'
  rw [hr] at hs; rw [hr'] at hs'
  exact (honest_exposures p hv _ sk r _ hs).trans (honest_exposures p hv _ sk r' _ hs').symm

/-- The checked device's answer is the honest signature `σ`, or nothing, according to
whether the faulted run's output equals `σ`. -/
theorem checked_simulated (p : Params) (sk : Bytes) (q : Request) :
    checked p sk q =
      let σ := slhSignInternal p q.msg sk q.addrnd
      match q.fault with
      | none => some σ
      | some (_, out) => if out sk = σ then some σ else none := by
  unfold checked run
  rcases q.fault with _ | ⟨_ | _, out⟩ <;> simp only [eq_comm] <;> split <;> simp_all

/-- For a fault with an output the attacker fixes, the checked device is simulated by the
honest signing oracle: its answer is a function of the honest signature and the request. -/
theorem checked_simulated_known (p : Params) (sk : Bytes) (q : Request) (which : Bool) (out : Bytes)
    (h : q.fault = some (which, fun _ => out)) :
    checked p sk q =
      let σ := slhSignInternal p q.msg sk q.addrnd
      if out = σ then some σ else none := by
  rw [checked_simulated, h]

end Spec.OneTime

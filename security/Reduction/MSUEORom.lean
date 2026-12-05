import Reduction.MSUEO
import Reduction.ExclusiveOwnership

/-!
# M-S-UEO with `H_msg` a random oracle: the two-root binding game

`Reduction.MSUEO` splits an M-S-UEO win (one signature `σ` valid under two adversarial keys
`pk₁ ≠ pk₂`) by whether the two roots are equal. Equal roots give a `Thash` collision across
seeds. Different roots force `σ` to solve two fixed-point equations
`root_i = Root_{seed_i}(σ, H_msg(R, seed_i, root_i, m_i))`. With `Thash` fixed, no statistical
bound holds for that case.

This file models `H_msg` as a random oracle, as `Reduction.ExclusiveOwnership` does, and
reduces the different-roots case to a named game on the root-recomputation function alone.

**The two-root binding game** (`twoRootExp`, `twoRootWin`, `twoRootAdvantage`). It is
parameterized by a nonce type `N`. The adversary has a random oracle
`O : PK.seed × PK.root × N → digest`. Each query commits to a key `(seed, root)` and receives a
fresh uniform digest for it. The adversary wins if it outputs two committed keys with different
roots, `(seed₁, root₁, n₁)` and `(seed₂, root₂, n₂)`, and one signature `σ` that verifies under
both from their digests: `verD σ pk_i (O(seed_i, root_i, n_i)) = true` for `i = 1, 2`. Only the
FORS and hypertree parts of `σ` and `Thash` matter. `H_msg`, the randomizer and the messages do
not appear.

**The reduction** (`msueoToTwoRoot`) relabels each `H_msg` query `(R, seed, root, M)` as
`O(seed, root, (R, M))`. `msueoRom_roots_eq` shows it is exact: the probability of an M-S-UEO
win with different roots equals the two-root advantage of `msueoToTwoRoot A`. With the
equal-roots case this gives `msueoRom_bound`:

  `Pr[M-S-UEO] ≤ Pr[cross-seed Thash collision] + twoRootAdvantage (msueoToTwoRoot A)`.

**Why a named game rather than an ideal-`Thash` bound.** In the ideal-`Thash` model the
different-roots case would need an extraction argument over the whole hypertree. Every
recomputation call must have been queried before the digest that selects it. One then has to
show that a fixed `σ` reaches a committed root for a fresh digest only with probability about
`2^{-(k·a + h)}`. The `Ideal/` machinery is specific to SHA2-128s compression functions and has
no two-seed extraction. We state the property as an assumption instead, following the usual
SM-DT-TCR / SM-DT-PRE style: a named game and a named reduction.

**Why the assumption is plausible, and not trivially false.**
* One commitment is always openable: build an honest key with root `root₁`, query its digest,
  sign it. The game asks for two commitments with different roots opened by the **same** `σ`.
* The commitments must come before the digests. If the digests were known first, the game would
  be trivial: sign `d₁` under an honest key, then set `root₂ := Root_{seed₂}(σ, d₂)`. The random
  oracle on `(seed, root, n)` rules this out. This is the same root-in-`H_msg` binding that
  gives S-CEO.
* Same seed, different roots: if the two digests agreed on every bit verification reads, both
  recomputations would give the same root (`msueo_sameSeed`). So `σ` must work from two
  essentially independent random index sets. Under different seeds, the two recomputations
  hash the shared values of `σ` with different keyed functions.
* In both cases, winning means making a recomputation from a fresh random digest land on a value
  fixed in advance. That is a multi-target, adaptively chosen form of the preimage and
  second-preimage problems behind SM-DT-PRE and SM-DT-TCR. Here the targets are the
  adversary's own committed roots, and the inputs are constrained by sharing one `σ` across
  both keys. We know of no attack better than generic search, and of no reduction to SM-DT-TCR
  or SM-DT-PRE: the targets are adversarial, so the standard single-function games do not apply
  directly.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security
open scoped ENNReal

/-! ## Relabeling a random oracle along an equivalence of domains -/

namespace OracleComp

variable {D D' Rg : Type} [DecidableEq D] [DecidableEq D'] [SampleableType Rg]

/-- Forward every query along `e`. -/
def relabelImpl (e : D → D') :
    QueryImpl (OracleSpec.ofFn fun _ : D => Rg) (OracleComp (OracleSpec.ofFn fun _ : D' => Rg)) :=
  fun t => liftM ((OracleSpec.ofFn fun _ : D' => Rg).query (e t))

/-- Transport a cache along `e`. -/
def trCache (e : D ≃ D') (c : (OracleSpec.ofFn fun _ : D => Rg).QueryCache) :
    (OracleSpec.ofFn fun _ : D' => Rg).QueryCache :=
  QueryCache.ofFn fun y => c (e.symm y)

omit [SampleableType Rg] in
theorem trCache_cacheQuery (e : D ≃ D') (c : (OracleSpec.ofFn fun _ : D => Rg).QueryCache)
    (t : D) (u : Rg) :
    trCache e (c.cacheQuery t u) = (trCache e c).cacheQuery (e t) u := by
  refine QueryCache.ext fun y => ?_
  by_cases hy : y = e t
  · subst hy
    simp only [trCache, QueryCache.ofFn_apply]
    rw [show e.symm (e t) = t from e.symm_apply_apply t, QueryCache.cacheQuery_self,
      QueryCache.cacheQuery_self]
  · have hy' : e.symm y ≠ t := fun h => hy (by rw [← h]; simp)
    simp only [trCache, QueryCache.ofFn_apply]
    rw [QueryCache.cacheQuery_of_ne _ _ hy', QueryCache.cacheQuery_of_ne _ _ hy]
    rfl

/-- The lazy random oracle is invariant under relabeling its domain. -/
theorem relabel_run {α : Type} (e : D ≃ D') (oa : OracleComp (OracleSpec.ofFn fun _ : D => Rg) α)
    (c : (OracleSpec.ofFn fun _ : D => Rg).QueryCache) :
    (simulateQ randomOracle (simulateQ (relabelImpl e) oa)).run (trCache e c) =
      (fun z => (z.1, trCache e z.2)) <$> (simulateQ randomOracle oa).run c := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    have hq : simulateQ randomOracle (relabelImpl (Rg := Rg) e t) =
        (randomOracle : QueryImpl (OracleSpec.ofFn fun _ : D' => Rg) _) (e t) := by
      unfold relabelImpl; rw [simulateQ_spec_query]
    rw [hq, randomOracle.run_eq, randomOracle.run_eq]
    have hc : (trCache e c) (e t) = c t := by
      simp only [trCache, QueryCache.ofFn_apply]
      rw [show e.symm (e t) = t from e.symm_apply_apply t]
    rw [hc]
    cases h : c t with
    | some u => simp [ih]
    | none =>
      simp only [bind_assoc, pure_bind]
      refine bind_congr fun u => ?_
      rw [← trCache_cacheQuery, ih]

omit [DecidableEq D] [DecidableEq D'] [SampleableType Rg] in
theorem trCache_empty (e : D ≃ D') :
    trCache e (∅ : (OracleSpec.ofFn fun _ : D => Rg).QueryCache) = ∅ := rfl

theorem randomOracle_run'_map {α β : Type} (f : α → β)
    (oa : OracleComp (OracleSpec.ofFn fun _ : D' => Rg) α) :
    (simulateQ randomOracle (f <$> oa)).run' ∅ = f <$> (simulateQ randomOracle oa).run' ∅ := by
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

theorem relabel_run' {α : Type} (e : D ≃ D') (oa : OracleComp (OracleSpec.ofFn fun _ : D => Rg) α) :
    (simulateQ randomOracle (simulateQ (relabelImpl e) oa)).run' ∅ =
      (simulateQ randomOracle oa).run' ∅ := by
  rw [StateT.run'_eq, StateT.run'_eq, ← trCache_empty e, relabel_run, Functor.map_map]

end OracleComp

namespace Reduction.Ceo

variable {vp : ValidatedParams} (prims : Primitives vp.params)

section Msueo

variable [DecidableEq prims.Y] [DecidableEq prims.PkSeed]

omit [DecidableEq prims.PkSeed] in
/-- Verification from a digest is the comparison of the recomputed root with `PK.root`. -/
theorem verD_eq_decide (sig : GeneralScheme.SignatureCore vp prims.core)
    (pk : PublicKeyCore prims.core) (d : Bytes vp.params.m) :
    verD prims sig pk d = decide (GeneralHypertree.pkFromSig vp prims
      (forsPkFromSig prims sig.fors (splitDigest vp.params d).md.toList pk.pkSeed
        (splitDigest vp.params d).forsAdrs) sig.hypertree pk.pkSeed (splitDigest vp.params d) =
          pk.pkRoot) := by
  unfold verD verRest GeneralHypertree.verifyM
  rw [col_sim_bind, col_sim_bind]
  rfl

omit [DecidableEq prims.PkSeed] in
/-- **M-S-UEO from digests, equal roots.** If `σ` verifies under two different keys with equal
roots from digests `d₁`, `d₂`, the seeds differ and the two recomputations contain a `Thash`
collision across seeds. -/
theorem msueo_verD_extract (pk pk' : PublicKeyCore prims.core)
    (sig : GeneralScheme.SignatureCore vp prims.core) (d d' : Bytes vp.params.m) (hne : pk ≠ pk')
    (hv : verD prims sig pk d = true) (hv' : verD prims sig pk' d' = true)
    (hroot : pk.pkRoot = pk'.pkRoot) :
    pk.pkSeed ≠ pk'.pkSeed ∧
      msueo_Coll pk.pkSeed pk'.pkSeed (msueo_partsCalls pk.pkSeed sig (splitDigest vp.params d))
        (msueo_partsCalls pk'.pkSeed sig (splitDigest vp.params d')) := by
  have hs : pk.pkSeed ≠ pk'.pkSeed := by
    intro hs
    apply hne
    cases pk; cases pk'
    simp only at hs hroot
    rw [hs, hroot]
  rw [verD_eq_decide] at hv hv'
  obtain ⟨c, hc, he⟩ := msueo_root_out_parts pk.pkSeed pk.pkRoot sig _ (of_decide_eq_true hv)
  obtain ⟨c', hc', he'⟩ := msueo_root_out_parts pk'.pkSeed pk'.pkRoot sig _ (of_decide_eq_true hv')
  exact ⟨hs, c, hc, c', hc', fun h => hs (congrArg Prod.fst h), he.trans (hroot.trans he'.symm)⟩

/-! ## The M-S-UEO experiment with `H_msg` a random oracle -/

/-- The experiment: run the adversary, then make the two verification queries. By `ro_verify`,
verifying `(mᵢ, σ)` under `pkᵢ` with `H_msg` a random oracle is this query followed by
`verD σ pkᵢ`. -/
def msueoRomExp (A : OracleComp (hSpec prims) (MsueoOut vp prims)) :
    OracleComp (hSpec prims) (MsueoOut vp prims × Bytes vp.params.m × Bytes vp.params.m) := do
  let o ← A
  let d1 ← liftM ((hSpec prims).query (o.2.2.2.2.randomness, o.1.pkSeed, o.1.pkRoot, o.2.1))
  let d2 ← liftM ((hSpec prims).query
    (o.2.2.2.2.randomness, o.2.2.1.pkSeed, o.2.2.1.pkRoot, o.2.2.2.1))
  pure (o, d1, d2)

/-- The adversary wins: two different keys, and its signature valid under both. -/
def msueoRomWin (r : MsueoOut vp prims × Bytes vp.params.m × Bytes vp.params.m) : Prop :=
  r.1.1 ≠ r.1.2.2.1 ∧ verD prims r.1.2.2.2.2 r.1.1 r.2.1 = true ∧
    verD prims r.1.2.2.2.2 r.1.2.2.1 r.2.2 = true

/-- The two recomputations contain a `Thash` collision across the two seeds. -/
def msueoRomColl (r : MsueoOut vp prims × Bytes vp.params.m × Bytes vp.params.m) : Prop :=
  msueo_Coll r.1.1.pkSeed r.1.2.2.1.pkSeed
    (msueo_partsCalls r.1.1.pkSeed r.1.2.2.2.2 (splitDigest vp.params r.2.1))
    (msueo_partsCalls r.1.2.2.1.pkSeed r.1.2.2.2.2 (splitDigest vp.params r.2.2))

/-! ## The two-root binding game -/

/-- A commitment `(PK.seed, PK.root, nonce)`. -/
abbrev TwoRootIn (N : Type) := prims.PkSeed × prims.Y × N

/-- The commitment oracle: a random oracle from commitments to digests. -/
abbrev twoRootSpec (N : Type) : OracleSpec (TwoRootIn prims N) :=
  OracleSpec.ofFn (fun _ : TwoRootIn prims N => Bytes vp.params.m)

/-- What a two-root adversary outputs: two commitments and one signature. -/
abbrev TwoRootOut (N : Type) :=
  TwoRootIn prims N × TwoRootIn prims N × GeneralScheme.SignatureCore vp prims.core

/-- The two-root experiment: run the adversary, then read the digests of its two commitments. -/
def twoRootExp {N : Type} (B : OracleComp (twoRootSpec prims N) (TwoRootOut prims N)) :
    OracleComp (twoRootSpec prims N) (TwoRootOut prims N × Bytes vp.params.m × Bytes vp.params.m) := do
  let o ← B
  let d1 ← liftM ((twoRootSpec prims N).query o.1)
  let d2 ← liftM ((twoRootSpec prims N).query o.2.1)
  pure (o, d1, d2)

/-- The two-root adversary wins: the roots differ, and its signature verifies under both
committed keys from their digests. -/
def twoRootWin {N : Type}
    (r : TwoRootOut prims N × Bytes vp.params.m × Bytes vp.params.m) : Prop :=
  r.1.1.2.1 ≠ r.1.2.1.2.1 ∧
    verD prims r.1.2.2 ⟨r.1.1.1, r.1.1.2.1⟩ r.2.1 = true ∧
    verD prims r.1.2.2 ⟨r.1.2.1.1, r.1.2.1.2.1⟩ r.2.2 = true

/-- **The two-root binding advantage**: the probability that `B` commits two keys with
different roots and opens both with one signature. -/
noncomputable def twoRootAdvantage {N : Type} [DecidableEq N]
    (B : OracleComp (twoRootSpec prims N) (TwoRootOut prims N)) : ℝ≥0∞ :=
  Pr{let r ← (simulateQ randomOracle (twoRootExp prims B)).run' ∅}[twoRootWin prims r]

/-- `H_msg` inputs `(R, seed, root, M)` as commitments `(seed, root, (R, M))`. -/
def hInEquiv : HIn prims ≃ TwoRootIn prims (prims.Y × List Byte) where
  toFun x := (x.2.1, x.2.2.1, (x.1, x.2.2.2))
  invFun y := (y.2.2.1, y.1, y.2.1, y.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The reduction.** Run the M-S-UEO adversary with each `H_msg` query forwarded as the
commitment `(seed, root, (R, M))`, and output its two keys with nonces `(R, mᵢ)`. -/
def msueoToTwoRoot (A : OracleComp (hSpec prims) (MsueoOut vp prims)) :
    OracleComp (twoRootSpec prims (prims.Y × List Byte)) (TwoRootOut prims (prims.Y × List Byte)) :=
  (fun o => ((o.1.pkSeed, o.1.pkRoot, (o.2.2.2.2.randomness, o.2.1)),
      (o.2.2.1.pkSeed, o.2.2.1.pkRoot, (o.2.2.2.2.randomness, o.2.2.2.1)), o.2.2.2.2)) <$>
    simulateQ (relabelImpl (Rg := Bytes vp.params.m) (hInEquiv prims)) A

omit [DecidableEq prims.Y] [DecidableEq prims.PkSeed] in
theorem twoRootExp_msueoToTwoRoot (A : OracleComp (hSpec prims) (MsueoOut vp prims)) :
    twoRootExp prims (msueoToTwoRoot prims A) =
      (fun r => (((r.1.1.pkSeed, r.1.1.pkRoot, (r.1.2.2.2.2.randomness, r.1.2.1)),
          (r.1.2.2.1.pkSeed, r.1.2.2.1.pkRoot, (r.1.2.2.2.2.randomness, r.1.2.2.2.1)),
            r.1.2.2.2.2), r.2.1, r.2.2)) <$>
        simulateQ (relabelImpl (Rg := Bytes vp.params.m) (hInEquiv prims)) (msueoRomExp prims A) := by
  unfold twoRootExp msueoToTwoRoot msueoRomExp
  simp only [simulateQ_bind, simulateQ_pure, bind_map_left, map_bind, map_pure]
  rfl

/-- **The reduction is exact.** The probability that an M-S-UEO adversary wins with two
different roots equals the two-root advantage of `msueoToTwoRoot A`. -/
theorem msueoRom_roots_eq (A : OracleComp (hSpec prims) (MsueoOut vp prims)) :
    Pr{let r ← (simulateQ randomOracle (msueoRomExp prims A)).run' ∅}[msueoRomWin prims r ∧
        r.1.1.pkRoot ≠ r.1.2.2.1.pkRoot] =
      twoRootAdvantage prims (msueoToTwoRoot prims A) := by
  unfold twoRootAdvantage
  rw [twoRootExp_msueoToTwoRoot, randomOracle_run'_map, relabel_run', prEvent_map]
  refine prEvent_congr _ _ _ fun r => ?_
  simp only [msueoRomWin, twoRootWin]
  constructor
  · rintro ⟨⟨-, h1, h2⟩, hr⟩
    exact ⟨hr, h1, h2⟩
  · rintro ⟨hr, h1, h2⟩
    exact ⟨⟨fun h => hr (congrArg PublicKeyCore.pkRoot h), h1, h2⟩, hr⟩

/-- **M-S-UEO with `H_msg` a random oracle.** For every M-S-UEO adversary `A`, the probability
of a win is at most the probability that the two recomputations contain a `Thash` collision
across seeds, plus the two-root binding advantage of the named reduction `msueoToTwoRoot A`. -/
theorem msueoRom_bound (A : OracleComp (hSpec prims) (MsueoOut vp prims)) :
    Pr{let r ← (simulateQ randomOracle (msueoRomExp prims A)).run' ∅}[msueoRomWin prims r] ≤
      Pr{let r ← (simulateQ randomOracle (msueoRomExp prims A)).run' ∅}[msueoRomColl prims r] +
        twoRootAdvantage prims (msueoToTwoRoot prims A) := by
  rw [← msueoRom_roots_eq]
  refine le_trans (prEvent_mono _ _ _ fun r hw => ?_) (prEvent_or_le _ _ _)
  by_cases hr : r.1.1.pkRoot = r.1.2.2.1.pkRoot
  · exact Or.inl (msueo_verD_extract prims _ _ _ _ _ hw.1 hw.2.1 hw.2.2 hr).2
  · exact Or.inr ⟨hw, hr⟩

end Msueo

end Reduction.Ceo

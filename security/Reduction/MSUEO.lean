import Reduction.MessageBinding

/-!
# Malicious-strong universal exclusive ownership (BUFF, M-S-UEO)

M-S-UEO (Cremers, Düzlü, Fiedler, Fischlin, Janson, "BUFFing signature schemes beyond
unforgeability and the case of post-quantum signatures", S&P 2021; game `Exp^{M-S-UEO}` as
restated in Düzlü–Fiedler–Fischlin, SAC 2024, Fig. 3): the adversary outputs
`(m₁, m₂, σ, pk₁, pk₂)` and wins if `pk₁ ≠ pk₂`, `Verify(pk₁, m₁, σ) = 1` and
`Verify(pk₂, m₂, σ) = 1`. Both keys are its own; `m₁ = m₂` is allowed.

For SLH-DSA, verification of `σ = (R, SIG_FORS, SIG_HT)` under `pk = (PK.seed, PK.root)`
recomputes a root from `σ` and the digest `H_msg(R, PK.seed, PK.root, M)` and compares it with
`PK.root`. Two keys `pk₁ ≠ pk₂` split into two cases.

* **Equal roots** (`msueo_extract`). The seeds then differ, and both recomputed roots are the
  output of the last tweakable-hash call of their verification. So the two verifications contain
  calls `(PK.seed₁, tweak₁, x₁)` and `(PK.seed₂, tweak₂, x₂)` with equal `Thash` output: a
  collision of `Thash` across public seeds (`msueo_Coll`). This is deterministic, like
  `messageBinding_extract`.
* **Different roots.** Nothing is forced. Each root is an `H_msg` input, so `σ` must satisfy
  two fixed-point equations `root_i = Root_{seed_i}(σ, H_msg(R, seed_i, root_i, m_i))`. With equal
  seeds the two digests must differ on the bits verification reads (`msueo_sameSeed`): if they
  agreed, both verifications would recompute the same root. That is a necessary condition,
  not a bound.

  This case has **no statistical bound** in the model of `Reduction.ExclusiveOwnership`
  (`H_msg` a random oracle, `Thash` a fixed function, adversaries unbounded). In S-CEO the
  signature is the honest one, a function of the oracle table. Here `σ` is chosen after both
  digests are known. For a `Thash` that looks random, the signatures satisfying one root
  equation make up about a `2^{-8n}` fraction of the signature space (`n` the hash length in
  bytes). The signature space has thousands of bits, so signatures satisfying both equations
  almost always exist, and an unbounded adversary can search for one. Any proof of this case
  needs a computational assumption on `Thash` (or `Thash` modeled ideally), not an `H_msg`
  random-oracle argument. We do not formalize this existence claim.

`msueo_bound` is the union bound over an adversary's output: the winning probability is at most
the probability of a cross-seed `Thash` collision plus the probability of winning with two
different roots. With `H_msg` a random oracle, `Reduction.MSUEORom` bounds the second term by
the advantage of a named reduction against a named game on the root recomputation (the two-root
binding game).
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security

namespace Reduction

variable {vp : ValidatedParams} {prims : Primitives vp.params}

/-! ## Collisions across public seeds -/

/-- Two logs, made under seeds `s` and `s'`, contain calls with equal `Thash` output that are
different as `(seed, tweak, input)` triples. With `s ≠ s'` every equal-output pair counts. -/
def msueo_Coll (s s' : prims.PkSeed) (L L' : List (prims.AdrsKey × List prims.Y)) : Prop :=
  ∃ c ∈ L, ∃ c' ∈ L', (s, c) ≠ (s', c') ∧ prims.Thash s c.1 c.2 = prims.Thash s' c'.1 c'.2

/-! ## The recovered root is the output of a logged call -/

/-- A climb returns its start node (empty path) or the output of one of its calls. -/
theorem msueo_climb_out (pk : prims.PkSeed) :
    ∀ (auth : List prims.Y) (nA : ℕ → ℕ → Adrs) (idx : ℕ) (n : prims.Y),
    (∃ c ∈ col_calls (PerfectMerkleTree.climbM
        (fun z t l r => PublicHash.h prims.core pk (nA z t) l r) idx n auth :
          OracleComp (publicHashSpec prims.core) prims.Y),
        prims.Thash pk c.1 c.2 = simulateQ (PublicHash.impl prims) (PerfectMerkleTree.climbM
          (fun z t l r => PublicHash.h prims.core pk (nA z t) l r) idx n auth :
            OracleComp (publicHashSpec prims.core) prims.Y)) ∨
      simulateQ (PublicHash.impl prims) (PerfectMerkleTree.climbM
          (fun z t l r => PublicHash.h prims.core pk (nA z t) l r) idx n auth :
            OracleComp (publicHashSpec prims.core) prims.Y) = n := by
  intro auth
  induction auth with
  | nil => intro nA idx n; exact Or.inr rfl
  | cons a r ih =>
    intro nA idx n
    rw [mb_climbM_cons, col_sim_bind, PublicHash.simulateQ_h]
    set l := if idx % 2 = 0 then n else a
    set r1 := if idx % 2 = 0 then a else n
    have hc : (prims.adrsToKey (nA 1 (idx / 2)), [l, r1]) ∈ col_calls
        (PublicHash.h prims.core pk (nA 1 (idx / 2)) l r1 >>= fun p =>
          PerfectMerkleTree.climbM
            (fun z t l r => PublicHash.h prims.core pk (nA (z + 1) t) l r) (idx / 2) p r :
          OracleComp (publicHashSpec prims.core) prims.Y) :=
      col_mem_bind_left _ (by rw [col_calls_h]; exact List.mem_singleton_self _)
    left
    rcases ih (fun z t => nA (z + 1) t) (idx / 2) (prims.H pk (nA 1 (idx / 2)) l r1) with
      ⟨c, hc', he⟩ | he
    · refine ⟨c, col_mem_bind_right _ ?_, he⟩
      rw [PublicHash.simulateQ_h]; exact hc'
    · exact ⟨_, hc, he.symm⟩

/-- The XMSS root recovered from a signature is the output of one of the recovery's calls. -/
theorem msueo_xmss_out (pk : prims.PkSeed) (idx : ℕ) (g : XmssSig vp.params prims.core)
    (m : prims.Y) (A : Adrs) :
    ∃ c ∈ col_calls (xmssPkFromSigM prims.core idx g m pk A :
        OracleComp (publicHashSpec prims.core) prims.Y),
      prims.Thash pk c.1 c.2 = xmssPkFromSig prims idx g m pk A := by
  have hprog : (xmssPkFromSigM prims.core idx g m pk A :
        OracleComp (publicHashSpec prims.core) prims.Y) =
      ((wotsPkFromSigTopsM prims.core g.wots m pk (wotsLeafAdrs A idx) :
          OracleComp (publicHashSpec prims.core) (Vector prims.Y vp.params.len)) >>= fun tops =>
        PublicHash.tl prims.core pk (wotsPkAdrs (wotsLeafAdrs A idx)) tops.toList) >>=
      fun leaf => PerfectMerkleTree.climbM
        (fun z t l r => PublicHash.h prims.core pk (xmssNodeAdrs A z t) l r) idx leaf
        g.auth.toList := rfl
  have hleaf : simulateQ (PublicHash.impl prims)
        ((wotsPkFromSigTopsM prims.core g.wots m pk (wotsLeafAdrs A idx) :
          OracleComp (publicHashSpec prims.core) (Vector prims.Y vp.params.len)) >>= fun tops =>
        PublicHash.tl prims.core pk (wotsPkAdrs (wotsLeafAdrs A idx)) tops.toList) =
      prims.Tl pk (wotsPkAdrs (wotsLeafAdrs A idx))
        (wotsPkFromSigTops prims g.wots m pk (wotsLeafAdrs A idx)).toList := by
    rw [col_sim_bind, PublicHash.simulateQ_tl]
    rfl
  have hval : xmssPkFromSig prims idx g m pk A =
      simulateQ (PublicHash.impl prims) (xmssPkFromSigM prims.core idx g m pk A :
        OracleComp (publicHashSpec prims.core) prims.Y) := rfl
  rw [hval, hprog, col_sim_bind, hleaf]
  rcases msueo_climb_out pk g.auth.toList (xmssNodeAdrs A) idx _ with ⟨c, hc, he⟩ | he
  · refine ⟨c, col_mem_bind_right _ ?_, he⟩
    rw [hleaf]; exact hc
  · refine ⟨(prims.adrsToKey (wotsPkAdrs (wotsLeafAdrs A idx)),
      (wotsPkFromSigTops prims g.wots m pk (wotsLeafAdrs A idx)).toList), ?_, he.symm⟩
    exact col_mem_bind_left _ (col_mem_bind_right _
      (by rw [col_calls_tl]; exact List.mem_singleton_self _))

section Main

variable [DecidableEq prims.Y]

/-- The tweakable-hash calls of verification at digest parts `q` under seed `pkSeed`. -/
def msueo_partsCalls (pkSeed : prims.PkSeed) (sig : GeneralScheme.SignatureCore vp prims.core)
    (q : DigestParts vp.params) : List (prims.AdrsKey × List prims.Y) :=
  col_calls (forsPkFromSigM prims.core sig.fors q.md.toList pkSeed q.forsAdrs :
      OracleComp (publicHashSpec prims.core) prims.Y) ++
    col_calls (GeneralHypertree.pkFromSigM vp prims.core
      (forsPkFromSig prims sig.fors q.md.toList pkSeed q.forsAdrs) sig.hypertree pkSeed q :
        OracleComp (publicHashSpec prims.core) prims.Y)

omit [DecidableEq prims.Y] in
/-- A root recomputed at digest parts `q` is the output of one of the recomputation's calls. -/
theorem msueo_root_out_parts (pkSeed : prims.PkSeed) (root : prims.Y)
    (sig : GeneralScheme.SignatureCore vp prims.core) (q : DigestParts vp.params)
    (h1 : GeneralHypertree.pkFromSig vp prims (forsPkFromSig prims sig.fors q.md.toList pkSeed
      q.forsAdrs) sig.hypertree pkSeed q = root) :
    ∃ c ∈ msueo_partsCalls pkSeed sig q, prims.Thash pkSeed c.1 c.2 = root := by
  set M := forsPkFromSig prims sig.fors q.md.toList pkSeed q.forsAdrs
  obtain ⟨hroot, hsub⟩ := col_pkFromSig pkSeed q sig.hypertree M
  rw [hroot] at h1
  have hd := vp.valid.d_pos
  obtain ⟨d0, hd0⟩ : ∃ d0, vp.params.d = d0 + 1 := ⟨vp.params.d - 1, by omega⟩
  let j : Fin vp.params.d := ⟨d0, by omega⟩
  have e : layerMsg pkSeed q sig.hypertree M vp.params.d =
      layerMsg pkSeed q sig.hypertree M (j.val + 1) :=
    congrArg (layerMsg pkSeed q sig.hypertree M) hd0
  rw [e, col_layerMsg_succ] at h1
  obtain ⟨c, hc, he⟩ := msueo_xmss_out pkSeed (LayerPosition.atLayer vp q j).leaf.val
    sig.hypertree[j.val] (layerMsg pkSeed q sig.hypertree M j.val) (LayerPosition.atLayer vp q j).toAdrs
  have hc' : c ∈ col_calls (col_layerProg pkSeed q sig.hypertree M j) := hc
  have he' : prims.Thash pkSeed c.1 c.2 =
      simulateQ (PublicHash.impl prims) (col_layerProg pkSeed q sig.hypertree M j) := he
  exact ⟨c, List.mem_append_right _ (hsub j c hc'), he'.trans h1⟩

/-- An accepting verification recomputes `PK.root` as the output of one of its calls. -/
theorem msueo_root_out (pk : PublicKeyCore prims.core) (msg : List Byte)
    (sig : GeneralScheme.SignatureCore vp prims.core)
    (hv : GeneralScheme.verifyInternal vp prims msg sig pk = true) :
    ∃ c ∈ verifyCalls pk msg sig, prims.Thash pk.pkSeed c.1 c.2 = pk.pkRoot := by
  rw [GeneralScheme.verifyInternal_eq_decide] at hv
  have h1 := of_decide_eq_true hv
  change GeneralHypertree.pkFromSig vp prims (forsPkFromSig prims sig.fors
      (digestParts pk sig.randomness msg).md.toList pk.pkSeed
      (digestParts pk sig.randomness msg).forsAdrs) sig.hypertree pk.pkSeed
      (digestParts pk sig.randomness msg) = pk.pkRoot at h1
  rw [col_verifyCalls_eq]
  exact msueo_root_out_parts pk.pkSeed pk.pkRoot sig _ h1

/-- **M-S-UEO, equal roots.** If one signature verifies under two different keys with the same
root, the seeds differ and the two verifications contain a `Thash` collision across seeds. -/
theorem msueo_extract (pk pk' : PublicKeyCore prims.core) (msg msg' : List Byte)
    (sig : GeneralScheme.SignatureCore vp prims.core) (hne : pk ≠ pk')
    (hv : GeneralScheme.verifyInternal vp prims msg sig pk = true)
    (hv' : GeneralScheme.verifyInternal vp prims msg' sig pk' = true)
    (hroot : pk.pkRoot = pk'.pkRoot) :
    pk.pkSeed ≠ pk'.pkSeed ∧
      msueo_Coll pk.pkSeed pk'.pkSeed (verifyCalls pk msg sig) (verifyCalls pk' msg' sig) := by
  have hs : pk.pkSeed ≠ pk'.pkSeed := by
    intro hs
    apply hne
    cases pk; cases pk'
    simp only at hs hroot
    rw [hs, hroot]
  obtain ⟨c, hc, he⟩ := msueo_root_out pk msg sig hv
  obtain ⟨c', hc', he'⟩ := msueo_root_out pk' msg' sig hv'
  exact ⟨hs, c, hc, c', hc', fun h => hs (congrArg Prod.fst h),
    he.trans (hroot.trans he'.symm)⟩

end Main

/-! ## Same seed: the digests must differ on what verification reads -/

theorem msueo_next_congr {pos pos' : LayerPosition vp} (h : pos = pos')
    (hn : pos.layer.val + 1 < vp.params.d) (hn' : pos'.layer.val + 1 < vp.params.d) :
    pos.next hn = pos'.next hn' := by
  subst h; rfl

theorem msueo_atWithLayer_congr {q q' : DigestParts vp.params} (ht : q.idxTree = q'.idxTree)
    (hl : q.idxLeaf = q'.idxLeaf) :
    ∀ (j : ℕ) (hj : j < vp.params.d),
      (LayerPosition.atWithLayer vp q j hj).val = (LayerPosition.atWithLayer vp q' j hj).val
  | 0, _ => by
    show LayerPosition.initial vp q = LayerPosition.initial vp q'
    unfold LayerPosition.initial
    simp only [ht, hl]
  | j + 1, hj => by
    show (LayerPosition.atWithLayer vp q j (by omega)).val.next _ =
      (LayerPosition.atWithLayer vp q' j (by omega)).val.next _
    exact msueo_next_congr (msueo_atWithLayer_congr ht hl j (by omega)) _ _

theorem msueo_layerMsg_congr (pkSeed : prims.PkSeed) {q q' : DigestParts vp.params}
    (s : HtSigCore vp.params prims.core) (m0 : prims.Y)
    (hat : LayerPosition.atLayer vp q = LayerPosition.atLayer vp q') :
    ∀ j, layerMsg pkSeed q s m0 j = layerMsg pkSeed q' s m0 j
  | 0 => rfl
  | j + 1 => by
    simp only [layerMsg]
    rw [msueo_layerMsg_congr pkSeed s m0 hat j, hat]

/-- FORS recovery reads the FORS message only through the leaf indices. -/
theorem msueo_fors_congr (pk : prims.PkSeed) (s : ForsSigCore vp.params prims.core)
    (md md' : List Byte) (adrs : Adrs)
    (h : ∀ i, i < vp.params.k → forsIdx vp.params md i = forsIdx vp.params md' i) :
    forsPkFromSig prims s md pk adrs = forsPkFromSig prims s md' pk adrs := by
  let tree : List Byte → Fin vp.params.k → OracleComp (publicHashSpec prims.core) prims.Y :=
    fun md i => do
      let leaf ← PublicHash.f prims.core pk
        (forsNodeAdrs adrs 0 (i.val * 2 ^ vp.params.a + forsIdx vp.params md i.val)) (s[i.val]).sk
      PerfectMerkleTree.climbM (forsNodeHashWith (PublicHash.h prims.core pk) adrs)
        (i.val * 2 ^ vp.params.a + forsIdx vp.params md i.val) leaf (s[i.val]).auth.toList
  have hprog : ∀ md : List Byte,
      (forsPkFromSigM prims.core s md pk adrs : OracleComp (publicHashSpec prims.core) prims.Y) =
        Vector.ofFnM (tree md) >>= fun roots =>
          PublicHash.tl prims.core pk (forsPkAdrs adrs) roots.toList := fun _ => rfl
  have hval : ∀ md : List Byte, forsPkFromSig prims s md pk adrs =
      prims.Tl pk (forsPkAdrs adrs)
        (simulateQ (PublicHash.impl prims) (Vector.ofFnM (tree md))).toList := by
    intro md
    show simulateQ (PublicHash.impl prims) (forsPkFromSigM prims.core s md pk adrs :
      OracleComp (publicHashSpec prims.core) prims.Y) = _
    rw [hprog, col_sim_bind, PublicHash.simulateQ_tl]
  have ht : tree md = tree md' := by
    funext i
    simp only [tree, h i.val i.isLt]
  rw [hval, hval, ht]

section SameSeed

variable [DecidableEq prims.Y]

/-- **M-S-UEO, same seed.** If one signature verifies under two keys with the same seed and
different roots, the two `H_msg` digests differ on the bits verification reads: otherwise both
verifications would recompute the same root. -/
theorem msueo_sameSeed (pk pk' : PublicKeyCore prims.core) (msg msg' : List Byte)
    (sig : GeneralScheme.SignatureCore vp prims.core) (hs : pk.pkSeed = pk'.pkSeed)
    (hroot : pk.pkRoot ≠ pk'.pkRoot)
    (hv : GeneralScheme.verifyInternal vp prims msg sig pk = true)
    (hv' : GeneralScheme.verifyInternal vp prims msg' sig pk' = true) :
    ¬ mb_hmsgColl (digestParts pk sig.randomness msg) (digestParts pk' sig.randomness msg') := by
  rintro ⟨htree, hleaf, hfors⟩
  apply hroot
  rw [GeneralScheme.verifyInternal_eq_decide] at hv hv'
  have h1 := of_decide_eq_true hv
  have h2 := of_decide_eq_true hv'
  change GeneralHypertree.pkFromSig vp prims (forsPkFromSig prims sig.fors
      (digestParts pk sig.randomness msg).md.toList pk.pkSeed
      (digestParts pk sig.randomness msg).forsAdrs) sig.hypertree pk.pkSeed
      (digestParts pk sig.randomness msg) = pk.pkRoot at h1
  change GeneralHypertree.pkFromSig vp prims (forsPkFromSig prims sig.fors
      (digestParts pk' sig.randomness msg').md.toList pk'.pkSeed
      (digestParts pk' sig.randomness msg').forsAdrs) sig.hypertree pk'.pkSeed
      (digestParts pk' sig.randomness msg') = pk'.pkRoot at h2
  rw [← h1, ← h2, ← hs]
  generalize digestParts pk sig.randomness msg = q at htree hleaf hfors ⊢
  generalize digestParts pk' sig.randomness msg' = q' at htree hleaf hfors ⊢
  have hfa : q'.forsAdrs = (BottomPosition.ofDigestParts vp q).forsAdrs := by
    rw [BottomPosition.forsAdrs_ofDigestParts]
    unfold DigestParts.forsAdrs
    rw [htree, hleaf]
  have hfa0 : q.forsAdrs = (BottomPosition.ofDigestParts vp q).forsAdrs :=
    (BottomPosition.forsAdrs_ofDigestParts vp q).symm
  rw [hfa, hfa0, msueo_fors_congr pk.pkSeed sig.fors q.md.toList q'.md.toList _ hfors]
  have hat : LayerPosition.atLayer vp q = LayerPosition.atLayer vp q' := by
    funext j
    exact msueo_atWithLayer_congr htree hleaf j.val j.isLt
  rw [(col_pkFromSig pk.pkSeed q sig.hypertree _).1, (col_pkFromSig pk.pkSeed q' sig.hypertree _).1]
  exact msueo_layerMsg_congr pk.pkSeed sig.hypertree _ hat _

end SameSeed

/-! ## The M-S-UEO game -/

section Game

variable [DecidableEq prims.Y]

/-- An output `(pk₁, m₁, pk₂, m₂, σ)` of an M-S-UEO adversary. -/
abbrev MsueoOut (vp : ValidatedParams) (prims : Primitives vp.params) : Type :=
  PublicKeyCore prims.core × List Byte × PublicKeyCore prims.core × List Byte ×
    GeneralScheme.SignatureCore vp prims.core

/-- The adversary wins M-S-UEO: two different keys and one signature valid under both, for
messages of its choosing (equal or not). -/
def msueoWin (o : MsueoOut vp prims) : Prop :=
  o.1 ≠ o.2.2.1 ∧ GeneralScheme.verifyInternal vp prims o.2.1 o.2.2.2.2 o.1 = true ∧
    GeneralScheme.verifyInternal vp prims o.2.2.2.1 o.2.2.2.2 o.2.2.1 = true

/-- The output's two verifications contain a `Thash` collision across the two seeds. -/
def msueoColl (o : MsueoOut vp prims) : Prop :=
  msueo_Coll o.1.pkSeed o.2.2.1.pkSeed (verifyCalls o.1 o.2.1 o.2.2.2.2)
    (verifyCalls o.2.2.1 o.2.2.2.1 o.2.2.2.2)

/-- The output wins with two different roots: the case with no reduction here. -/
def msueoRoots (o : MsueoOut vp prims) : Prop :=
  msueoWin o ∧ o.1.pkRoot ≠ o.2.2.1.pkRoot

/-- **M-S-UEO, union bound.** For every M-S-UEO adversary `A`, the probability that it wins is
at most the probability that its output contains a `Thash` collision across seeds, plus the
probability that it wins with two different roots. The second event has no bound in the
`H_msg` random-oracle model with `Thash` fixed (see the module docstring). -/
theorem msueo_bound [MeasurableSpace (MsueoOut vp prims)] (A : ProbComp (MsueoOut vp prims)) :
    𝒟[A] {o | msueoWin o} ≤ 𝒟[A] {o | msueoColl o} + 𝒟[A] {o | msueoRoots o} := by
  have hsub : {o : MsueoOut vp prims | msueoWin o} ⊆ {o | msueoColl o} ∪ {o | msueoRoots o} := by
    rintro ⟨pk, msg, pk', msg', sig⟩ hw
    obtain ⟨hne, hv, hv'⟩ := hw
    by_cases hr : pk.pkRoot = pk'.pkRoot
    · exact Or.inl (msueo_extract pk pk' msg msg' sig hne hv hv' hr).2
    · exact Or.inr ⟨⟨hne, hv, hv'⟩, hr⟩
  exact (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)

end Game

end Reduction

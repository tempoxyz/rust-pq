import Cachepath.EndToEnd

/-!
# Stored-value faults in the signing cache

`cachedHtSign` reads two stored trees: the top XMSS tree (layer `d - 1`) and, on a hit, one
layer `d - 2` tree. The theorems of `Cachepath.EndToEnd` assume both hold the FIPS 205 nodes
(`SpecTreeOk`). Here the stored trees are arbitrary lists, which models any corruption of the
cache between its construction and its use.

What is proved, for every valid parameter set and both hash families:

* `cachedInput_eq_fips`: the value each one-time key signs, and the key that signs it, are
  those of FIPS 205 whenever the last cell (the root) of the layer `d - 2` hit is the FIPS root.
  No other cell of either tree is in the hypothesis.
* `cachedHtSign_eq_layers`: under the same hypothesis the signature is, layer by layer, the
  FIPS one-time signature followed by an authentication path; only the paths read from the
  cache can differ from FIPS 205.
* `top_key_signs_root_slot`: on a hit, the top one-time key signs the root cell, whatever it
  holds. This is the cell the first two theorems leave out.
* `root_slot_of_check`: a check that recomputes the root from the emitted layer and compares it
  with the root cell implies the cell is the FIPS root, when at most one cell differs from a
  correctly built tree. The Rust signer does not make this check.

Not covered: a tree whose cells are wrong but consistent with one another (a fault while the
tree is built) passes that check; faults in a computation; anything about the compiled program.
-/

open slhdsa.cache.endtoend

namespace slhdsa.cache.fault

/-- The `(root, tree, leaf)` entering layer `c` of cached signing: the value the one-time key
of layer `c` signs, and the tree and leaf that select the key. -/
def cachedInput (p : Spec.Params) (skSeed pkSeed : Spec.Bytes)
    (topTree : List Spec.Bytes) (d2Hit : Option (List Spec.Bytes))
    (msg : Spec.Bytes) (idxTree idxLeaf c : Nat) : Spec.Bytes × Nat × Nat :=
  ((List.range c).foldl (cachedHtLayer p skSeed pkSeed topTree d2Hit)
    ([], msg, idxTree, idxLeaf)).2

/-- The same triple in FIPS 205 hypertree signing. -/
def fipsInput (p : Spec.Params) (skSeed pkSeed : Spec.Bytes)
    (msg : Spec.Bytes) (idxTree idxLeaf c : Nat) : Spec.Bytes × Nat × Nat :=
  ((List.range c).foldl (Spec.htLayer p skSeed pkSeed) ([], msg, idxTree, idxLeaf)).2

/-- The FIPS 205 authentication path of `leaf` in the tree at `adrs`. -/
def fipsAuthPath (p : Spec.Params) (skSeed pkSeed : Spec.Bytes) (adrs : Spec.Adrs)
    (leaf : Nat) : Spec.Bytes :=
  (List.range p.hp).flatMap fun h => Spec.xmssNode p skSeed ((leaf / 2 ^ h) ^^^ 1) h pkSeed adrs

/-- The authentication path that cached signing emits at layer `j`. -/
def authOut (p : Spec.Params) (skSeed pkSeed : Spec.Bytes)
    (topTree : List Spec.Bytes) (d2Hit : Option (List Spec.Bytes))
    (tree leaf j : Nat) : Spec.Bytes :=
  if j = p.d - 1 then cachedAuthPath p topTree leaf
  else if j + 2 = p.d then
    match d2Hit with
    | some d2 => cachedAuthPath p d2 leaf
    | none => fipsAuthPath p skSeed pkSeed { Spec.Adrs.zero with layer := j, tree := tree } leaf
  else fipsAuthPath p skSeed pkSeed { Spec.Adrs.zero with layer := j, tree := tree } leaf

/-- The bytes cached signing emits at layer `j` from the input `(root, tree, leaf)`: the
FIPS 205 one-time signature of `root` under the key of `(j, tree, leaf)`, then a path. -/
def layerOut (p : Spec.Params) (skSeed pkSeed : Spec.Bytes)
    (topTree : List Spec.Bytes) (d2Hit : Option (List Spec.Bytes))
    (st : Spec.Bytes × Nat × Nat) (j : Nat) : Spec.Bytes :=
  Spec.wotsSign p st.1 skSeed pkSeed
      { ({ Spec.Adrs.zero with layer := j, tree := st.2.1 } : Spec.Adrs).setTypeAndClear
          Spec.WOTS_HASH with keypair := st.2.2 } ++
    authOut p skSeed pkSeed topTree d2Hit st.2.1 st.2.2 j

/-- One layer appends `layerOut` of its input, for any stored trees. -/
theorem cachedHtLayer_sig (p : Spec.Params) (skSeed pkSeed : Spec.Bytes)
    (topTree : List Spec.Bytes) (d2Hit : Option (List Spec.Bytes))
    (st : Spec.Bytes × Spec.Bytes × Nat × Nat) (j : Nat) :
    (cachedHtLayer p skSeed pkSeed topTree d2Hit st j).1 =
      st.1 ++ layerOut p skSeed pkSeed topTree d2Hit st.2 j := by
  obtain ⟨sig, root, tree, leaf⟩ := st
  unfold cachedHtLayer layerOut authOut
  by_cases h1 : j = p.d - 1
  · simp [h1]
  · by_cases h2 : j + 2 = p.d
    · cases d2Hit with
      | none => simp [h1, h2, Spec.htLayer, Spec.xmssSign, fipsAuthPath]
      | some d2 => simp [h1, h2]
    · simp [h1, h2, Spec.htLayer, Spec.xmssSign, fipsAuthPath]

/-- The signature is the concatenation of `layerOut` over the inputs of the layers. -/
theorem cachedHtSign_eq_flatMap (p : Spec.Params) (skSeed pkSeed : Spec.Bytes)
    (topTree : List Spec.Bytes) (d2Hit : Option (List Spec.Bytes))
    (msg : Spec.Bytes) (idxTree idxLeaf : Nat) :
    cachedHtSign p msg skSeed pkSeed idxTree idxLeaf topTree d2Hit =
      (List.range p.d).flatMap fun j =>
        layerOut p skSeed pkSeed topTree d2Hit
          (cachedInput p skSeed pkSeed topTree d2Hit msg idxTree idxLeaf j) j := by
  unfold cachedHtSign
  suffices h : ∀ c,
      ((List.range c).foldl (cachedHtLayer p skSeed pkSeed topTree d2Hit)
        ([], msg, idxTree, idxLeaf)).1 =
      (List.range c).flatMap fun j =>
        layerOut p skSeed pkSeed topTree d2Hit
          (cachedInput p skSeed pkSeed topTree d2Hit msg idxTree idxLeaf j) j from h p.d
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      cachedHtLayer_sig, ih, List.flatMap_append]
    simp [cachedInput]

/-- **Which cells matter.** For arbitrary contents of the top tree and of the layer `d - 2`
hit, every layer's one-time key signs the FIPS 205 value, under the FIPS 205 tree and leaf,
provided the root cell of the hit holds the FIPS root. -/
theorem cachedInput_eq_fips (p : Spec.Params) (hv : p.Valid)
    (msg skSeed pkSeed : Spec.Bytes) (idxTree idxLeaf : Nat) (hleaf : idxLeaf < 2 ^ p.hp)
    (topTree : List Spec.Bytes) (d2Hit : Option (List Spec.Bytes))
    (hroot : ∀ d2, d2Hit = some d2 →
      d2[d2.length - 1]! = Spec.xmssNode p skSeed 0 p.hp pkSeed
        (layerAdrs (p.d - 2) (idxTree >>> ((p.d - 2) * p.hp)))) :
    ∀ c, c < p.d →
      cachedInput p skSeed pkSeed topTree d2Hit msg idxTree idxLeaf c =
        fipsInput p skSeed pkSeed msg idxTree idxLeaf c := by
  intro c
  induction c with
  | zero => intro _; rfl
  | succ c ih =>
    intro hc
    have ih' := ih (by omega)
    have hst := htLayer_state p hv skSeed pkSeed msg idxTree idxLeaf hleaf c (by omega)
    unfold cachedInput fipsInput at ih' ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil]
    generalize (List.range c).foldl
      (cachedHtLayer p skSeed pkSeed topTree d2Hit) ([], msg, idxTree, idxLeaf) = L at ih' ⊢
    generalize (List.range c).foldl (Spec.htLayer p skSeed pkSeed)
      ([], msg, idxTree, idxLeaf) = R at ih' hst ⊢
    obtain ⟨Lsig, Lroot, Ltree, Lleaf⟩ := L
    obtain ⟨Rsig, Rroot, Rtree, Rleaf⟩ := R
    simp only [Prod.mk.injEq] at ih' hst
    obtain ⟨hr, ht, hl⟩ := ih'
    subst hr ht hl
    have hc1 : c ≠ p.d - 1 := by omega
    unfold cachedHtLayer Spec.htLayer
    simp only [hc1, ↓reduceIte]
    by_cases hc2 : c + 2 = p.d
    · simp only [hc2, ↓reduceIte]
      cases hopt : d2Hit with
      | none => rfl
      | some d2 =>
        have hcd2 : c = p.d - 2 := by omega
        have htree_d2 : Ltree = idxTree >>> ((p.d - 2) * p.hp) := by
          rw [hst.1, hcd2, Nat.mul_comm]
        have hx := Spec.xmss_correct p hv Lroot skSeed pkSeed Lleaf
          { Spec.Adrs.zero with layer := c, tree := Ltree } hst.2
        have hslot : d2[d2.length - 1]! = Spec.xmssNode p skSeed 0 p.hp pkSeed
            { Spec.Adrs.zero with layer := c, tree := Ltree } := by
          rw [hroot d2 hopt, htree_d2, hcd2]
          rfl
        simp only [hslot, hx]
    · simp [hc2]

/-- **What a corrupted cache can change.** Under the hypothesis of `cachedInput_eq_fips`, the
signature is, at every layer, the FIPS 205 one-time signature of the FIPS 205 value, followed
by the path `authOut`. The stored trees appear only in `authOut`. -/
theorem cachedHtSign_eq_layers (p : Spec.Params) (hv : p.Valid)
    (msg skSeed pkSeed : Spec.Bytes) (idxTree idxLeaf : Nat) (hleaf : idxLeaf < 2 ^ p.hp)
    (topTree : List Spec.Bytes) (d2Hit : Option (List Spec.Bytes))
    (hroot : ∀ d2, d2Hit = some d2 →
      d2[d2.length - 1]! = Spec.xmssNode p skSeed 0 p.hp pkSeed
        (layerAdrs (p.d - 2) (idxTree >>> ((p.d - 2) * p.hp)))) :
    cachedHtSign p msg skSeed pkSeed idxTree idxLeaf topTree d2Hit =
      (List.range p.d).flatMap fun j =>
        layerOut p skSeed pkSeed topTree d2Hit
          (fipsInput p skSeed pkSeed msg idxTree idxLeaf j) j := by
  rw [cachedHtSign_eq_flatMap]
  apply List.flatMap_congr
  intro j hj
  rw [cachedInput_eq_fips p hv msg skSeed pkSeed idxTree idxLeaf hleaf topTree d2Hit hroot j
    (List.mem_range.mp hj)]

/-- **The cell that is not harmless.** On a layer `d - 2` hit the top one-time key signs the
root cell of the stored tree, whatever it holds. -/
theorem top_key_signs_root_slot (p : Spec.Params) (hv : p.Valid)
    (msg skSeed pkSeed : Spec.Bytes) (idxTree idxLeaf : Nat)
    (topTree d2 : List Spec.Bytes) :
    (cachedInput p skSeed pkSeed topTree (some d2) msg idxTree idxLeaf (p.d - 1)).1 =
      d2[d2.length - 1]! := by
  have hd := hv.d_ge
  obtain ⟨c, hc⟩ : ∃ c, p.d - 1 = c + 1 := ⟨p.d - 2, by omega⟩
  unfold cachedInput
  rw [hc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize (List.range c).foldl
    (cachedHtLayer p skSeed pkSeed topTree (some d2)) ([], msg, idxTree, idxLeaf) = L
  obtain ⟨Lsig, Lroot, Ltree, Lleaf⟩ := L
  have h1 : c ≠ p.d - 1 := by omega
  have h2 : c + 2 = p.d := by omega
  unfold cachedHtLayer
  simp [h1, h2]

/-- The cells of the authentication path of any leaf lie strictly below the root cell. -/
theorem path_index_lt_root (hp h x : Nat) (hh : h < hp) (hx : x < 2 ^ (hp - h)) :
    levelOff hp h + x < treeSize hp - 1 := by
  have h1 : hp + 1 - h = (hp - h) + 1 := by omega
  have hle : 2 ^ (hp + 1 - h) ≤ 2 ^ (hp + 1) := two_pow_le_two_pow (by omega)
  have h2 : 2 ≤ 2 ^ (hp - h) := by
    simpa using two_pow_le_two_pow (show 1 ≤ hp - h by omega)
  simp only [levelOff, treeSize]
  rw [h1, Nat.pow_succ] at hle ⊢
  omega

/-- **A check on a hit.** Let `d2` differ from a correctly built tree `good` in at most one
cell. If the root recomputed from the emitted layer (the one-time signature of `root` and the
path read from `d2`) equals the root cell of `d2`, that cell holds the FIPS 205 root. -/
theorem root_slot_of_check (p : Spec.Params) (hv : p.Valid)
    (root skSeed pkSeed : Spec.Bytes) (adrs : Spec.Adrs) (leaf : Nat) (hleaf : leaf < 2 ^ p.hp)
    (good d2 : List Spec.Bytes)
    (hgood : SpecTreeOk p skSeed pkSeed adrs good)
    (hlen : d2.length = good.length)
    (hone : ∃ i : Nat, ∀ k : Nat, k ≠ i → d2[k]! = good[k]!)
    (hcheck : Spec.xmssPkFromSig p leaf
        (Spec.wotsSign p root skSeed pkSeed
            { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := leaf } ++
          cachedAuthPath p d2 leaf) root pkSeed adrs = d2[d2.length - 1]!) :
    d2[d2.length - 1]! = Spec.xmssNode p skSeed 0 p.hp pkSeed adrs := by
  obtain ⟨i, hi⟩ := hone
  have hgood_root : good[good.length - 1]! = Spec.xmssNode p skSeed 0 p.hp pkSeed adrs := by
    have h0 := hgood.2 p.hp 0 (le_refl _) (by simp)
    have hoff : levelOff p.hp p.hp + 0 = good.length - 1 := by
      have hpos : 2 ≤ 2 ^ (p.hp + 1) := by
        simpa using two_pow_le_two_pow (show 1 ≤ p.hp + 1 by omega)
      rw [hgood.1]
      simp only [levelOff, treeSize, show p.hp + 1 - p.hp = 1 by omega, pow_one]
      omega
    rw [hoff] at h0
    exact h0
  by_cases hroot : i = d2.length - 1
  · -- The differing cell is the root: every path cell is intact, so the recomputed root is
    -- the FIPS root, and the check transfers it to the root cell.
    have hpath : cachedAuthPath p d2 leaf = fipsAuthPath p skSeed pkSeed adrs leaf := by
      rw [fipsAuthPath, ← cachedAuthPath_eq p skSeed pkSeed adrs good leaf hleaf hgood]
      unfold cachedAuthPath
      apply List.flatMap_congr
      intro h hmem
      have hh : h < p.hp := List.mem_range.mp hmem
      have hsplit : 2 ^ p.hp = 2 ^ (p.hp - h) * 2 ^ h := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hdiv : leaf / 2 ^ h < 2 ^ (p.hp - h) :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)).mpr (by rw [← hsplit]; exact hleaf)
      have h1 : 1 < 2 ^ (p.hp - h) :=
        lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (two_pow_le_two_pow (by omega))
      have hlt := path_index_lt_root p.hp h _ hh (Nat.xor_lt_two_pow hdiv h1)
      apply hi
      rw [hroot, hlen, hgood.1]
      omega
    rw [← hcheck, hpath]
    exact Spec.xmss_correct p hv root skSeed pkSeed leaf adrs hleaf
  · -- The differing cell is not the root: the root cell is the one of the built tree.
    rw [hi (d2.length - 1) (fun h => hroot h.symm), hlen]
    exact hgood_root

/-- **Single stored-value fault with the check.** If the layer `d - 2` hit differs from a
correctly built tree in at most one cell and passes the check of `root_slot_of_check`, every
one-time key signs the FIPS 205 value, for arbitrary contents of the top tree. -/
theorem cachedInput_eq_fips_of_check (p : Spec.Params) (hv : p.Valid)
    (msg skSeed pkSeed : Spec.Bytes) (idxTree idxLeaf : Nat) (hleaf : idxLeaf < 2 ^ p.hp)
    (topTree good d2 : List Spec.Bytes)
    (hgood : SpecTreeOk p skSeed pkSeed
      (layerAdrs (p.d - 2) (idxTree >>> ((p.d - 2) * p.hp))) good)
    (hlen : d2.length = good.length)
    (hone : ∃ i : Nat, ∀ k : Nat, k ≠ i → d2[k]! = good[k]!)
    (root : Spec.Bytes) (leaf : Nat) (hleaf2 : leaf < 2 ^ p.hp)
    (hcheck : Spec.xmssPkFromSig p leaf
        (Spec.wotsSign p root skSeed pkSeed
            { (layerAdrs (p.d - 2) (idxTree >>> ((p.d - 2) * p.hp))).setTypeAndClear
                Spec.WOTS_HASH with keypair := leaf } ++
          cachedAuthPath p d2 leaf) root pkSeed
        (layerAdrs (p.d - 2) (idxTree >>> ((p.d - 2) * p.hp))) = d2[d2.length - 1]!) :
    ∀ c, c < p.d →
      cachedInput p skSeed pkSeed topTree (some d2) msg idxTree idxLeaf c =
        fipsInput p skSeed pkSeed msg idxTree idxLeaf c := by
  apply cachedInput_eq_fips p hv msg skSeed pkSeed idxTree idxLeaf hleaf topTree (some d2)
  intro d2' h
  cases h
  exact root_slot_of_check p hv root skSeed pkSeed _ leaf hleaf2 good d2 hgood hlen hone hcheck

end slhdsa.cache.fault

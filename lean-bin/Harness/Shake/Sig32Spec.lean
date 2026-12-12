/- Algorithm 19 for SHAKE-256: instantiate the generic signing theorem with
the functions computed by the linked machine-code callees. -/
import Harness.Shake.SigSpec
import Harness.Shake.ForsSpec
import Harness.Shake.Vfy32Spec
import Harness.Shake.Fors32Node
import Harness.Shake.Xmss32Spec

namespace Harness.Shake.Sig32

open Harness.Adrs

/-- The FORS secret key of leaf `d` of tree `i` (`PRF`, address type `FORS_PRF`). -/
def skB (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (i d a : Nat) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree 6#32 kp 0#32
    (BitVec.ofNat 32 (i * 2 ^ a + d))).bytes ++ sk) 32

/-- The sibling of the path from leaf `d` of tree `i` at height `j`. -/
def authB (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (i d a j : Nat) : List (BitVec 8) :=
  Fors32.forsH seed sk layer tree 3#32 kp j (BitVec.ofNat 32 (i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1)))

/-- Tree `i`'s part of the signature. -/
def treeSig (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (a i d : Nat) : List (BitVec 8) :=
  skB seed sk layer tree kp i d a ++ (List.range' 0 a).flatMap (authB seed sk layer tree kp i d a)

/-- The first `n` trees' parts, with leaves `ds`. -/
def forsSigL (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (a : Nat) (ds : List Nat) (n : Nat) : List (BitVec 8) :=
  (List.range n).flatMap fun i => treeSig seed sk layer tree kp a i (ds.getD i 0)

theorem forsH_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (ty kp : BitVec 32) (z : Nat) (i : BitVec 32) :
    (Fors32.forsH seed sk layer tree ty kp z i).length = 32 := by
  cases z <;> simp [Fors32.forsH, Spec.shake256_length]

theorem skB_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (i d a : Nat) : (skB seed sk layer tree kp i d a).length = 32 := by
  simp [skB, Spec.shake256_length]

theorem auth_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (i d a : Nat) :
    ∀ j n, ((List.range' j n).flatMap (authB seed sk layer tree kp i d a)).length = 32 * n := by
  intro j n
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, List.length_append, ih, authB, forsH_length]
    omega

theorem treeSig_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (a i d : Nat) : (treeSig seed sk layer tree kp a i d).length = 32 * (a + 1) := by
  rw [treeSig, List.length_append, skB_length, auth_length]; omega

theorem forsSigL_succ (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (a : Nat) (ds : List Nat) (n : Nat) (h : n < ds.length) :
    forsSigL seed sk layer tree kp a ds (n + 1) =
      forsSigL seed sk layer tree kp a ds n ++ treeSig seed sk layer tree kp a n ds[n] := by
  simp [forsSigL, List.range_succ, List.flatMap_append, List.getD_eq_getElem?_getD, h]

theorem forsSigL_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (a : Nat) (ds : List Nat) :
    ∀ n, (forsSigL seed sk layer tree kp a ds n).length = 32 * (a + 1) * n := by
  intro n
  induction n with
  | zero => simp [forsSigL]
  | succ n ih =>
    simp only [forsSigL, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, treeSig_length] at ih ⊢
    rw [ih, Nat.mul_succ]
    try (rw [Nat.mul_add, Nat.mul_one])

theorem forsSigL_zero (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (a : Nat) (ds : List Nat) : forsSigL seed sk layer tree kp a ds 0 = [] := by
  simp [forsSigL]


/-- The WOTS+ signature (Algorithm 10's `wots_sign`): chain `c` runs `ds[c]` steps from its
secret key. -/
def wsigB (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (ds : List Nat) : List (BitVec 8) :=
  (List.range 67).flatMap fun c =>
    Wots32.chainH seed layer tree 0#32 kp (BitVec.ofNat 32 c) 0 ds[c]! (Wots32.skC seed sk layer tree kp c)

/-- The authentication path of leaf `leaf`: the sibling at every height below `hp`. -/
def xauthB (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (leaf hp : Nat) :
    List (BitVec 8) :=
  (List.range hp).flatMap fun j =>
    Xmss32.xmssH seed sk layer tree j (BitVec.ofNat 32 ((leaf / 2 ^ j) ^^^ 1))

/-- The XMSS signature of `msg` at leaf `leaf`. -/
def xsigB (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (leaf hp : Nat)
    (msg : List (BitVec 8)) : List (BitVec 8) :=
  wsigB seed sk layer tree (BitVec.ofNat 32 leaf) (WDig32.wdig msg) ++ xauthB seed sk layer tree leaf hp

/-- One hypertree layer as the binary runs it: sign the current root, climb to the next one. -/
def htStepS (seed sk : List (BitVec 8)) (hp : Nat)
    (st : List (BitVec 8) × List (BitVec 8) × Nat × Nat) (j : Nat) :
    List (BitVec 8) × List (BitVec 8) × Nat × Nat :=
  let (sig, root, tree, leaf) := st
  let s := xsigB seed sk (BitVec.ofNat 32 j) (BitVec.ofNat 64 tree) leaf hp root
  (sig ++ s, Xpk32.rootP seed (BitVec.ofNat 32 j) (BitVec.ofNat 64 tree) (BitVec.ofNat 32 leaf) s
    (WDig32.wdig root) hp, tree >>> hp, tree % 2 ^ hp)

theorem chainH_length' (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (i c : BitVec 32) (n j : Nat) (m : List (BitVec 8)) (hm : m.length = 32) :
    (Wots32.chainH seed layer tree 0#32 i c j n m).length = 32 :=
  Wots32.chainH_length seed layer tree 0#32 i c n j m hm

theorem wsigB_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (ds : List Nat) : (wsigB seed sk layer tree kp ds).length = 2144 := by
  unfold wsigB
  rw [List.length_flatMap]
  have : ∀ c, (Wots32.chainH seed layer tree 0#32 kp (BitVec.ofNat 32 c) 0 ds[c]!
      (Wots32.skC seed sk layer tree kp c)).length = 32 := fun c =>
    chainH_length' _ _ _ _ _ _ _ _ (by simp [Wots32.skC, Spec.shake256_length])
  simp only [this, List.map_const', List.length_range]
  rfl


/-- `R = PRF_msg(SK.prf, addrnd, M)`. -/
abbrev rB (msg sk addrnd : List (BitVec 8)) : List (BitVec 8) :=
  Spec.shake256 ((sk.drop 32).take 32 ++ addrnd ++ msg) 32

/-- The digest `h_msg` returns. -/
abbrev digB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : List (BitVec 8) :=
  Sponge.finishRef
    (HMsg32.result (rB msg sk addrnd) ((sk.drop 64).take 32) ((sk.drop 96).take 32) msg).1
    (HMsg32.result (rB msg sk addrnd) ((sk.drop 64).take 32) ((sk.drop 96).take 32) msg).2 p.m

/-- The FORS indices: `base_2b` of the message digest. -/
abbrev dsB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : List Nat :=
  Fpk16.digits ((digB p msg sk addrnd).take p.mdBytes) p.a p.k

/-- The tree and leaf indices. -/
abbrev tB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : Nat :=
  Vfy16.treeB p (digB p msg sk addrnd)

abbrev lB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : Nat :=
  Vfy16.leafB p (digB p msg sk addrnd)

/-- The FORS signature. -/
abbrev sigFB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : List (BitVec 8) :=
  forsSigL ((sk.drop 64).take 32) (sk.take 32) 0#32 (BitVec.ofNat 64 (tB p msg sk addrnd))
    (BitVec.ofNat 32 (lB p msg sk addrnd)) p.a (dsB p msg sk addrnd) p.k

/-- The FORS public key `fors_pk_from_sig` returns. -/
abbrev pkFB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : List (BitVec 8) :=
  Sponge.finishRef
    (Fpk32.rootsSt ((sk.drop 64).take 32) 0#32 (BitVec.ofNat 64 (tB p msg sk addrnd)) 3#32
      (BitVec.ofNat 32 (lB p msg sk addrnd)) (sigFB p msg sk addrnd) (dsB p msg sk addrnd) p.a p.k).1
    (Fpk32.rootsSt ((sk.drop 64).take 32) 0#32 (BitVec.ofNat 64 (tB p msg sk addrnd)) 3#32
      (BitVec.ofNat 32 (lB p msg sk addrnd)) (sigFB p msg sk addrnd) (dsB p msg sk addrnd) p.a p.k).2 32

/-- The hypertree signature. -/
abbrev sigHB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : List (BitVec 8) :=
  ((List.range p.d).foldl (htStepS ((sk.drop 64).take 32) (sk.take 32) p.hp)
    ([], pkFB p msg sk addrnd, tB p msg sk addrnd, lB p msg sk addrnd)).1

/-- The signature the binary assembles. -/
abbrev signB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : List (BitVec 8) :=
  rB msg sk addrnd ++ sigFB p msg sk addrnd ++ sigHB p msg sk addrnd


open SigMath

theorem chainH_eq (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i c : BitVec 32)
    (s : Nat) : ∀ (j : Nat) (m : List (BitVec 8)),
      Wots32.chainH seed layer tree 0#32 i c j s m = chainG 32 seed layer tree i c j s m := by
  induction s with
  | zero => intro j m; rfl
  | succ s ih => intro j m; simp only [Wots32.chainH, chainG]; exact ih _ _

theorem wsigB_eq (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (ds : List Nat) :
    wsigB seed sk layer tree kp ds = wsigG 32 67 seed sk layer tree kp ds := by
  unfold wsigB wsigG
  simp only [chainH_eq]

theorem xsigB_eq (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (leaf hp : Nat)
    (msg : List (BitVec 8)) :
    xsigB seed sk layer tree leaf hp msg =
      xsigG 32 67 seed sk layer tree (Xmss32.xmssH seed sk layer tree) leaf hp (WDig32.wdig msg) := by
  unfold xsigB xsigG
  rw [wsigB_eq]
  rfl

/-- The hypertree callees at `n = 32`. -/
def ht32 (seed sk : List (BitVec 8)) : HtModel :=
  ⟨Xmss32.xmssH seed sk, Xpk32.rootP seed, WDig32.wdig⟩

theorem htStepS_eq (seed sk : List (BitVec 8)) (hp : Nat) :
    htStepS seed sk hp = htStepG 32 67 seed sk hp (ht32 seed sk) := by
  funext st j
  obtain ⟨sig, root, tree, leaf⟩ := st
  simp only [htStepS, htStepG, xsigB_eq]
  rfl

theorem forsSigL_eq (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (a : Nat) (ds : List Nat) (k : Nat) :
    forsSigL seed sk layer tree kp a ds k =
      forsSigG 32 seed sk layer tree kp (Fors32.forsH seed sk layer tree 3#32 kp) a ds k := rfl

/-- The callee models at `n = 32`. -/
def models32 (p : Spec.Params) : Models where
  hmsg r seed root msg :=
    Sponge.finishRef (HMsg32.result r seed root msg).1 (HMsg32.result r seed root msg).2 p.m
  fnode seed sk layer tree kp := Fors32.forsH seed sk layer tree 3#32 kp
  fpk seed tree kp sig ds :=
    Sponge.finishRef (Fpk32.rootsSt seed 0#32 tree 3#32 kp sig ds p.a p.k).1
      (Fpk32.rootsSt seed 0#32 tree 3#32 kp sig ds p.a p.k).2 32
  ht := ht32

theorem ht32_ok (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32) (hv : p.Valid)
    (seed sk : List (BitVec 8)) : (ht32 seed sk).Ok p seed sk p.hp where
  node_eq layer tree z i hi := Xmss32.xmss32_eq_spec p hf hn hv.lgw_eq seed sk layer tree z i hi
  wdig_eq msg hm := WDig32.wotsDigits_eq p hn hv.lgw_eq msg (hn ▸ hm)
  wdig_lt msg hm c hc := by
    have hl := Xpk32.wdig_length msg (hn ▸ hm)
    have h67 := Wots32.len67 p hn hv.lgw_eq
    show (WDig32.wdig msg)[c]! < 16
    rw [getElem!_pos (WDig32.wdig msg) c (by omega)]
    exact Xpk32.wdig_lt msg c (by omega)
  root_eq layer tree kp sig msg adrs hm hla htr :=
    Xpk32.xpk32_eq_spec p hf hn hv.lgw_eq p.hp rfl (by have := hv.hp_le; omega) seed sig msg
      (hn ▸ hm) layer tree kp adrs hla htr
  root_length layer tree kp sig ds := by
    rw [hn]; exact Xpk32.rootP_length _ _ _ _ _ _ _

theorem models32_ok (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32) (hv : p.Valid) :
    (models32 p).Ok p where
  hmsg_eq r seed root msg := HMsg32.hMsg32_eq_spec p hf r seed root msg
  fnode_eq seed sk layer tree kp z i hi := Fors32.fors32_eq_spec p hf hn seed sk layer tree kp z i hi
  fpk_eq seed tree kp sig md :=
    Fpk32.fpk32_eq_spec p hf hn seed sig md 0#32 tree 3#32 kp
      ⟨0, tree.toNat, Spec.FORS_TREE, kp.toNat, 0, 0⟩ rfl rfl rfl rfl p.a p.k
      (by have := hv.a_le; omega) rfl rfl (VfySpec.ka_le p hv)
  fpk_length seed tree kp sig ds := by rw [hn]; exact Xpk32.finishRef_length _ _ _
  ht_ok seed sk := ht32_ok p hf hn hv seed sk

/-- `Sig32.signB` is the generic signature at `n = 32`. -/
theorem signB_eq (p : Spec.Params) (hn : p.n = 32) (hl : p.lgw = 4) (msg sk addrnd : List (BitVec 8)) :
    signB p msg sk addrnd = signG p (models32 p) msg sk addrnd := by
  have hb0 : Spec.block p sk 0 = sk.take 32 := by simp [Spec.block, hn]
  have hb1 : Spec.block p sk 1 = (sk.drop 32).take 32 := by simp [Spec.block, hn]
  have hb2 : Spec.block p sk 2 = (sk.drop 64).take 32 := by simp [Spec.block, hn]
  have hb3 : Spec.block p sk 3 = (sk.drop 96).take 32 := by simp [Spec.block, hn]
  have hlen := Wots32.len67 p hn hl
  simp only [signG, rG, sigFG, sigHG, pkFG, dsG, digG, tG, lG, hb0, hb1, hb2, hb3, hn, hlen,
    models32, ← htStepS_eq, ← forsSigL_eq]
  rfl

/-- `sign32_eq_spec`, from the generic theorem. -/
theorem sign32_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32)
    (hv : p.Valid) (msg sk addrnd : List (BitVec 8)) :
    Spec.slhSignInternal p msg sk addrnd = signB p msg sk addrnd := by
  rw [signB_eq p hn hv.lgw_eq]
  exact signG_eq_spec p hf hv (models32 p) (models32_ok p hf hn hv) msg sk addrnd


end Harness.Shake.Sig32

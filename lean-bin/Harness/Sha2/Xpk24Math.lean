import Harness.Sha2.Xpk24Spec
import Harness.Shake.Climb24
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs
arm64_proof_prelude

def up (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (j ti : Nat) (node auth : List (BitVec 8)) : List (BitVec 8) :=
  let ac := adc layer tree typ kp (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2))
  truncH (Spec.SHA512.compress (seedSt512 seed)
    (if ti % 2 = 1 then pairBlk ac auth node else pairBlk ac node auth))

theorem up_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (j ti : Nat) (node auth : List (BitVec 8)) : (up seed layer tree typ kp j ti node auth).length = 24 := by
  exact truncH_length _ (SF.compress_length _ _)

/-- One climb level at height `jj`, the path block read from `sig` at `base + 24·jj`. -/
def climbF (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base : Nat) (st : List (BitVec 8) × Nat) (jj : Nat) :
    List (BitVec 8) × Nat :=
  (up seed layer tree typ kp jj st.2 st.1 (ProofLib.ByteSlice.slice sig (base + 24 * jj) 24), st.2 / 2)

theorem climbF_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp : BitVec 32) (sig : List (BitVec 8)) (base : Nat) (st : List (BitVec 8) × Nat)
    (l : List Nat) (h : st.1.length = 24) :
    (l.foldl (climbF seed layer tree typ kp sig base) st).1.length = 24 := by
  induction l generalizing st with
  | nil => exact h
  | cons x l ih => exact ih _ (up_length ..)

/-- The climb result after the levels `j .. j + rem - 1`. -/
abbrev climbR (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base j rem : Nat) (node : List (BitVec 8)) (ti : Nat) :
    List (BitVec 8) × Nat :=
  (List.range' j rem).foldl (climbF seed layer tree typ kp sig base) (node, ti)

theorem climbR_succ (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base j r : Nat) (node : List (BitVec 8)) (ti : Nat) :
    climbR seed layer tree typ kp sig base j (r + 1) node ti =
      climbR seed layer tree typ kp sig base (j + 1) r
        (up seed layer tree typ kp j ti node (ProofLib.ByteSlice.slice sig (base + 24 * j) 24)) (ti / 2) := by
  simp only [climbR]; rw [List.range'_succ]; rfl

theorem block_auth (p : Spec.Params) (hn : p.n = 24) (sig : List (BitVec 8)) (x a jj : Nat)
    (hj : jj < a) :
    Spec.block p ((sig.drop ((x + 1) * 24)).take (a * 24)) jj =
      ProofLib.ByteSlice.slice sig (24 * x + 24 + 24 * jj) 24 := by
  simp only [Spec.block, ProofLib.ByteSlice.slice, hn, List.drop_take, List.take_take,
    List.drop_drop]
  congr 2 <;> omega

/-- The climb as a fold whose state stays `(node, T / 2^j)`: any step that agrees with the code's
on such states gives the same fold. -/
theorem climb_fold (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x a T : Nat)
    (g : List (BitVec 8) × Nat → Nat → List (BitVec 8) × Nat)
    (hg : ∀ jj (nd : List (BitVec 8)), jj < a → nd.length = 24 → g (nd, T / 2 ^ jj) jj =
      climbF seed layer tree typ kp sig (24 * x + 24) (nd, T / 2 ^ jj) jj) :
    ∀ rem jj (nd : List (BitVec 8)), jj + rem = a → nd.length = 24 →
      (List.range' jj rem).foldl (climbF seed layer tree typ kp sig (24 * x + 24)) (nd, T / 2 ^ jj) =
        (List.range' jj rem).foldl g (nd, T / 2 ^ jj) := by
  intro rem
  induction rem with
  | zero => intros; rfl
  | succ r ih =>
    intro jj nd hjr hl
    have hc : climbF seed layer tree typ kp sig (24 * x + 24) (nd, T / 2 ^ jj) jj =
        ((climbF seed layer tree typ kp sig (24 * x + 24) (nd, T / 2 ^ jj) jj).1, T / 2 ^ (jj + 1)) := by
      simp only [climbF, Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [List.range'_succ, List.foldl_cons, List.foldl_cons, hg jj nd (by omega) hl, hc]
    exact ih (jj + 1) _ (by omega) (up_length ..)

theorem climb_eq (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 24)
    (seed sig node : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = typ.toNat) (hkp : adrs.keypair = kp.toNat)
    (i d a x : Nat) (hseed : seed.length = 24) (hnod : node.length = 24)
    (hsig : 24 * x + 24 + 24 * a ≤ sig.length) (ha : a < 32) (hT : i * 2 ^ a + d < 2 ^ 32) :
    (climbR seed layer tree typ kp sig (24 * x + 24) 0 a node (i * 2 ^ a + d)).1 =
      Spec.climb p node d (i * 2 ^ a + d) ((sig.drop ((x + 1) * 24)).take (a * 24)) a seed adrs := by
  unfold Spec.climb
  simp only [climbR]
  rw [List.range_eq_range', show (node, i * 2 ^ a + d) = (node, (i * 2 ^ a + d) / 2 ^ 0) from by simp]
  refine congrArg Prod.fst (climb_fold seed layer tree typ kp sig x a (i * 2 ^ a + d) _
    (fun jj nd hj hl => ?_) a 0 node (by omega) hnod)
  have hpar := Shake.Climb16.ti_par i d a jj hj
  have hlt : (i * 2 ^ a + d) / 2 ^ jj / 2 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)) hT
  have hauth : (ProofLib.ByteSlice.slice sig (24 * x + 24 + 24 * jj) 24).length = 24 := by
    simp only [ProofLib.ByteSlice.slice,List.length_take,List.length_drop]; omega
  simp only [climbF, up, adc]
  by_cases h0 : d / 2 ^ jj % 2 = 0
  · have hev : ¬ (i * 2 ^ a + d) / 2 ^ jj % 2 = 1 := by
      generalize (i * 2 ^ a + d) / 2 ^ jj = t at hpar ⊢
      generalize d / 2 ^ jj = u at hpar h0
      omega
    rw [ite_eq_left h0, ite_eq_right hev, Shake.Climb16.adrs_eq adrs layer tree typ kp hla htr hty hkp (jj + 1) _
      (by omega) hlt, block_auth p hn sig x a jj hj,
      H_eq p hf hn _ _ _ _ hseed hl hauth]
  · have hodd : ((i * 2 ^ a + d) / 2 ^ jj - 1) / 2 = (i * 2 ^ a + d) / 2 ^ jj / 2 := by
      generalize (i * 2 ^ a + d) / 2 ^ jj = t at hpar ⊢
      generalize d / 2 ^ jj = u at hpar h0
      omega
    have hodd1 : (i * 2 ^ a + d) / 2 ^ jj % 2 = 1 := by
      generalize (i * 2 ^ a + d) / 2 ^ jj = t at hpar ⊢
      generalize d / 2 ^ jj = u at hpar h0
      omega
    rw [ite_eq_right h0, ite_eq_left hodd1, hodd, Shake.Climb16.adrs_eq adrs layer tree typ kp hla htr hty hkp (jj + 1) _
      (by omega) hlt, block_auth p hn sig x a jj hj,
      H_eq p hf hn _ _ _ _ hseed hauth hl]


abbrev root (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig msg : List (BitVec 8)) (hp : Nat) : List (BitVec 8) :=
  (climbR seed layer tree 2#32 0#32 sig 1224 0 hp (node seed layer tree kp sig msg) kp.toNat).1

theorem root_len (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (sig msg : List (BitVec 8)) (hp : Nat) :
    (root seed layer tree kp sig msg hp).length = 24 :=
  climbF_length _ _ _ _ _ _ _ _ _ (node_length ..)

/-- Recover the XMSS root from the WOTS+ signature and authentication path (Algorithm 11). -/
theorem root_eq (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 24) (hl : p.lgw = 4)
    (hp : Nat) (hhp : p.hp = hp) (hp32 : hp < 32)
    (seed sig msg : List (BitVec 8)) (hm : msg.length = 24) (hseed : seed.length = 24)
    (hsig : 1224 + 24 * hp ≤ sig.length)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat) :
    root seed layer tree kp sig msg hp = Spec.xmssPkFromSig p kp.toNat sig msg seed adrs := by
  unfold Spec.xmssPkFromSig
  simp only [len51 p hn hl, hn, hhp]
  rw [← node_eq p hf hn hl seed sig msg hseed (by omega) hm layer tree kp adrs hla htr]
  unfold root
  have e := climb_eq p hf hn seed sig (node seed layer tree kp sig msg)
    layer tree 2#32 0#32 (adrs.setTypeAndClear Spec.TREE)
    (by simp [Spec.Adrs.setTypeAndClear,hla]) (by simp [Spec.Adrs.setTypeAndClear,htr])
    (by simp [Spec.Adrs.setTypeAndClear,Spec.TREE]) (by simp [Spec.Adrs.setTypeAndClear])
    0 kp.toNat hp 50 hseed (node_length ..) (by omega) hp32 (by simpa using kp.isLt)
  simp only [Nat.zero_mul,Nat.zero_add,Nat.reduceMul,Nat.reduceAdd] at e
  exact e

end Harness.Sha2.Xpk24

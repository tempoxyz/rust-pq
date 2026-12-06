/-
`fors_pk_from_sig::<16>`'s tree loop (`0x228b54` .. `0x228b50`): every tree's root, in order,
absorbed into the `T` sponge.
-/
import Harness.Shake.Fpk16Tree
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Alloc

namespace Harness.Shake.Fpk16

arm64_proof_prelude

/-- The roots of trees `i .. i + n - 1`, concatenated. -/
def rootsFrom (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (a i n : Nat) : List (BitVec 8) :=
  (List.range' i n).flatMap fun j =>
    (rootN seed layer tree typ kp sig a (j * (a + 1)) (ds.getD j 0 + j * 2 ^ a)).1

theorem rootsFrom_cons (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp : BitVec 32) (sig : List (BitVec 8)) (ds : List Nat) (a i n : Nat) :
    rootsFrom seed layer tree typ kp sig ds a i (n + 1) =
      (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds.getD i 0 + i * 2 ^ a)).1 ++
        rootsFrom seed layer tree typ kp sig ds a (i + 1) n := by
  simp only [rootsFrom]; rw [List.range'_succ, List.flatMap_cons]

theorem getD_at (ds : List Nat) (i : Nat) (h : i < ds.length) : ds.getD i 0 = ds[i] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The frame cells the tree loop only reads. -/
abbrev Fix (sp dp sigp seedp : BitVec 64) (a siglen : Nat) : SepProp :=
  ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
  ((sp + 40#64) ↦₆₄ dp) ∗ ((sp + 72#64) ↦₆₄ sigp) ∗ ((sp + 80#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
  ((sp + 88#64) ↦₆₄ seedp)

/-- The inputs, tables and the callees' stack. -/
abbrev Ctx (sp dp sigp seedp : BitVec 64) (ds : List Nat) (sig seed : List (BitVec 8)) : SepProp :=
  (dp ↦ₛ enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
  stackFrameAt sp 1008

/-- What the loop step keeps. -/
abbrev K_k (s0 s : State) : Prop := KeepRegs [19#5, 23#5, 25#5, 26#5, 27#5] s0 s

set_option maxHeartbeats 8000000 in
/-- `0x228b34`: the next tree's index and path offset, and the exit test. -/
theorem kstep (s : State) (i K off b : Nat) (hK : K < 2 ^ 32) (hi : i < K)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228b34#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = (if i + 1 = K then 0x228d48#64 else 0x228b54#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (i + 1) → K_k s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 b) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 i) ∗
          ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (off + b)) ∗ ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 K) ∗
          F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 b) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 i) ∗
        ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 off) ∗ ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 K) ∗
        F) post := by
  have hcode := fpk16_hasCode
  wp_sym_steps 8
  rw [add1, ← BitVec.ofNat_add]
  have hbeq : (BitVec.ofNat 64 (i + 1) == BitVec.ofNat 64 K) = decide (i + 1 = K) := by
    by_cases h : i + 1 = K
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      omega
  rw [hbeq]
  refine hnext _ (by by_cases h : i + 1 = K <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

theorem off_succ (i a : Nat) : 16 * (i * (a + 1)) + 16 + 16 * (a + 1) = 16 * ((i + 1) * (a + 1)) + 16 := by
  rw [Nat.add_mul, Nat.one_mul]; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- The tree loop from tree `i` to the last, `K - 1`. -/
theorem trees (hth : subroutine_ok Harness.Text.textProg 0x225710#64 Thash16.thash16Spec)
    (hpair : subroutine_ok Harness.Text.textProg 0x225cd4#64 ThashPair16.thashPair16Spec)
    (s : State) (sigp seedp dp : BitVec 64) (sig seed j1 j2 : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 16) (hj1 : j1.length = 16) (hj2 : j2.length = 16) (A : Sponge.Lanes)
    (hA : A.length = 25) (k : Nat) (hk : k < 136) (layer typ kp : BitVec 32) (tree t0 z0 : BitVec 64)
    (l0 ty0 k0 h0 i0 : BitVec 32) (i a K : Nat)
    (ha : 0 < a) (ha24 : a < 24) (hK : K = ds.length) (hiK : i < K) (hK32 : K < 2 ^ 32)
    (hdsall : ∀ j (hj : j < ds.length), ds[j] < 2 ^ a) (hKa : K * 2 ^ a ≤ 2 ^ 32)
    (hsig : 16 * (K * (a + 1)) ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228b54#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx12 : s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 i)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 112#64)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx25 : s.readReg64 (.gpr 25#5) = tree)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 layer)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 typ)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 kp)
    (hnext : ∀ (s' : State) (r : List (BitVec 8)) (z : BitVec 64) (w2 w3 : BitVec 32),
      r.length = 16 → s'.pc = 0x228d48#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = s.sp + 112#64 → K_tb s s' →
      SepWP Harness.Text.textProg target s'
        (Fix s.sp dp sigp seedp a sig.length ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (16 * (a + 1))) ∗
         ((s.sp + 48#64) ↦₆₄ z) ∗ ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (16 * (K * (a + 1)) + 16)) ∗
         ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 K) ∗
         ((s.sp + 112#64) ↦₆₄*
            (Sponge.absorbL (A, k) (rootsFrom seed layer tree typ kp sig ds a i (K - i))).1) ∗
         ((s.sp + 312#64) ↦₆₄
            BitVec.ofNat 64 (Sponge.absorbL (A, k) (rootsFrom seed layer tree typ kp sig ds a i (K - i))).2) ∗
         ((s.sp + 320#64) ↦ₛ r) ∗ ((s.sp + 336#64) ↦₃₂ kp) ∗ ((s.sp + 340#64) ↦₃₂ w2) ∗
         ((s.sp + 344#64) ↦₃₂ w3) ∗ ((s.sp + 528#64) ↦ₛ r) ∗ ((s.sp + 544#64) ↦ₛ r) ∗
         Ctx s.sp dp sigp seedp ds sig seed ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Fix s.sp dp sigp seedp a sig.length ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (16 * (a + 1))) ∗
       ((s.sp + 48#64) ↦₆₄ z0) ∗ ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (16 * (i * (a + 1)) + 16)) ∗
       ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 K) ∗ ((s.sp + 112#64) ↦₆₄* A) ∗
       ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗ AtF s.sp l0 t0 ty0 k0 h0 i0 ∗
       ((s.sp + 528#64) ↦ₛ j1) ∗ ((s.sp + 544#64) ↦ₛ j2) ∗
       Ctx s.sp dp sigp seedp ds sig seed ∗ F) post := by
  have hi : i < ds.length := hK ▸ hiK
  have hdi := hdsall i hi
  have hle : (i + 1) * (a + 1) ≤ K * (a + 1) := Nat.mul_le_mul_right _ (by omega)
  have hle2 : (i + 1) * 2 ^ a ≤ K * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hle hle2
  have hti : ds[i] + i * 2 ^ a < 2 ^ 32 := by omega
  have hroot := rootN_length seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)
  have hA' := Sponge.absorbL_length (A, k)
    (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1 hA
  have hk' := Sponge.absorbL_pos (A, k)
    (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1 hk
  refine sepWP_of_pre_eq ?_ (tree_body hth hpair s sigp seedp dp sig seed j1 j2 ds hseed hj1 hj2
    A hA k hk layer typ kp tree t0 z0 l0 ty0 k0 h0 i0 i a ha ha24 hi hdi (by omega) hti
    (by omega) hsl
    (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (16 * (a + 1))) ∗ ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 K) ∗ F)
    target post hpc hrun hal hx12 hx19 hx23 hx25 hx26 hx27 hx29 ?_)
  · simp only [Fix, Ctx]; ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h19 hk1
  refine sepWP_of_pre_eq ?_ (kstep s1 i K (16 * (i * (a + 1)) + 16) (16 * (a + 1)) hK32 hiK
    (Fix s.sp dp sigp seedp a sig.length ∗
     ((s.sp + 112#64) ↦₆₄* (Sponge.absorbL (A, k)
        (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1).1) ∗
     ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (Sponge.absorbL (A, k)
        (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1).2) ∗
     ((s.sp + 320#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
     ((s.sp + 336#64) ↦₃₂ kp) ∗ ((s.sp + 340#64) ↦₃₂ BitVec.ofNat 32 (0 + a)) ∗
     ((s.sp + 344#64) ↦₃₂
        BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2) ∗
     ((s.sp + 528#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
     ((s.sp + 544#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
     Ctx s.sp dp sigp seedp ds sig seed ∗ F)
    target post hpc1 hrun1 hal1 ?_)
  · rw [hsp1]; simp only [Fix, Ctx]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 h12 hk2
  have hs2 : s2.sp = s.sp := hsp2.trans hsp1
  have h19' : s2.readReg64 (.gpr 19#5) = s.sp + 112#64 := by rw [hk2.1 19#5 (by simp), h19]
  have m : ∀ r ∈ [23#5, 25#5, 26#5, 27#5], r ∈ [19#5, 23#5, 25#5, 26#5, 27#5] := by decide
  have hk12 : K_tb s s2 := hk1.trans (KeepRegs.mono m hk2)
  by_cases hlast : i + 1 = K
  · rw [if_pos hlast] at hpc2
    refine sepWP_of_pre_eq ?_ (hnext s2 _ (BitVec.ofNat 64 i) (BitVec.ofNat 32 (0 + a))
      (BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2) hroot hpc2 hrun2 hal2 hs2 h19' hk12)
    rw [hsp1, show K - i = 0 + 1 by omega, rootsFrom_cons, getD_at ds i hi, off_succ, hlast]
    simp only [rootsFrom, List.range'_zero, List.flatMap_nil, List.append_nil, Fix, Ctx]
    ac_rfl
  · rw [if_neg hlast] at hpc2
    obtain ⟨w0, w1, _, hw⟩ := exists_unpack64_of_length_16 hroot
    refine sepWP_of_pre_eq ?_ (trees hth hpair s2 sigp seedp dp sig seed _ _ ds hseed hroot hroot _ hA' _ hk'
      layer typ kp tree w0 (BitVec.ofNat 64 i) (w1.extractLsb' 0 32) (w1.extractLsb' 32 32) kp
      (BitVec.ofNat 32 (0 + a))
      (BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2)
      (i + 1) a K ha ha24 hK (by omega) hK32 hdsall hKa hsig hsl F target post hpc2 hrun2 hal2
      h12 (by rw [h19', hs2])
      (by rw [hk12.1 23#5 (by simp), hx23]) (by rw [hk12.1 25#5 (by simp), hx25])
      (by rw [hk12.1 26#5 (by simp), hx26]) (by rw [hk12.1 27#5 (by simp), hx27])
      (hk12.2.1.trans hx29) ?_)
    · rw [hs2, hsp1, off_succ]
      simp only [AtF, Fix, Ctx]
      rw [hw (s.sp + 320#64), pointsTo64_split32 (s.sp + 320#64 + 8#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ac_rfl
    intro s' r z w2 w3 hr hpc' hrun' hal' hsp' h19'' hk'
    refine sepWP_of_pre_eq ?_ (hnext s' r z w2 w3 hr hpc' hrun' hal' (hsp'.trans hs2)
      (by rw [h19'', hs2]) (hk12.trans hk'))
    rw [hs2, show K - i = (K - (i + 1)) + 1 by omega, rootsFrom_cons, getD_at ds i hi,
      Sponge.absorbL_append]
termination_by K - i
decreasing_by omega

end Harness.Shake.Fpk16

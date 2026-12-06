/-
`fors_pk_from_sig::<16>` end to end (`0x2289d0` to `ret`): the prologue, the `base_2b` digits,
the `FORS_ROOTS` sponge, the `K` trees, the squeeze into `out`, and the epilogue.
-/
import Harness.Shake.Fpk16Frame
import Harness.Shake.Fpk16B2b
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start16 Harness.Shake.Xmss16

namespace Harness.Shake.Fpk16

arm64_proof_prelude

theorem b2bGo_length (x : List (BitVec 8)) (b : Nat) :
    ∀ out inp bits total, (Spec.base2bGo x b out inp bits total).length = out := by
  intro out
  induction out with
  | zero => intros; rfl
  | succ o ih => intros; simp [Spec.base2bGo, ih]

theorem b2bGo_lt (x : List (BitVec 8)) (b : Nat) :
    ∀ out inp bits total, ∀ v ∈ Spec.base2bGo x b out inp bits total, v < 2 ^ b := by
  intro out
  induction out with
  | zero => intro _ _ _ v hv; simp [Spec.base2bGo] at hv
  | succ o ih =>
    intro inp bits total v hv
    simp only [Spec.base2bGo, List.mem_cons] at hv
    rcases hv with hv | hv
    · rw [hv]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact ih _ _ _ _ hv

/-- The callees' stack below the frame, in the four pieces the calls use. -/
theorem sf1008 (sp : BitVec 64) : stackFrameAt sp 1008 =
    (stackFrameAt sp 112 ∗ stackFrameAt (sp - 112#64) 64 ∗ stackFrameAt (sp - 176#64) 336 ∗
      stackFrameAt (sp - 512#64) 496) := by
  rw [show stackFrameAt sp 1008 = (stackFrameAt sp 112 ∗ stackFrameAt (sp - BitVec.ofNat 64 112) 896)
      from stackFrameAt_split sp 112 896,
    show stackFrameAt (sp - BitVec.ofNat 64 112) 896 = (stackFrameAt (sp - BitVec.ofNat 64 112) 64 ∗
      stackFrameAt (sp - BitVec.ofNat 64 112 - BitVec.ofNat 64 64) 832) from stackFrameAt_split _ 64 832,
    show stackFrameAt (sp - BitVec.ofNat 64 112 - BitVec.ofNat 64 64) 832 =
      (stackFrameAt (sp - BitVec.ofNat 64 112 - BitVec.ofNat 64 64) 336 ∗
      stackFrameAt (sp - BitVec.ofNat 64 112 - BitVec.ofNat 64 64 - BitVec.ofNat 64 336) 496)
      from stackFrameAt_split _ 336 496,
    show sp - BitVec.ofNat 64 112 - BitVec.ofNat 64 64 - BitVec.ofNat 64 336 = sp - 512#64 from by bv_omega,
    show sp - BitVec.ofNat 64 112 - BitVec.ofNat 64 64 = sp - 176#64 from by bv_omega]

theorem sf512 (sp : BitVec 64) : stackFrameAt sp 512 =
    (stackFrameAt sp 112 ∗ stackFrameAt (sp - 112#64) 64 ∗ stackFrameAt (sp - 176#64) 336) := by
  rw [show stackFrameAt sp 512 = (stackFrameAt sp 112 ∗ stackFrameAt (sp - BitVec.ofNat 64 112) 400)
      from stackFrameAt_split sp 112 400,
    show stackFrameAt (sp - BitVec.ofNat 64 112) 400 = (stackFrameAt (sp - BitVec.ofNat 64 112) 64 ∗
      stackFrameAt (sp - BitVec.ofNat 64 112 - BitVec.ofNat 64 64) 336) from stackFrameAt_split _ 64 336,
    show sp - BitVec.ofNat 64 112 - BitVec.ofNat 64 64 = sp - 176#64 from by bv_omega]

theorem sf176 (sp : BitVec 64) : stackFrameAt sp 176 =
    (stackFrameAt sp 112 ∗ stackFrameAt (sp - 112#64) 64) := by
  rw [show stackFrameAt sp 176 = (stackFrameAt sp 112 ∗ stackFrameAt (sp - BitVec.ofNat 64 112) 64)
      from stackFrameAt_split sp 112 64]

/-- The `FORS_ROOTS` address cells, the last node and the unused tail are one 208-byte region. -/
theorem area_join (sp : BitVec 64) (r : List (BitVec 8)) (hr : r.length = 16) (x y z : BitVec 32)
    (R : SepProp) :
    ((sp + 320#64) ↦ₛ r) ∗ ((sp + 336#64) ↦₃₂ x) ∗ ((sp + 340#64) ↦₃₂ y) ∗ ((sp + 344#64) ↦₃₂ z) ∗
      memRegion (sp + 348#64) 180 ∗ R ⊢ memRegion (sp + 320#64) 208 ∗ R := by
  rw [show memRegion (sp + 320#64) 208 = (memRegion (sp + 320#64) 16 ∗
      memRegion (sp + 320#64 + BitVec.ofNat 64 16) 192) from memRegion_split _ 16 192 (by decide),
    show memRegion (sp + 320#64 + BitVec.ofNat 64 16) 192 = (memRegion (sp + 320#64 + BitVec.ofNat 64 16) 4 ∗
      memRegion (sp + 320#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 4) 188) from memRegion_split _ 4 188 (by decide),
    show memRegion (sp + 320#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 4) 188 =
      (memRegion (sp + 320#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 4) 4 ∗
      memRegion (sp + 320#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4) 184)
      from memRegion_split _ 4 184 (by decide),
    show memRegion (sp + 320#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4) 184 =
      (memRegion (sp + 320#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4) 4 ∗
      memRegion (sp + 320#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 +
        BitVec.ofNat 64 4) 180) from memRegion_split _ 4 180 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  exact sepConj_mono (pointsToBytes_entails_memRegion_of_length hr)
    (sepConj_mono (pointsTo32_entails_memRegion _ _) (sepConj_mono (pointsTo32_entails_memRegion _ _)
      (sepConj_mono (pointsTo32_entails_memRegion _ _) (Entails.refl _))))

/-- The digits `base_2b` gives. -/
abbrev digits (bytes : List (BitVec 8)) (a K : Nat) : List Nat := Spec.base2bGo bytes a K 0 0 0

/-- The `FORS_ROOTS` sponge over the `K` roots. -/
abbrev rootsSt (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (a K : Nat) : Sponge.Lanes × Nat :=
  Sponge.absorbL (tStart seed layer tree kp) (rootsFrom seed layer tree typ kp sig ds a 0 K)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
open Harness.Alloc in
/-- `fors_pk_from_sig::<16>` from entry to `ret`, the frame given as cells. -/
theorem body (hgo : subroutine_ok Harness.Text.textProg 0x218c24#64 growOneSpec)
    (h16 : subroutine_ok Harness.Text.textProg 0x2254fc#64 start16Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x225710#64 Thash16.thash16Spec)
    (hpair : subroutine_ok Harness.Text.textProg 0x225cd4#64 ThashPair16.thashPair16Spec)
    (hmc : MemcpyOk)
    (s : State) (out md sigp seedp adrsp : BitVec 64) (bytes sig seed j1 j2 : List (BitVec 8))
    (layer typ kp w2 w3 : BitVec 32) (tree : BitVec 64) (a K off0 : Nat)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 c40 c64 c72 c80 c88 c320 c328 c336 : BitVec 64)
    (z8 z16 z24 z32 z48 z56 z96 z104 : BitVec 64) (j344 : BitVec 32)
    (ha0 : 0 < a) (ha : a < 24) (hK0 : 0 < K) (hk20 : K < 2 ^ 20)
    (hheap : off0 + 20 * K + 20 ≤ 0x1000000) (hL : (a * K + 7) / 8 ≤ bytes.length)
    (hbl : bytes.length < 2 ^ 32) (hKa : K * 2 ^ a ≤ 2 ^ 32)
    (hsig : 16 * (K * (a + 1)) ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (hseed : seed.length = 16) (hj1 : j1.length = 16) (hj2 : j2.length = 16)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2289d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = out) (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 K) (hx3 : s.readReg64 (.gpr 3#5) = sigp)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 sig.length) (hx5 : s.readReg64 (.gpr 5#5) = md)
    (hx6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 bytes.length)
    (hx7 : s.readReg64 (.gpr 7#5) = seedp)
    (hnext : ∀ (s' : State) (ptr : BitVec 64) (cap g off : Nat) (r : List (BitVec 8))
        (z z0 z1 : BitVec 64),
      VecOk ptr K cap off0 g off → r.length = 16 →
      s'.pc = s.readReg64 (.gpr 30#5) → s'.status = .Running → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) →
      s'.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) →
      s'.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 21#5) →
      s'.readReg64 (.gpr 22#5) = s.readReg64 (.gpr 22#5) →
      s'.readReg64 (.gpr 23#5) = s.readReg64 (.gpr 23#5) →
      s'.readReg64 (.gpr 24#5) = s.readReg64 (.gpr 24#5) →
      s'.readReg64 (.gpr 25#5) = s.readReg64 (.gpr 25#5) →
      s'.readReg64 (.gpr 26#5) = s.readReg64 (.gpr 26#5) →
      s'.readReg64 (.gpr 27#5) = s.readReg64 (.gpr 27#5) →
      s'.readReg64 (.gpr 28#5) = s.readReg64 (.gpr 28#5) →
      s'.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 29#5) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
          (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
        ((out ↦ₛ Sponge.finishRef (rootsSt seed layer tree typ kp sig (digits bytes a K) a K).1
            (rootsSt seed layer tree typ kp sig (digits bytes a K) a K).2 16) ∗
         ((s.sp - 656#64 + 8#64) ↦₆₄ out) ∗ ((s.sp - 656#64 + 16#64) ↦₆₄ BitVec.ofNat 64 a) ∗
         ((s.sp - 656#64 + 24#64) ↦₆₄ BitVec.ofNat 64 (16 * (a + 1))) ∗
         ((s.sp - 656#64 + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((s.sp - 656#64 + 40#64) ↦₆₄ ptr) ∗
         ((s.sp - 656#64 + 48#64) ↦₆₄ z) ∗
         ((s.sp - 656#64 + 56#64) ↦₆₄ BitVec.ofNat 64 (16 * (K * (a + 1)) + 16)) ∗
         ((s.sp - 656#64 + 64#64) ↦₆₄ BitVec.ofNat 64 K) ∗ ((s.sp - 656#64 + 72#64) ↦₆₄ sigp) ∗
         ((s.sp - 656#64 + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
         ((s.sp - 656#64 + 88#64) ↦₆₄ seedp) ∗ ((s.sp - 656#64 + 96#64) ↦₆₄ z0) ∗
         ((s.sp - 656#64 + 104#64) ↦₆₄ z1) ∗ memRegion (s.sp - 656#64 + 112#64) 208 ∗
         memRegion (s.sp - 656#64 + 320#64) 208 ∗ ((s.sp - 656#64 + 528#64) ↦ₛ r) ∗
         ((s.sp - 656#64 + 544#64) ↦ₛ r) ∗ (s.sp ↦₆₄ adrsp) ∗ At adrsp layer tree typ kp w2 w3 ∗
         (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         (ptr ↦ₛ enc (digits bytes a K)) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * K)) (4 * cap - 4 * K) ∗
         memRegion (0x230000#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off ∗
         stackFrameAt (s.sp - 656#64) 112 ∗ stackFrameAt (s.sp - 656#64 - 112#64) 64 ∗
         stackFrameAt (s.sp - 656#64 - 176#64) 336 ∗ stackFrameAt (s.sp - 656#64 - 512#64) 496) ∗ F)) :
    SepWP Harness.Text.textProg (s.readReg64 (.gpr 30#5)) s
      (((s.sp - 96#64) ↦₆₄ v0) ∗ ((s.sp - 88#64) ↦₆₄ v1) ∗ ((s.sp - 80#64) ↦₆₄ v2) ∗
       ((s.sp - 72#64) ↦₆₄ v3) ∗ ((s.sp - 64#64) ↦₆₄ v4) ∗ ((s.sp - 56#64) ↦₆₄ v5) ∗
       ((s.sp - 48#64) ↦₆₄ v6) ∗ ((s.sp - 40#64) ↦₆₄ v7) ∗ ((s.sp - 32#64) ↦₆₄ v8) ∗
       ((s.sp - 24#64) ↦₆₄ v9) ∗ ((s.sp - 16#64) ↦₆₄ v10) ∗ ((s.sp - 8#64) ↦₆₄ v11) ∗
       ((s.sp - 616#64) ↦₆₄ c40) ∗ ((s.sp - 592#64) ↦₆₄ c64) ∗ ((s.sp - 584#64) ↦₆₄ c72) ∗
       ((s.sp - 576#64) ↦₆₄ c80) ∗ ((s.sp - 568#64) ↦₆₄ c88) ∗ ((s.sp - 336#64) ↦₆₄ c320) ∗
       ((s.sp - 328#64) ↦₆₄ c328) ∗ ((s.sp - 320#64) ↦₆₄ c336) ∗
       (((s.sp - 656#64 + 8#64) ↦₆₄ z8) ∗ ((s.sp - 656#64 + 16#64) ↦₆₄ z16) ∗
        ((s.sp - 656#64 + 24#64) ↦₆₄ z24) ∗ ((s.sp - 656#64 + 32#64) ↦₆₄ z32) ∗
        ((s.sp - 656#64 + 48#64) ↦₆₄ z48) ∗ ((s.sp - 656#64 + 56#64) ↦₆₄ z56) ∗
        ((s.sp - 656#64 + 96#64) ↦₆₄ z96) ∗ ((s.sp - 656#64 + 104#64) ↦₆₄ z104) ∗
        memRegion (s.sp - 656#64 + 112#64) 208 ∗ ((s.sp - 656#64 + 344#64) ↦₃₂ j344) ∗
        memRegion (s.sp - 656#64 + 348#64) 180 ∗ ((s.sp - 656#64 + 528#64) ↦ₛ j1) ∗
        ((s.sp - 656#64 + 544#64) ↦ₛ j2) ∗ (s.sp ↦₆₄ adrsp) ∗ At adrsp layer tree typ kp w2 w3 ∗
        memRegion out 16 ∗ (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗
        Thash16.Tables2 ∗ rc ∗ HeapAt off0 ∗
        stackFrameAt (s.sp - 656#64) 112 ∗ stackFrameAt (s.sp - 656#64 - 112#64) 64 ∗
        stackFrameAt (s.sp - 656#64 - 176#64) 336 ∗ stackFrameAt (s.sp - 656#64 - 512#64) 496 ∗ F))
      post := by
  have hdl : (digits bytes a K).length = K := b2bGo_length _ _ _ _ _ _
  refine fpro s v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 c40 c64 c72 c80 c88 c320 c328 c336 a K ha hK0
    (by omega) _ _ post hpc hrun hal hx1 hx2 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 h8 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hv1
  have e : s.sp - 656#64 = s1.sp := hsp1.symm
  have e' : s1.sp + 656#64 = s.sp := by rw [hsp1]; bv_omega
  rw [e, hx3, hx4, hx7]
  -- the digits
  have hvok : VecOk 4#64 0 0 off0 0 off0 :=
    ⟨Nat.le_refl _, by omega, by omega, by omega, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  refine sepWP_of_pre_eq ?_ (b2b_loop hgo md bytes a K off0 ha ha0 hbl hk20 hheap hL K [] 0 0 0 s1
    4#64 (BitVec.ofNat 64 0) 0 0 off0
    (Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
        (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
        (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
        (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
      ((s1.sp + 40#64) ↦₆₄ 4#64) ∗ ((s1.sp + 72#64) ↦₆₄ sigp) ∗
      ((s1.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ ((s1.sp + 88#64) ↦₆₄ seedp) ∗
      ((s1.sp + 8#64) ↦₆₄ z8) ∗ ((s1.sp + 16#64) ↦₆₄ z16) ∗ ((s1.sp + 24#64) ↦₆₄ z24) ∗
      ((s1.sp + 32#64) ↦₆₄ z32) ∗ ((s1.sp + 48#64) ↦₆₄ z48) ∗ ((s1.sp + 56#64) ↦₆₄ z56) ∗
      ((s1.sp + 96#64) ↦₆₄ z96) ∗ ((s1.sp + 104#64) ↦₆₄ z104) ∗ memRegion (s1.sp + 112#64) 208 ∗
      ((s1.sp + 344#64) ↦₃₂ j344) ∗ memRegion (s1.sp + 348#64) 180 ∗ ((s1.sp + 528#64) ↦ₛ j1) ∗
      ((s1.sp + 544#64) ↦ₛ j2) ∗ (s.sp ↦₆₄ adrsp) ∗ At adrsp layer tree typ kp w2 w3 ∗
      memRegion out 16 ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
      stackFrameAt (s1.sp - 112#64) 64 ∗ stackFrameAt (s1.sp - 176#64) 336 ∗
      stackFrameAt (s1.sp - 512#64) 496 ∗ F)
    _ post (by simp) hK0 hvok (by omega) (by simp) hpc1 hrun1 hal1 h8 h20 h21 h22 h23
    (by rw [h25, hx6]) (by rw [h26, hx5]) h27 h28 ?_)
  · simp only [VecMem, enc, List.flatMap_nil, List.length_nil, Nat.mul_zero, Nat.sub_self,
      memRegion_zero, pointsToBytes_nil, emp_sepConj]
    ac_rfl
  intro s2 ptr cap g off hok hpc2 hrun2 hal2 hsp2 h8' hk2
  simp only [List.nil_append, VecMem]
  rw [hdl]
  -- the address, `start`, the loop cells
  refine sepWP_of_pre_eq ?_ (setup h16 s2 out ptr seedp adrsp (BitVec.ofNat 64 cap) (BitVec.ofNat 64 K)
    z8 z16 z24 z32 4#64 z56 j344 seed hseed layer typ kp w2 w3 tree a K ha hK0 (by omega)
    ((Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
        (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
        (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
        (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5))) ∗ ((s1.sp + 64#64) ↦₆₄ BitVec.ofNat 64 K) ∗ ((s1.sp + 72#64) ↦₆₄ sigp) ∗
      ((s1.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ ((s1.sp + 48#64) ↦₆₄ z48) ∗
      ((s1.sp + 96#64) ↦₆₄ z96) ∗ ((s1.sp + 104#64) ↦₆₄ z104) ∗ memRegion (s1.sp + 348#64) 180 ∗
      ((s1.sp + 528#64) ↦ₛ j1) ∗ ((s1.sp + 544#64) ↦ₛ j2) ∗ memRegion out 16 ∗ (md ↦ₛ bytes) ∗
      (sigp ↦ₛ sig) ∗ Thash16.Tables2 ∗ (ptr ↦ₛ enc (digits bytes a K)) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * K)) (4 * cap - 4 * K) ∗
      memRegion (0x230000#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off ∗
      stackFrameAt (s1.sp - 512#64) 496 ∗ F)
    _ post hpc2 hrun2 hal2 (by rw [hk2.1 19#5 (by simp), h19]) (by rw [hk2.1 23#5 (by simp), h23])
    (by rw [hk2.1 24#5 (by simp), h24]) ((hk2.2.1.trans h29).trans hx0) ?_)
  · rw [hsp2, sf512, ← e']
    try simp only [digits]
    ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 h12 h19s h20s h25s h26s h27s h29s hk3
  rw [hsp2]
  -- the trees
  have hA := result_length seed layer tree 4#32 kp 0#32 0#32
  have hk0 : (tStart seed layer tree kp).2 < 136 := Sponge.absorbL_pos _ _ (by decide)
  refine sepWP_of_pre_eq ?_ (trees hth hpair s3 sigp seedp ptr sig seed j1 j2 (digits bytes a K)
    hseed hj1 hj2 (tStart seed layer tree kp).1 hA (tStart seed layer tree kp).2 hk0 layer typ kp
    tree tree z48 layer 4#32 kp 0#32 0#32 0 a K ha0 ha hdl.symm hK0 (by omega)
    (fun j hj => b2bGo_lt bytes a K 0 0 0 _ (List.getElem_mem hj)) hKa hsig hsl
    ((Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
        (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
        (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
        (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5))) ∗ ((s1.sp + 8#64) ↦₆₄ out) ∗ ((s1.sp + 96#64) ↦₆₄ z96) ∗ ((s1.sp + 104#64) ↦₆₄ z104) ∗
      memRegion (s1.sp + 348#64) 180 ∗ (s.sp ↦₆₄ adrsp) ∗ At adrsp layer tree typ kp w2 w3 ∗
      memRegion out 16 ∗ (md ↦ₛ bytes) ∗
      memRegion (ptr + BitVec.ofNat 64 (4 * K)) (4 * cap - 4 * K) ∗
      memRegion (0x230000#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off ∗ F)
    _ post hpc3 hrun3 hal3 h12 (by rw [h19s, hsp3])
    ((hk3.1 23#5 (by simp)).trans ((hk2.1 23#5 (by simp)).trans h23)) h25s h26s h27s h29s ?_)
  · rw [hsp3, hsp2]
    simp only [Fix, Ctx]
    rw [sf1008, sf512, ← e']
    try simp only [digits]
    ac_rfl
  intro s4 r z w2' w3' hr hpc4 hrun4 hal4 hsp4 h19t hk4
  rw [hsp3, hsp2]
  simp only [Nat.sub_zero, Prod.eta]
  -- the squeeze
  refine SepWP.weaken_pre (Entails.trans (Entails.of_eq (?_ : _ = (((s1.sp + 320#64) ↦ₛ r) ∗
      ((s1.sp + 336#64) ↦₃₂ kp) ∗ ((s1.sp + 340#64) ↦₃₂ w2') ∗ ((s1.sp + 344#64) ↦₃₂ w3') ∗
      memRegion (s1.sp + 348#64) 180 ∗ (memRegion out 16 ∗ ((s1.sp + 112#64) ↦₆₄* (rootsSt seed layer tree typ kp sig (digits bytes a K) a K).1) ∗
      ((s1.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (rootsSt seed layer tree typ kp sig (digits bytes a K) a K).2) ∗ Thash16.Tables2 ∗ ((s1.sp + 96#64) ↦₆₄ z96) ∗
      ((s1.sp + 104#64) ↦₆₄ z104) ∗ ((s1.sp + 8#64) ↦₆₄ out) ∗ rc ∗
      stackFrameAt s1.sp 112 ∗ stackFrameAt (s1.sp - 112#64) 64 ∗ ((Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
        (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
        (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
        (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5))) ∗
      ((s1.sp + 16#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((s1.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
      ((s1.sp + 40#64) ↦₆₄ ptr) ∗ ((s1.sp + 72#64) ↦₆₄ sigp) ∗
      ((s1.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ ((s1.sp + 88#64) ↦₆₄ seedp) ∗
      ((s1.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (16 * (a + 1))) ∗ ((s1.sp + 48#64) ↦₆₄ z) ∗
      ((s1.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (16 * (K * (a + 1)) + 16)) ∗
      ((s1.sp + 64#64) ↦₆₄ BitVec.ofNat 64 K) ∗ ((s1.sp + 528#64) ↦ₛ r) ∗ ((s1.sp + 544#64) ↦ₛ r) ∗
      (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗
      stackFrameAt (s1.sp - 176#64) 336 ∗ stackFrameAt (s1.sp - 512#64) 496 ∗
      (s.sp ↦₆₄ adrsp) ∗ At adrsp layer tree typ kp w2 w3 ∗ (md ↦ₛ bytes) ∗
      (ptr ↦ₛ enc (digits bytes a K)) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * K)) (4 * cap - 4 * K) ∗
      memRegion (0x230000#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off ∗ F)))))
    (area_join s1.sp r hr kp w2' w3' _)) ?_
  · simp only [Fix, Ctx]
    rw [sf1008]
    try simp only [rootsSt, digits]
    ac_rfl
  refine sepWP_of_pre_eq ?_ (fin_out hmc s4 out z96 z104
    (rootsSt seed layer tree typ kp sig (digits bytes a K) a K).1 (Sponge.absorbL_length _ _ hA)
    (rootsSt seed layer tree typ kp sig (digits bytes a K) a K).2 (Sponge.absorbL_pos _ _ hk0)
    ((Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
        (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
        (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
        (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5))) ∗
      ((s1.sp + 16#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((s1.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
      ((s1.sp + 40#64) ↦₆₄ ptr) ∗ ((s1.sp + 72#64) ↦₆₄ sigp) ∗
      ((s1.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ ((s1.sp + 88#64) ↦₆₄ seedp) ∗
      ((s1.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (16 * (a + 1))) ∗ ((s1.sp + 48#64) ↦₆₄ z) ∗
      ((s1.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (16 * (K * (a + 1)) + 16)) ∗
      ((s1.sp + 64#64) ↦₆₄ BitVec.ofNat 64 K) ∗ ((s1.sp + 528#64) ↦ₛ r) ∗ ((s1.sp + 544#64) ↦ₛ r) ∗
      (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗
      stackFrameAt (s1.sp - 176#64) 336 ∗ stackFrameAt (s1.sp - 512#64) 496 ∗
      (s.sp ↦₆₄ adrsp) ∗ At adrsp layer tree typ kp w2 w3 ∗ (md ↦ₛ bytes) ∗
      (ptr ↦ₛ enc (digits bytes a K)) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * K)) (4 * cap - 4 * K) ∗
      memRegion (0x230000#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off ∗ F) _ post hpc4 hrun4 hal4 ?_)
  · rw [hsp4, hsp3, hsp2, sf176]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s5 z0' z1' hpc5 hrun5 hal5 hsp5 hk5
  rw [hsp4, hsp3, hsp2]
  -- the epilogue
  refine sepWP_of_pre_eq ?_ (fepi s5 (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5))
    (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5))
    (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5))
    (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5))
    (s.readReg64 (.gpr 30#5)) (((out ↦ₛ Sponge.finishRef (rootsSt seed layer tree typ kp sig (digits bytes a K) a K).1
            (rootsSt seed layer tree typ kp sig (digits bytes a K) a K).2 16) ∗
         ((s1.sp + 8#64) ↦₆₄ out) ∗ ((s1.sp + 16#64) ↦₆₄ BitVec.ofNat 64 a) ∗
         ((s1.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (16 * (a + 1))) ∗
         ((s1.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((s1.sp + 40#64) ↦₆₄ ptr) ∗
         ((s1.sp + 48#64) ↦₆₄ z) ∗
         ((s1.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (16 * (K * (a + 1)) + 16)) ∗
         ((s1.sp + 64#64) ↦₆₄ BitVec.ofNat 64 K) ∗ ((s1.sp + 72#64) ↦₆₄ sigp) ∗
         ((s1.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
         ((s1.sp + 88#64) ↦₆₄ seedp) ∗ ((s1.sp + 96#64) ↦₆₄ z0') ∗
         ((s1.sp + 104#64) ↦₆₄ z1') ∗ memRegion (s1.sp + 112#64) 208 ∗
         memRegion (s1.sp + 320#64) 208 ∗ ((s1.sp + 528#64) ↦ₛ r) ∗
         ((s1.sp + 544#64) ↦ₛ r) ∗ (s.sp ↦₆₄ adrsp) ∗ At adrsp layer tree typ kp w2 w3 ∗
         (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         (ptr ↦ₛ enc (digits bytes a K)) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * K)) (4 * cap - 4 * K) ∗
         memRegion (0x230000#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off ∗
         stackFrameAt (s1.sp) 112 ∗ stackFrameAt (s1.sp - 112#64) 64 ∗
         stackFrameAt (s1.sp - 176#64) 336 ∗ stackFrameAt (s1.sp - 512#64) 496) ∗ F) post hpc5 hrun5 hal5 ?_)
  · rw [hsp5, hsp4, hsp3, hsp2, e', sf176]
    ac_rfl
  intro s6 hpc6 hrun6 hsp6 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 hv6
  have hfin := hnext s6 ptr cap g off r z z0' z1' hok hr hpc6 hrun6
    (by rw [hsp6, hsp5, hsp4, hsp3, hsp2, e']) g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29
    (hv6.trans (hk5.2.2.trans (hk4.2.2.trans (hk3.2.trans (hk2.2.2.trans hv1)))))
  rw [e] at hfin
  rw [hsp5, hsp4, hsp3, hsp2, e']
  exact hfin

end Harness.Shake.Fpk16

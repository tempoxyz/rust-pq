/-
`fors_pk_from_sig::<24>`'s tree body (`0x22ab2c` to `0x22ab0c`): the leaf `thash` over the
secret-key block, the climb, and the root absorbed into the `T` sponge.
-/
import Harness.Shake.Fpk24Climb
import Harness.Shake.Fpk16Tree
import Harness.Shake.Fpk24Loops
import Harness.Shake.Fpk24Push
import Harness.Shake.Xmss24Wots
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Alloc

namespace Harness.Shake.Fpk24

arm64_proof_prelude

/-- What the root copy leaves alone. -/
abbrev K_rc (s0 s : State) : Prop :=
  KeepRegs [19#5, 20#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s0 s

set_option maxHeartbeats 8000000 in
/-- `0x22ad00`: the root's three words over the ADRS's first 24 bytes, then into the absorb loop. -/
theorem root_copy (s : State) (root : List (BitVec 8)) (hroot : root.length = 24) (k : Nat)
    (t0 : BitVec 64) (l0 ty0 k0 h0 i0 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ad00#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22ad30#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 k →
      s'.readReg64 (.gpr 21#5) = 0#64 → s'.readReg64 (.gpr 22#5) = s.sp + 320#64 → K_rc s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 320#64) ↦ₛ root) ∗ ((s.sp + 344#64) ↦₃₂ i0) ∗ ((s.sp + 528#64) ↦ₛ root) ∗
          ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Fpk16.AtF s.sp l0 t0 ty0 k0 h0 i0 ∗ ((s.sp + 528#64) ↦ₛ root) ∗
        ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨w0, w1, w2, _, hw⟩ := Xmss24.exists_unpack64_of_length_24 hroot
  rw [← Fpk16.at_eq_F, hw]
  simp only [At, BitVec.add_assoc, BitVec.reduceAdd]
  rw [show s.sp + 340#64 = s.sp + 336#64 + 4#64 from by bv_omega, Xmss16.merge32R (s.sp + 336#64)]
  wp_sym_steps 9
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, hw, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

/-- `thash::<24>`'s contract with the output buffer given as any 24 bytes. -/
theorem call_thash24b (h : subroutine_ok Harness.Text.textProg 0x226720#64 Thash24.thash24Spec)
    (s : State) (out src a vp : BitVec 64) (seed : List (BitVec 8)) (hseed : seed.length = 24)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (v : List (BitVec 8))
    (hv : v.length = 24) (junk : List (BitVec 8)) (hjunk : junk.length = 24)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x226720#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = src) (hx2 : s.readReg64 (.gpr 2#5) = a)
    (hx3 : s.readReg64 (.gpr 3#5) = vp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ v) 24) ∗
         (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((out ↦ₛ junk) ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗
        rc ∗ stackFrameAt s.sp 1008 ∗ F) post :=
  SepWP.weaken_pre (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length hjunk))
    (Xmss24.call_thash24 h s out src a vp seed hseed layer tree typ kp w2 w3 v hv F ret target post
      hpc hrun hal hlr hx0 hx1 hx2 hx3 hnext)

theorem off24 (x : Nat) (h : 24 * x < 2 ^ 64) :
    (BitVec.ofNat 64 x + BitVec.ofNat 64 x <<< 1) <<< 3 = BitVec.ofNat 64 (24 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem ls_ok (n : Nat) (h : n + 25 < 2 ^ 64) :
    ConditionHolds CondCode.LS (addsPState64 (BitVec.ofNat 64 n) 25#64) = true := by
  simp only [ConditionHolds, addsPState64, AddWithCarry64]
  simp
  left
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_false_iff_not]
  omega

/-- The leaf node of tree `i`: `thash` over the secret-key block at `24·i·(a+1)`. -/
def leafN (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x ti : Nat) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree typ kp 0#32 (BitVec.ofNat 32 ti)).bytes ++
    ProofLib.ByteSlice.slice sig (24 * x) 24) 24

theorem leafN_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x ti : Nat) : (leafN seed layer tree typ kp sig x ti).length = 24 := by
  simp [leafN, Spec.shake256_length]

/-- The tree body's registers that the leaf keeps. -/
abbrev K_lf (s0 s : State) : Prop := KeepRegs [19#5, 20#5, 23#5, 26#5, 27#5] s0 s

/-- The stack slots the tree loop reads. -/
abbrev SlotsT (sp : BitVec 64) (a : Nat) (dp : BitVec 64) (i : BitVec 64) (off : Nat) : SepProp :=
  ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((sp + 40#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
    ((sp + 48#64) ↦₆₄ dp) ∗ ((sp + 56#64) ↦₆₄ i) ∗ ((sp + 64#64) ↦₆₄ BitVec.ofNat 64 off)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
theorem tree_leaf (hth : subroutine_ok Harness.Text.textProg 0x226720#64 Thash24.thash24Spec)
    (s : State) (sigp seedp dp : BitVec 64) (sig seed j1 : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 24) (hj1 : j1.length = 24) (layer typ kp : BitVec 32) (tree t0 z0 : BitVec 64)
    (l0 ty0 k0 h0 i0 : BitVec 32) (i a : Nat)
    (ha : 0 < a) (ha24 : a < 24) (hi : i < ds.length) (hds : ds[i] < 2 ^ a) (hi32 : i < 2 ^ 32)
    (hti : ds[i] + i * 2 ^ a < 2 ^ 32)
    (hsig : 24 * (i * (a + 1)) + 24 ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ab2c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 i)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 kp)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 typ)
    (hx29 : s.readReg64 Reg.fp = BitVec.setWidth 64 layer)
    (hnext : ∀ s' : State, s'.pc = 0x22acb4#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (0 + 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (ds[i] + i * 2 ^ a) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (24 * (i * (a + 1)) + 24 + 24 * 0) →
      K_lf s s' →
      SepWP Harness.Text.textProg target s'
        (SlotsT s.sp a dp (BitVec.ofNat 64 i) (24 * (i * (a + 1)) + 24) ∗
         SlotsC s.sp sigp tree sig.length seedp ∗
         Fpk16.AtF s.sp layer tree typ kp 0#32 (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) ∗
         ((s.sp + 528#64) ↦ₛ leafN seed layer tree typ kp sig (i * (a + 1)) (ds[i] + i * 2 ^ a)) ∗
         (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (SlotsT s.sp a dp z0 (24 * (i * (a + 1)) + 24) ∗ SlotsC s.sp sigp tree sig.length seedp ∗
       Fpk16.AtF s.sp l0 t0 ty0 k0 h0 i0 ∗ ((s.sp + 528#64) ↦ₛ j1) ∗
       (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 1024 ∗ F) post := by
  have hcode := fpk24_hasCode
  have hsk : (ProofLib.ByteSlice.slice sig (24 * (i * (a + 1))) 24).length = 24 :=
    ProofLib.ByteSlice.slice_length sig _ 24 hsig
  have hm : i * (a + 1) * 24 < 2 ^ 32 := by omega
  have hd : (BitVec.ofNat 32 ds[i]).toNat = ds[i] := by
    rw [BitVec.toNat_ofNat]; omega
  have hz1 : BitVec.setWidth 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := w32_of a (by omega)
  rw [Fpk16.enc_focus dp ds i hi, ← shl2 i (by omega), pointsToBytes_focus sigp sig _ 24 hsig,
    show stackFrameAt s.sp 1024 = stackFrameAt s.sp 1008 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 1008) 16
      from stackFrameAt_split s.sp 1008 16]
  simp only [Fpk16.AtF, SlotsT, SlotsC]
  have hz2 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]; omega
  have hz3 : (BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a)) == 0#64) = false := by
    rw [hz1]; exact hz2
  have hlo : (BitVec.ofNat 64 sig.length).ult (BitVec.ofNat 64 (24 * (i * (a + 1))) + 24#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  wp_sym_steps 20
  rw [Fpk16.mul_val i (a + 1) (by omega), off24 _ (by omega), ls_ok _ (by omega)]
  simp only [ite_true, hlo]
  rw [← hz1, Fpk16.leaf_val _ i a ha24 hi32 (by rw [hd]; omega), hd]
  wp_sym_steps 7
  refine sepWP_of_pre_eq ?_ (call_thash24b hth _ (s.sp + 528#64) seedp (s.sp + 320#64)
    (sigp + BitVec.ofNat 64 (24 * (i * (a + 1)))) seed hseed layer tree typ kp 0#32
    (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) _ hsk j1 hj1
    (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
     ((s.sp + 48#64) ↦₆₄ dp) ∗ ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 i) ∗
     ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (24 * (i * (a + 1)) + 24)) ∗
     ((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 88#64) ↦₆₄ tree) ∗
     ((s.sp + 96#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ ((s.sp + 104#64) ↦₆₄ seedp) ∗
     ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 ds[i]) ∗ (dp ↦ₛ Fpk16.enc (ds.take i)) ∗
     ((dp + BitVec.ofNat 64 (4 * i + 4)) ↦ₛ Fpk16.enc (ds.drop (i + 1))) ∗
     (sigp ↦ₛ List.take (24 * (i * (a + 1))) sig) ∗
     ((sigp + BitVec.ofNat 64 (24 * (i * (a + 1)) + 24)) ↦ₛ List.drop (24 * (i * (a + 1)) + 24) sig) ∗
     stackFrameAt (s.sp - BitVec.ofNat 64 1008) 16 ∗ F)
    0x22ab98#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, At, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pointsTo64_split32 (s.sp + 328#64), lo_append, hi_append]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [hx23] at c23
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrunf])
    (by unfold State.spAligned at *; simpa [wp_norm] using half) (by simp [wp_norm, hspf])
    (by simp [wp_norm]) (by simp [wp_norm, hspf]) (by simp [wp_norm, c28, w64_of32 _ hti])
    (by simp [wp_norm, hspf]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, hspf, leafN, SlotsT, SlotsC]
    rw [Fpk16.enc_focus dp ds i hi, ← shl2 i (by omega), pointsToBytes_focus sigp sig _ 24 hsig,
      show stackFrameAt s.sp 1024 = stackFrameAt s.sp 1008 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 1008) 16
        from stackFrameAt_split s.sp 1008 16]
    simp only [At, Fpk16.AtF, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pointsTo64_split32 (s.sp + 328#64), lo_append, hi_append]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm, c19, c20, c23, c26, c27, hx23]
  · simp [wp_norm, cfp]
  · simp [wp_norm, cv]

/-- What a pass of the tree body keeps. -/
abbrev K_tb (s0 s : State) : Prop := KeepRegs [20#5, 23#5, 26#5, 27#5] s0 s

/-- The root of tree `i`. -/
abbrev rootN (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (a x ti : Nat) : List (BitVec 8) × Nat :=
  climbR seed layer tree typ kp sig (24 * x + 24) 0 a (leafN seed layer tree typ kp sig x ti) ti

theorem rootN_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (a x ti : Nat) : (rootN seed layer tree typ kp sig a x ti).1.length = 24 :=
  climbF_length seed layer tree typ kp sig _ _ _ (leafN_length seed layer tree typ kp sig x ti)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- One pass of the tree loop, `0x22ab2c` to `0x22ab0c`: tree `i`'s root absorbed into `T`. -/
theorem tree_body (hth : subroutine_ok Harness.Text.textProg 0x226720#64 Thash24.thash24Spec)
    (hpair : subroutine_ok Harness.Text.textProg 0x226880#64 ThashPair24.thashPair24Spec)
    (s : State) (sigp seedp dp : BitVec 64) (sig seed j1 j2 : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 24) (hj1 : j1.length = 24) (hj2 : j2.length = 24) (A : Sponge.Lanes)
    (hA : A.length = 25)
    (k : Nat) (hk : k < 136) (layer typ kp : BitVec 32) (tree t0 z0 : BitVec 64)
    (l0 ty0 k0 h0 i0 : BitVec 32) (i a : Nat)
    (ha : 0 < a) (ha24 : a < 24) (hi : i < ds.length) (hds : ds[i] < 2 ^ a) (hi32 : i < 2 ^ 32)
    (hti : ds[i] + i * 2 ^ a < 2 ^ 32)
    (hsig : 24 * (i * (a + 1)) + 24 + 24 * a ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ab2c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 i)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 112#64)
    (hx20 : s.readReg64 (.gpr 20#5) = s.sp + 552#64)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 kp)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 typ)
    (hx29 : s.readReg64 Reg.fp = BitVec.setWidth 64 layer)
    (hnext : ∀ s' : State, s'.pc = 0x22ab0c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = s.sp + 112#64 → K_tb s s' →
      SepWP Harness.Text.textProg target s'
        (SlotsT s.sp a dp (BitVec.ofNat 64 i) (24 * (i * (a + 1)) + 24) ∗
         SlotsC s.sp sigp tree sig.length seedp ∗
         ((s.sp + 112#64) ↦₆₄* (Sponge.absorbL (A, k)
            (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1).1) ∗
         ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (Sponge.absorbL (A, k)
            (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1).2) ∗
         ((s.sp + 320#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
         ((s.sp + 344#64) ↦₃₂
            BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2) ∗
         ((s.sp + 528#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
         ((s.sp + 552#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
         (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (SlotsT s.sp a dp z0 (24 * (i * (a + 1)) + 24) ∗ SlotsC s.sp sigp tree sig.length seedp ∗
       ((s.sp + 112#64) ↦₆₄* A) ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       Fpk16.AtF s.sp l0 t0 ty0 k0 h0 i0 ∗ ((s.sp + 528#64) ↦ₛ j1) ∗ ((s.sp + 552#64) ↦ₛ j2) ∗
       (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 1024 ∗ F) post := by
  have hroot := rootN_length seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)
  refine sepWP_of_pre_eq ?_ (tree_leaf hth s sigp seedp dp sig seed j1 ds hseed hj1 layer typ kp
    tree t0 z0 l0 ty0 k0 h0 i0 i a ha ha24 hi hds hi32 hti (by omega) hsl
    (((s.sp + 112#64) ↦₆₄* A) ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗
      ((s.sp + 552#64) ↦ₛ j2) ∗ F)
    target post hpc hrun hal hx11 hx23 hx26 hx27 hx29 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h21 h22 h28 h24 hk1
  refine sepWP_of_pre_eq ?_ (climb_loop hpair s1 sigp seedp sig seed _ j2 hseed
    (leafN_length seed layer tree typ kp sig (i * (a + 1)) (ds[i] + i * 2 ^ a)) hj2
    layer typ kp tree tree layer typ kp 0#32 (BitVec.ofNat 32 (ds[i] + i * 2 ^ a))
    (24 * (i * (a + 1)) + 24) 0 a (ds[i] + i * 2 ^ a) ha (by omega) hsl hti (by omega)
    (SlotsT s.sp a dp (BitVec.ofNat 64 i) (24 * (i * (a + 1)) + 24) ∗ (dp ↦ₛ Fpk16.enc ds) ∗
     ((s.sp + 112#64) ↦₆₄* A) ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗ F)
    target post hpc1 hrun1 hal1 (by rw [hk1.1 20#5 (by simp), hx20, hsp1]) h21 h22 h28 h24
    (by rw [hk1.1 26#5 (by simp), hx26]) (by rw [hk1.1 27#5 (by simp), hx27])
    (by rw [hk1.2.1, hx29]) ?_)
  · rw [hsp1]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 h21b h22b h28b h24b hk2
  refine sepWP_of_pre_eq ?_ (root_copy s2
    (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1 hroot k
    tree layer typ kp (BitVec.ofNat 32 (0 + a))
    (BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2)
    (SlotsT s.sp a dp (BitVec.ofNat 64 i) (24 * (i * (a + 1)) + 24) ∗
     SlotsC s.sp sigp tree sig.length seedp ∗ ((s.sp + 112#64) ↦₆₄* A) ∗
     ((s.sp + 552#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
     (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
     stackFrameAt s.sp 1024 ∗ F)
    target post hpc2 hrun2 hal2 ?_)
  · rw [hsp2, hsp1]; simp only [rootN]; ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 h8 h21c h22c hk3
  have hs3 : s3.sp = s.sp := by rw [hsp3, hsp2, hsp1]
  refine sepWP_of_pre_eq ?_ (rl_loop _ hroot 23 s3 (s.sp + 112#64) (s2.sp + 320#64) A k 0
    (SlotsT s.sp a dp (BitVec.ofNat 64 i) (24 * (i * (a + 1)) + 24) ∗
     SlotsC s.sp sigp tree sig.length seedp ∗
     ((s.sp + 344#64) ↦₃₂
        BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2) ∗
     ((s.sp + 528#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
     ((s.sp + 552#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
     (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗
     stackFrameAt (s.sp - BitVec.ofNat 64 176) 848 ∗ F)
    target post hA hk (by omega) (by rw [hs3]) hpc3 hrun3 hal3 h8 (by rw [h21c]) h22c
    (by rw [hk3.1 19#5 (by simp), hk2.1 19#5 (by simp), hk1.1 19#5 (by simp), hx19]) ?_)
  · simp only [Inv_rl]
    rw [hs3, hsp2, hsp1, show stackFrameAt s.sp 1024 =
      stackFrameAt s.sp 176 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 176) 848
        from stackFrameAt_split s.sp 176 848]
    ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 h8d h22d h19d hk4
  refine sepWP_of_pre_eq ?_ (hnext s4 hpc4 hrun4 hal4 (hsp4.trans hs3) (by rw [h19d]) ?_)
  · simp only [Inv_rl, List.drop_zero]
    rw [hs3, hsp2, hsp1, show stackFrameAt s.sp 1024 =
      stackFrameAt s.sp 176 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 176) 848
        from stackFrameAt_split s.sp 176 848]
    ac_rfl
  exact (((KeepRegs.mono (by decide) hk1).trans (KeepRegs.mono (by decide) hk2)).trans
    (KeepRegs.mono (by decide) hk3)).trans (KeepRegs.mono (by decide) hk4)

end Harness.Shake.Fpk24

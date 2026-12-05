/-
`fors_pk_from_sig::<16>`'s tree body (`0x228b54` to `0x228b34`): the leaf `thash` over the
secret-key block, the climb, and the root absorbed into the `T` sponge.
-/
import Harness.Shake.Fpk16Climb
import Harness.Shake.Fpk16Arith
import Harness.Shake.Fpk16Loops
import Harness.Shake.Fpk16Push
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Alloc

namespace Harness.Shake.Fpk16

arm64_proof_prelude

/-- The `i`-th digit of the encoded `Vec<u32>` as its own cell. -/
theorem enc_focus (dp : BitVec 64) (ds : List Nat) (i : Nat) (h : i < ds.length) :
    (dp ↦ₛ enc ds) =
      ((dp + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 ds[i]) ∗
      ((dp ↦ₛ enc (ds.take i)) ∗ ((dp + BitVec.ofNat 64 (4 * i + 4)) ↦ₛ enc (ds.drop (i + 1)))) := by
  have hds : ds = ds.take i ++ ds[i] :: ds.drop (i + 1) := by
    simp
  have he : enc ds = enc (ds.take i) ++ (unpack32 (BitVec.ofNat 32 ds[i]) ++ enc (ds.drop (i + 1))) := by
    calc enc ds = enc (ds.take i ++ ds[i] :: ds.drop (i + 1)) := congrArg enc hds
      _ = _ := by simp only [enc, List.flatMap_append, List.flatMap_cons]
  have hti : (ds.take i).length = i := List.length_take_of_le (by omega)
  rw [he, pointsToBytes_append, pointsToBytes_append, enc_length, hti, unpack32_length,
    ← pointsTo32_eq_pointsToBytes, BitVec.add_assoc,
    show BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * i + 4) by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
  ac_rfl

/-- What the root copy leaves alone. -/
abbrev K_rc (s0 s : State) : Prop :=
  KeepRegs [19#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s0 s

set_option maxHeartbeats 8000000 in
/-- `0x228cd4`: the root's two words over the ADRS's first 16 bytes, then into the absorb loop. -/
theorem root_copy (s : State) (root : List (BitVec 8)) (hroot : root.length = 16) (k : Nat)
    (t0 : BitVec 64) (l0 ty0 k0 h0 i0 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228cd4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x228cfc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 k →
      s'.readReg64 (.gpr 20#5) = 0#64 → s'.readReg64 (.gpr 21#5) = s.sp + 320#64 → K_rc s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 320#64) ↦ₛ root) ∗ ((s.sp + 336#64) ↦₃₂ k0) ∗ ((s.sp + 340#64) ↦₃₂ h0) ∗
          ((s.sp + 344#64) ↦₃₂ i0) ∗ ((s.sp + 528#64) ↦ₛ root) ∗
          ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (AtF s.sp l0 t0 ty0 k0 h0 i0 ∗ ((s.sp + 528#64) ↦ₛ root) ∗
        ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗ F) post := by
  have hcode := fpk16_hasCode
  obtain ⟨w0, w1, _, hw⟩ := exists_unpack64_of_length_16 hroot
  rw [← at_eq_F, hw]
  simp only [At, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 7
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

/-- `thash::<16>`'s contract with the output buffer given as any 16 bytes. -/
theorem call_thash16b (h : subroutine_ok Harness.Text.textProg 0x225710#64 Thash16.thash16Spec)
    (s : State) (out src a vp : BitVec 64) (seed : List (BitVec 8)) (hseed : seed.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (v : List (BitVec 8))
    (hv : v.length = 16) (junk : List (BitVec 8)) (hjunk : junk.length = 16)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x225710#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = src) (hx2 : s.readReg64 (.gpr 2#5) = a)
    (hx3 : s.readReg64 (.gpr 3#5) = vp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ v) 16) ∗
         (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗
         Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 992 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((out ↦ₛ junk) ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗
        Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 992 ∗ F) post :=
  SepWP.weaken_pre (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length hjunk))
    (Xmss16.call_thash16 h s out src a vp seed hseed layer tree typ kp w2 w3 v hv F ret target post
      hpc hrun hal hlr hx0 hx1 hx2 hx3 hnext)

theorem sw_ze (d : BitVec 32) : BitVec.setWidth 32 (BitVec.zeroExtend 64 d) = d := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := d.isLt; omega

theorem tr_sw (x : BitVec 32) : BitVec.truncate 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.toNat_setWidth]
  have := x.isLt; omega

/-- The leaf node of tree `i`: `thash` over the secret-key block at `16·i·(a+1)`. -/
def leafN (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x ti : Nat) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree typ kp 0#32 (BitVec.ofNat 32 ti)).bytes ++
    ProofLib.ByteSlice.slice sig (16 * x) 16) 16

theorem leafN_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x ti : Nat) : (leafN seed layer tree typ kp sig x ti).length = 16 := by
  simp [leafN, Spec.shake256_length]

/-- The tree body's registers that the leaf keeps. -/
abbrev K_lf (s0 s : State) : Prop := KeepRegs [19#5, 23#5, 25#5, 26#5, 27#5] s0 s

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x228b54` to the climb: the leaf address, the bounds check on the secret-key block, the leaf
`thash`, then the climb registers. -/
theorem tree_leaf (hth : subroutine_ok Harness.Text.textProg 0x225710#64 Thash16.thash16Spec)
    (s : State) (sigp seedp dp : BitVec 64) (sig seed j1 : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 16) (hj1 : j1.length = 16) (layer typ kp : BitVec 32) (tree t0 z0 : BitVec 64)
    (l0 ty0 k0 h0 i0 : BitVec 32) (i a : Nat)
    (ha : 0 < a) (ha24 : a < 24) (hi : i < ds.length) (hds : ds[i] < 2 ^ a) (hi32 : i < 2 ^ 32)
    (hti : ds[i] + i * 2 ^ a < 2 ^ 32)
    (hsig : 16 * (i * (a + 1)) + 16 ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228b54#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx12 : s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 i)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx25 : s.readReg64 (.gpr 25#5) = tree)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 layer)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 typ)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 kp)
    (hnext : ∀ s' : State, s'.pc = 0x228c8c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (0 + 1) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ds[i] + i * 2 ^ a) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16 * (i * (a + 1)) + 16 + 16 * 0) →
      K_lf s s' → s'.readReg64 (.gpr 29#5) = BitVec.setWidth 64 kp →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
         ((s.sp + 40#64) ↦₆₄ dp) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 i) ∗
         ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (16 * (i * (a + 1)) + 16)) ∗
         ((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
         ((s.sp + 88#64) ↦₆₄ seedp) ∗
         AtF s.sp layer tree typ kp 0#32 (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) ∗
         ((s.sp + 528#64) ↦ₛ leafN seed layer tree typ kp sig (i * (a + 1)) (ds[i] + i * 2 ^ a)) ∗
         (dp ↦ₛ enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
       ((s.sp + 40#64) ↦₆₄ dp) ∗ ((s.sp + 48#64) ↦₆₄ z0) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (16 * (i * (a + 1)) + 16)) ∗
       ((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       ((s.sp + 88#64) ↦₆₄ seedp) ∗ AtF s.sp l0 t0 ty0 k0 h0 i0 ∗ ((s.sp + 528#64) ↦ₛ j1) ∗
       (dp ↦ₛ enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
       stackFrameAt s.sp 1008 ∗ F) post := by
  have hcode := fpk16_hasCode
  have hsk : (ProofLib.ByteSlice.slice sig (16 * (i * (a + 1))) 16).length = 16 :=
    ProofLib.ByteSlice.slice_length sig _ 16 hsig
  have hm : i * (a + 1) * 16 < 2 ^ 32 := by omega
  have hlo : (BitVec.ofNat 64 sig.length).ule (BitVec.ofNat 64 (16 * (i * (a + 1)) + 15)) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have hd : (BitVec.ofNat 32 ds[i]).toNat = ds[i] := by
    rw [BitVec.toNat_ofNat]; omega
  have hz1 : BitVec.setWidth 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := w32_of a (by omega)
  have hz2 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]; omega
  have hz3 : (BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a)) == 0#64) = false := by
    rw [hz1]; exact hz2
  rw [enc_focus dp ds i hi, ← shl2 i (by omega), pointsToBytes_focus sigp sig _ 16 hsig,
    show stackFrameAt s.sp 1008 = stackFrameAt s.sp 992 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 992) 16
      from stackFrameAt_split s.sp 992 16]
  simp only [AtF]
  wp_sym_steps 17
  rw [sw_ze, ← hz1, leaf_val _ i a ha24 hi32 (by rw [hd]; omega), hd, mul_val i (a + 1) (by omega),
    bfi_val _ (by omega), shl4_val _ (by omega)]
  wp_sym_steps 8
  try simp only [tr_sw]
  refine sepWP_of_pre_eq ?_ (call_thash16b hth _ (s.sp + 528#64) seedp (s.sp + 320#64)
    (sigp + BitVec.ofNat 64 (16 * (i * (a + 1)))) seed hseed layer tree typ kp 0#32
    (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) _ hsk j1 hj1
    (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
     ((s.sp + 40#64) ↦₆₄ dp) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 i) ∗
     ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (16 * (i * (a + 1)) + 16)) ∗
     ((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
     ((s.sp + 88#64) ↦₆₄ seedp) ∗
     ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 ds[i]) ∗ (dp ↦ₛ enc (ds.take i)) ∗
     ((dp + BitVec.ofNat 64 (4 * i + 4)) ↦ₛ enc (ds.drop (i + 1))) ∗
     (sigp ↦ₛ List.take (16 * (i * (a + 1))) sig) ∗
     ((sigp + BitVec.ofNat 64 (16 * (i * (a + 1)) + 16)) ↦ₛ List.drop (16 * (i * (a + 1)) + 16) sig) ∗
     stackFrameAt (s.sp - BitVec.ofNat 64 992) 16 ∗ F)
    0x228bb8#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, At, AtF, BitVec.add_assoc, BitVec.reduceAdd]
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
    (by simp [wp_norm]) (by simp [wp_norm, hspf]) (by simp [wp_norm, c22, w64_of32 _ hti])
    (by simp [wp_norm, hspf]) ?_ (by simp [wp_norm, cfp, hx29]))
  · simp only [wp_norm, -reduceStackFrameAt, hspf, leafN]
    rw [enc_focus dp ds i hi, ← shl2 i (by omega), pointsToBytes_focus sigp sig _ 16 hsig,
      show stackFrameAt s.sp 1008 = stackFrameAt s.sp 992 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 992) 16
        from stackFrameAt_split s.sp 992 16]
    simp only [At, AtF, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pointsTo64_split32 (s.sp + 328#64), lo_append, hi_append]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm, c19, c23, c25, c26, c27, hx23]
  · simp [wp_norm, cfp]
  · simp [wp_norm, cv]

/-- What a pass of the tree body keeps. -/
abbrev K_tb (s0 s : State) : Prop := KeepRegs [23#5, 25#5, 26#5, 27#5] s0 s

/-- The root of tree `i`. -/
abbrev rootN (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (a x ti : Nat) : List (BitVec 8) × Nat :=
  climbR seed layer tree typ kp sig (16 * x + 16) 0 a (leafN seed layer tree typ kp sig x ti) ti

theorem rootN_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (a x ti : Nat) : (rootN seed layer tree typ kp sig a x ti).1.length = 16 :=
  climbF_length seed layer tree typ kp sig _ _ _ (leafN_length seed layer tree typ kp sig x ti)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- One pass of the tree loop, `0x228b54` to `0x228b34`: tree `i`'s root absorbed into `T`. -/
theorem tree_body (hth : subroutine_ok Harness.Text.textProg 0x225710#64 Thash16.thash16Spec)
    (hpair : subroutine_ok Harness.Text.textProg 0x225cd4#64 ThashPair16.thashPair16Spec)
    (s : State) (sigp seedp dp : BitVec 64) (sig seed j1 j2 : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 16) (hj1 : j1.length = 16) (hj2 : j2.length = 16) (A : Sponge.Lanes) (hA : A.length = 25)
    (k : Nat) (hk : k < 136) (layer typ kp : BitVec 32) (tree t0 z0 : BitVec 64)
    (l0 ty0 k0 h0 i0 : BitVec 32) (i a : Nat)
    (ha : 0 < a) (ha24 : a < 24) (hi : i < ds.length) (hds : ds[i] < 2 ^ a) (hi32 : i < 2 ^ 32)
    (hti : ds[i] + i * 2 ^ a < 2 ^ 32)
    (hsig : 16 * (i * (a + 1)) + 16 + 16 * a ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228b54#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx12 : s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 i)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 112#64)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx25 : s.readReg64 (.gpr 25#5) = tree)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 layer)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 typ)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 kp)
    (hnext : ∀ s' : State, s'.pc = 0x228b34#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = s.sp + 112#64 → K_tb s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
         ((s.sp + 40#64) ↦₆₄ dp) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 i) ∗
         ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (16 * (i * (a + 1)) + 16)) ∗
         ((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
         ((s.sp + 88#64) ↦₆₄ seedp) ∗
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
         (dp ↦ₛ enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
       ((s.sp + 40#64) ↦₆₄ dp) ∗ ((s.sp + 48#64) ↦₆₄ z0) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (16 * (i * (a + 1)) + 16)) ∗
       ((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       ((s.sp + 88#64) ↦₆₄ seedp) ∗ ((s.sp + 112#64) ↦₆₄* A) ∗
       ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗ AtF s.sp l0 t0 ty0 k0 h0 i0 ∗
       ((s.sp + 528#64) ↦ₛ j1) ∗ ((s.sp + 544#64) ↦ₛ j2) ∗
       (dp ↦ₛ enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
       stackFrameAt s.sp 1008 ∗ F) post := by
  have hroot := rootN_length seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)
  refine sepWP_of_pre_eq ?_ (tree_leaf hth s sigp seedp dp sig seed j1 ds hseed hj1 layer typ kp tree t0 z0
    l0 ty0 k0 h0 i0 i a ha ha24 hi hds hi32 hti (by omega) hsl
    (((s.sp + 112#64) ↦₆₄* A) ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗
      ((s.sp + 544#64) ↦ₛ j2) ∗ F)
    target post hpc hrun hal hx12 hx23 hx25 hx26 hx27 hx29 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h20 h21 h22 h24 hk1 h29
  refine sepWP_of_pre_eq ?_ (climb_loop hpair s1 sigp seedp sig seed _ j2 hseed
    (leafN_length seed layer tree typ kp sig (i * (a + 1)) (ds[i] + i * 2 ^ a)) hj2
    layer typ kp tree tree layer typ kp 0#32 (BitVec.ofNat 32 (ds[i] + i * 2 ^ a))
    (16 * (i * (a + 1)) + 16) 0 a (ds[i] + i * 2 ^ a) ha (by omega) hsl hti (by omega)
    (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
     ((s.sp + 40#64) ↦₆₄ dp) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 i) ∗
     ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (16 * (i * (a + 1)) + 16)) ∗ (dp ↦ₛ enc ds) ∗
     ((s.sp + 112#64) ↦₆₄* A) ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗ F)
    target post hpc1 hrun1 hal1 h20 h21 h22 h24
    (by rw [hk1.1 25#5 (by simp), hx25]) (by rw [hk1.1 26#5 (by simp), hx26])
    (by rw [hk1.1 27#5 (by simp), hx27]) h29 ?_)
  · rw [hsp1]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 h20b h21b h22b h24b hk2
  refine sepWP_of_pre_eq ?_ (root_copy s2
    (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1 hroot k
    tree layer typ kp (BitVec.ofNat 32 (0 + a))
    (BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2)
    (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
     ((s.sp + 40#64) ↦₆₄ dp) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 i) ∗
     ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (16 * (i * (a + 1)) + 16)) ∗
     ((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
     ((s.sp + 88#64) ↦₆₄ seedp) ∗ ((s.sp + 112#64) ↦₆₄* A) ∗
     ((s.sp + 544#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
     (dp ↦ₛ enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
     stackFrameAt s.sp 1008 ∗ F)
    target post hpc2 hrun2 hal2 ?_)
  · rw [hsp2, hsp1]; simp only [rootN]; ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 h8 h20c h21c hk3
  have hs3 : s3.sp = s.sp := by rw [hsp3, hsp2, hsp1]
  refine sepWP_of_pre_eq ?_ (rl_loop _ hroot 15 s3 (s.sp + 112#64) (s2.sp + 320#64) A k 0
    (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
     ((s.sp + 40#64) ↦₆₄ dp) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 i) ∗
     ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (16 * (i * (a + 1)) + 16)) ∗
     ((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
     ((s.sp + 88#64) ↦₆₄ seedp) ∗
     ((s.sp + 336#64) ↦₃₂ kp) ∗ ((s.sp + 340#64) ↦₃₂ BitVec.ofNat 32 (0 + a)) ∗
     ((s.sp + 344#64) ↦₃₂
        BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2) ∗
     ((s.sp + 528#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
     ((s.sp + 544#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
     (dp ↦ₛ enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗
     stackFrameAt (s.sp - BitVec.ofNat 64 176) 832 ∗ F)
    target post hA hk (by omega) (by rw [hs3]) hpc3 hrun3 hal3 h8 (by rw [h20c]) h21c
    (by rw [hk3.1 19#5 (by simp), hk2.1 19#5 (by simp), hk1.1 19#5 (by simp), hx19]) ?_)
  · simp only [Inv_rl]
    rw [hs3, hsp2, hsp1, show stackFrameAt s.sp 1008 =
      stackFrameAt s.sp 176 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 176) 832
        from stackFrameAt_split s.sp 176 832]
    ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 h8d h21d h19d hk4
  refine sepWP_of_pre_eq ?_ (hnext s4 hpc4 hrun4 hal4 (hsp4.trans hs3) (by rw [h19d]) ?_)
  · simp only [Inv_rl, List.drop_zero]
    rw [hs3, hsp2, hsp1, show stackFrameAt s.sp 1008 =
      stackFrameAt s.sp 176 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 176) 832
        from stackFrameAt_split s.sp 176 832]
    ac_rfl
  have m : ∀ r ∈ [23#5, 25#5, 26#5, 27#5], r ∈ [19#5, 23#5, 25#5, 26#5, 27#5] := by decide
  exact (((KeepRegs.mono m hk1).trans (KeepRegs.mono m hk2)).trans
    (KeepRegs.mono (by decide) hk3)).trans (KeepRegs.mono (by decide) hk4)

end Harness.Shake.Fpk16

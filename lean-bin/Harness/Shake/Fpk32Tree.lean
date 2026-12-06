/-
`fors_pk_from_sig::<32>`'s tree body (`0x22cbf8` to `0x22cbd8`): the leaf `thash` over the
secret-key block, the climb, and the root absorbed into the `T` sponge.
-/
import Harness.Shake.Fpk32Climb
import Harness.Shake.Fpk16Tree
import Harness.Shake.Fpk32Loops
import Harness.Shake.Fpk32Push
import Harness.Shake.Wots32Wots
import Harness.Shake.Wots32Leaf
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Alloc

namespace Harness.Shake.Fpk32

arm64_proof_prelude

/-- The leaf node of tree `i`: `thash` over the secret-key block at `32·i·(a+1)`. -/
def leafN (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x ti : Nat) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree typ kp 0#32 (BitVec.ofNat 32 ti)).bytes ++
    ProofLib.ByteSlice.slice sig (32 * x) 32) 32

theorem leafN_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x ti : Nat) : (leafN seed layer tree typ kp sig x ti).length = 32 := by
  simp [leafN, Spec.shake256_length]

/-- The tree body's registers that the leaf keeps. -/
abbrev K_lf (s0 s : State) : Prop := KeepRegs [19#5, 23#5, 26#5, 27#5, 28#5] s0 s

/-- The stack slots the tree loop reads. -/
abbrev SlotsT (sp : BitVec 64) (a : Nat) (dp : BitVec 64) (i : BitVec 64) (off : Nat) : SepProp :=
  ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((sp + 40#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
    ((sp + 48#64) ↦₆₄ dp) ∗ ((sp + 56#64) ↦₆₄ i) ∗ ((sp + 64#64) ↦₆₄ BitVec.ofNat 64 off)

theorem off32 (x : Nat) (h : 32 * x < 2 ^ 64) :
    BitVec.ofNat 64 x <<< 5 = BitVec.ofNat 64 (32 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem bfi32 (m : Nat) (h : 32 * m + 31 < 2 ^ 64) :
    31#64 ||| (BitVec.ofNat 64 m &&& 576460752303423487#64) <<< 5 = BitVec.ofNat 64 (32 * m + 31) := by
  have h1 : BitVec.ofNat 64 m &&& 576460752303423487#64 = BitVec.ofNat 64 m := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (576460752303423487#64).toNat = 2 ^ 59 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    omega
  rw [h1, off32 m (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := 32 * m) (by omega), Nat.mod_eq_of_lt (a := 32 * m + 31) (by omega),
    show (31 % 2 ^ 64) = 31 from rfl, Nat.or_comm,
    show 32 * m = m <<< 5 by simp only [Nat.shiftLeft_eq, Nat.reducePow]; omega,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : 31 < 2 ^ 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
theorem tree_leaf (hth : subroutine_ok Harness.Text.textProg 0x22747c#64 Thash32.thash32Spec)
    (s : State) (sigp seedp dp : BitVec 64) (sig seed : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 32) (layer typ kp : BitVec 32) (tree z0 : BitVec 64)
    (i a : Nat)
    (ha : 0 < a) (ha24 : a < 24) (hi : i < ds.length) (hds : ds[i] < 2 ^ a) (hi32 : i < 2 ^ 32)
    (hti : ds[i] + i * 2 ^ a < 2 ^ 32)
    (hsig : 32 * (i * (a + 1)) + 32 ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cbf8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx12 : s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 i)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 kp)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 typ)
    (hx29 : s.readReg64 Reg.fp = BitVec.setWidth 64 layer)
    (hnext : ∀ s' : State, s'.pc = 0x22cdcc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (0 + 1) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ds[i] + i * 2 ^ a) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (32 * (i * (a + 1)) + 32 + 32 * 0) →
      K_lf s s' →
      SepWP Harness.Text.textProg target s'
        (SlotsT s.sp a dp (BitVec.ofNat 64 i) (32 * (i * (a + 1)) + 32) ∗
         SlotsC s.sp sigp tree sig.length seedp ∗
         Fpk16.AtF s.sp layer tree typ kp 0#32 (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) ∗
         memRegion (s.sp + 348#64) 4 ∗
         ((s.sp + 528#64) ↦ₛ leafN seed layer tree typ kp sig (i * (a + 1)) (ds[i] + i * 2 ^ a)) ∗
         (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (SlotsT s.sp a dp z0 (32 * (i * (a + 1)) + 32) ∗ SlotsC s.sp sigp tree sig.length seedp ∗
       memRegion (s.sp + 320#64) 32 ∗ memRegion (s.sp + 528#64) 32 ∗
       (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 1024 ∗ F) post := by
  have hcode := fpk32_hasCode
  have hsk : (ProofLib.ByteSlice.slice sig (32 * (i * (a + 1))) 32).length = 32 :=
    ProofLib.ByteSlice.slice_length sig _ 32 hsig
  have hm : i * (a + 1) * 32 < 2 ^ 32 := by omega
  have hd : (BitVec.ofNat 32 ds[i]).toNat = ds[i] := by
    rw [BitVec.toNat_ofNat]; omega
  have hz1 : BitVec.setWidth 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := w32_of a (by omega)
  rw [show memRegion (s.sp + 320#64) 32 = memRegion (s.sp + 320#64) 28 ∗ memRegion (s.sp + 348#64) 4 by
    rw [show memRegion (s.sp + 320#64) 32 = memRegion (s.sp + 320#64) (28 + 4) from rfl,
      memRegion_split _ 28 4 (by decide), BitVec.add_assoc]; rfl]
  refine sepWP_of_pre_eq (P' := memRegion (s.sp + 320#64) 28 ∗
    (SlotsT s.sp a dp z0 (32 * (i * (a + 1)) + 32) ∗ SlotsC s.sp sigp tree sig.length seedp ∗
       memRegion (s.sp + 348#64) 4 ∗ memRegion (s.sp + 528#64) 32 ∗
       (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 1024 ∗ F)) (by ac_rfl) ?_
  refine Xmss16.sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  rw [Fpk16.enc_focus dp ds i hi, ← shl2 i (by omega), pointsToBytes_focus sigp sig _ 32 hsig,
    show stackFrameAt s.sp 1024 = stackFrameAt s.sp 1008 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 1008) 16
      from stackFrameAt_split s.sp 1008 16]
  simp only [Xmss16.Cells, SlotsT, SlotsC, BitVec.add_assoc, BitVec.reduceAdd]
  have hz2 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]; omega
  have hz3 : (BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a)) == 0#64) = false := by
    rw [hz1]; exact hz2
  have hlo : (BitVec.ofNat 64 sig.length).ule (BitVec.ofNat 64 (32 * (i * (a + 1)) + 31)) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  wp_sym_steps 20
  rw [Fpk16.mul_val i (a + 1) (by omega), bfi32 _ (by omega), off32 _ (by omega)]
  simp only [hlo, Bool.false_eq_true, ite_false]
  rw [← hz1, Fpk16.leaf_val _ i a ha24 hi32 (by rw [hd]; omega), hd]
  wp_sym_steps 7
  refine sepWP_of_pre_eq ?_ (Wots32.call_thash32 hth _ (s.sp + 528#64) seedp (s.sp + 320#64)
    (sigp + BitVec.ofNat 64 (32 * (i * (a + 1)))) seed hseed layer tree typ kp 0#32
    (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) _ hsk
    (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
     ((s.sp + 48#64) ↦₆₄ dp) ∗ ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 i) ∗
     ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (32 * (i * (a + 1)) + 32)) ∗
     ((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 88#64) ↦₆₄ tree) ∗
     ((s.sp + 96#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ ((s.sp + 104#64) ↦₆₄ seedp) ∗
     memRegion (s.sp + 348#64) 4 ∗
     ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 ds[i]) ∗ (dp ↦ₛ Fpk16.enc (ds.take i)) ∗
     ((dp + BitVec.ofNat 64 (4 * i + 4)) ↦ₛ Fpk16.enc (ds.drop (i + 1))) ∗
     (sigp ↦ₛ List.take (32 * (i * (a + 1))) sig) ∗
     ((sigp + BitVec.ofNat 64 (32 * (i * (a + 1)) + 32)) ↦ₛ List.drop (32 * (i * (a + 1)) + 32) sig) ∗
     stackFrameAt (s.sp - BitVec.ofNat 64 1008) 16 ∗ F)
    0x22cc64#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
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
    (by simp [wp_norm]) (by simp [wp_norm, hspf]) (by simp [wp_norm, c22, w64_of32 _ hti])
    (by simp [wp_norm, hspf]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, hspf, leafN, SlotsT, SlotsC]
    rw [Fpk16.enc_focus dp ds i hi, ← shl2 i (by omega), pointsToBytes_focus sigp sig _ 32 hsig,
      show stackFrameAt s.sp 1024 = stackFrameAt s.sp 1008 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 1008) 16
        from stackFrameAt_split s.sp 1008 16]
    simp only [At, Fpk16.AtF, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pointsTo64_split32 (s.sp + 328#64), lo_append, hi_append]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm, c19, c23, c26, c27, c28, hx23]
  · simp [wp_norm, cfp]
  · simp [wp_norm, cv]

theorem exists_unpack64_of_length_32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ w0 w1 w2 w3 : BitVec 64, bs = unpack64 w0 ++ unpack64 w1 ++ unpack64 w2 ++ unpack64 w3 := by
  obtain ⟨w0, w1, w2, hw, _⟩ := Xmss24.exists_unpack64_of_length_24 (bs := bs.take 24) (by simp [h])
  obtain ⟨w3, hw3⟩ := exists_unpack64_of_length_8 (bs := bs.drop 24) (by simp [h])
  exact ⟨w0, w1, w2, w3, by rw [← hw, ← hw3, List.take_append_drop]⟩

/-- What the root copy leaves alone. -/
abbrev K_rc (s0 s : State) : Prop :=
  KeepRegs [19#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s0 s

set_option maxHeartbeats 8000000 in
/-- `0x22ce18`: the root's four words over `sp + 320`, then into the absorb loop. -/
theorem root_copy (s : State) (root : List (BitVec 8)) (hroot : root.length = 32) (k : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ce18#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22ce48#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 k →
      s'.readReg64 (.gpr 20#5) = 0#64 → K_rc s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 320#64) ↦ₛ root) ∗ ((s.sp + 528#64) ↦ₛ root) ∗
          ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 320#64) 32 ∗ ((s.sp + 528#64) ↦ₛ root) ∗
        ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗ F) post := by
  have hcode := fpk32_hasCode
  obtain ⟨w0, w1, w2, w3, rfl⟩ := exists_unpack64_of_length_32 hroot
  rw [Wots32.words4 (s.sp + 528#64)]
  refine Wots32.sepWP_mem32 fun d0 d1 d2 d3 => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 9
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [Wots32.words4, Wots32.words4]
    simp only [wp_norm, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

/-- What a pass of the tree body keeps. -/
abbrev K_tb (s0 s : State) : Prop := KeepRegs [23#5, 26#5, 27#5] s0 s

/-- The root of tree `i`. -/
abbrev rootN (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (a x ti : Nat) : List (BitVec 8) × Nat :=
  climbR seed layer tree typ kp sig (32 * x + 32) 0 a (leafN seed layer tree typ kp sig x ti) ti

theorem rootN_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (a x ti : Nat) : (rootN seed layer tree typ kp sig a x ti).1.length = 32 :=
  climbF_length seed layer tree typ kp sig _ _ _ (leafN_length seed layer tree typ kp sig x ti)

theorem mem320 (sp : BitVec 64) :
    memRegion (sp + 320#64) 32 = memRegion (sp + 320#64) 28 ∗ memRegion (sp + 348#64) 4 := by
  rw [show memRegion (sp + 320#64) 32 = memRegion (sp + 320#64) (28 + 4) from rfl,
    memRegion_split _ 28 4 (by decide), BitVec.add_assoc]; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- One pass of the tree loop, `0x22cbf8` to `0x22cbd8`: tree `i`'s root absorbed into `T`. -/
theorem tree_body (hth : subroutine_ok Harness.Text.textProg 0x22747c#64 Thash32.thash32Spec)
    (hpair : subroutine_ok Harness.Text.textProg 0x227098#64 ThashPair32.thashPair32Spec)
    (s : State) (sigp seedp dp : BitVec 64) (sig seed : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 32) (A : Sponge.Lanes) (hA : A.length = 25)
    (k : Nat) (hk : k < 136) (layer typ kp : BitVec 32) (tree z0 : BitVec 64) (i a : Nat)
    (ha : 0 < a) (ha24 : a < 24) (hi : i < ds.length) (hds : ds[i] < 2 ^ a) (hi32 : i < 2 ^ 32)
    (hti : ds[i] + i * 2 ^ a < 2 ^ 32)
    (hsig : 32 * (i * (a + 1)) + 32 + 32 * a ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cbf8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx12 : s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 i)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 112#64)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 320#64)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 kp)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 typ)
    (hx29 : s.readReg64 Reg.fp = BitVec.setWidth 64 layer)
    (hnext : ∀ s' : State, s'.pc = 0x22cbd8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = s.sp + 112#64 →
      s'.readReg64 (.gpr 28#5) = s.sp + 320#64 → K_tb s s' →
      SepWP Harness.Text.textProg target s'
        (SlotsT s.sp a dp (BitVec.ofNat 64 i) (32 * (i * (a + 1)) + 32) ∗
         SlotsC s.sp sigp tree sig.length seedp ∗
         ((s.sp + 112#64) ↦₆₄* (Sponge.absorbL (A, k)
            (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1).1) ∗
         ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (Sponge.absorbL (A, k)
            (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1).2) ∗
         memRegion (s.sp + 320#64) 32 ∗ memRegion (s.sp + 528#64) 32 ∗ memRegion (s.sp + 560#64) 28 ∗
         (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (SlotsT s.sp a dp z0 (32 * (i * (a + 1)) + 32) ∗ SlotsC s.sp sigp tree sig.length seedp ∗
       ((s.sp + 112#64) ↦₆₄* A) ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       memRegion (s.sp + 320#64) 32 ∗ memRegion (s.sp + 528#64) 32 ∗ memRegion (s.sp + 560#64) 28 ∗
       (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 1024 ∗ F) post := by
  have hroot := rootN_length seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)
  have hleaf := leafN_length seed layer tree typ kp sig (i * (a + 1)) (ds[i] + i * 2 ^ a)
  refine sepWP_of_pre_eq ?_ (tree_leaf hth s sigp seedp dp sig seed ds hseed layer typ kp
    tree z0 i a ha ha24 hi hds hi32 hti (by omega) hsl
    (((s.sp + 112#64) ↦₆₄* A) ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗
      memRegion (s.sp + 560#64) 28 ∗ F)
    target post hpc hrun hal hx12 hx23 hx26 hx27 hx29 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h20 h21 h22 h24 hk1
  have hA320 : Fpk16.AtF s.sp layer tree typ kp 0#32 (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) ∗
      memRegion (s.sp + 348#64) 4 ⊢ memRegion (s.sp + 320#64) 32 := by
    rw [← Fpk16.at_eq_F, mem320]
    exact sepConj_mono_left (Xmss16.at_mem _ _ _ _ _ _ _)
  refine SepWP.weaken_pre (Entails.trans (Entails.of_eq (?_ : _ =
    ((Fpk16.AtF s.sp layer tree typ kp 0#32 (BitVec.ofNat 32 (ds[i] + i * 2 ^ a)) ∗
      memRegion (s.sp + 348#64) 4) ∗
     (memRegion (s.sp + 560#64) 28 ∗ SlotsC s.sp sigp tree sig.length seedp ∗
      ((s.sp + 528#64) ↦ₛ leafN seed layer tree typ kp sig (i * (a + 1)) (ds[i] + i * 2 ^ a)) ∗
      (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗
      (SlotsT s.sp a dp (BitVec.ofNat 64 i) (32 * (i * (a + 1)) + 32) ∗ (dp ↦ₛ Fpk16.enc ds) ∗
       ((s.sp + 112#64) ↦₆₄* A) ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗ F)))))
    (sepConj_mono_left hA320)) ?_
  · ac_rfl
  refine sepWP_of_pre_eq (P' := memRegion (s.sp + 560#64) 28 ∗ (memRegion (s.sp + 320#64) 32 ∗
      SlotsC s.sp sigp tree sig.length seedp ∗
      ((s.sp + 528#64) ↦ₛ leafN seed layer tree typ kp sig (i * (a + 1)) (ds[i] + i * 2 ^ a)) ∗
      (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗
      (SlotsT s.sp a dp (BitVec.ofNat 64 i) (32 * (i * (a + 1)) + 32) ∗ (dp ↦ₛ Fpk16.enc ds) ∗
       ((s.sp + 112#64) ↦₆₄* A) ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗ F))) (by ac_rfl) ?_
  refine Xmss16.sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  rw [Xmss16.cells_at]
  refine sepWP_of_pre_eq ?_ (climb_loop hpair s1 sigp seedp sig seed _ hseed hleaf
    layer typ kp tree o0 o1 o2 o3 o4 o5
    (32 * (i * (a + 1)) + 32) 0 a (ds[i] + i * 2 ^ a) ha (by omega) hsl hti (by omega)
    (SlotsT s.sp a dp (BitVec.ofNat 64 i) (32 * (i * (a + 1)) + 32) ∗ (dp ↦ₛ Fpk16.enc ds) ∗
     ((s.sp + 112#64) ↦₆₄* A) ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗ F)
    target post hpc1 hrun1 hal1 (by rw [hk1.1 28#5 (by simp), hx28, hsp1]) h20 h21 h22 h24
    (by rw [hk1.1 26#5 (by simp), hx26]) (by rw [hk1.1 27#5 (by simp), hx27])
    (by rw [hk1.2.1, hx29]) ?_)
  · rw [hsp1]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 h20b h21b h22b h24b hk2
  refine SepWP.weaken_pre ?_ (root_copy s2
    (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1 hroot k
    (SlotsT s.sp a dp (BitVec.ofNat 64 i) (32 * (i * (a + 1)) + 32) ∗
     SlotsC s.sp sigp tree sig.length seedp ∗ ((s.sp + 112#64) ↦₆₄* A) ∗
     At (s.sp + 560#64) layer tree typ kp (BitVec.ofNat 32 (0 + a))
       (BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2) ∗
     (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
     stackFrameAt s.sp 1024 ∗ F)
    target post hpc2 hrun2 hal2 ?_)
  · rw [hsp2, hsp1]
    refine Entails.trans (Entails.of_eq ?_)
      (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length hroot))
    simp only [rootN]; ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 h8 h20c hk3
  have hs3 : s3.sp = s.sp := by rw [hsp3, hsp2, hsp1]
  refine sepWP_of_pre_eq ?_ (rl_loop _ hroot 31 s3 (s.sp + 112#64) (s.sp + 320#64) A k 0
    (SlotsT s.sp a dp (BitVec.ofNat 64 i) (32 * (i * (a + 1)) + 32) ∗
     SlotsC s.sp sigp tree sig.length seedp ∗
     At (s.sp + 560#64) layer tree typ kp (BitVec.ofNat 32 (0 + a))
       (BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2) ∗
     ((s.sp + 528#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
     (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗
     stackFrameAt (s.sp - BitVec.ofNat 64 176) 848 ∗ F)
    target post hA hk (by omega) (by rw [hs3]) hpc3 hrun3 hal3 h8 (by rw [h20c])
    (by rw [hk3.1 28#5 (by simp), hk2.1 28#5 (by simp), hk1.1 28#5 (by simp), hx28])
    (by rw [hk3.1 19#5 (by simp), hk2.1 19#5 (by simp), hk1.1 19#5 (by simp), hx19]) ?_)
  · simp only [Inv_rl]
    rw [hs3, hsp2, hsp1, show stackFrameAt s.sp 1024 =
      stackFrameAt s.sp 176 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 176) 848
        from stackFrameAt_split s.sp 176 848]
    ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 h8d h28d h19d hk4
  refine SepWP.weaken_pre ?_ (hnext s4 hpc4 hrun4 hal4 (hsp4.trans hs3) h19d h28d
    ((((KeepRegs.mono (by decide) hk1).trans (KeepRegs.mono (by decide) hk2)).trans
      (KeepRegs.mono (by decide) hk3)).trans (KeepRegs.mono (by decide) hk4)))
  simp only [Inv_rl, List.drop_zero]
  rw [hs3, show stackFrameAt s.sp 1024 =
      stackFrameAt s.sp 176 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 176) 848
        from stackFrameAt_split s.sp 176 848]
  refine Entails.trans (Entails.of_eq (?_ : _ =
    (((s.sp + 320#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
     ((s.sp + 528#64) ↦ₛ (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1) ∗
     At (s.sp + 560#64) layer tree typ kp (BitVec.ofNat 32 (0 + a))
       (BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2) ∗
     (SlotsT s.sp a dp (BitVec.ofNat 64 i) (32 * (i * (a + 1)) + 32) ∗
      SlotsC s.sp sigp tree sig.length seedp ∗
      ((s.sp + 112#64) ↦₆₄* (Sponge.absorbL (A, k)
         (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1).1) ∗
      ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (Sponge.absorbL (A, k)
         (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1).2) ∗
      (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
      stackFrameAt s.sp 176 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 176) 848 ∗ F))))
    (Entails.trans (sepConj_mono (pointsToBytes_entails_memRegion_of_length hroot)
      (sepConj_mono (pointsToBytes_entails_memRegion_of_length hroot)
        (sepConj_mono_left (Xmss16.at_mem _ _ _ _ _ _ _)))) (Entails.of_eq ?_))
  · ac_rfl
  · ac_rfl

end Harness.Shake.Fpk32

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

end Harness.Shake.Fpk32

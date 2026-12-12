/- The output loop writes the n low bytes of the padded and permuted state. -/
import Harness.Shake.Sign32Fin
import Harness.Shake.Sign32Sq
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
open Harness.Shake.Wots32 (cells32R words4 sepWP_mem32)
open Harness.Shake.Start32
open Harness.Shake.Xmss16 (atom_weaken)

namespace Harness.Shake.Sign32

arm64_proof_prelude

theorem spongeCopy (x c0 c1 c2 c3 v : BitVec 64) (t : List (BitVec 64)) (ht : t.length = 21) :
    ((x + 720#64) ↦₆₄ c0) ∗ ((x + 728#64) ↦₆₄ c1) ∗ ((x + 736#64) ↦₆₄ c2) ∗
      ((x + 744#64) ↦₆₄ c3) ∗ ((x + 752#64) ↦₆₄* t) ∗ ((x + 920#64) ↦₆₄ v) =
    ((x + 720#64) ↦ₛ unpackL ((c0 :: c1 :: c2 :: c3 :: t) ++ [v])) := by
  rw [← sponge_bytes _ _ (by simp [ht]) v, pointsToWords64_cons, pointsToWords64_cons,
    pointsToWords64_cons, pointsToWords64_cons]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

set_option maxHeartbeats 36000000 in
theorem takeR (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (k : Nat)
    (hk : k < 136) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f89c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ sf : State, sf.pc = 0x22f94c#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs [20#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 928#64) ↦ₛ Sponge.finishRef A k 32) ∗ memRegion (s.sp + 512#64) 208 ∗
          memRegion (s.sp + 720#64) 208 ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 928#64) 32 ∗ ((s.sp + 512#64) ↦₆₄* A) ∗
       ((s.sp + 712#64) ↦₆₄ BitVec.ofNat 64 k) ∗ memRegion (s.sp + 720#64) 208 ∗
        rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  have hk' : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine sepWP_mem32 fun z0 z1 z2 z3 => ?_
  refine sepWP_of_pre_eq ?_ (sfin hmc s A hA (BitVec.ofNat 64 k) (by rw [hk'];exact hk)
    z0 z1 z2 z3 F target post hpc hrun hal ?_)
  · rw [← sponge_bytes _ A hA]
    simp only [BitVec.add_assoc,BitVec.reduceAdd]
    ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h19 hk1
  rw [hk']
  have hA2 : (Ref.keccakF (Sponge.pad A k)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length,hA])
  obtain ⟨l0, l1, l2, l3, t, hlt⟩ : ∃ l0 l1 l2 l3 t, Ref.keccakF (Sponge.pad A k) = l0 :: l1 :: l2 :: l3 :: t := by
    match Ref.keccakF (Sponge.pad A k), hA2 with
    | l0 :: l1 :: l2 :: l3 :: t, _ => exact ⟨l0, l1, l2, l3, t, rfl⟩
  have ht : t.length = 21 := by rw [hlt] at hA2;simpa using hA2
  rw [hlt,pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  refine sepWP_of_pre_eq ?_ (readR s1 (s.sp + 720#64) l0 l1 l2 l3 ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8)
    (((s.sp + 752#64) ↦₆₄* t) ∗ ((s.sp + 920#64) ↦₆₄ BitVec.ofNat 64 k) ∗
      ((s.sp + 512#64) ↦ₛ unpackL (A ++ [BitVec.ofNat 64 k])) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F)
    target post hpc1 hrun1 hal1 h19 ?_)
  · rw [← cells32R,hsp1];simp only [BitVec.add_assoc,BitVec.reduceAdd];ac_rfl
  intro s2 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 he24 he25 he26 he27 he28 he29 he30 he31 hpc2 hrun2 hal2 hsp2 hk2
  subst he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 he24 he25 he26 he27 he28 he29 he30 he31
  rw [← cells32R,hsp1]
  simp only [BitVec.add_assoc,BitVec.reduceAdd]
  have fin : Sponge.finishRef A k 32 = unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3 := by
    unfold Sponge.finishRef
    rw [hlt]
    simp [Sponge.sqz, Sponge.byteAt, unpack64, Thash32.tbyte0, Thash32.tshift_ext]
  wp_reframe [(s.sp + 720#64) ↦₆₄ l0, (s.sp + 728#64) ↦₆₄ l1, (s.sp + 736#64) ↦₆₄ l2, (s.sp + 744#64) ↦₆₄ l3,
    (s.sp + 752#64) ↦₆₄* t, (s.sp + 920#64) ↦₆₄ BitVec.ofNat 64 k]
  rw [spongeCopy _ _ _ _ _ _ _ ht]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, ht])) ?_
  wp_reframe [(s.sp + 512#64) ↦ₛ unpackL (A ++ [BitVec.ofNat 64 k])]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, hA])) ?_
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hsp1)
    (KeepRegs.trans (KeepRegs.mono (by decide) hk1) (KeepRegs.mono (by decide) hk2)))
  rw [fin,words4]
  simp only [BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]
  ac_rfl

set_option maxHeartbeats 36000000 in
theorem takeF (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (k : Nat)
    (hk : k < 136) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ffc8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hp : s.readReg64 (.gpr 25#5) = s.sp + 720#64)
    (hb : s.readReg64 (.gpr 22#5) = s.sp + 928#64)
    (hnext : ∀ sf : State, sf.pc = 0x22ff20#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs [19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 928#64) ↦ₛ Sponge.finishRef A k 32) ∗ memRegion (s.sp + 512#64) 208 ∗
          memRegion (s.sp + 720#64) 208 ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 928#64) 32 ∗ ((s.sp + 512#64) ↦₆₄* A) ∗
       ((s.sp + 712#64) ↦₆₄ BitVec.ofNat 64 k) ∗ memRegion (s.sp + 720#64) 208 ∗
        rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  have hk' : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine sepWP_mem32 fun z0 z1 z2 z3 => ?_
  refine sepWP_of_pre_eq ?_ (chainFin hmc s A hA (BitVec.ofNat 64 k) (by rw [hk'];exact hk)
    z0 z1 z2 z3 F target post hpc hrun hal hp ?_)
  · rw [← sponge_bytes _ A hA]
    simp only [BitVec.add_assoc,BitVec.reduceAdd]
    ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hk1
  have h19 : s1.readReg64 (.gpr 25#5) = s.sp + 720#64 := by
    rw [hk1.1 25#5 (by decide), hp]
  have hb1 : s1.readReg64 (.gpr 22#5) = s1.sp + 928#64 := by
    rw [hk1.1 22#5 (by decide),hb,hsp1]
  rw [hk']
  have hA2 : (Ref.keccakF (Sponge.pad A k)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length,hA])
  obtain ⟨l0, l1, l2, l3, t, hlt⟩ : ∃ l0 l1 l2 l3 t, Ref.keccakF (Sponge.pad A k) = l0 :: l1 :: l2 :: l3 :: t := by
    match Ref.keccakF (Sponge.pad A k), hA2 with
    | l0 :: l1 :: l2 :: l3 :: t, _ => exact ⟨l0, l1, l2, l3, t, rfl⟩
  have ht : t.length = 21 := by rw [hlt] at hA2;simpa using hA2
  rw [hlt,pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  refine sepWP_of_pre_eq ?_ (readF s1 (s.sp + 720#64) l0 l1 l2 l3 ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8)
    (((s.sp + 752#64) ↦₆₄* t) ∗ ((s.sp + 920#64) ↦₆₄ BitVec.ofNat 64 k) ∗
      ((s.sp + 512#64) ↦ₛ unpackL (A ++ [BitVec.ofNat 64 k])) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F)
    target post hpc1 hrun1 hal1 h19 hb1 ?_)
  · rw [← cells32R,hsp1];simp only [BitVec.add_assoc,BitVec.reduceAdd];ac_rfl
  intro s2 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 he24 he25 he26 he27 he28 he29 he30 he31 hpc2 hrun2 hal2 hsp2 hk2
  subst he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 he24 he25 he26 he27 he28 he29 he30 he31
  rw [← cells32R,hsp1]
  simp only [BitVec.add_assoc,BitVec.reduceAdd]
  have fin : Sponge.finishRef A k 32 = unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3 := by
    unfold Sponge.finishRef
    rw [hlt]
    simp [Sponge.sqz, Sponge.byteAt, unpack64, Thash32.tbyte0, Thash32.tshift_ext]
  wp_reframe [(s.sp + 720#64) ↦₆₄ l0, (s.sp + 728#64) ↦₆₄ l1, (s.sp + 736#64) ↦₆₄ l2, (s.sp + 744#64) ↦₆₄ l3,
    (s.sp + 752#64) ↦₆₄* t, (s.sp + 920#64) ↦₆₄ BitVec.ofNat 64 k]
  rw [spongeCopy _ _ _ _ _ _ _ ht]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, ht])) ?_
  wp_reframe [(s.sp + 512#64) ↦ₛ unpackL (A ++ [BitVec.ofNat 64 k])]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, hA])) ?_
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hsp1)
    (KeepRegs.trans (KeepRegs.mono (by decide) hk1) (KeepRegs.mono (by decide) hk2)))
  rw [fin,words4]
  simp only [BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]
  ac_rfl

end Harness.Shake.Sign32

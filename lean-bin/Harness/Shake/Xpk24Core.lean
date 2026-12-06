/-
`xmss_pk_from_sig::<24>` from the outer loop to the copy out: the 51 chains, the public-key sponge's
`finish`, and the climb (`0x22af60` to `0x22b464`).
-/
import Harness.Shake.Xpk24Frame
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps

namespace Harness.Shake.Xpk24

arm64_proof_prelude

theorem sqz_length (m : Nat) : ∀ (A : Sponge.Lanes) (k : Nat), (Sponge.sqz A k m).length = m := by
  induction m with
  | zero => intro A k; rfl
  | succ m ih => intro A k; unfold Sponge.sqz; split <;> simp [ih]

theorem finishRef_length (L : Sponge.Lanes) (pos n : Nat) : (Sponge.finishRef L pos n).length = n :=
  sqz_length n _ 0

/-- The root `xmss_pk_from_sig::<24>` returns. -/
abbrev rootP (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (hp : Nat) : List (BitVec 8) :=
  (Fpk24.climbR seed layer tree 2#32 0#32 sig 1224 0 hp
    (Sponge.finishRef (pkP seed layer tree kp sig ds 51).1 (pkP seed layer tree kp sig ds 51).2 24)
    kp.toNat).1

theorem rootP_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (hp : Nat) :
    (rootP seed layer tree kp sig ds hp).length = 24 :=
  Fpk24.climbF_length _ _ _ _ _ _ _ _ _ (by simp [finishRef_length])

theorem f1024 (x : BitVec 64) :
    stackFrameAt x 1024 = stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 336 ∗
      stackFrameAt (x - 512#64) 512 := by
  rw [show (1024 : Nat) = 512 + 512 from rfl, stackFrameAt_split x 512 512, f512, sepConj_assoc]

theorem m600b (x : BitVec 64) :
    memRegion (x + 600#64) 208 = memRegion (x + 600#64) 28 ∗ memRegion (x + 628#64) 180 := by
  rw [show memRegion (x + 600#64) 208 = memRegion (x + 600#64) (28 + 180) from rfl,
    memRegion_split _ 28 180 (by decide), BitVec.add_assoc]; rfl

theorem m392 (x : BitVec 64) :
    memRegion (x + 392#64) 208 = memRegion (x + 392#64) 24 ∗ memRegion (x + 416#64) 184 := by
  rw [show memRegion (x + 392#64) 208 = memRegion (x + 392#64) (24 + 184) from rfl,
    memRegion_split _ 24 184 (by decide), BitVec.add_assoc]; rfl

theorem atx_mem (sp tree : BitVec 64) (layer typ kp w2 w3 : BitVec 32) :
    AtX sp layer tree typ kp w2 w3 ⊢ memRegion (sp + 600#64) 28 := by
  rw [← at_eq_X]; exact Xmss16.at_mem _ _ _ _ _ _ _

/-- What the core leaves besides the root. -/
abbrev RestC (sp seedp sigp dp : BitVec 64) (seed sig : List (BitVec 8)) (ds : List Nat)
    (tree : BitVec 64) (lim hp : Nat) (F : SepProp) : SepProp :=
  memRegion (sp + 104#64) 208 ∗ memRegion (sp + 312#64) 24 ∗ memRegion (sp + 360#64) 28 ∗
  memRegion (sp + 392#64) 208 ∗ memRegion (sp + 600#64) 208 ∗ memRegion (sp + 808#64) 24 ∗
  ((sp + 72#64) ↦₆₄ tree) ∗ ((sp + 40#64) ↦₆₄ dp) ∗ ((sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗
  ((sp + 56#64) ↦₆₄ 51#64) ∗ ((sp + 32#64) ↦₆₄ sigp) ∗ (seedp ↦ₛ seed) ∗ (dp ↦ₛ Fpk16.enc ds) ∗
  (sigp ↦ₛ sig) ∗ Tables ∗ rc ∗ stackFrameAt sp 1024 ∗ ((sp + 28#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
  ((sp + 64#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ Xmss16.TreeTyp ∗ F

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
theorem pcore (hmc : MemcpyOk) (hs24 : subroutine_ok Harness.Text.textProg 0x22650c#64 Start24.start24Spec)
    (hpair : subroutine_ok Harness.Text.textProg 0x226880#64 ThashPair24.thashPair24Spec)
    (s : State) (seedp sigp dp : BitVec 64) (seed sig : List (BitVec 8)) (ds : List Nat)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (lim hp : Nat)
    (hseed : seed.length = 24) (hds : ds.length = 51)
    (hdig : ∀ (j : Nat) (hj : j < ds.length), ds[j] < 16) (hsig : 1224 + 24 * hp ≤ sig.length)
    (hsl : sig.length < 2 ^ 32) (hlim : 51 ≤ lim) (hlim2 : lim < 2 ^ 32) (hhp : hp < 2 ^ 20)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22af60#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hR : RegsP s seedp layer kp) (h22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 0)
    (h26 : s.readReg64 (.gpr 26#5) = sigp)
    (hnext : ∀ s' : State, s'.pc = 0x22b464#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 336#64) ↦ₛ rootP seed layer tree kp sig ds hp) ∗
          RestC s.sp seedp sigp dp seed sig ds tree lim hp F) post) :
    SepWP Harness.Text.textProg target s
      (InvP s.sp seedp sigp dp seed sig ds layer tree kp lim 0
        (memRegion (s.sp + 336#64) 24 ∗ ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
         ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ Xmss16.TreeTyp ∗
         stackFrameAt (s.sp - 512#64) 512 ∗ F)) post := by
  obtain ⟨hA, hk⟩ := pkP_ok seed layer tree kp sig ds 51
  refine oloop hmc hs24 seedp sigp dp seed sig ds layer tree kp lim hseed hds hdig (by omega) hlim
    hlim2 50 s 0 _ target post (by omega) hpc hrun hal hR h22 h26 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hR1 h26a hv1
  unfold InvP
  rw [f512, ← hsp1]
  refine sepWP_of_pre_eq ?_ (pnode hmc s1 _ hA _ hk
    (memRegion (s1.sp + 312#64) 24 ∗ memRegion (s1.sp + 360#64) 28 ∗ memRegion (s1.sp + 392#64) 208 ∗
     memRegion (s1.sp + 808#64) 24 ∗ ((s1.sp + 72#64) ↦₆₄ tree) ∗ ((s1.sp + 40#64) ↦₆₄ dp) ∗
     ((s1.sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗ ((s1.sp + 56#64) ↦₆₄ 51#64) ∗
     ((s1.sp + 32#64) ↦₆₄ sigp) ∗ (seedp ↦ₛ seed) ∗ (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ Tables ∗
     stackFrameAt (s1.sp - 176#64) 336 ∗ ((s1.sp + 28#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
     ((s1.sp + 64#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ Xmss16.TreeTyp ∗
     stackFrameAt (s1.sp - 512#64) 512 ∗ F)
    target post hpc1 hrun1 hal1 ?_)
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 hk2
  rw [← hsp2]
  refine sepWP_of_pre_eq ?_ (xinit s2 hp (by omega)
    (((s2.sp + 336#64) ↦ₛ Sponge.finishRef (pkP seed layer tree kp sig ds 51).1
        (pkP seed layer tree kp sig ds 51).2 24) ∗ memRegion (s2.sp + 104#64) 208 ∗
     memRegion (s2.sp + 600#64) 208 ∗ rc ∗ stackFrameAt s2.sp 176 ∗
     memRegion (s2.sp + 312#64) 24 ∗ memRegion (s2.sp + 360#64) 28 ∗ memRegion (s2.sp + 392#64) 208 ∗
     memRegion (s2.sp + 808#64) 24 ∗ ((s2.sp + 72#64) ↦₆₄ tree) ∗ ((s2.sp + 40#64) ↦₆₄ dp) ∗
     ((s2.sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗ ((s2.sp + 56#64) ↦₆₄ 51#64) ∗
     ((s2.sp + 32#64) ↦₆₄ sigp) ∗ (seedp ↦ₛ seed) ∗ (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ Tables ∗
     stackFrameAt (s2.sp - 176#64) 336 ∗
     ((s2.sp + 64#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
     stackFrameAt (s2.sp - 512#64) 512 ∗ F)
    target post hpc2 hrun2 hal2 ?_)
  · ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 hregs hk3
  have hs : s3.sp = s.sp := hsp3.trans (hsp2.trans hsp1)
  have hs2 : s2.sp = s.sp := hsp2.trans hsp1
  have hv : calleeSavedVRegs s3 = calleeSavedVRegs s := hk3.2.2.trans (hk2.2.2.trans hv1)
  by_cases h0 : hp = 0
  · subst h0
    simp only [ite_true] at hpc3
    refine sepWP_of_pre_eq ?_ (hnext s3 hpc3 hrun3 hal3 hs hv)
    rw [hs2]
    simp only [rootP, Fpk24.climbR, List.range'_zero, List.foldl_nil, RestC, f1024]
    ac_rfl
  · simp only [h0, ite_false] at hpc3
    obtain ⟨e22, e27, e19, e25, e28, e23⟩ := hregs h0
    have e24 : s3.readReg64 (.gpr 24#5) = BitVec.ofNat 64 kp.toNat := by
      rw [hk3.1 24#5 (by decide), hk2.1 24#5 (by decide), hR1.r24]
      apply BitVec.eq_of_toNat_eq; simp
    have e20 : (s3.readReg64 (.gpr 20#5)).truncate 32 = layer := by
      rw [hk3.1 20#5 (by decide), hk2.1 20#5 (by decide), hR1.r20]
    have e26 : s3.readReg64 (.gpr 26#5) = sigp := by
      rw [hk3.1 26#5 (by decide), hk2.1 26#5 (by decide), h26a]
    have e21 : s3.readReg64 (.gpr 21#5) = seedp := by
      rw [hk3.1 21#5 (by decide), hk2.1 21#5 (by decide), hR1.r21]
    have hfl : (Sponge.finishRef (pkP seed layer tree kp sig ds 51).1
        (pkP seed layer tree kp sig ds 51).2 24).length = 24 := by
      simp [finishRef_length]
    rw [m600b, m392, ← hsp3]
    wp_reframe [memRegion (s3.sp + 600#64) 28]
    refine Xmss16.sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
    wp_reframe [memRegion (s3.sp + 392#64) 24]
    refine Xmss24.sepWP_mem24 fun z0 z1 z2 => ?_
    rw [← Xmss24.words3R]
    obtain ⟨n, rfl⟩ : ∃ n, hp = n + 1 := ⟨hp - 1, by omega⟩
    refine sepWP_of_pre_eq ?_ (xloop hpair s3 sigp seedp sig seed _ (unpack64 z0 ++ unpack64 z1 ++ unpack64 z2) hseed hfl
      (by simp [unpack64]) layer tree
      o0 o1 o2 o3 o4 o5 1224 0 (n + 1) kp.toNat (by omega) (by omega) hsl kp.isLt (by omega)
      (memRegion (s3.sp + 628#64) 180 ∗ memRegion (s3.sp + 416#64) 184 ∗
       memRegion (s3.sp + 104#64) 208 ∗ memRegion (s3.sp + 312#64) 24 ∗ memRegion (s3.sp + 360#64) 28 ∗
       memRegion (s3.sp + 808#64) 24 ∗ ((s3.sp + 40#64) ↦₆₄ dp) ∗
       ((s3.sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗ ((s3.sp + 56#64) ↦₆₄ 51#64) ∗
       ((s3.sp + 32#64) ↦₆₄ sigp) ∗ (dp ↦ₛ Fpk16.enc ds) ∗
       ((s3.sp + 28#64) ↦₃₂ BitVec.ofNat 32 (n + 1)) ∗ Xmss16.TreeTyp ∗ F)
      target post hpc3 hrun3 hal3 (by rw [e28, hsp3]) e27 e22 e24 e25 e19 e23 e20 e26 e21 ?_)
    · simp only [SlotsX, AtX, Xmss16.Cells, f1024, Tables, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    intro s4 hpc4 hrun4 hal4 hsp4 hk4
    simp only [SlotsX]
    wp_reframe [AtX s3.sp layer tree 2#32 0#32 (BitVec.ofNat 32 (0 + (n + 1)))
      (BitVec.ofNat 32 (Fpk24.climbR seed layer tree 2#32 0#32 sig 1224 0 (n + 1)
        (Sponge.finishRef (pkP seed layer tree kp sig ds 51).1 (pkP seed layer tree kp sig ds 51).2 24)
        kp.toNat).2)]
    refine Xmss16.atom_weaken (atx_mem _ _ _ _ _ _ _) ?_
    wp_reframe [(s3.sp + 392#64) ↦ₛ (Fpk24.climbR seed layer tree 2#32 0#32 sig 1224 0 (n + 1)
        (Sponge.finishRef (pkP seed layer tree kp sig ds 51).1 (pkP seed layer tree kp sig ds 51).2 24)
        kp.toNat).1]
    refine Xmss16.atom_weaken (pointsToBytes_entails_memRegion_of_length
      (rootP_length seed layer tree kp sig ds (n + 1))) ?_
    refine sepWP_of_pre_eq ?_ (hnext s4 hpc4 hrun4 hal4 (hsp4.trans hs) (hk4.2.2.trans hv))
    rw [hsp3, hs2]
    simp only [RestC, m600b, m392, Tables]
    ac_rfl

end Harness.Shake.Xpk24

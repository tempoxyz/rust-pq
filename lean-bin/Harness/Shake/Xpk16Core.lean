/-
`xmss_pk_from_sig::<16>` from the outer loop to the copy out: the 35 chains, the public-key sponge's
`finish`, and the climb (`0x228fd8` to `0x229434`).
-/
import Harness.Shake.Xpk16Frame
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16

namespace Harness.Shake.Xpk16

arm64_proof_prelude

theorem sqz_length (m : Nat) : ∀ (A : Sponge.Lanes) (k : Nat), (Sponge.sqz A k m).length = m := by
  induction m with
  | zero => intro A k; rfl
  | succ m ih => intro A k; unfold Sponge.sqz; split <;> simp [ih]

theorem finishRef_length (L : Sponge.Lanes) (pos n : Nat) : (Sponge.finishRef L pos n).length = n :=
  sqz_length n _ 0

/-- The root `xmss_pk_from_sig::<16>` returns. -/
abbrev rootP (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (hp : Nat) : List (BitVec 8) :=
  (Fpk16.climbR seed layer tree 2#32 0#32 sig 560 0 hp
    (Sponge.finishRef (pkP seed layer tree kp sig ds 35).1 (pkP seed layer tree kp sig ds 35).2 16)
    kp.toNat).1

theorem rootP_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (hp : Nat) :
    (rootP seed layer tree kp sig ds hp).length = 16 :=
  Fpk16.climbF_length _ _ _ _ _ _ _ _ _ (by simp [finishRef_length])

theorem f1008 (x : BitVec 64) :
    stackFrameAt x 1008 = stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 336 ∗
      stackFrameAt (x - 512#64) 496 := by
  rw [show (1008 : Nat) = 512 + 496 from rfl, stackFrameAt_split x 512 496, f512]
  rw [sepConj_assoc]

theorem m432 (x : BitVec 64) :
    memRegion (x + 432#64) 208 = memRegion (x + 432#64) 16 ∗ memRegion (x + 448#64) 192 := by
  rw [show memRegion (x + 432#64) 208 = memRegion (x + 432#64) (16 + 192) from rfl,
    memRegion_split _ 16 192 (by decide), BitVec.add_assoc]; rfl

theorem m640b (x : BitVec 64) :
    memRegion (x + 640#64) 208 = memRegion (x + 640#64) 28 ∗ memRegion (x + 668#64) 180 := by
  rw [show memRegion (x + 640#64) 208 = memRegion (x + 640#64) (28 + 180) from rfl,
    memRegion_split _ 28 180 (by decide), BitVec.add_assoc]; rfl

/-- What the core leaves besides the climb's memory. -/
abbrev RestC (sp sigp dp : BitVec 64) (A : Sponge.Lanes) (k : Nat) (ds : List Nat) (lim hp siglen : Nat)
    (F : SepProp) : SepProp :=
  memRegion (sp + 668#64) 180 ∗ memRegion (sp + 448#64) 192 ∗
  ((sp + 160#64) ↦ₛ unpackL (A ++ [BitVec.ofNat 64 k])) ∗ ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
  ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗ ((sp + 56#64) ↦₆₄ sigp) ∗ TreeTyp ∗
  memRegion (sp + 368#64) 16 ∗ memRegion (sp + 400#64) 28 ∗ ((sp + 32#64) ↦₆₄ dp) ∗
  ((sp + 40#64) ↦₆₄ BitVec.ofNat 64 lim) ∗ ((sp + 48#64) ↦₆₄ 35#64) ∗ TabP sp ∗
  (dp ↦ₛ Fpk16.enc ds) ∗ F

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
theorem pcore (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x2254fc#64 start16Spec)
    (hpair : subroutine_ok Harness.Text.textProg 0x225cd4#64 ThashPair16.thashPair16Spec)
    (s : State) (seedp sigp dp : BitVec 64) (seed sig : List (BitVec 8)) (ds : List Nat)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (lim hp : Nat)
    (hseed : seed.length = 16) (hds : ds.length = 35)
    (hdig : ∀ (j : Nat) (hj : j < ds.length), ds[j] < 16) (hsig : 560 + 16 * hp ≤ sig.length)
    (hsl : sig.length < 2 ^ 32) (hlim : 35 ≤ lim) (hlim2 : lim < 2 ^ 32) (hp0 : 0 < hp)
    (hhp : hp < 2 ^ 20)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228fd8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hR : RegsP s seedp layer kp) (h22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 0)
    (hnext : ∀ s' : State, s'.pc = 0x229434#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvX s.sp seedp sigp seed sig tree (rootP seed layer tree kp sig ds hp)
          (RestC s.sp sigp dp (pkP seed layer tree kp sig ds 35).1 (pkP seed layer tree kp sig ds 35).2
            ds lim hp sig.length F)) post) :
    SepWP Harness.Text.textProg target s
      (InvP s.sp seedp sigp dp seed sig ds layer tree kp lim 0
        (memRegion (s.sp + 384#64) 16 ∗ ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
         ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ TreeTyp ∗ Thash16.Tables2 ∗
         stackFrameAt (s.sp - 512#64) 496 ∗ F)) post := by
  obtain ⟨hA, hk⟩ := pkP_ok seed layer tree kp sig ds 35
  refine oloop hmc h16 seedp sigp dp seed sig ds layer tree kp lim hseed hds hdig (by omega) hlim
    hlim2 34 s 0 _ target post (by omega) hpc hrun hal hR h22 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hR1 hv1
  unfold InvP
  rw [f512]
  rw [← hsp1]
  refine sepWP_of_pre_eq ?_ (pmid hmc s1 _ hA _ hk sigp sig.length hp hsl (by omega) hp0
    (memRegion (s1.sp + 368#64) 16 ∗ memRegion (s1.sp + 400#64) 28 ∗ memRegion (s1.sp + 432#64) 208 ∗
     ((s1.sp + 128#64) ↦₆₄ tree) ∗ ((s1.sp + 32#64) ↦₆₄ dp) ∗
     ((s1.sp + 40#64) ↦₆₄ BitVec.ofNat 64 lim) ∗ ((s1.sp + 48#64) ↦₆₄ 35#64) ∗ TabP s1.sp ∗
     (seedp ↦ₛ seed) ∗ (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ Tables ∗ Thash16.Tables2 ∗
     stackFrameAt (s1.sp - 176#64) 336 ∗ stackFrameAt (s1.sp - 512#64) 496 ∗ F)
    target post hpc1 hrun1 hal1 ?_)
  · simp only [TabP, Tables, TreeTyp, Thash16.Tables2]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 e20 e22 e25 e27 e28 e19 e29 hk2
  have hfl : (Sponge.finishRef (pkP seed layer tree kp sig ds 35).1 (pkP seed layer tree kp sig ds 35).2 16).length = 16 := by
    simp [finishRef_length]
  have hRX : RegsX s2 seedp sigp layer (bnd sig.length) hp :=
    { r20 := e20, r21 := by rw [hk2.1 21#5 (by decide), hR1.r21], r22 := e22, r25 := e25,
      r26 := by rw [hk2.1 26#5 (by decide), hR1.r26], r27 := e27, r28 := e28 }
  have e23 : s2.readReg64 (.gpr 23#5) = BitVec.ofNat 64 kp.toNat := by
    rw [hk2.1 23#5 (by decide), hR1.r23]; apply BitVec.eq_of_toNat_eq; simp
  obtain ⟨n, rfl⟩ : ∃ n, hp = n + 1 := ⟨hp - 1, by omega⟩
  rw [← hsp2]
  refine sepWP_of_pre_eq ?_ (xloop hpair seedp sigp seed sig hseed layer tree (bnd sig.length) (n + 1)
    hsig hsl (bnd_ge _ _ hsig) (by simp only [bnd]; split <;> omega) n s2 0 _ kp.toNat
    (RestC s2.sp sigp dp (pkP seed layer tree kp sig ds 35).1 (pkP seed layer tree kp sig ds 35).2
      ds lim (n + 1) sig.length F)
    target post (by omega) hfl kp.isLt hpc2 hrun2 hal2 hRX e19 e29 e23 ?_)
  · simp only [InvX, RestC, TabP, Tables, TreeTyp, Thash16.Tables2, f1008, m640b, m432]; ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 _ hv3
  have hs : s2.sp = s.sp := hsp2.trans hsp1
  have := hnext s3 hpc3 hrun3 hal3 (hsp3.trans hs) (hv3.trans (hk2.2.2.trans hv1))
  rw [← hs] at this
  exact this

end Harness.Shake.Xpk16

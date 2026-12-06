/-
`xmss_pk_from_sig::<32>` from the outer loop to the copy out: the 67 chains, the public-key
sponge's `finish`, and the climb (`0x22d06c` to `0x22d5f8`).
-/
import Harness.Shake.Xpk32Frame
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32
open Harness.Shake.Xmss16 (TreeTyp)
open Harness.Shake.Wots32 (f512)

namespace Harness.Shake.Xpk32

arm64_proof_prelude

theorem sqz_length (m : Nat) : ∀ (A : Sponge.Lanes) (k : Nat), (Sponge.sqz A k m).length = m := by
  induction m with
  | zero => intro A k; rfl
  | succ m ih => intro A k; unfold Sponge.sqz; split <;> simp [ih]

theorem finishRef_length (L : Sponge.Lanes) (pos n : Nat) : (Sponge.finishRef L pos n).length = n :=
  sqz_length n _ 0

/-- The root `xmss_pk_from_sig::<32>` returns: the climb from the WOTS+ public key. -/
abbrev rootP (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (hp : Nat) : List (BitVec 8) :=
  (Fpk32.climbR seed layer tree 2#32 0#32 sig 2144 0 hp
    (Sponge.finishRef (pkP seed layer tree kp sig ds 67).1 (pkP seed layer tree kp sig ds 67).2 32)
    kp.toNat).1

theorem rootP_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (hp : Nat) :
    (rootP seed layer tree kp sig ds hp).length = 32 :=
  Fpk32.climbF_length _ _ _ _ _ _ _ _ _ (by simp [finishRef_length])

theorem f1024 (x : BitVec 64) :
    stackFrameAt x 1024 = stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 336 ∗
      stackFrameAt (x - 512#64) 512 := by
  rw [show (1024 : Nat) = 512 + 512 from rfl, stackFrameAt_split x 512 512, f512]
  rw [sepConj_assoc]

theorem m416 (x : BitVec 64) :
    memRegion (x + 416#64) 208 = memRegion (x + 416#64) 28 ∗ memRegion (x + 444#64) 180 := by
  rw [show memRegion (x + 416#64) 208 = memRegion (x + 416#64) (28 + 180) from rfl,
    memRegion_split _ 28 180 (by decide), BitVec.add_assoc]; rfl

/-- What the core leaves besides the climb's memory. -/
abbrev RestC (sp sigp dp : BitVec 64) (ds : List Nat) (lim hp siglen : Nat) (F : SepProp) : SepProp :=
  memRegion (sp + 444#64) 180 ∗ memRegion (sp + 656#64) 176 ∗ memRegion (sp + 112#64) 208 ∗
  memRegion (sp + 320#64) 32 ∗ memRegion (sp + 384#64) 28 ∗ memRegion (sp + 832#64) 32 ∗
  ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
  ((sp + 64#64) ↦₆₄ sigp) ∗ TreeTyp ∗ ((sp + 40#64) ↦₆₄ dp) ∗
  ((sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗ ((sp + 56#64) ↦₆₄ 67#64) ∗ (dp ↦ₛ Fpk16.enc ds) ∗ F

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
theorem pcore (hmc : MemcpyOk) (hs32 : subroutine_ok Harness.Text.textProg 0x227268#64 start32Spec)
    (hpair : subroutine_ok Harness.Text.textProg 0x227098#64 ThashPair32.thashPair32Spec)
    (s : State) (seedp sigp dp : BitVec 64) (seed sig : List (BitVec 8)) (ds : List Nat)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (lim hp : Nat)
    (hseed : seed.length = 32) (hds : ds.length = 67)
    (hdig : ∀ (j : Nat) (hj : j < ds.length), ds[j] < 16) (hsig : 2144 + 32 * hp ≤ sig.length)
    (hsl : sig.length < 2 ^ 32) (hlim : 67 ≤ lim) (hlim2 : lim < 2 ^ 32) (hp0 : 0 < hp)
    (hhp : hp < 2 ^ 27)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d06c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hR : RegsP s seedp kp) (h19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 0)
    (hnext : ∀ s' : State, s'.pc = 0x22d5f8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvX s.sp seedp sigp seed sig layer tree (rootP seed layer tree kp sig ds hp)
          (RestC s.sp sigp dp ds lim hp sig.length F)) post) :
    SepWP Harness.Text.textProg target s
      (InvP s.sp seedp sigp dp seed sig ds layer tree kp lim 0
        (memRegion (s.sp + 352#64) 32 ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
         ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ TreeTyp ∗
         stackFrameAt (s.sp - 512#64) 512 ∗ F)) post := by
  obtain ⟨hA, hk⟩ := pkP_ok seed layer tree kp sig ds 67
  refine oloop hmc hs32 seedp sigp dp seed sig ds layer tree kp lim hseed hds hdig (by omega) hlim
    hlim2 66 s 0 _ target post (by omega) hpc hrun hal hR h19 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hR1 hv1
  unfold InvP
  rw [f512]
  rw [← hsp1]
  refine sepWP_of_pre_eq ?_ (pnode hmc s1 _ hA _ hk
    (memRegion (s1.sp + 320#64) 32 ∗ memRegion (s1.sp + 384#64) 28 ∗ memRegion (s1.sp + 416#64) 208 ∗
     memRegion (s1.sp + 832#64) 32 ∗ ((s1.sp + 80#64) ↦₆₄ tree) ∗ ((s1.sp + 76#64) ↦₃₂ layer) ∗
     ((s1.sp + 40#64) ↦₆₄ dp) ∗ ((s1.sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗
     ((s1.sp + 56#64) ↦₆₄ 67#64) ∗ ((s1.sp + 64#64) ↦₆₄ sigp) ∗
     (seedp ↦ₛ seed) ∗ (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ Tables ∗
     stackFrameAt (s1.sp - 176#64) 336 ∗ ((s1.sp + 24#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
     ((s1.sp + 32#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ TreeTyp ∗
     stackFrameAt (s1.sp - 512#64) 512 ∗ F)
    target post hpc1 hrun1 hal1 hR1.r27 ?_)
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 hk2
  have k23 := hk2.1 23#5 (by decide)
  have k26 := hk2.1 26#5 (by decide)
  rw [← hsp2]
  refine sepWP_of_pre_eq ?_ (xinit s2 sigp sig.length hp hsl hp0 hhp
    (((s2.sp + 352#64) ↦ₛ Sponge.finishRef (pkP seed layer tree kp sig ds 67).1
        (pkP seed layer tree kp sig ds 67).2 32) ∗
     memRegion (s2.sp + 112#64) 208 ∗ memRegion (s2.sp + 624#64) 208 ∗ rc ∗ stackFrameAt s2.sp 176 ∗
     memRegion (s2.sp + 320#64) 32 ∗ memRegion (s2.sp + 384#64) 28 ∗ memRegion (s2.sp + 416#64) 208 ∗
     memRegion (s2.sp + 832#64) 32 ∗ ((s2.sp + 80#64) ↦₆₄ tree) ∗ ((s2.sp + 76#64) ↦₃₂ layer) ∗
     ((s2.sp + 40#64) ↦₆₄ dp) ∗ ((s2.sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗
     ((s2.sp + 56#64) ↦₆₄ 67#64) ∗
     (seedp ↦ₛ seed) ∗ (dp ↦ₛ Fpk16.enc ds) ∗ (sigp ↦ₛ sig) ∗ Tables ∗
     stackFrameAt (s2.sp - 176#64) 336 ∗ stackFrameAt (s2.sp - 512#64) 512 ∗ F)
    target post hpc2 hrun2 hal2 ?_)
  · ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 e20 e21 e22 e24 e27 e28 e19 e29 hk3
  have hfl : (Sponge.finishRef (pkP seed layer tree kp sig ds 67).1
      (pkP seed layer tree kp sig ds 67).2 32).length = 32 := by
    simp [finishRef_length]
  have hRX : RegsX s3 s3.sp seedp sigp (bnd sig.length) hp :=
    { r20 := e20, r21 := e21, r22 := e22, r24 := by rw [e24, hsp3],
      r26 := by rw [hk3.1 26#5 (by decide), k26, hR1.r26], r27 := e27, r28 := e28 }
  have e23 : s3.readReg64 (.gpr 23#5) = BitVec.ofNat 64 kp.toNat := by
    rw [hk3.1 23#5 (by decide), k23, hR1.r23]; apply BitVec.eq_of_toNat_eq; simp
  obtain ⟨n, rfl⟩ : ∃ n, hp = n + 1 := ⟨hp - 1, by omega⟩
  rw [← hsp3]
  refine sepWP_of_pre_eq ?_ (xloop hpair seedp sigp seed sig hseed layer tree (bnd sig.length) (n + 1)
    hsig hsl (bnd_ge _ _ hsig) (by simp only [bnd]; split <;> omega) n s3 0 _ kp.toNat
    (RestC s3.sp sigp dp ds lim (n + 1) sig.length F)
    target post (by omega) hfl kp.isLt hpc3 hrun3 hal3 hRX e19 e29 e23 ?_)
  · simp only [InvX, RestC, f1024, m416, m624]; ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 _ hv4
  have hs : s3.sp = s.sp := hsp3.trans (hsp2.trans hsp1)
  have := hnext s4 hpc4 hrun4 hal4 (hsp4.trans hs) (hv4.trans (hk3.2.2.trans (hk2.2.2.trans hv1)))
  rw [← hs] at this
  exact this

end Harness.Shake.Xpk32

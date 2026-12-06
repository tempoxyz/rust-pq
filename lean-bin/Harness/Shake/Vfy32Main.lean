/-
`slh_verify_internal::<32>` from the passed length check (`0x22e0cc`) to its own return: the root
copy, `h_msg`, then `vtail`.
-/
import Harness.Shake.Vfy32Args
import Harness.Shake.Vfy32Tail
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Shake.Vfy32

arm64_proof_prelude

open Harness.Shake.Vfy16 (Prm treeI leafI keep_of ForsTyp)

/-- `h_msg::<32>`'s digest. -/
abbrev digF32 (r seed root msg : List (BitVec 8)) (m : Nat) : List (BitVec 8) :=
  Sponge.finishRef (HMsg32.result r seed root msg).1 (HMsg32.result r seed root msg).2 m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22e0cc` to the return. -/
theorem vmain (hmc : MemcmpOk) (hhm : subroutine_ok Harness.Text.textProg 0x22c6c8#64 HMsg32.hMsg32Spec)
    (hf : subroutine_ok Harness.Text.textProg 0x22ca64#64 Fpk32.fpk32Spec)
    (hx : subroutine_ok Harness.Text.textProg 0x22cfa4#64 Xpk32.xpk32Spec)
    (s : State) (P msgp u0 u1 u5 v0 v1 v2 v3 : BitVec 64) (u2 u3 u4 : BitVec 32)
    (r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 : BitVec 64)
    (msg r seed rt sigF htsig : List (BitVec 8))
    (m h hp a k fs sl d off0 : Nat)
    (hr : r.length = 32) (hseed : seed.length = 32) (hrt : rt.length = 32)
    (hmsg : msg.length < 2 ^ 64) (hm0 : 0 < m)
    (hsigF : sigF.length = fs) (hfs : 32 * (k * (a + 1)) ≤ fs)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha0 : 0 < a) (ha : a < 24)
    (hk0 : 0 < k) (hk : k < 2 ^ 20) (htb : 0 < (h - hp + 7) / 8) (hlb : 0 < (hp + 7) / 8)
    (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 + (hp + 7) / 8 ≤ m) (hm32 : m < 2 ^ 32)
    (hhd : h - hp ≤ 64) (hp0 : 0 < hp) (hp32 : hp ≤ 32) (hsl : fs + 32 ≤ sl) (hsl64 : sl < 2 ^ 64)
    (hKa : k * 2 ^ a ≤ 2 ^ 32) (hfs32 : fs < 2 ^ 32)
    (hd0 : 0 < d) (hd : d < 2 ^ 32) (hXd : d * (2144 + 32 * hp) ≤ sl - (fs + 32))
    (hsig : d * (2144 + 32 * hp) ≤ htsig.length)
    (hheap : off0 + m + 24 * k + 48 + 2600 * d ≤ 0x1000000)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e0cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = P) (hx1 : s.readReg64 (.gpr 1#5) = msgp)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 sl)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 k)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 fs)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (2144 + 32 * hp))
    (hnext : ∀ s' : State, s'.pc = r30 → s'.status = .Running → s'.sp = s.sp + 272#64 →
      s'.readReg64 (.gpr 0#5) =
        (if foldF32 seed sigF htsig (digF32 r seed rt msg m) h hp a k d = rt then 1#64 else 0#64) →
      s'.readReg64 (.gpr 19#5) = r19 → s'.readReg64 (.gpr 20#5) = r20 →
      s'.readReg64 (.gpr 21#5) = r21 → s'.readReg64 (.gpr 22#5) = r22 →
      s'.readReg64 (.gpr 23#5) = r23 → s'.readReg64 (.gpr 24#5) = r24 →
      s'.readReg64 (.gpr 25#5) = r25 → s'.readReg64 (.gpr 26#5) = r26 →
      s'.readReg64 (.gpr 27#5) = r27 → s'.readReg64 (.gpr 28#5) = r28 →
      s'.readReg64 (.gpr 29#5) = r29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      ∀ off' : Nat, off0 + m ≤ off' → off' ≤ off0 + m + 24 * k + 48 + 2600 * d →
      post s' (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
        (s.sp ↦₃₂ BitVec.ofNat 32 (0 + d - 1)) ∗ ((s.sp + 4#64) ↦₃₂ (s.sp + 80#64).extractLsb' 32 32) ∗
        ((s.sp + 112#64) ↦ₛ foldF32 seed sigF htsig (digF32 r seed rt msg m) h hp a k d) ∗
        memRegion (s.sp + 144#64) 32 ∗ Ht16.Used (off0 + m) off' ∗
        Ht32.Inv s.sp 0x123000a#64 (0x123006a#64 + BitVec.ofNat 64 fs) seed htsig ∗
        ((s.sp + 24#64) ↦ₛ rt) ∗
        (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗
         ((s.sp + 64#64) ↦₆₄ (0x230000#64 + BitVec.ofNat 64 off0)) ∗
         ((s.sp + 72#64) ↦₆₄ BitVec.ofNat 64 m) ∗
         ((0x230000#64 + BitVec.ofNat 64 off0) ↦ₛ digF32 r seed rt msg m) ∗
         ForsTyp ∗
         At (s.sp + 80#64) 0#32
           (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp)
             (digF32 r seed rt msg m)))
           3#32
           (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp
             (digF32 r seed rt msg m)))
           0#32 0#32 ∗
         (0x123006a#64 ↦ₛ sigF) ∗
         (((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (P ↦₆₄ BitVec.ofNat 64 32) ∗
          ((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗ ((P + 20#64) ↦₃₂ BitVec.ofNat 32 d) ∗
          ((P + 24#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ ((P + 28#64) ↦₃₂ BitVec.ofNat 32 a) ∗
          ((P + 32#64) ↦₃₂ BitVec.ofNat 32 k) ∗ (0x123004a#64 ↦ₛ r) ∗
          (0x123002a#64 ↦ₛ rt) ∗ (msgp ↦ₛ msg) ∗ F)))) :
    SepWP Harness.Text.textProg r30 s
      (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
       Prm P 32 m h d hp a k ∗ (msgp ↦ₛ msg) ∗ (0x123000a#64 ↦ₛ seed) ∗
       (0x123002a#64 ↦ₛ rt) ∗ (0x123004a#64 ↦ₛ r) ∗ (0x123006a#64 ↦ₛ sigF) ∗
       ((0x123006a#64 + BitVec.ofNat 64 fs) ↦ₛ htsig) ∗
       Tables ∗ TreeTyp ∗ ForsTyp ∗ rc ∗ HeapAt off0 ∗
       (s.sp ↦₆₄ u5) ∗ ((s.sp + 24#64) ↦₆₄ v0) ∗ ((s.sp + 32#64) ↦₆₄ v1) ∗
       ((s.sp + 40#64) ↦₆₄ v2) ∗ ((s.sp + 48#64) ↦₆₄ v3) ∗ memRegion (s.sp + 56#64) 24 ∗
       ((s.sp + 80#64) ↦₆₄ u0) ∗ ((s.sp + 88#64) ↦₆₄ u1) ∗
       ((s.sp + 96#64) ↦₃₂ u2) ∗ ((s.sp + 100#64) ↦₃₂ u3) ∗ ((s.sp + 104#64) ↦₃₂ u4) ∗
       memRegion (s.sp + 112#64) 32 ∗ memRegion (s.sp + 144#64) 32 ∗
       stackFrameAt s.sp 1984 ∗ F) post := by
  refine sepWP_of_pre_eq ?_ (vargs s P m rt hrt v0 v1 v2 v3
    (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
      (P ↦₆₄ BitVec.ofNat 64 32) ∗ ((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗
      ((P + 20#64) ↦₃₂ BitVec.ofNat 32 d) ∗ ((P + 24#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
      ((P + 28#64) ↦₃₂ BitVec.ofNat 32 a) ∗ ((P + 32#64) ↦₃₂ BitVec.ofNat 32 k) ∗
      (msgp ↦ₛ msg) ∗ (0x123000a#64 ↦ₛ seed) ∗ (0x123004a#64 ↦ₛ r) ∗ (0x123006a#64 ↦ₛ sigF) ∗
      ((0x123006a#64 + BitVec.ofNat 64 fs) ↦ₛ htsig) ∗
      Tables ∗ TreeTyp ∗ ForsTyp ∗ rc ∗ HeapAt off0 ∗
      (s.sp ↦₆₄ u5) ∗ memRegion (s.sp + 56#64) 24 ∗
      ((s.sp + 80#64) ↦₆₄ u0) ∗ ((s.sp + 88#64) ↦₆₄ u1) ∗
      ((s.sp + 96#64) ↦₃₂ u2) ∗ ((s.sp + 100#64) ↦₃₂ u3) ∗ ((s.sp + 104#64) ↦₃₂ u4) ∗
      memRegion (s.sp + 112#64) 32 ∗ memRegion (s.sp + 144#64) 32 ∗
      stackFrameAt s.sp 1984 ∗ F)
    r30 post hpc hrun hal hx0 ?_)
  · simp only [Prm, sepConj_assoc]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 hlr2 a0 a1 a2 a3 a4 a5 a6 a21 a25 a27 hk2
  rw [← hsp2]
  have hsplit : stackFrameAt s2.sp 1984 =
      (stackFrameAt s2.sp 720 ∗ stackFrameAt (s2.sp - BitVec.ofNat 64 720) 1264) :=
    stackFrameAt_split s2.sp 720 1264
  refine sepWP_of_pre_eq ?_ (call_hmsg hhm s2 (s2.sp + 56#64) 0x123004a#64 0x123000a#64 0x123002a#64
    msgp r seed rt msg m off0 hr hseed hrt hmsg hm0 (by omega)
    (Saved (s2.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
      (P ↦₆₄ BitVec.ofNat 64 32) ∗ ((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗
      ((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗
      ((P + 20#64) ↦₃₂ BitVec.ofNat 32 d) ∗ ((P + 24#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
      ((P + 28#64) ↦₃₂ BitVec.ofNat 32 a) ∗ ((P + 32#64) ↦₃₂ BitVec.ofNat 32 k) ∗
      (0x123006a#64 ↦ₛ sigF) ∗ ((0x123006a#64 + BitVec.ofNat 64 fs) ↦ₛ htsig) ∗
      Tables ∗ TreeTyp ∗ ForsTyp ∗
      (s2.sp ↦₆₄ u5) ∗ ((s2.sp + 24#64) ↦ₛ rt) ∗
      ((s2.sp + 80#64) ↦₆₄ u0) ∗ ((s2.sp + 88#64) ↦₆₄ u1) ∗
      ((s2.sp + 96#64) ↦₃₂ u2) ∗ ((s2.sp + 100#64) ↦₃₂ u3) ∗ ((s2.sp + 104#64) ↦₃₂ u4) ∗
      memRegion (s2.sp + 112#64) 32 ∗ memRegion (s2.sp + 144#64) 32 ∗
      stackFrameAt (s2.sp - BitVec.ofNat 64 720) 1264 ∗ F)
    0x22e180#64 r30 post hpc2 hrun2 hal2 hlr2 (by rw [a0, hsp2]) a1 a2 a3 a4 (by rw [a5, hx1])
    (by rw [a6, hx2]) ?_)
  · rw [hsplit]; ac_rfl
  intro sf hpcf hrunf halff hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  rw [← hspf]
  have hsplit' : stackFrameAt sf.sp 1984 =
      (stackFrameAt sf.sp 720 ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 720) 1264) :=
    stackFrameAt_split sf.sp 720 1264
  refine sepWP_of_pre_eq ?_ (vtail hmc hf hx sf P (0x230000#64 + BitVec.ofNat 64 off0) u0 u1 u5
    u2 u3 u4 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30
    (digF32 r seed rt msg m) sigF seed htsig rt hrt m h hp a k fs sl d (off0 + m)
    (Xpk32.finishRef_length _ _ _) hsigF hfs hseed hhp hh hak ha0 ha hk0 hk htb hlb hm hm32 hhd
    hp0 hp32 hsl hsl64 hKa hfs32 hd0 hd hXd hsig (by omega)
    (((sf.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (P ↦₆₄ BitVec.ofNat 64 32) ∗
      ((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗ ((P + 20#64) ↦₃₂ BitVec.ofNat 32 d) ∗
      ((P + 24#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ ((P + 28#64) ↦₃₂ BitVec.ofNat 32 a) ∗
      ((P + 32#64) ↦₃₂ BitVec.ofNat 32 k) ∗ (0x123004a#64 ↦ₛ r) ∗
      (0x123002a#64 ↦ₛ rt) ∗ (msgp ↦ₛ msg) ∗ F)
    post hpcf hrunf halff (by rw [c21, a21])
    (by rw [c24, keep_of hk2 24#5 (by decide), hx24])
    (by rw [c23, keep_of hk2 23#5 (by decide), hx23])
    (by rw [c19, keep_of hk2 19#5 (by decide), hx19])
    (by rw [c22, keep_of hk2 22#5 (by decide), hx22])
    (by rw [c25, a25, hx3]) (by rw [c27, a27])
    (by rw [c28, keep_of hk2 28#5 (by decide), hx28])
    (by rw [c20, keep_of hk2 20#5 (by decide), hx20]) ?_)
  · rw [hsplit', show sf.sp + 56#64 + 8#64 = sf.sp + 64#64 from by bv_omega,
      show sf.sp + 56#64 + 16#64 = sf.sp + 72#64 from by bv_omega]
    simp only [digF32, sepConj_assoc]
    ac_rfl
  intro s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv off' o1 o2
  have hs : sf.sp = s.sp := by rw [hspf, hsp2]
  rw [hs]
  exact hnext s' hpc' hrun' (by rw [hsp', hs]) h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29
    (by rw [hv, cv, hk2.2.2]) off' o1 o2

end Harness.Shake.Vfy32

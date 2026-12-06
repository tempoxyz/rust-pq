/-
`slh_verify_internal::<16>` from the passed length check (`0x22d7cc`) to its return: the
arguments, `h_msg`, then `vtail`.
-/
import Harness.Shake.Vfy16Tail
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Shake.Vfy16

arm64_proof_prelude

/-- The root's bytes are the eight halfwords the verifier reads. -/
theorem root16_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8) :
    (0x123001a#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) =
      Root16 (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12)
        (c15 ++ c14) := by
  simp only [Root16, ← pointsToBytes2_eq_pointsTo16]
  rw [show [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] =
    [c0, c1] ++ ([c2, c3] ++ ([c4, c5] ++ ([c6, c7] ++ ([c8, c9] ++ ([c10, c11] ++
      ([c12, c13] ++ [c14, c15])))))) from rfl]
  simp only [pointsToBytes_append, List.length_cons, List.length_nil, Nat.reduceAdd,
    BitVec.reduceAdd]

/-- `h_msg`'s digest. -/
abbrev digF (r seed root msg : List (BitVec 8)) (m : Nat) : List (BitVec 8) :=
  Sponge.finishRef (HMsg16.result r seed root msg).1 (HMsg16.result r seed root msg).2 m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22d7cc` to the return. -/
theorem vmain (hhm : subroutine_ok Harness.Text.textProg 0x228634#64 HMsg16.hMsg16Spec)
    (hf : subroutine_ok Harness.Text.textProg 0x2289d0#64 Fpk16.fpk16Spec)
    (hx : subroutine_ok Harness.Text.textProg 0x228ee4#64 Xpk16.xpk16Spec)
    (s : State) (P msgp w0 w1 u0 u1 u5 v0 v1 : BitVec 64) (u2 u3 u4 z0 z1 z2 z3 : BitVec 32)
    (r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 : BitVec 64)
    (msg r seed sigF htsig : List (BitVec 8))
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8)
    (m h hp a k fs sl d off0 : Nat)
    (hr : r.length = 16) (hseed : seed.length = 16) (hmsg : msg.length < 2 ^ 64) (hm0 : 0 < m)
    (hsigF : sigF.length = fs) (hfs : 16 * (k * (a + 1)) ≤ fs)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha0 : 0 < a) (ha : a < 24)
    (hk0 : 0 < k) (hk : k < 2 ^ 20) (htb : 0 < (h - hp + 7) / 8) (hlb : 0 < (hp + 7) / 8)
    (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 + (hp + 7) / 8 ≤ m) (hm32 : m < 2 ^ 32)
    (hhd : h - hp ≤ 64) (hp0 : 0 < hp) (hp32 : hp ≤ 32) (hsl : fs + 16 ≤ sl) (hsl64 : sl < 2 ^ 64)
    (hKa : k * 2 ^ a ≤ 2 ^ 32) (hfs32 : fs < 2 ^ 32)
    (hd0 : 0 < d) (hd : d < 2 ^ 32) (hXd : d * (560 + 16 * hp) ≤ sl - (fs + 16))
    (hsig : d * (560 + 16 * hp) ≤ htsig.length)
    (hheap : off0 + m + 24 * k + 48 + 1200 * d ≤ 0x1000000)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d7cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = P) (hx1 : s.readReg64 (.gpr 1#5) = msgp)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 sl)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 k)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 fs)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (560 + 16 * hp))
    (hnext : ∀ s' : State, s'.pc = r30 → s'.status = .Running → s'.sp = s.sp + 240#64 →
      s'.readReg64 (.gpr 0#5) =
        (if foldF seed sigF htsig
              (digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] msg m)
              h hp a k d =
            [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] then 1#64
          else 0#64) →
      s'.readReg64 (.gpr 19#5) = r19 → s'.readReg64 (.gpr 20#5) = r20 →
      s'.readReg64 (.gpr 21#5) = r21 → s'.readReg64 (.gpr 22#5) = r22 →
      s'.readReg64 (.gpr 23#5) = r23 → s'.readReg64 (.gpr 24#5) = r24 →
      s'.readReg64 (.gpr 25#5) = r25 → s'.readReg64 (.gpr 26#5) = r26 →
      s'.readReg64 (.gpr 27#5) = r27 → s'.readReg64 (.gpr 28#5) = r28 →
      s'.readReg64 (.gpr 29#5) = r29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      ∀ off' : Nat, off0 + m ≤ off' → off' ≤ off0 + m + 24 * k + 48 + 1200 * d →
      post s' (Saved (s.sp + 240#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
        (s.sp ↦₃₂ BitVec.ofNat 32 (0 + d - 1)) ∗ ((s.sp + 4#64) ↦₃₂ (s.sp + 80#64).extractLsb' 32 32) ∗
        ((s.sp + 112#64) ↦ₛ foldF seed sigF htsig
          (digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] msg m)
          h hp a k d) ∗
        memRegion (s.sp + 128#64) 16 ∗ Ht16.Used (off0 + m) off' ∗
        Ht16.Inv s.sp 0x123000a#64 (0x123003a#64 + BitVec.ofNat 64 fs) seed htsig ∗
        Halves s.sp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 ∗
        (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗
         ((s.sp + 64#64) ↦₆₄ (0x230000#64 + BitVec.ofNat 64 off0)) ∗
         ((s.sp + 72#64) ↦₆₄ BitVec.ofNat 64 m) ∗
         ((0x230000#64 + BitVec.ofNat 64 off0) ↦ₛ
           digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] msg m) ∗
         ForsTyp ∗
         At (s.sp + 80#64) 0#32
           (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp)
             (digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] msg m)))
           3#32
           (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp
             (digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] msg m)))
           0#32 0#32 ∗
         (0x123003a#64 ↦ₛ sigF) ∗
         (((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (P ↦₆₄ BitVec.ofNat 64 16) ∗
          ((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗ ((P + 20#64) ↦₃₂ BitVec.ofNat 32 d) ∗
          ((P + 24#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ ((P + 28#64) ↦₃₂ BitVec.ofNat 32 a) ∗
          ((P + 32#64) ↦₃₂ BitVec.ofNat 32 k) ∗ (0x123002a#64 ↦ₛ r) ∗
          (0x123001a#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) ∗
          (msgp ↦ₛ msg) ∗ F)))) :
    SepWP Harness.Text.textProg r30 s
      (Saved (s.sp + 240#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
       Prm P 16 m h d hp a k ∗ (msgp ↦ₛ msg) ∗ (0x123000a#64 ↦ₛ seed) ∗
       (0x123001a#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) ∗
       (0x123002a#64 ↦ₛ r) ∗ (0x123003a#64 ↦ₛ sigF) ∗
       ((0x123003a#64 + BitVec.ofNat 64 fs) ↦ₛ htsig) ∗
       Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ ForsTyp ∗ rc ∗ HeapAt off0 ∗
       (s.sp ↦₆₄ u5) ∗ ((s.sp + 8#64) ↦₆₄ w0) ∗ ((s.sp + 16#64) ↦₆₄ w1) ∗
       ((s.sp + 24#64) ↦₃₂ z0) ∗ ((s.sp + 28#64) ↦₃₂ z1) ∗ ((s.sp + 32#64) ↦₆₄ v0) ∗
       ((s.sp + 40#64) ↦₆₄ v1) ∗ ((s.sp + 48#64) ↦₃₂ z2) ∗ ((s.sp + 52#64) ↦₃₂ z3) ∗
       memRegion (s.sp + 56#64) 24 ∗ ((s.sp + 80#64) ↦₆₄ u0) ∗ ((s.sp + 88#64) ↦₆₄ u1) ∗
       ((s.sp + 96#64) ↦₃₂ u2) ∗ ((s.sp + 100#64) ↦₃₂ u3) ∗ ((s.sp + 104#64) ↦₃₂ u4) ∗
       memRegion (s.sp + 112#64) 16 ∗ memRegion (s.sp + 128#64) 16 ∗
       stackFrameAt s.sp 1952 ∗ F) post := by
  rw [root16_eq]
  refine sepWP_of_pre_eq ?_ (vargs s P m (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8)
    (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) z0 z1 z2 z3 v0 v1
    (Saved (s.sp + 240#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
      (P ↦₆₄ BitVec.ofNat 64 16) ∗ ((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗
      ((P + 20#64) ↦₃₂ BitVec.ofNat 32 d) ∗ ((P + 24#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
      ((P + 28#64) ↦₃₂ BitVec.ofNat 32 a) ∗ ((P + 32#64) ↦₃₂ BitVec.ofNat 32 k) ∗
      (msgp ↦ₛ msg) ∗ (0x123000a#64 ↦ₛ seed) ∗ (0x123002a#64 ↦ₛ r) ∗ (0x123003a#64 ↦ₛ sigF) ∗
      ((0x123003a#64 + BitVec.ofNat 64 fs) ↦ₛ htsig) ∗
      Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ ForsTyp ∗ rc ∗ HeapAt off0 ∗
      (s.sp ↦₆₄ u5) ∗ ((s.sp + 8#64) ↦₆₄ w0) ∗ ((s.sp + 16#64) ↦₆₄ w1) ∗
      memRegion (s.sp + 56#64) 24 ∗ ((s.sp + 80#64) ↦₆₄ u0) ∗ ((s.sp + 88#64) ↦₆₄ u1) ∗
      ((s.sp + 96#64) ↦₃₂ u2) ∗ ((s.sp + 100#64) ↦₃₂ u3) ∗ ((s.sp + 104#64) ↦₃₂ u4) ∗
      memRegion (s.sp + 112#64) 16 ∗ memRegion (s.sp + 128#64) 16 ∗
      stackFrameAt s.sp 1952 ∗ F)
    r30 post hpc hrun hal hx0 ?_)
  · simp only [Prm, Root16, sepConj_assoc]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 hlr2 a0 a1 a2 a3 a4 a5 a6 a21 a25 a26 a27 a28 hk2
  rw [← root16_eq, ← hsp2]
  have hsplit : stackFrameAt s2.sp 1952 =
      (stackFrameAt s2.sp 720 ∗ stackFrameAt (s2.sp - BitVec.ofNat 64 720) 1232) :=
    stackFrameAt_split s2.sp 720 1232
  refine sepWP_of_pre_eq ?_ (call_hmsg hhm s2 (s2.sp + 56#64) 0x123002a#64 0x123000a#64 0x123001a#64
    msgp r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] msg m off0
    hr hseed rfl hmsg hm0 (by omega)
    (Saved (s2.sp + 240#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
      (P ↦₆₄ BitVec.ofNat 64 16) ∗ ((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗
      ((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗
      ((P + 20#64) ↦₃₂ BitVec.ofNat 32 d) ∗ ((P + 24#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
      ((P + 28#64) ↦₃₂ BitVec.ofNat 32 a) ∗ ((P + 32#64) ↦₃₂ BitVec.ofNat 32 k) ∗
      (0x123003a#64 ↦ₛ sigF) ∗ ((0x123003a#64 + BitVec.ofNat 64 fs) ↦ₛ htsig) ∗
      Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ ForsTyp ∗
      (s2.sp ↦₆₄ u5) ∗ ((s2.sp + 8#64) ↦₆₄ w0) ∗ ((s2.sp + 16#64) ↦₆₄ w1) ∗
      ((s2.sp + 24#64) ↦₃₂ BitVec.zeroExtend 32 (c5 ++ c4)) ∗
      ((s2.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (c7 ++ c6)) ∗
      ((s2.sp + 32#64) ↦₆₄ BitVec.zeroExtend 64 (c1 ++ c0)) ∗
      ((s2.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 (c3 ++ c2)) ∗
      ((s2.sp + 48#64) ↦₃₂ BitVec.zeroExtend 32 (c13 ++ c12)) ∗
      ((s2.sp + 52#64) ↦₃₂ BitVec.zeroExtend 32 (c15 ++ c14)) ∗
      ((s2.sp + 80#64) ↦₆₄ u0) ∗ ((s2.sp + 88#64) ↦₆₄ u1) ∗
      ((s2.sp + 96#64) ↦₃₂ u2) ∗ ((s2.sp + 100#64) ↦₃₂ u3) ∗ ((s2.sp + 104#64) ↦₃₂ u4) ∗
      memRegion (s2.sp + 112#64) 16 ∗ memRegion (s2.sp + 128#64) 16 ∗
      stackFrameAt (s2.sp - BitVec.ofNat 64 720) 1232 ∗ F)
    0x22d830#64 r30 post hpc2 hrun2 hal2 hlr2 (by rw [a0, hsp2]) a1 a2 a3 a4 (by rw [a5, hx1]) (by rw [a6, hx2]) ?_)
  · rw [hsplit]; ac_rfl
  intro sf hpcf hrunf halff hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  rw [← hspf]
  have hsplit' : stackFrameAt sf.sp 1952 =
      (stackFrameAt sf.sp 720 ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 720) 1232) :=
    stackFrameAt_split sf.sp 720 1232
  refine sepWP_of_pre_eq ?_ (vtail hf hx sf P (0x230000#64 + BitVec.ofNat 64 off0) w0 w1 u0 u1 u5
    u2 u3 u4 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30
    (digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] msg m)
    sigF seed htsig c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 m h hp a k fs sl d (off0 + m)
    (Xpk16.finishRef_length _ _ _) hsigF hfs hseed hhp hh hak ha0 ha hk0 hk htb hlb hm hm32 hhd hp0
    hp32 hsl hsl64 hKa hfs32 hd0 hd hXd hsig (by omega)
    (((sf.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (P ↦₆₄ BitVec.ofNat 64 16) ∗
      ((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗ ((P + 20#64) ↦₃₂ BitVec.ofNat 32 d) ∗
      ((P + 24#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ ((P + 28#64) ↦₃₂ BitVec.ofNat 32 a) ∗
      ((P + 32#64) ↦₃₂ BitVec.ofNat 32 k) ∗ (0x123002a#64 ↦ₛ r) ∗
      (0x123001a#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) ∗
      (msgp ↦ₛ msg) ∗ F)
    post hpcf hrunf halff (by rw [c21, a21])
    (by rw [c24, keep_of hk2 24#5 (by decide), hx24])
    (by rw [c23, keep_of hk2 23#5 (by decide), hx23])
    (by rw [c19, keep_of hk2 19#5 (by decide), hx19])
    (by rw [c22, keep_of hk2 22#5 (by decide), hx22])
    (by rw [c25, a25, hx3]) (by rw [c26, a26])
    (cfp.trans (by rw [show Reg.fp = Reg.gpr 29#5 from rfl, keep_of hk2 29#5 (by decide), hx29]))
    (by rw [c20, keep_of hk2 20#5 (by decide), hx20])
    (by rw [c28, a28]) (by rw [c27, a27]) ?_)
  · rw [hsplit', show sf.sp + 56#64 + 8#64 = sf.sp + 64#64 from by bv_omega,
      show sf.sp + 56#64 + 16#64 = sf.sp + 72#64 from by bv_omega]
    simp only [digF, sepConj_assoc]
    ac_rfl
  intro s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv off' o1 o2
  have hs : sf.sp = s.sp := by rw [hspf, hsp2]
  rw [hs]
  exact hnext s' hpc' hrun' (by rw [hsp', hs]) h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29
    (by rw [hv, cv, hk2.2.2]) off' o1 o2

end Harness.Shake.Vfy16

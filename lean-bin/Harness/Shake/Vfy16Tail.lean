/-
`slh_verify_internal::<16>` from `h_msg`'s return (`0x22d830`) to its own return: the digest
split and `fors_pk_from_sig` (`vmid`), then the hypertree, the compare and the epilogue (`vfin`).
-/
import Harness.Shake.Vfy16Mid
import Harness.Shake.Vfy16Fin
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Shake.Vfy16

arm64_proof_prelude

/-- The FORS public key `vmid` leaves at `sp + 0x70`. -/
abbrev nodeF (seed sigF dg : List (BitVec 8)) (h hp a k : Nat) : List (BitVec 8) :=
  Sponge.finishRef
    (Fpk16.rootsSt seed 0#32
      (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
      (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) sigF
      (Fpk16.digits (dg.take ((a * k + 7) / 8)) a k) a k).1
    (Fpk16.rootsSt seed 0#32
      (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
      (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) sigF
      (Fpk16.digits (dg.take ((a * k + 7) / 8)) a k) a k).2 16

/-- The node the hypertree loop leaves. -/
abbrev foldF (seed sigF htsig dg : List (BitVec 8)) (h hp a k d : Nat) : List (BitVec 8) :=
  ((List.range' 0 d).foldl (Ht16.htStep seed htsig hp (560 + 16 * hp))
    (nodeF seed sigF dg h hp a k, treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg,
      leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22d830` to the return. -/
theorem vtail (hf : subroutine_ok Harness.Text.textProg 0x2289d0#64 Fpk16.fpk16Spec)
    (hx : subroutine_ok Harness.Text.textProg 0x228ee4#64 Xpk16.xpk16Spec)
    (s : State) (P dp w0 w1 u0 u1 u5 : BitVec 64) (u2 u3 u4 : BitVec 32)
    (r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 : BitVec 64)
    (dg sigF seed htsig : List (BitVec 8))
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8)
    (m h hp a k fs sl d off1 : Nat)
    (hdl : dg.length = m) (hsigF : sigF.length = fs) (hfs : 16 * (k * (a + 1)) ≤ fs)
    (hseed : seed.length = 16)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha0 : 0 < a) (ha : a < 24)
    (hk0 : 0 < k) (hk : k < 2 ^ 20) (htb : 0 < (h - hp + 7) / 8) (hlb : 0 < (hp + 7) / 8)
    (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 + (hp + 7) / 8 ≤ m) (hm32 : m < 2 ^ 32)
    (hhd : h - hp ≤ 64) (hp0 : 0 < hp) (hp32 : hp ≤ 32) (hsl : fs + 16 ≤ sl) (hsl64 : sl < 2 ^ 64)
    (hKa : k * 2 ^ a ≤ 2 ^ 32) (hfs32 : fs < 2 ^ 32)
    (hd0 : 0 < d) (hd : d < 2 ^ 32) (hXd : d * (560 + 16 * hp) ≤ sl - (fs + 16))
    (hsig : d * (560 + 16 * hp) ≤ htsig.length)
    (hheap : off1 + 24 * k + 48 + 1200 * d ≤ 0x1000000)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d830#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = P) (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 k)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 fs)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 sl)
    (hx26 : s.readReg64 (.gpr 26#5) = 0x123000a#64)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (560 + 16 * hp))
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.zeroExtend 64 (c9 ++ c8))
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 (c11 ++ c10))
    (hnext : ∀ s' : State, s'.pc = r30 → s'.status = .Running → s'.sp = s.sp + 240#64 →
      s'.readReg64 (.gpr 0#5) =
        (if foldF seed sigF htsig dg h hp a k d =
            [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] then 1#64
          else 0#64) →
      s'.readReg64 (.gpr 19#5) = r19 → s'.readReg64 (.gpr 20#5) = r20 →
      s'.readReg64 (.gpr 21#5) = r21 → s'.readReg64 (.gpr 22#5) = r22 →
      s'.readReg64 (.gpr 23#5) = r23 → s'.readReg64 (.gpr 24#5) = r24 →
      s'.readReg64 (.gpr 25#5) = r25 → s'.readReg64 (.gpr 26#5) = r26 →
      s'.readReg64 (.gpr 27#5) = r27 → s'.readReg64 (.gpr 28#5) = r28 →
      s'.readReg64 (.gpr 29#5) = r29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      ∀ off' : Nat, off1 ≤ off' → off' ≤ off1 + 24 * k + 48 + 1200 * d →
      post s' (Saved (s.sp + 240#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
        (s.sp ↦₃₂ BitVec.ofNat 32 (0 + d - 1)) ∗ ((s.sp + 4#64) ↦₃₂ (s.sp + 80#64).extractLsb' 32 32) ∗
        ((s.sp + 112#64) ↦ₛ foldF seed sigF htsig dg h hp a k d) ∗
        memRegion (s.sp + 128#64) 16 ∗ Ht16.Used off1 off' ∗
        Ht16.Inv s.sp 0x123000a#64 (0x123003a#64 + BitVec.ofNat 64 fs) seed htsig ∗
        Halves s.sp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 ∗
        (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((s.sp + 64#64) ↦₆₄ dp) ∗
         ((s.sp + 72#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (dp ↦ₛ dg) ∗ ForsTyp ∗
         At (s.sp + 80#64) 0#32
           (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
           (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) 0#32 0#32 ∗
         (0x123003a#64 ↦ₛ sigF) ∗ F))) :
    SepWP Harness.Text.textProg r30 s
      (Saved (s.sp + 240#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
       ((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((s.sp + 64#64) ↦₆₄ dp) ∗
       ((s.sp + 72#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (dp ↦ₛ dg) ∗
       ((s.sp + 8#64) ↦₆₄ w0) ∗ ((s.sp + 16#64) ↦₆₄ w1) ∗ ForsTyp ∗
       ((s.sp + 80#64) ↦₆₄ u0) ∗ ((s.sp + 88#64) ↦₆₄ u1) ∗ ((s.sp + 96#64) ↦₃₂ u2) ∗
       ((s.sp + 100#64) ↦₃₂ u3) ∗ ((s.sp + 104#64) ↦₃₂ u4) ∗ (s.sp ↦₆₄ u5) ∗
       memRegion (s.sp + 112#64) 16 ∗ memRegion (s.sp + 128#64) 16 ∗
       (0x123003a#64 ↦ₛ sigF) ∗ ((0x123003a#64 + BitVec.ofNat 64 fs) ↦ₛ htsig) ∗
       (0x123000a#64 ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ rc ∗ HeapAt off1 ∗
       ((s.sp + 24#64) ↦₃₂ BitVec.zeroExtend 32 (c5 ++ c4)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (c7 ++ c6)) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.zeroExtend 64 (c1 ++ c0)) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 (c3 ++ c2)) ∗
       ((s.sp + 48#64) ↦₃₂ BitVec.zeroExtend 32 (c13 ++ c12)) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.zeroExtend 32 (c15 ++ c14)) ∗
       stackFrameAt s.sp 1952 ∗ F) post := by
  have hsplit : stackFrameAt s.sp 1952 =
      (stackFrameAt s.sp 1664 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 1664) 288) :=
    stackFrameAt_split s.sp 1664 288
  refine sepWP_of_pre_eq ?_ (vmid hf s P dp w0 w1 u0 u1 u5 u2 u3 u4 dg sigF seed m h hp a k fs sl off1
    hdl hsigF hfs hseed hhp hh hak ha0 ha hk0 hk htb hlb hm hm32 hhd hp32 hsl hsl64 hKa hfs32
    (by omega)
    (Saved (s.sp + 240#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
      memRegion (s.sp + 128#64) 16 ∗ ((0x123003a#64 + BitVec.ofNat 64 fs) ↦ₛ htsig) ∗ TreeTyp ∗
      ((s.sp + 24#64) ↦₃₂ BitVec.zeroExtend 32 (c5 ++ c4)) ∗
      ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (c7 ++ c6)) ∗
      ((s.sp + 32#64) ↦₆₄ BitVec.zeroExtend 64 (c1 ++ c0)) ∗
      ((s.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 (c3 ++ c2)) ∗
      ((s.sp + 48#64) ↦₃₂ BitVec.zeroExtend 32 (c13 ++ c12)) ∗
      ((s.sp + 52#64) ↦₃₂ BitVec.zeroExtend 32 (c15 ++ c14)) ∗
      stackFrameAt (s.sp - BitVec.ofNat 64 1664) 288 ∗ F)
    r30 post hpc hrun hal hx21 hx24 hx23 hx19 hx22 hx25 hx26 ?_)
  · rw [hsplit]; ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 g24 g21 g27 g28 g19 g20 g22 g29 gv offx q1 q2 q3
  have hT : treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide))
  have hL : leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hp32)
  refine sepWP_of_pre_eq ?_ (vfin hx s4 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 (s.sp + 80#64)
    seed htsig (nodeF seed sigF dg h hp a k) hseed (Xpk16.finishRef_length _ _ _)
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    d (560 + 16 * hp) (sl - (fs + 16)) hp
    (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)
    (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg) fs off1 offx
    hd0 hd hXd (by omega) hsig rfl hp0 hp32 hT hL q1 (by omega)
    (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((s.sp + 64#64) ↦₆₄ dp) ∗
     ((s.sp + 72#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (dp ↦ₛ dg) ∗ ForsTyp ∗
     At (s.sp + 80#64) 0#32
       (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
       (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) 0#32 0#32 ∗
     (0x123003a#64 ↦ₛ sigF) ∗ F)
    post hpc4 hrun4 hal4 (by rw [g29, hx29]) (by rw [g22, hx22]) g24 (by rw [g20, hx20]) g27 g21
    (by rw [g19, hx19]) g28 ?_)
  · rw [hsp4, hx28, hx27]
    simp only [Ht16.Inv, Ht16.Used, Halves, nodeF, sepConj_assoc]
    rw [hsplit]
    simp only [sepConj_assoc]
    ac_rfl
  intro s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv off' o1 o2
  rw [hsp4]
  exact hnext s' hpc' hrun' (by rw [hsp', hsp4]) h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29
    (by rw [hv, gv]) off' (by omega) (by omega)

end Harness.Shake.Vfy16

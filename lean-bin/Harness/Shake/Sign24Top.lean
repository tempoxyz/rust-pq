import Harness.Shake.Sign24Contract
import Harness.Shake.Vfy24Ok
import Harness.MemOpsProof
import Harness.Alloc.GrowOne
import Harness.Alloc.DoReserve
import Harness.Alloc.DoReserve1
import Harness.Shake.HMsg24Ok
import Harness.Shake.Thash24Ok
import Harness.Shake.ThashPair24Ok
import Harness.Shake.Fors24Node
import Harness.Shake.Fpk24Ok
import Harness.Shake.Start24Ok
import Harness.Shake.WDig24Ok
import Harness.Shake.Xmss24Node
import Harness.Shake.Xpk24Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc Harness.Sponge.Finish
  Harness.Adrs

namespace Harness.Shake.Sign24

arm64_proof_prelude

open Harness.Shake.Start24

theorem resultEq (p : _root_.Spec.Params) (msg sk addrnd : List (BitVec 8)) :
    Sig24.signB p msg sk addrnd =
      SignResult p ((sk.drop 48).take 24) (sk.take 24) (Sig24.rB msg sk addrnd) (Sig24.digB p msg sk addrnd) := by
  simp only [Sig24.signB, Sig24.sigFB, Sig24.sigHB, Sig24.pkFB, Sig24.dsB, Sig24.tB, Sig24.lB,
    SignResult, assemble, finalBytes, hyper, mPK, List.range_eq_range']

set_option maxRecDepth 64000 in
set_option maxHeartbeats 64000000 in
theorem sign24_okC (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x21f0fc#64 WDig24.wdig24Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22eb08#64 (Xmss24.xmss24Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x22ee88#64 Xpk24.xpk24Spec)
    (hfpk : subroutine_ok Harness.Text.textProg 0x22e134#64 Fpk24.fpk24Spec) (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x22e024#64 (Fors24.fors24Spec z))
    (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (hms : MemsetOk)
    (hHM : subroutine_ok Harness.Text.textProg 0x22dc3c#64 HMsg24.hMsg24Spec) :
    subroutine_ok Harness.Text.textProg 0x22ce3c#64 sign24Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨p, outp, P, pm, msg, sk, addrnd, off⟩ R0 s0 hpc hrun hpre hal
  simp only [sign24Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, _, _, hv, hsk, hrnd, hmsg, bound⟩, hm⟩ := hpre
  have hm0 : 0 < p.m := by
    rw [hv.m_eq]
    have : 0 < p.leafBytes := by
      unfold _root_.Spec.Params.leafBytes
      rw [Vfy16.hdiv p hv]
      have := hv.hp_pos; omega
    omega
  have hoff : off + p.m ≤ 0x1000000 := by have := bound.2; omega
  obtain ⟨S, hS⟩ : ∃ S, S = s0.sp - 976#64 := ⟨_, rfl⟩
  have hfr : stackFrameAt s0.sp 10976 =
      (memRegion S 976 ∗ stackFrameAt S 720 ∗ stackFrameAt (S - BitVec.ofNat 64 720) 9280) := by
    rw [stackFrameAt_split s0.sp 976 10000, stackFrameAt_eq_memRegion s0.sp 976,
      stackFrameAt_split (s0.sp - BitVec.ofNat 64 976) 720 9280, hS]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, ha⟩ := Kg24.len24 (sk.take 24) (by simp; omega)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hc⟩ := Kg24.len24 ((sk.drop 24).take 24) (by simp; omega)
  have hseed : ((sk.drop 48).take 24).length = 24 := by simp; omega
  have hroot : (sk.drop 72).length = 24 := by simp; omega
  have hskm : (0x1244642#64 ↦ₛ sk) =
      (SK48 (a1 ++ a0) (a3 ++ a2) (a5 ++ a4) (a7 ++ a6) (a9 ++ a8) (a11 ++ a10) (a13 ++ a12) (a15 ++ a14) (a17 ++ a16) (a19 ++ a18) (a21 ++ a20) (a23 ++ a22) (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) (c17 ++ c16) (c19 ++ c18) (c21 ++ c20) (c23 ++ c22) ∗
       (0x1244672#64 ↦ₛ (sk.drop 48).take 24) ∗ (0x124468a#64 ↦ₛ sk.drop 72)) := by
    rw [sk_split sk hsk, ha, hc, ← sk_eq, sepConj_assoc]
  rw [hfr, frame_mem S, hskm] at hm
  simp only [memRegion_eight] at hm
  simp (config := { maxSteps := 4000000 }) only [sepExists_sepConj_left, sepExists_sepConj_right,
    satisfies_sepExists] at hm
  obtain ⟨v5, v4, v3, v2, v1, v0, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0, hm⟩ := hm
  refine ⟨_, hm, ?_⟩
  refine sepWP_of_pre_eq ?_ (shead hms hmc hHM s0 S hS
    (a1 ++ a0) (a3 ++ a2) (a5 ++ a4) (a7 ++ a6) (a9 ++ a8) (a11 ++ a10) (a13 ++ a12) (a15 ++ a14) (a17 ++ a16) (a19 ++ a18) (a21 ++ a20) (a23 ++ a22) (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) (c17 ++ c16) (c19 ++ c18) (c21 ++ c20) (c23 ++ c22)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 v0 v1 v2 v3 v4 v5 P pm addrnd ((sk.drop 48).take 24) (sk.drop 72) msg
    p.m off hrnd hseed hroot hmsg hm0 hoff
    (Prep S ∗ (P ↦₆₄ᵣ 24#64) ∗ ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 p.d) ∗ ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 p.hp) ∗
       ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 p.a) ∗ ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 p.k) ∗
       memRegion outp 24 ∗ Tables ∗ Xmss16.TreeTyp ∗ TypS ∗
       stackFrameAt (S - BitVec.ofNat 64 720) 9280)
    (s0.readReg64 .lr) (Done s0 outp (Sig24.signB p msg sk addrnd) R0) hpc hrun hal hx1 hx2 hx3 ?_)
  · rw [hS]
    simp only [Vfy16.PrmR, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    frame_perm
  intro sf pc1 run1 al1 sp1 _ _ g22 g24 g28 gv1
  clear hm
  have fr : InFrame s0 sf := ⟨by rw [sp1,hS]; bv_omega,gv1⟩
  have hR : (Spec.shake256 (prfOf (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) (c17 ++ c16) (c19 ++ c18) (c21 ++ c20) (c23 ++ c22) ++ addrnd ++ msg) 24) = Sig24.rB msg sk addrnd := by
    simp only [Sig24.rB, hc, prfOf, Kg16.gather_hw, List.cons_append, List.nil_append]
  have hD : (sk.drop 72).take 24 = sk.drop 72 := List.take_of_length_le (Nat.le_of_eq hroot)
  rw [← sp1, hR, resultEq]
  refine sepWP_of_pre_eq ?_ (digest hdr hmc hs hth hwd hxn hxpk hfpk hfn hgo s0 sf outp P
    (0x244638#64 + BitVec.ofNat 64 off) ((sk.drop 48).take 24) (sk.take 24) (Sig24.rB msg sk addrnd)
    (Sig24.digB p msg sk addrnd) hseed (by simp; omega)
    (by simp only [Sig24.rB, Spec.shake256_length]) p (off+p.m) hv
    (Xpk16.finishRef_length _ _ _) bound
    (((sf.sp + 136#64) ↦ₛ prfOf (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) (c17 ++ c16) (c19 ++ c18) (c21 ++ c20) (c23 ++ c22)) ∗
      SK48 (a1 ++ a0) (a3 ++ a2) (a5 ++ a4) (a7 ++ a6) (a9 ++ a8) (a11 ++ a10) (a13 ++ a12) (a15 ++ a14) (a17 ++ a16) (a19 ++ a18) (a21 ++ a20) (a23 ++ a22) (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) (c17 ++ c16) (c19 ++ c18) (c21 ++ c20) (c23 ++ c22) ∗
      ((sf.sp + 184#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
      (0x12446a2#64 ↦ₛ addrnd) ∗ (0x124468a#64 ↦ₛ sk.drop 72) ∗ (pm ↦ₛ msg) ∗
      memRegion (sf.sp + 8#64) 16 ∗ memRegion (sf.sp + 436#64) 4)
    R0 pc1 run1 fr al1 g22 (g24.trans hx0) g28)
  rw [SignWide.stackSplit sf.sp 10000 720 (by decide) (by decide), ha, asWords]
  simp only [Prep, DecIn, Flex, TailPad, Sig24.digB, hD, SavedAt, Vfy16.PrmR, HMsg24.HeapAt, HeapAt,
    BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split' (b := sf.sp + 440#64) (N := 208) (n := 32) (k := 176) (b' := sf.sp + 472#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sf.sp + 648#64) (N := 208) (n := 24) (k := 184) (b' := sf.sp + 672#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sf.sp + 672#64) (N := 184) (n := 8) (k := 176) (b' := sf.sp + 680#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

theorem sign24_ok : subroutine_ok Harness.Text.textProg 0x22ce3c#64 sign24Spec :=
  let hms := Harness.MemOpsProof.memset_ok
  let hmc := Harness.MemOpsProof.memcpy_ok
  let hgo := go_ok hmc
  let st := Start24.start24_ok hms hmc
  let th := Thash24.thash24_ok hms hmc
  sign24_okC (dr1_ok hmc) hmc st th (WDig24.wdig24_ok hgo (dr_ok hmc))
    (Xmss24.xmss24_ok hms hmc)
    (Xpk24.xpk24_ok hgo (dr_ok hmc) st (ThashPair24.thashPair24_ok hms hmc) hmc)
    (Fpk24.fpk24_ok hgo st th hmc) (Fors24.fors24_ok hms hmc) hgo hms (HMsg24.hMsg24_ok hms hmc)

theorem sign24_ok_at (p : _root_.Spec.Params)
    (hsig : ∀ msg sk addrnd,
      _root_.Spec.slhSignInternal p msg sk addrnd = Sig24.signB p msg sk addrnd) :
    subroutine_ok Harness.Text.textProg 0x22ce3c#64 (sign24SpecAt p) :=
  subroutine_ok_refine sign24_ok (fun ⟨outp, P, pm, msg, sk, addrnd, off⟩ R s0 hp =>
    ⟨(p, outp, P, pm, msg, sk, addrnd, off), hp, fun sf hq => by
      show sf.mem ⊨ OutSig outp s0.sp (_root_.Spec.slhSignInternal p msg sk addrnd) ∗ R
      rw [hsig]; exact hq⟩)

theorem sign24_ok_192s :
    subroutine_ok Harness.Text.textProg 0x22ce3c#64 (sign24SpecAt _root_.Spec.shake_192s) :=
  sign24_ok_at _ (Sig24.sign24_eq_spec _ rfl rfl Vfy24.shake_192s_valid)

theorem sign24_ok_192f :
    subroutine_ok Harness.Text.textProg 0x22ce3c#64 (sign24SpecAt _root_.Spec.shake_192f) :=
  sign24_ok_at _ (Sig24.sign24_eq_spec _ rfl rfl Vfy24.shake_192f_valid)


end Harness.Shake.Sign24

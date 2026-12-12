import Harness.Shake.Sign32Contract
import Harness.Shake.Vfy32Ok
import Harness.MemOpsProof
import Harness.Alloc.GrowOne
import Harness.Alloc.DoReserve
import Harness.Alloc.DoReserve1
import Harness.Shake.HMsg32Ok
import Harness.Shake.Thash32Ok
import Harness.Shake.ThashPair32Ok
import Harness.Shake.Fors32Node
import Harness.Shake.Fpk32Ok
import Harness.Shake.Start32Ok
import Harness.Shake.WDig32Ok
import Harness.Shake.Xmss32Node
import Harness.Shake.Xpk32Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc Harness.Sponge.Finish
  Harness.Adrs

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.Start32

theorem resultEq (p : _root_.Spec.Params) (msg sk addrnd : List (BitVec 8)) :
    Sig32.signB p msg sk addrnd =
      SignResult p ((sk.drop 64).take 32) (sk.take 32) (Sig32.rB msg sk addrnd) (Sig32.digB p msg sk addrnd) := by
  simp only [Sig32.signB, Sig32.sigFB, Sig32.sigHB, Sig32.pkFB, Sig32.dsB, Sig32.tB, Sig32.lB,
    SignResult, assemble, finalBytes, hyper, mPK, List.range_eq_range']

set_option maxRecDepth 64000 in
set_option maxHeartbeats 64000000 in
theorem sign32_okC (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x22600c#64 WDig32.wdig32Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x231414#64 (Xmss32.xmss32Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x231500#64 Xpk32.xpk32Spec)
    (hfpk : subroutine_ok Harness.Text.textProg 0x230a14#64 Fpk32.fpk32Spec) (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x230904#64 (Fors32.fors32Spec z))
    (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (hms : MemsetOk)
    (hHM : subroutine_ok Harness.Text.textProg 0x23051c#64 HMsg32.hMsg32Spec) :
    subroutine_ok Harness.Text.textProg 0x22f670#64 sign32Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨p, outp, P, pm, msg, sk, addrnd, off⟩ R0 s0 hpc hrun hpre hal
  simp only [sign32Spec] at hpre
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
  obtain ⟨S, hS⟩ : ∃ S, S = s0.sp - 1056#64 := ⟨_, rfl⟩
  have hfr : stackFrameAt s0.sp 11056 =
      (memRegion S 1056 ∗ stackFrameAt S 720 ∗ stackFrameAt (S - BitVec.ofNat 64 720) 9280) := by
    rw [stackFrameAt_split s0.sp 1056 10000, stackFrameAt_eq_memRegion s0.sp 1056,
      stackFrameAt_split (s0.sp - BitVec.ofNat 64 1056) 720 9280, hS]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, ha⟩ := Kg32.len32 (sk.take 32) (by simp; omega)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, hc⟩ := Kg32.len32 ((sk.drop 32).take 32) (by simp; omega)
  have hseed : ((sk.drop 64).take 32).length = 32 := by simp; omega
  have hroot : (sk.drop 96).length = 32 := by simp; omega
  have hskm : (0x1244642#64 ↦ₛ sk) =
      (SK64 (a1 ++ a0) (a3 ++ a2) (a5 ++ a4) (a7 ++ a6) (a9 ++ a8) (a11 ++ a10) (a13 ++ a12) (a15 ++ a14) (a17 ++ a16) (a19 ++ a18) (a21 ++ a20) (a23 ++ a22) (a25 ++ a24) (a27 ++ a26) (a29 ++ a28) (a31 ++ a30) (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) (c17 ++ c16) (c19 ++ c18) (c21 ++ c20) (c23 ++ c22) (c25 ++ c24) (c27 ++ c26) (c29 ++ c28) (c31 ++ c30) ∗
       (0x1244682#64 ↦ₛ (sk.drop 64).take 32) ∗ (0x12446a2#64 ↦ₛ sk.drop 96)) := by
    rw [sk_split sk hsk, ha, hc, ← sk_eq, sepConj_assoc]
  rw [hfr, frame_mem S, hskm] at hm
  simp only [memRegion_eight] at hm
  simp (config := { maxSteps := 4000000 }) only [sepExists_sepConj_left, sepExists_sepConj_right,
    satisfies_sepExists] at hm
  obtain ⟨v7, v6, v5, v4, v3, v2, v1, v0, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0, hm⟩ := hm
  refine ⟨_, hm, ?_⟩
  refine sepWP_of_pre_eq ?_ (shead hms hmc hHM s0 S hS
    (a1 ++ a0) (a3 ++ a2) (a5 ++ a4) (a7 ++ a6) (a9 ++ a8) (a11 ++ a10) (a13 ++ a12) (a15 ++ a14) (a17 ++ a16) (a19 ++ a18) (a21 ++ a20) (a23 ++ a22) (a25 ++ a24) (a27 ++ a26) (a29 ++ a28) (a31 ++ a30) (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) (c17 ++ c16) (c19 ++ c18) (c21 ++ c20) (c23 ++ c22) (c25 ++ c24) (c27 ++ c26) (c29 ++ c28) (c31 ++ c30)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 v0 v1 v2 v3 v4 v5 v6 v7 P pm addrnd ((sk.drop 64).take 32) (sk.drop 96) msg
    p.m off hrnd hseed hroot hmsg hm0 hoff
    (Prep S ∗ (P ↦₆₄ᵣ 32#64) ∗ ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 p.d) ∗ ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 p.hp) ∗
       ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 p.a) ∗ ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 p.k) ∗
       memRegion outp 24 ∗ Tables ∗ Xmss16.TreeTyp ∗ TypS ∗
       stackFrameAt (S - BitVec.ofNat 64 720) 9280)
    (s0.readReg64 .lr) (Done s0 outp (Sig32.signB p msg sk addrnd) R0) hpc hrun hal hx1 hx2 hx3 ?_)
  · rw [hS]
    simp only [Vfy16.PrmR, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    frame_perm
  intro sf pc1 run1 al1 sp1 _ _ g22 g24 g28 gv1
  clear hm
  have fr : InFrame s0 sf := ⟨by rw [sp1,hS]; bv_omega,gv1⟩
  have hR : (Spec.shake256 (prfOf (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) (c17 ++ c16) (c19 ++ c18) (c21 ++ c20) (c23 ++ c22) (c25 ++ c24) (c27 ++ c26) (c29 ++ c28) (c31 ++ c30) ++ addrnd ++ msg) 32) = Sig32.rB msg sk addrnd := by
    simp only [Sig32.rB, hc, prfOf, Kg16.gather_hw, List.cons_append, List.nil_append]
  have hD : (sk.drop 96).take 32 = sk.drop 96 := List.take_of_length_le (Nat.le_of_eq hroot)
  rw [← sp1, hR, resultEq]
  refine sepWP_of_pre_eq ?_ (digest hdr hmc hs hth hwd hxn hxpk hfpk hfn hgo s0 sf outp P
    (0x244638#64 + BitVec.ofNat 64 off) ((sk.drop 64).take 32) (sk.take 32) (Sig32.rB msg sk addrnd)
    (Sig32.digB p msg sk addrnd) hseed (by simp; omega)
    (by simp only [Sig32.rB, Spec.shake256_length]) p (off+p.m) hv
    (Xpk16.finishRef_length _ _ _) bound
    (((sf.sp + 160#64) ↦ₛ prfOf (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) (c17 ++ c16) (c19 ++ c18) (c21 ++ c20) (c23 ++ c22) (c25 ++ c24) (c27 ++ c26) (c29 ++ c28) (c31 ++ c30)) ∗
      SK64 (a1 ++ a0) (a3 ++ a2) (a5 ++ a4) (a7 ++ a6) (a9 ++ a8) (a11 ++ a10) (a13 ++ a12) (a15 ++ a14) (a17 ++ a16) (a19 ++ a18) (a21 ++ a20) (a23 ++ a22) (a25 ++ a24) (a27 ++ a26) (a29 ++ a28) (a31 ++ a30) (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) (c17 ++ c16) (c19 ++ c18) (c21 ++ c20) (c23 ++ c22) (c25 ++ c24) (c27 ++ c26) (c29 ++ c28) (c31 ++ c30) ∗
      ((sf.sp + 224#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
      (0x12446c2#64 ↦ₛ addrnd) ∗ (0x12446a2#64 ↦ₛ sk.drop 96) ∗ (pm ↦ₛ msg) ∗
      memRegion (sf.sp + 8#64) 16 ∗ memRegion (sf.sp + 508#64) 4)
    R0 pc1 run1 fr al1 g22 (g24.trans hx0) g28)
  rw [SignWide.stackSplit sf.sp 10000 720 (by decide) (by decide), ha, asWords]
  simp only [Prep, DecIn, Flex, TailPad, Sig32.digB, hD, SavedAt, Vfy16.PrmR, HMsg32.HeapAt, HeapAt,
    BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split' (b := sf.sp + 512#64) (N := 208) (n := 32) (k := 176) (b' := sf.sp + 544#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sf.sp + 720#64) (N := 208) (n := 24) (k := 184) (b' := sf.sp + 744#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sf.sp + 744#64) (N := 184) (n := 8) (k := 176) (b' := sf.sp + 752#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

theorem sign32_ok : subroutine_ok Harness.Text.textProg 0x22f670#64 sign32Spec :=
  let hms := Harness.MemOpsProof.memset_ok
  let hmc := Harness.MemOpsProof.memcpy_ok
  let hgo := go_ok hmc
  let st := Start32.start32_ok hms hmc
  let th := Thash32.thash32_ok hms hmc
  sign32_okC (dr1_ok hmc) hmc st th (WDig32.wdig32_ok hgo (dr_ok hmc))
    (Xmss32.xmss32_ok hms hmc)
    (Xpk32.xpk32_ok hgo (dr_ok hmc) st (ThashPair32.thashPair32_ok hms hmc) hmc)
    (Fpk32.fpk32_ok hgo st th hmc) (Fors32.fors32_ok hms hmc) hgo hms (HMsg32.hMsg32_ok hms hmc)

theorem sign32_ok_at (p : _root_.Spec.Params)
    (hsig : ∀ msg sk addrnd,
      _root_.Spec.slhSignInternal p msg sk addrnd = Sig32.signB p msg sk addrnd) :
    subroutine_ok Harness.Text.textProg 0x22f670#64 (sign32SpecAt p) :=
  subroutine_ok_refine sign32_ok (fun ⟨outp, P, pm, msg, sk, addrnd, off⟩ R s0 hp =>
    ⟨(p, outp, P, pm, msg, sk, addrnd, off), hp, fun sf hq => by
      show sf.mem ⊨ OutSig outp s0.sp (_root_.Spec.slhSignInternal p msg sk addrnd) ∗ R
      rw [hsig]; exact hq⟩)

theorem sign32_ok_256s :
    subroutine_ok Harness.Text.textProg 0x22f670#64 (sign32SpecAt _root_.Spec.shake_256s) :=
  sign32_ok_at _ (Sig32.sign32_eq_spec _ rfl rfl Vfy32.shake_256s_valid)

theorem sign32_ok_256f :
    subroutine_ok Harness.Text.textProg 0x22f670#64 (sign32SpecAt _root_.Spec.shake_256f) :=
  sign32_ok_at _ (Sig32.sign32_eq_spec _ rfl rfl Vfy32.shake_256f_valid)


end Harness.Shake.Sign32

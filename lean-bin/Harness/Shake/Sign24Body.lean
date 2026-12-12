/- From the FORS digit loop to a complete serialized SLH-DSA signature. -/
import Harness.Shake.Sign24Forest
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start24

namespace Harness.Shake.Sign24

arm64_proof_prelude

open Harness.Shake.SignWide

abbrev assemble (seed sk R mdBytes : List (BitVec 8)) (t leaf hp d a k : Nat) :=
  let fs := Sig24.forsSigL seed sk 0#32 (BitVec.ofNat 64 t) (BitVec.ofNat 32 leaf) a (Fpk16.digits mdBytes a k) k
  finalBytes seed sk R fs (mPK seed t leaf fs mdBytes a k) t leaf hp d

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 48000 in
theorem body (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x21f0fc#64 WDig24.wdig24Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22eb08#64 (Xmss24.xmss24Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x22ee88#64 Xpk24.xpk24Spec)
    (hfpk : subroutine_ok Harness.Text.textProg 0x22e134#64 Fpk24.fpk24Spec) (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x22e024#64 (Fors24.fors24Spec z))
    (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (s0 s : State) (outp sp0 P md : BitVec 64)
    (seed sk R mdBytes : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (hR : R.length = 24) (t leaf hp d m h a k off : Nat) (ht : t < 2^64) (hf : leaf < 2^32)
    (hh : 0 < hp) (hh9 : hp ≤ 9) (hd : 0 < d) (hd32 : d < 2^32)
    (ha0 : 0 < a) (ha : a < 24) (hk0 : 0 < k) (hk : k < 2 ^ 20)
    (hL : (a*k+7)/8 ≤ mdBytes.length) (hbl : mdBytes.length < 2^32) (hka : k * 2^a ≤ 2^32)
    (hsize : 24 + k * (24 + 24*a) + d * xl hp < 65536)
    (hfit : off + 48*k + 400 + 7 * (k * (24 + 24*a)) + htCost hp d + d*xl hp ≤ 0x1000000)
    (u v a0 a1 a2 a3 a4 a6 : BitVec 64) (a5 : BitVec 32)
    (F R0 : SepProp) (pc : s.pc = 0x22d4c0#64) (run : s.status = .Running) (frame : InFrame s0 s)
    (al : s.spAligned = true) (h20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 leaf)
    (h22 : s.readReg64 (.gpr 22#5) = ~~~(BitVec.ofNat 64 (2^hp-1)))
    (h24 : s.readReg64 (.gpr 24#5) = outp)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k)
    (h26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 mdBytes.length)
    (h28 : s.readReg64 (.gpr 28#5) = md) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s
      (((s.sp + 40#64) ↦₆₄ u) ∗ ((s.sp + 56#64) ↦₆₄ v) ∗
       ((s.sp + 648#64) ↦₆₄ 0#64) ∗ ((s.sp + 656#64) ↦₆₄ 4#64) ∗ ((s.sp + 664#64) ↦₆₄ 0#64) ∗
       HeapAt off ∗ (md ↦ₛ mdBytes) ∗
       Xmss16.Cells (s.sp + 440#64) (BitVec.ofNat 64 t) 0#32 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗
       ((s.sp + 856#64) ↦₆₄ a0) ∗ ((s.sp + 864#64) ↦₆₄ a1) ∗ ((s.sp + 872#64) ↦₆₄ a2) ∗
       ((s.sp + 48#64) ↦₆₄ a3) ∗ ((s.sp + 80#64) ↦₆₄ a4) ∗ ((s.sp + 104#64) ↦₃₂ a5) ∗
       ((s.sp + 88#64) ↦₆₄ a6) ∗ memRegion (s.sp + 672#64) 8 ∗
       ((s.sp + 72#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion (s.sp + 408#64) 24 ∗ ((s.sp + 240#64) ↦ₛ seed) ∗ ((s.sp + 112#64) ↦ₛ sk) ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 5968 ∗ (s.sp ↦₆₄ sp0) ∗ memRegion (s.sp + 264#64) 24 ∗ At (s.sp + 208#64) 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗
       memRegion (s.sp + 288#64) 24 ∗ memRegion (s.sp + 312#64) 24 ∗
       ((s.sp + 64#64) ↦₆₄ P) ∗ Vfy16.PrmR P 24 m h d hp a k ∗
       ((s.sp + 96#64) ↦₆₄ BitVec.ofNat 64 t) ∗ Xmss16.TreeTyp ∗ SavedAt s0 ∗ memRegion outp 24 ∗
       ((s.sp + 160#64) ↦ₛ R) ∗ Spare s.sp ∗ stackFrameAt (s.sp - BitVec.ofNat 64 5968) (10000-5968) ∗ F) (Done s0 outp (assemble seed sk R mdBytes t leaf hp d a k) R0) := by
  obtain _ | a := a
  · omega
  obtain _ | k := k
  · omega
  refine forest hgo hdr hmc hth hfn seed sk hseed hsk md mdBytes a k off ha hbl hk hL hka
    (by omega) s (BitVec.ofNat 64 t) u v 0#64 a0 a1 a2 a3 a4 a6 (BitVec.ofNat 64 hp)
    outp (BitVec.ofNat 64 leaf) (~~~(BitVec.ofNat 64 (2^hp-1))) 0#32 3#32 (BitVec.ofNat 32 leaf)
    0#32 0#32 a5 _ _ _ pc run al h20 h22 h24 h25 h26 h27 h28 ?_
  intro sf cap fp dp off0 off' J _ ho hv pcf runf alf spf r20 r21 r22 r23 r24 keep
  let fs := Sig24.forsSigL seed sk 0#32 (BitVec.ofNat 64 t) (BitVec.ofNat 32 leaf) (a+1) (Fpk16.digits mdBytes (a+1) (k+1)) (k+1)
  have hl : fs.length = (k+1) * (24 + 24 * (a+1)) := by
    unfold fs
    rw [← forsSigF0, forsSigF_length]
  have hmul : (k+1) * (24 + 24 * (a+1)) = 24 * ((k+1) * (a+1+1)) := by
    rw [Nat.mul_left_comm 24]
    congr 1
    omega
  have pos : 1 ≤ (k+1) * (a+1+1) := Nat.mul_pos (by omega) (by omega)
  have hcap := hv.2.2.2.1
  have hbound := hv.2.2.2.2.2.1
  refine SepWP.weaken_pre ?_ (bridge hdr hmc hs hth hwd hxn hxpk hfpk s0 sf outp fp sp0 P md seed sk R fs
    hseed hsk hR (by omega) t leaf hp d off' ht hf hh hh9 hd hd32 (by omega)
    mdBytes m h (a+1) (k+1) ha0 ha hk0 hk hL hbl hka (by omega) (by omega)
    (Waste fp cap off0 off' fs ∗ J ∗ F) R0 pcf runf (frame.step spf keep.2.2) alf
    r20 r21 r22 (by rw [hl,r23]) r24
    (by rw [keep.1 25#5 (by decide), h25])
    (by rw [keep.1 26#5 (by decide), h26])
    (by rw [keep.1 27#5 (by decide), h27])
    (by rw [keep.1 28#5 (by decide), h28]))
  rw [spf, stackSplit s.sp 10000 5968 (by decide) (by decide), forsSigF0]
  refine Entails.trans (Entails.of_eq ?_) (Entails.trans
    (sepConj_mono_left (Q := ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
      ((s.sp + 240#64) ↦ₛ seed) ∗ ((s.sp + 112#64) ↦ₛ sk) ∗
      J ∗ Tables ∗ rc ∗ stackFrameAt s.sp 5968 ∗ ((s.sp + 48#64) ↦₆₄ outp) ∗ (md ↦ₛ mdBytes) ∗
      (s.sp ↦₆₄ sp0) ∗ memRegion (s.sp + 264#64) 24 ∗ At (s.sp + 208#64) 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗
       memRegion (s.sp + 288#64) 24 ∗ memRegion (s.sp + 312#64) 24 ∗
       ((s.sp + 64#64) ↦₆₄ P) ∗ Vfy16.PrmR P 24 m h d hp (a+1) (k+1) ∗
       ((s.sp + 96#64) ↦₆₄ BitVec.ofNat 64 t) ∗ Xmss16.TreeTyp ∗ SavedAt s0 ∗ memRegion outp 24 ∗
       ((s.sp + 160#64) ↦ₛ R) ∗ stackFrameAt (s.sp - BitVec.ofNat 64 5968) (10000-5968) ∗ F)
      (recycle s.sp t leaf hp dp fp cap off0 off' fs))
    (Entails.of_eq ?_))
  · rw [Used,hl]
    simp only [fs, Fpk16.digits]
    frame_perm
  · unfold Pending
    frame_perm

end Harness.Shake.Sign24

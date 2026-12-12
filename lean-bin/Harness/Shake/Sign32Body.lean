/- From the FORS digit loop to a complete serialized SLH-DSA signature. -/
import Harness.Shake.Sign32Forest
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.SignWide

abbrev assemble (seed sk R mdBytes : List (BitVec 8)) (t leaf hp d a k : Nat) :=
  let fs := Sig32.forsSigL seed sk 0#32 (BitVec.ofNat 64 t) (BitVec.ofNat 32 leaf) a (Fpk16.digits mdBytes a k) k
  finalBytes seed sk R fs (mPK seed t leaf fs mdBytes a k) t leaf hp d

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 48000 in
theorem body (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x22600c#64 WDig32.wdig32Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x231414#64 (Xmss32.xmss32Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x231500#64 Xpk32.xpk32Spec)
    (hfpk : subroutine_ok Harness.Text.textProg 0x230a14#64 Fpk32.fpk32Spec) (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x230904#64 (Fors32.fors32Spec z))
    (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (s0 s : State) (outp sp0 P md : BitVec 64)
    (seed sk R mdBytes : List (BitVec 8)) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (hR : R.length = 32) (t leaf hp d m h a k off : Nat) (ht : t < 2^64) (hf : leaf < 2^32)
    (hh : 0 < hp) (hh9 : hp ≤ 9) (hd : 0 < d) (hd32 : d < 2^32)
    (ha0 : 0 < a) (ha : a < 24) (hk0 : 0 < k) (hk : k < 2 ^ 20)
    (hL : (a*k+7)/8 ≤ mdBytes.length) (hbl : mdBytes.length < 2^32) (hka : k * 2^a ≤ 2^32)
    (hsize : 32 + k * (32 + 32*a) + d * xl hp < 65536)
    (hfit : off + 48*k + 400 + 7 * (k * (32 + 32*a)) + htCost hp d + d*xl hp ≤ 0x1000000)
    (u v a0 a1 a2 a3 a4 a6 : BitVec 64) (a5 : BitVec 32)
    (F R0 : SepProp) (pc : s.pc = 0x22fdac#64) (run : s.status = .Running) (frame : InFrame s0 s)
    (al : s.spAligned = true) (h20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 leaf)
    (h21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 hp)
    (h24 : s.readReg64 (.gpr 24#5) = outp)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k)
    (h26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 mdBytes.length)
    (h28 : s.readReg64 (.gpr 28#5) = md) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s
      (((s.sp + 80#64) ↦₆₄ u) ∗ ((s.sp + 64#64) ↦₆₄ v) ∗
       ((s.sp + 720#64) ↦₆₄ 0#64) ∗ ((s.sp + 728#64) ↦₆₄ 4#64) ∗ ((s.sp + 736#64) ↦₆₄ 0#64) ∗
       HeapAt off ∗ (md ↦ₛ mdBytes) ∗
       Xmss16.Cells (s.sp + 928#64) (BitVec.ofNat 64 t) 0#32 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗
       ((s.sp + 480#64) ↦₆₄ a0) ∗ ((s.sp + 488#64) ↦₆₄ a1) ∗ ((s.sp + 496#64) ↦₆₄ a2) ∗
       ((s.sp + 56#64) ↦₆₄ a3) ∗ ((s.sp + 96#64) ↦₆₄ a4) ∗ ((s.sp + 120#64) ↦₃₂ a5) ∗
       ((s.sp + 104#64) ↦₆₄ a6) ∗ memRegion (s.sp + 744#64) 8 ∗
       ((s.sp + 72#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       memRegion (s.sp + 512#64) 32 ∗ ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 128#64) ↦ₛ sk) ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 5968 ∗ (s.sp ↦₆₄ sp0) ∗ memRegion (s.sp + 312#64) 32 ∗ At (s.sp + 248#64) 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗
       memRegion (s.sp + 344#64) 24 ∗ memRegion (s.sp + 368#64) 32 ∗
       ((s.sp + 88#64) ↦₆₄ P) ∗ Vfy16.PrmR P 32 m h d hp a k ∗
       ((s.sp + 112#64) ↦₆₄ BitVec.ofNat 64 t) ∗ Xmss16.TreeTyp ∗ SavedAt s0 ∗ memRegion outp 24 ∗
       ((s.sp + 192#64) ↦ₛ R) ∗ Spare s.sp ∗ stackFrameAt (s.sp - BitVec.ofNat 64 5968) (10000-5968) ∗ F) (Done s0 outp (assemble seed sk R mdBytes t leaf hp d a k) R0) := by
  obtain _ | a := a
  · omega
  obtain _ | k := k
  · omega
  refine forest hgo hdr hmc hth hfn seed sk hseed hsk md mdBytes a k off ha hbl hk hL hka
    (by omega) s (BitVec.ofNat 64 t) u v 0#64 a0 a1 a2 a3 a4 a6 (BitVec.ofNat 64 hp)
    outp (BitVec.ofNat 64 leaf) (~~~(BitVec.ofNat 64 (2^hp-1))) 0#32 3#32 (BitVec.ofNat 32 leaf)
    0#32 0#32 a5 _ _ _ pc run al h20 h21 h24 h25 h26 h27 h28 ?_
  intro sf cap fp dp off0 off' J _ ho hv pcf runf alf spf r20 r21  r23 r24 keep
  let fs := Sig32.forsSigL seed sk 0#32 (BitVec.ofNat 64 t) (BitVec.ofNat 32 leaf) (a+1) (Fpk16.digits mdBytes (a+1) (k+1)) (k+1)
  have hl : fs.length = (k+1) * (32 + 32 * (a+1)) := by
    unfold fs
    rw [← forsSigF0, forsSigF_length]
  have hmul : (k+1) * (32 + 32 * (a+1)) = 32 * ((k+1) * (a+1+1)) := by
    rw [Nat.mul_left_comm 32]
    congr 1
    omega
  have pos : 1 ≤ (k+1) * (a+1+1) := Nat.mul_pos (by omega) (by omega)
  have hcap := hv.2.2.2.1
  have hbound := hv.2.2.2.2.2.1
  refine SepWP.weaken_pre ?_ (bridge hdr hmc hs hth hwd hxn hxpk hfpk s0 sf outp fp sp0 P md seed sk R fs
    hseed hsk hR (by omega) t leaf hp d off' ht hf hh hh9 hd hd32 (by omega)
    mdBytes m h (a+1) (k+1) ha0 ha hk0 hk hL hbl hka (by omega) (by omega)
    (Waste fp cap off0 off' fs ∗ J ∗ F) R0 pcf runf (frame.step spf keep.2.2) alf
    r20 r21  (by rw [hl,r23]) r24
    (by rw [keep.1 25#5 (by decide), h25])
    (by rw [keep.1 26#5 (by decide), h26])
    (by rw [keep.1 27#5 (by decide), h27])
    (by rw [keep.1 28#5 (by decide), h28]))
  rw [spf, stackSplit s.sp 10000 5968 (by decide) (by decide), forsSigF0]
  refine Entails.trans (Entails.of_eq ?_) (Entails.trans
    (sepConj_mono_left (Q := ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
      ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 128#64) ↦ₛ sk) ∗
      J ∗ Tables ∗ rc ∗ stackFrameAt s.sp 5968 ∗ ((s.sp + 56#64) ↦₆₄ outp) ∗ (md ↦ₛ mdBytes) ∗
      (s.sp ↦₆₄ sp0) ∗ memRegion (s.sp + 312#64) 32 ∗ At (s.sp + 248#64) 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗
       memRegion (s.sp + 344#64) 24 ∗ memRegion (s.sp + 368#64) 32 ∗
       ((s.sp + 88#64) ↦₆₄ P) ∗ Vfy16.PrmR P 32 m h d hp (a+1) (k+1) ∗
       ((s.sp + 112#64) ↦₆₄ BitVec.ofNat 64 t) ∗ Xmss16.TreeTyp ∗ SavedAt s0 ∗ memRegion outp 24 ∗
       ((s.sp + 192#64) ↦ₛ R) ∗ stackFrameAt (s.sp - BitVec.ofNat 64 5968) (10000-5968) ∗ F)
      (recycle s.sp t leaf hp dp fp cap off0 off' fs))
    (Entails.of_eq ?_))
  · rw [Used,hl]
    simp only [fs, Fpk16.digits]
    frame_perm
  · unfold Pending
    frame_perm

end Harness.Shake.Sign32

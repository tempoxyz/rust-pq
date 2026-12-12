/- Entry to the signing loops after message digest decoding. -/
import Harness.Shake.Sign24Body
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start24

namespace Harness.Shake.Sign24

arm64_proof_prelude

open Harness.Shake.SignWide

def Fresh (sp : BitVec 64) : SepProp :=
  memRegion sp 8 ∗ memRegion (sp + 40#64) 8 ∗
  memRegion (sp + 56#64) 8 ∗
  memRegion (sp + 856#64) 8 ∗
  memRegion (sp + 864#64) 8 ∗
  memRegion (sp + 872#64) 8 ∗
  memRegion (sp + 48#64) 8 ∗
  memRegion (sp + 80#64) 8 ∗
  memRegion (sp + 88#64) 8 ∗ memRegion (sp + 104#64) 4 ∗
  memRegion (sp + 264#64) 24 ∗ memRegion (sp + 288#64) 24 ∗ memRegion (sp + 312#64) 24 ∗
  Spare sp

def TailPad (sp : BitVec 64) := memRegion (sp + 672#64) 8

set_option maxRecDepth 32000 in
set_option maxHeartbeats 40000000 in
theorem ready (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x21f0fc#64 WDig24.wdig24Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22eb08#64 (Xmss24.xmss24Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x22ee88#64 Xpk24.xpk24Spec)
    (hfpk : subroutine_ok Harness.Text.textProg 0x22e134#64 Fpk24.fpk24Spec) (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x22e024#64 (Fors24.fors24Spec z))
    (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (s0 s : State) (outp P md : BitVec 64)
    (seed sk R mdBytes : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (hR : R.length = 24) (t leaf hp d m h a k off : Nat) (ht : t < 2^64) (hf : leaf < 2^32)
    (hh : 0 < hp) (hh9 : hp ≤ 9) (hd : 0 < d) (hd32 : d < 2^32)
    (ha0 : 0 < a) (ha : a < 24) (hk0 : 0 < k) (hk : k < 2 ^ 20)
    (hL : (a*k+7)/8 ≤ mdBytes.length) (hbl : mdBytes.length < 2^32) (hka : k * 2^a ≤ 2^32)
    (hsize : 24 + k * (24 + 24*a) + d * xl hp < 65536)
    (hfit : off + 48*k + 400 + 7 * (k * (24 + 24*a)) + htCost hp d + d*xl hp ≤ 0x1000000)
    (F R0 : SepProp) (pc : s.pc = 0x22d4c0#64) (run : s.status = .Running) (frame : InFrame s0 s)
    (al : s.spAligned = true) (h20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 leaf)
    (h22 : s.readReg64 (.gpr 22#5) = ~~~(BitVec.ofNat 64 (2^hp-1)))
    (h24 : s.readReg64 (.gpr 24#5) = outp)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k)
    (h26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 mdBytes.length)
    (h28 : s.readReg64 (.gpr 28#5) = md) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s
      (Fresh s.sp ∗ ((s.sp + 72#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((s.sp + 96#64) ↦₆₄ BitVec.ofNat 64 t) ∗
       At (s.sp + 208#64) 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗ ((s.sp + 240#64) ↦ₛ seed) ∗
       At (s.sp + 440#64) 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗ ((s.sp + 648#64) ↦₆₄ 0#64) ∗ ((s.sp + 656#64) ↦₆₄ 4#64) ∗ ((s.sp + 664#64) ↦₆₄ 0#64) ∗
       TailPad s.sp ∗ memRegion (s.sp + 408#64) 24 ∗
       ((s.sp + 112#64) ↦ₛ sk) ∗ ((s.sp + 64#64) ↦₆₄ P) ∗ Vfy16.PrmR P 24 m h d hp a k ∗
       SavedAt s0 ∗ memRegion outp 24 ∗ ((s.sp + 160#64) ↦ₛ R) ∗
       (md ↦ₛ mdBytes) ∗ Tables ∗ rc ∗ Xmss16.TreeTyp ∗ HeapAt off ∗ stackFrameAt s.sp 10000 ∗ F) (Done s0 outp (assemble seed sk R mdBytes t leaf hp d a k) R0) := by
  unfold Fresh
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun a5 => ?_
  refine SepWP.exists_elim fun a6 => ?_
  refine SepWP.exists_elim fun a4 => ?_
  refine SepWP.exists_elim fun a3 => ?_
  refine SepWP.exists_elim fun a2 => ?_
  refine SepWP.exists_elim fun a1 => ?_
  refine SepWP.exists_elim fun a0 => ?_
  refine SepWP.exists_elim fun v => ?_
  refine SepWP.exists_elim fun u => ?_
  refine SepWP.exists_elim fun sp0 => ?_
  refine sepWP_of_pre_eq ?_ (body hdr hmc hs hth hwd hxn hxpk hfpk hfn hgo s0 s outp sp0 P md seed sk R mdBytes hseed hsk hR
    t leaf hp d m h a k off ht hf hh hh9 hd hd32 ha0 ha hk0 hk hL hbl hka hsize hfit
    u v a0 a1 a2 a3 a4 a6 a5 (F) R0 pc run frame al h20 h22 h24 h25 h26 h27 h28)
  rw [stackSplit s.sp 10000 5968 (by decide) (by decide), Xmss16.cells_at, TailPad]
  frame_perm

end Harness.Shake.Sign24

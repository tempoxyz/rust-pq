/- Recover the FORS public key from the bytes just signed, using the linked verifier routine. -/
import Harness.Shake.Sign24Staged
import Harness.Shake.Sign24FPk
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start24

namespace Harness.Shake.Sign24

arm64_proof_prelude

open Harness.Shake.SignWide

abbrev mPK (seed : List (BitVec 8)) (t leaf : Nat)
    (sig bytes : List (BitVec 8)) (a k : Nat) : List (BitVec 8) :=
  Sponge.finishRef
    (Fpk24.rootsSt seed 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) sig (Fpk16.digits bytes a k) a k).1
    (Fpk24.rootsSt seed 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) sig (Fpk16.digits bytes a k) a k).2 24

def Pending (s0 : State) (sp outp P : BitVec 64) (sk R : List (BitVec 8))
    (t hp d m h a k : Nat) : SepProp :=
  memRegion (sp + 288#64) 24 ∗ memRegion (sp + 312#64) 24 ∗
  ((sp + 64#64) ↦₆₄ P) ∗ Vfy16.PrmR P 24 m h d hp a k ∗
  Staging sp hp ∗ ((sp + 96#64) ↦₆₄ BitVec.ofNat 64 t) ∗
  ((sp + 112#64) ↦ₛ sk) ∗ Xmss16.TreeTyp ∗ SavedAt s0 ∗ ((sp + 48#64) ↦₆₄ outp) ∗
  memRegion outp 24 ∗ ((sp + 160#64) ↦ₛ R)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem bridge (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x21f0fc#64 WDig24.wdig24Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22eb08#64 (Xmss24.xmss24Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x22ee88#64 Xpk24.xpk24Spec)
    (hfpk : subroutine_ok Harness.Text.textProg 0x22e134#64 Fpk24.fpk24Spec)
    (s0 s : State) (outp fp sp0 P md : BitVec 64)
    (seed sk R fs : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (hR : R.length = 24) (hfs : 24 ≤ fs.length)
    (t leaf hp d off : Nat) (ht : t < 2^64) (hf : leaf < 2^32)
    (hh : 0 < hp) (hh9 : hp ≤ 9) (hd : 0 < d) (hd32 : d < 2^32)
    (hsize : 24 + fs.length + d * xl hp < 65536)
    (mdBytes : List (BitVec 8)) (m h a k : Nat)
    (ha0 : 0 < a) (ha : a < 24) (hk0 : 0 < k) (hk : k < 2 ^ 20)
    (hL : (a*k+7)/8 ≤ mdBytes.length) (hbl : mdBytes.length < 2^32) (hka : k * 2^a ≤ 2^32)
    (hsig : 24 * (k * (a + 1)) ≤ fs.length)
    (hfit : off + 24*k + 48 + htCost hp d + 3*fs.length + d*xl hp + 104 ≤ 0x1000000)
    (F R0 : SepProp)
    (pc : s.pc = 0x22d268#64) (run : s.status = .Running) (frame : InFrame s0 s)
    (al : s.spAligned = true)
    (h20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 leaf)
    (h21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 hp) (h22 : s.readReg64 (.gpr 22#5) = ~~~(BitVec.ofNat 64 (2^hp-1)))
    (h23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs.length)
    (h24 : s.readReg64 (.gpr 24#5) = fp)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k)
    (h26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 mdBytes.length)
    (h28 : s.readReg64 (.gpr 28#5) = md) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s
      (memRegion (s.sp + 264#64) 24 ∗ (md ↦ₛ mdBytes) ∗ (fp ↦ₛ fs) ∗
       ((s.sp + 240#64) ↦ₛ seed) ∗ (s.sp ↦₆₄ sp0) ∗ At (s.sp + 208#64) 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗
       Tables ∗ rc ∗ HeapAt off ∗ stackFrameAt s.sp 10000 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗ Pending s0 s.sp outp P sk R t hp d m h a k ∗ F)
      (Done s0 outp (finalBytes seed sk R fs (mPK seed t leaf fs mdBytes a k) t leaf hp d) R0) := by
  rw [stackSplit s.sp 10000 1936 (by decide) (by decide), sepConj_assoc (stackFrameAt s.sp 1936)]
  refine fpkCall29 hfpk s md fp sp0 mdBytes fs seed 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 a k off
    ha0 ha hk0 hk (by omega) hL hbl hka hsig (by omega) hseed _ _ _ pc run al h23 h24 h25 h26 h27 h28 ?_
  intro sf off' _ _ ho pcf runf alf spf h19 kf
  have hpk : (mPK seed t leaf fs mdBytes a k).length = 24 := Xpk16.finishRef_length _ _ _
  unfold Pending
  wp_reframe [memRegion (s.sp + 288#64) 24]
  refine Xmss24.sepWP_mem24 fun z0 z1 z2 => ?_
  wp_reframe [memRegion (s.sp + 312#64) 24]
  refine Xmss24.sepWP_mem24 fun z3 z4 z5 => ?_
  refine sepWP_of_pre_eq ?_
    (staged hdr hmc hs hth hwd hxn hxpk s0 sf outp fp ((s.sp + 208#64).extractLsb' 0 32)
      seed sk R fs hseed hsk hR hfs t leaf hp d off' ht hf hh hh9 hd hd32 hsize (by omega)
      P m h a k ((BitVec.ofNat 64 leaf).extractLsb' 0 32) (mPK seed t leaf fs mdBytes a k) hpk z0 z1 z2 z3 z4 z5
      ((md ↦ₛ mdBytes) ∗ ((s.sp + 4#64) ↦₃₂ (s.sp + 208#64).extractLsb' 32 32) ∗
       ((s.sp + 60#64) ↦₃₂ (BitVec.ofNat 64 leaf).extractLsb' 32 32) ∗
       At (s.sp + 208#64) 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 leaf) 0#32 0#32 ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (off'-off) ∗ F)
      R0 pcf runf (frame.step spf kf.2.2) alf (by rw [h19,spf])
      (by rw [kf.1 20#5 (by decide), h20])
    (by rw [kf.1 21#5 (by decide), h21])
    (by rw [kf.1 22#5 (by decide), h22])
    (by rw [kf.1 23#5 (by decide), h23])
    (by rw [kf.1 24#5 (by decide), h24]))
  rw [spf, pointsTo64_split32 s.sp, pointsTo64_split32 (s.sp + 56#64),
    stackSplit s.sp 10000 1936 (by decide) (by decide)]
  simp only [ReturnArea, mPK, At, Tables, HeapAt, Vfy16.PrmR, Xmss16.TreeTyp, BitVec.add_assoc, BitVec.reduceAdd]
  frame_perm

end Harness.Shake.Sign24

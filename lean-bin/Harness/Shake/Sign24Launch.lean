/- From a layer root to its complete WOTS+ signature in the bump arena. -/
import Harness.Shake.Sign24LHead
import Harness.Shake.Sign24XAuth
import Harness.Shake.SignWide
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start24

namespace Harness.Shake.Sign24

arm64_proof_prelude

open Harness.Shake.SignWide

def LayerRegs (s : State) (L : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = s.sp + 440#64 ∧ s.readReg64 (.gpr 20#5) = s.sp + 384#64 ∧
  s.readReg64 (.gpr 22#5) = s.sp + 856#64 ∧ s.readReg64 (.gpr 29#5) = s.sp + 648#64 ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 L ∧ s.readReg64 (.gpr 27#5) = 1#64

def LayerKeys (sp : BitVec 64) (seed sk : List (BitVec 8)) (tr : BitVec 64) (leaf hp : Nat) : SepProp :=
  ((sp + 96#64) ↦₆₄ tr) ∗ ((sp + 104#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
  ((sp + 240#64) ↦ₛ seed) ∗ ((sp + 112#64) ↦ₛ sk) ∗
  ((sp + 72#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ Tables ∗ rc

def WScratch (sp : BitVec 64) : SepProp :=
  memRegion (sp + 360#64) 8 ∗
  memRegion (sp + 368#64) 8 ∗
  memRegion (sp + 376#64) 8 ∗
  memRegion (sp + 64#64) 8 ∗
  memRegion (sp + 80#64) 8 ∗
  memRegion (sp + 40#64) 8 ∗
  memRegion (sp + 88#64) 8 ∗ memRegion (sp + 336#64) 24 ∗
  memRegion (sp + 408#64) 28 ∗ memRegion (sp + 384#64) 24 ∗
  memRegion (sp + 440#64) 208 ∗ memRegion (sp + 648#64) 208 ∗ memRegion (sp + 856#64) 24

def WSpares (sp : BitVec 64) : SepProp :=
  memRegion (sp + 336#64) 8 ∗
  memRegion (sp + 344#64) 8 ∗
  memRegion (sp + 352#64) 8 ∗
  memRegion (sp + 64#64) 8 ∗
  memRegion (sp + 80#64) 8 ∗
  memRegion (sp + 40#64) 8 ∗
  memRegion (sp + 88#64) 8 ∗
  memRegion (sp + 408#64) 28 ∗ memRegion (sp + 384#64) 24 ∗ memRegion (sp + 856#64) 24

abbrev layerW (seed sk : List (BitVec 8)) (tr : BitVec 64) (L leaf : Nat)
    (msg : List (BitVec 8)) := Sig24.wsigB seed sk (BitVec.ofNat 32 L) tr (BitVec.ofNat 32 leaf) (WDig24.wdig msg)

theorem layerW_length (seed sk : List (BitVec 8)) (tr : BitVec 64) (L leaf : Nat)
    (msg : List (BitVec 8)) : (layerW seed sk tr L leaf msg).length = 1224 :=
  Sig24.wsigB_length _ _ _ _ _ _

set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem launch (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x21f0fc#64 WDig24.wdig24Spec)
    (s : State) (seed sk msg : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (hm : msg.length = 24) (tr : BitVec 64) (L leaf hp off0 : Nat) (hL : L < 2 ^ 32)
    (hfit : off0 + 1400 + 4 * 1224 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (pc : s.pc = 0x22d590#64) (run : s.status = .Running) (al : s.spAligned = true)
    (r : LayerRegs s L)
    (hnext : ∀ (sf : State) (cap : Nat) (ptr : BitVec 64) (dOff off : Nat) (J : SepProp),
      off0 ≤ dOff → dOff ≤ off0 + 1400 → VIo dOff cap 1224 off ptr →
      sf.pc = 0x22d800#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 25#5) = BitVec.ofNat 64 L →
      sf.readReg64 (.gpr 21#5) = BitVec.ofNat 64 hp → KeepRegsV KLA s sf →
      SepWP Harness.Text.textProg target sf
        (WSpares s.sp ∗ memRegion (s.sp + 440#64) 208 ∗ memRegion (s.sp + 648#64) 208 ∗
         VMo (s.sp + 360#64) dOff cap ptr off (layerW seed sk tr L leaf msg) ∗
         ((s.sp + 376#64) ↦₆₄ 1224#64) ∗ LayerKeys s.sp seed sk tr leaf hp ∗
         ((s.sp + 312#64) ↦ₛ msg) ∗ stackFrameAt s.sp 1008 ∗ J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (WScratch s.sp ∗ LayerKeys s.sp seed sk tr leaf hp ∗
       ((s.sp + 312#64) ↦ₛ msg) ∗ HeapAt off0 ∗ stackFrameAt s.sp 1008 ∗ F) post := by
  unfold WScratch
  simp only [sepConj_assoc]
  refine openSeven fun z0 z1 z2 z3 z4 z5 w => ?_
  obtain ⟨h19,h20,h22,hcp,h28,h27⟩ := r
  refine sepWP_of_pre_eq ?_ (lhead hwd s msg hm off0 (by omega) z0 z1 z2 z3 z4 z5
    (((s.sp + 88#64) ↦₆₄ w) ∗ memRegion (s.sp + 408#64) 28 ∗ memRegion (s.sp + 384#64) 24 ∗
     memRegion (s.sp + 440#64) 208 ∗ memRegion (s.sp + 648#64) 208 ∗ memRegion (s.sp + 856#64) 24 ∗
     LayerKeys s.sp seed sk tr leaf hp ∗ stackFrameAt (s.sp - BitVec.ofNat 64 224) (1008-224) ∗ F)
    target post pc run al L hL h19 h20 h22 hcp h28 h27 ?_)
  · rw [stackSplit s.sp 1008 224 (by decide) (by decide)]; simp only [HeapAt]; frame_perm
  intro s1 capD pOff dOff hbase hdigits hbound hcost pc1 run1 al1 sp1 r1 k1
  have dl := Xpk24.wdig_length msg hm
  have small : ∀ j (hj : j < (WDig24.wdig msg).length), (WDig24.wdig msg)[j] < 2^32 := by
    intro j hj; have := Xpk24.wdig_lt msg j hj; omega
  let dp := 0x244638#64 + BitVec.ofNat 64 pOff
  let J := memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff-off0) ∗
    memRegion (0x244638#64 + BitVec.ofNat 64 (pOff+204)) (dOff - (pOff+204))
  refine sepWP_of_pre_eq ?_ (wloop hdr hmc hs hth seed sk hseed hsk L leaf 51 hL (by decide) tr
    (BitVec.ofNat 64 hp) dp (WDig24.wdig msg) (by omega)
    (((s.sp + 336#64) ↦₆₄ BitVec.ofNat 64 capD) ∗ ((s.sp + 344#64) ↦₆₄ dp) ∗
     ((s.sp + 352#64) ↦₆₄ 51#64) ∗ J ∗ ((s.sp + 312#64) ↦ₛ msg) ∗ F)
    target post 50 0 s1 1#64 dOff 0 dOff [] w (vmo_empty (s.sp + 360#64) _ hbound).1 (by simpa using (show dOff + 4 * 1224 ≤ 0x1000000 by omega)) rfl
    pc1 run1 al1 r1 ?_)
  · unfold WInv WData LayerKeys J dp
    rw [sp1, (vmo_empty _ _ hbound).2, stackSplit s.sp 1008 224 (by decide) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, List.length_nil]
    frame_perm
  intro s2 cap2 ptr2 off2 w2 hv2 pc2 run2 al2 sp2 r2 hp2 k2
  have kl := (KeepRegsV.mono (rs' := KLA) (by decide) k2)
  have hd : off0 ≤ dOff := by omega
  refine SepWP.weaken_pre ?_ (hnext s2 cap2 ptr2 dOff off2 (J ∗ (dp ↦ₛ WDig.enc (WDig24.wdig msg)))
    hd hcost hv2 pc2 run2 al2 (sp2.trans sp1) r2.2.2.2.2.1 hp2 (k1.trans kl))
  unfold WInv WData LayerKeys WSpares
  rw [sp1, show (50+1 : Nat) = 51 from rfl, wsigF_eq _ _ _ _ _ _ (by omega) small, List.nil_append]
  refine Entails.trans (Entails.of_eq ?_) (Entails.trans
    (forget7 (s.sp + 336#64) (s.sp + 344#64) (s.sp + 352#64) (s.sp + 64#64) (s.sp + 80#64) (s.sp + 40#64) (s.sp + 88#64) (BitVec.ofNat 64 capD) dp 51#64 51#64 dp ptr2 w2
      (memRegion (s.sp + 408#64) 28 ∗ memRegion (s.sp + 384#64) 24 ∗
       memRegion (s.sp + 856#64) 24 ∗ memRegion (s.sp + 440#64) 208 ∗ memRegion (s.sp + 648#64) 208 ∗
       VMo (s.sp + 360#64) dOff cap2 ptr2 off2 (layerW seed sk tr L leaf msg) ∗
       ((s.sp + 376#64) ↦₆₄ 1224#64) ∗ LayerKeys s.sp seed sk tr leaf hp ∗
       ((s.sp + 312#64) ↦ₛ msg) ∗ stackFrameAt s.sp 1008 ∗ J ∗ (dp ↦ₛ WDig.enc (WDig24.wdig msg)) ∗ F))
    (Entails.of_eq ?_)) <;>
    simp only [layerW, LayerKeys, List.length_append, List.length_nil, Sig24.wsigB_length, Nat.zero_add] <;>
    frame_perm

end Harness.Shake.Sign24

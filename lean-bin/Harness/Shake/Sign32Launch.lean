/- From a layer root to its complete WOTS+ signature in the bump arena. -/
import Harness.Shake.Sign32LHead
import Harness.Shake.Sign32XAuth
import Harness.Shake.SignWide
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.SignWide

def LayerRegs (s : State) (L : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = s.sp + 512#64 ∧ s.readReg64 (.gpr 20#5) = s.sp + 448#64 ∧
  s.readReg64 (.gpr 22#5) = s.sp + 928#64 ∧ s.readReg64 (.gpr 25#5) = s.sp + 720#64 ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 L ∧ s.readReg64 (.gpr 27#5) = 1#64

def LayerKeys (sp : BitVec 64) (seed sk : List (BitVec 8)) (tr : BitVec 64) (leaf hp : Nat) : SepProp :=
  ((sp + 112#64) ↦₆₄ tr) ∗ ((sp + 120#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
  ((sp + 280#64) ↦ₛ seed) ∗ ((sp + 128#64) ↦ₛ sk) ∗
  ((sp + 80#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ Tables ∗ rc

def WScratch (sp : BitVec 64) : SepProp :=
  memRegion (sp + 424#64) 8 ∗
  memRegion (sp + 432#64) 8 ∗
  memRegion (sp + 440#64) 8 ∗
  memRegion (sp + 88#64) 8 ∗
  memRegion (sp + 96#64) 8 ∗
  memRegion (sp + 72#64) 8 ∗
  memRegion (sp + 104#64) 8 ∗ memRegion (sp + 400#64) 24 ∗
  memRegion (sp + 480#64) 28 ∗ memRegion (sp + 448#64) 32 ∗
  memRegion (sp + 512#64) 208 ∗ memRegion (sp + 720#64) 208 ∗ memRegion (sp + 928#64) 32

def WSpares (sp : BitVec 64) : SepProp :=
  memRegion (sp + 400#64) 8 ∗
  memRegion (sp + 408#64) 8 ∗
  memRegion (sp + 416#64) 8 ∗
  memRegion (sp + 88#64) 8 ∗
  memRegion (sp + 96#64) 8 ∗
  memRegion (sp + 72#64) 8 ∗
  memRegion (sp + 104#64) 8 ∗
  memRegion (sp + 480#64) 28 ∗ memRegion (sp + 448#64) 32 ∗ memRegion (sp + 928#64) 32

abbrev layerW (seed sk : List (BitVec 8)) (tr : BitVec 64) (L leaf : Nat)
    (msg : List (BitVec 8)) := Sig32.wsigB seed sk (BitVec.ofNat 32 L) tr (BitVec.ofNat 32 leaf) (WDig32.wdig msg)

theorem layerW_length (seed sk : List (BitVec 8)) (tr : BitVec 64) (L leaf : Nat)
    (msg : List (BitVec 8)) : (layerW seed sk tr L leaf msg).length = 2144 :=
  Sig32.wsigB_length _ _ _ _ _ _

set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem launch (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x22600c#64 WDig32.wdig32Spec)
    (s : State) (seed sk msg : List (BitVec 8)) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (hm : msg.length = 32) (tr : BitVec 64) (L leaf hp off0 : Nat) (hL : L < 2 ^ 32)
    (hfit : off0 + 1800 + 4 * 2144 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (pc : s.pc = 0x22fe8c#64) (run : s.status = .Running) (al : s.spAligned = true)
    (r : LayerRegs s L)
    (hnext : ∀ (sf : State) (cap : Nat) (ptr : BitVec 64) (dOff off : Nat) (J : SepProp),
      off0 ≤ dOff → dOff ≤ off0 + 1800 → VIo dOff cap 2144 off ptr →
      sf.pc = 0x2300e0#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 26#5) = BitVec.ofNat 64 L →
      sf.readReg64 (.gpr 21#5) = BitVec.ofNat 64 hp → KeepRegsV KLA s sf →
      SepWP Harness.Text.textProg target sf
        (WSpares s.sp ∗ memRegion (s.sp + 512#64) 208 ∗ memRegion (s.sp + 720#64) 208 ∗
         VMo (s.sp + 424#64) dOff cap ptr off (layerW seed sk tr L leaf msg) ∗
         ((s.sp + 440#64) ↦₆₄ 2144#64) ∗ LayerKeys s.sp seed sk tr leaf hp ∗
         ((s.sp + 368#64) ↦ₛ msg) ∗ stackFrameAt s.sp 1008 ∗ J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (WScratch s.sp ∗ LayerKeys s.sp seed sk tr leaf hp ∗
       ((s.sp + 368#64) ↦ₛ msg) ∗ HeapAt off0 ∗ stackFrameAt s.sp 1008 ∗ F) post := by
  unfold WScratch
  simp only [sepConj_assoc]
  refine openSeven fun z0 z1 z2 z3 z4 z5 w => ?_
  obtain ⟨h19,h20,h22,hcp,h28,h27⟩ := r
  refine sepWP_of_pre_eq ?_ (lhead hwd s msg hm off0 (by omega) z0 z1 z2 z3 z4 z5
    (((s.sp + 104#64) ↦₆₄ w) ∗ memRegion (s.sp + 480#64) 28 ∗ memRegion (s.sp + 448#64) 32 ∗
     memRegion (s.sp + 512#64) 208 ∗ memRegion (s.sp + 720#64) 208 ∗ memRegion (s.sp + 928#64) 32 ∗
     LayerKeys s.sp seed sk tr leaf hp ∗ stackFrameAt (s.sp - BitVec.ofNat 64 224) (1008-224) ∗ F)
    target post pc run al L hL h19 h20 h22 hcp h28 h27 ?_)
  · rw [stackSplit s.sp 1008 224 (by decide) (by decide)]; simp only [HeapAt]; frame_perm
  intro s1 capD pOff dOff hbase hdigits hbound hcost pc1 run1 al1 sp1 r1 k1
  have dl := Xpk32.wdig_length msg hm
  have small : ∀ j (hj : j < (WDig32.wdig msg).length), (WDig32.wdig msg)[j] < 2^32 := by
    intro j hj; have := Xpk32.wdig_lt msg j hj; omega
  let dp := 0x244638#64 + BitVec.ofNat 64 pOff
  let J := memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff-off0) ∗
    memRegion (0x244638#64 + BitVec.ofNat 64 (pOff+268)) (dOff - (pOff+268))
  refine sepWP_of_pre_eq ?_ (wloop hdr hmc hs hth seed sk hseed hsk L leaf 67 hL (by decide) tr
    (BitVec.ofNat 64 hp) dp (WDig32.wdig msg) (by omega)
    (((s.sp + 400#64) ↦₆₄ BitVec.ofNat 64 capD) ∗ ((s.sp + 408#64) ↦₆₄ dp) ∗
     ((s.sp + 416#64) ↦₆₄ 67#64) ∗ J ∗ ((s.sp + 368#64) ↦ₛ msg) ∗ F)
    target post 66 0 s1 1#64 dOff 0 dOff [] w (vmo_empty (s.sp + 424#64) _ hbound).1 (by simpa using (show dOff + 4 * 2144 ≤ 0x1000000 by omega)) rfl
    pc1 run1 al1 r1 ?_)
  · unfold WInv WData LayerKeys J dp
    rw [sp1, (vmo_empty _ _ hbound).2, stackSplit s.sp 1008 224 (by decide) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, List.length_nil]
    frame_perm
  intro s2 cap2 ptr2 off2 w2 hv2 pc2 run2 al2 sp2 r2 hp2 k2
  have kl := (KeepRegsV.mono (rs' := KLA) (by decide) k2)
  have hd : off0 ≤ dOff := by omega
  refine SepWP.weaken_pre ?_ (hnext s2 cap2 ptr2 dOff off2 (J ∗ (dp ↦ₛ WDig.enc (WDig32.wdig msg)))
    hd hcost hv2 pc2 run2 al2 (sp2.trans sp1) r2.2.2.2.2.1 hp2 (k1.trans kl))
  unfold WInv WData LayerKeys WSpares
  rw [sp1, show (66+1 : Nat) = 67 from rfl, wsigF_eq _ _ _ _ _ _ (by omega) small, List.nil_append]
  refine Entails.trans (Entails.of_eq ?_) (Entails.trans
    (forget7 (s.sp + 400#64) (s.sp + 408#64) (s.sp + 416#64) (s.sp + 88#64) (s.sp + 96#64) (s.sp + 72#64) (s.sp + 104#64) (BitVec.ofNat 64 capD) dp 67#64 67#64 dp ptr2 w2
      (memRegion (s.sp + 480#64) 28 ∗ memRegion (s.sp + 448#64) 32 ∗
       memRegion (s.sp + 928#64) 32 ∗ memRegion (s.sp + 512#64) 208 ∗ memRegion (s.sp + 720#64) 208 ∗
       VMo (s.sp + 424#64) dOff cap2 ptr2 off2 (layerW seed sk tr L leaf msg) ∗
       ((s.sp + 440#64) ↦₆₄ 2144#64) ∗ LayerKeys s.sp seed sk tr leaf hp ∗
       ((s.sp + 368#64) ↦ₛ msg) ∗ stackFrameAt s.sp 1008 ∗ J ∗ (dp ↦ₛ WDig.enc (WDig32.wdig msg)) ∗ F))
    (Entails.of_eq ?_)) <;>
    simp only [layerW, LayerKeys, List.length_append, List.length_nil, Sig32.wsigB_length, Nat.zero_add] <;>
    frame_perm

end Harness.Shake.Sign32

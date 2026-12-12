/- Move the FORS root to its layer slot and enter the hypertree with an empty signature. -/
import Harness.Shake.Sign32Setup
import Harness.Shake.Sign32HPk
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.SignWide

def Staging (sp : BitVec 64) (hp : Nat) : SepProp :=
  InitSlots sp hp ∗
  memRegion (sp + 424#64) 8 ∗
  memRegion (sp + 432#64) 8 ∗
  memRegion (sp + 440#64) 8 ∗
  memRegion (sp + 96#64) 8 ∗
  memRegion (sp + 104#64) 8 ∗ memRegion (sp + 400#64) 24 ∗
  memRegion (sp + 480#64) 28 ∗ memRegion (sp + 448#64) 32 ∗
  memRegion (sp + 512#64) 208 ∗ memRegion (sp + 720#64) 208 ∗ memRegion (sp + 928#64) 32

set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem staged (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x22600c#64 WDig32.wdig32Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x231414#64 (Xmss32.xmss32Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x231500#64 Xpk32.xpk32Spec)
    (s0 s : State) (outp fp : BitVec 64) (z : BitVec 32)
    (seed sk R fs : List (BitVec 8)) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (hR : R.length = 32) (hfs : 32 ≤ fs.length)
    (t leaf hp d off : Nat) (ht : t < 2^64) (hf : leaf < 2^32)
    (hh : 0 < hp) (hh9 : hp ≤ 9) (hd : 0 < d) (hd32 : d < 2^32)
    (hsize : 32 + fs.length + d * xl hp < 65536)
    (hfit : off + htCost hp d + 3*fs.length + d*xl hp + 136 ≤ 0x1000000)
    (P : BitVec 64) (m h a k : Nat) (o : BitVec 32) (pk : List (BitVec 8)) (hpk : pk.length = 32)
    (z0 z1 z2 z3 z4 z5 z6 : BitVec 64) (F R0 : SepProp)
    (pc : s.pc = 0x22fb34#64) (run : s.status = .Running) (frame : InFrame s0 s)
    (al : s.spAligned = true) (h19 : s.readReg64 (.gpr 19#5) = s.sp + 312#64)
    (h20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 leaf)
    (h21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 hp)
    (h23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs.length)
    (h24 : s.readReg64 (.gpr 24#5) = fp) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s
      (((s.sp + 312#64) ↦ₛ pk) ∗
       ((s.sp + 344#64) ↦₆₄ z0) ∗
       ((s.sp + 352#64) ↦₆₄ z1) ∗
       ((s.sp + 360#64) ↦₆₄ z2) ∗
       ((s.sp + 368#64) ↦₆₄ z3) ∗
       ((s.sp + 376#64) ↦₆₄ z4) ∗
       ((s.sp + 384#64) ↦₆₄ z5) ∗
       ((s.sp + 392#64) ↦₆₄ z6) ∗ ((s.sp + 88#64) ↦₆₄ P) ∗ Vfy16.PrmR P 32 m h d hp a k ∗ ((s.sp + 64#64) ↦₃₂ o) ∗
       Staging s.sp hp ∗ (s.sp ↦₃₂ z) ∗ ((s.sp + 112#64) ↦₆₄ BitVec.ofNat 64 t) ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 128#64) ↦ₛ sk) ∗ Tables ∗ rc ∗
       HeapAt off ∗ stackFrameAt s.sp 10000 ∗ Xmss16.TreeTyp ∗ ReturnArea s0 s.sp outp fp R fs ∗ F)
      (Done s0 outp (finalBytes seed sk R fs pk t leaf hp d) R0) := by
  refine hpk29 s P 32 m h d hp a k z0 z1 z2 z3 z4 z5 z6 o pk hpk hd hd32 _ _ _ pc run al h19 ?_
  intro s1 pc1 run1 al1 sp1 _ _ k1
  unfold Staging
  rw [← sp1]
  wp_reframe [InitSlots s1.sp hp]
  refine setup s1 leaf hp (by omega) _ _ _ pc1 run1 al1
    (by rw [k1.1 20#5 (by decide), h20])
    (by rw [k1.1 21#5 (by decide), h21]) ?_
  intro s2 pc2 run2 al2 sp2 v2 p23 p24 lr
  refine SepWP.weaken_pre ?_
    (finish hdr hmc hs hth hwd hxn hxpk s0 s2 outp fp z seed sk R fs pk hseed hsk hR hfs hpk
      t leaf hp d off ht hf hh hh9 hd hd32 hsize hfit
      (((s1.sp + 312#64) ↦ₛ pk) ∗ Vfy16.PrmR P 32 m h d hp a k ∗ F)
      R0 pc2 run2 ((frame.step sp1 k1.2.2).step sp2 v2) al2
      (p23.trans ((k1.1 23#5 (by decide)).trans h23))
      (p24.trans ((k1.1 24#5 (by decide)).trans h24)) lr)
  rw [sp2]
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s1.sp + 88#64) P)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s1.sp + 72#64) (~~~(BitVec.ofNat 64 (2^hp-1))))
  refine Entails.of_eq ?_
  simp only [LInv, LayerKeys, WScratch, Control, Journal,
    (Sign16.vj_empty (s1.sp + 344#64) (xl hp)).2, List.length_nil, Tables, HeapAt, Vfy16.PrmR, Xmss16.TreeTyp, BitVec.add_assoc, BitVec.reduceAdd]
  frame_perm

end Harness.Shake.Sign32

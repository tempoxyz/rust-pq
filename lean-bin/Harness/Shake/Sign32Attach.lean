/- Extend a WOTS+ signature by the sibling node at every height; return the scratch frame. -/
import Harness.Shake.Sign32Launch
import Harness.Shake.Sign32LMid
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.SignWide

abbrev xs (seed sk : List (BitVec 8)) (tr : BitVec 64) (L leaf hp : Nat)
    (msg : List (BitVec 8)) := Sig32.xsigB seed sk (BitVec.ofNat 32 L) tr leaf hp msg

abbrev xl (hp : Nat) := 2144 + 32 * hp

theorem xl_eq (seed sk : List (BitVec 8)) (tr : BitVec 64) (L leaf hp : Nat)
    (msg : List (BitVec 8)) : (xs seed sk tr L leaf hp msg).length = xl hp := by
  unfold xs Sig32.xsigB
  rw [List.length_append, Sig32.wsigB_length, ← xauthF_eq, xauthF_length]

abbrev KLayer : List (BitVec 5) := [19#5,20#5,22#5,23#5,24#5,25#5]

def Signed (sp : BitVec 64) (seed sk : List (BitVec 8)) (tr : BitVec 64)
    (L leaf hp : Nat) (msg : List (BitVec 8)) (ptr : BitVec 64) (off : Nat) : SepProp :=
  WScratch sp ∗ LayerKeys sp seed sk tr leaf hp ∗ Xmss16.TreeTyp ∗
  (ptr ↦ₛ xs seed sk tr L leaf hp msg) ∗ HeapAt off ∗ stackFrameAt sp 10000

set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem attach (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x231414#64 (Xmss32.xmss32Spec z))
    (s : State) (seed sk msg : List (BitVec 8)) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (tr : BitVec 64) (L leaf hp : Nat) (hL : L < 2^32) (hleaf : leaf < 2^32)
    (hp0 : 0 < hp) (hp32 : hp < 32) (hframe : Xmss32.frameN hp ≤ 10000)
    (ptr : BitVec 64) (cap dOff off : Nat) (hv : VIo dOff cap 2144 off ptr)
    (hfit : dOff + 4*xl hp ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (pc : s.pc = 0x2300e0#64) (run : s.status = .Running) (al : s.spAligned = true)
    (hl : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 L)
    (hh : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 hp)
    (hnext : ∀ (sf : State) (sigp : BitVec 64) (off' : Nat) (J : SepProp),
      dOff ≤ off' → off' ≤ dOff + 6*xl hp →
      sf.pc = 0x23015c#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (xl hp) → sf.readReg64 (.gpr 28#5) = sigp →
      sf.readReg64 (.gpr 21#5) = BitVec.ofNat 64 hp →
      sf.readReg64 (.gpr 26#5) = BitVec.ofNat 64 L → KeepRegsV KLayer s sf →
      SepWP Harness.Text.textProg target sf
        (Signed s.sp seed sk tr L leaf hp msg sigp off' ∗ J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 512#64) 208 ∗ memRegion (s.sp + 720#64) 208 ∗
       VMo (s.sp + 424#64) dOff cap ptr off (layerW seed sk tr L leaf msg) ∗
       ((s.sp + 440#64) ↦₆₄ 2144#64) ∗ LayerKeys s.sp seed sk tr leaf hp ∗
       stackFrameAt s.sp 10000 ∗ Xmss16.TreeTyp ∗ WSpares s.sp ∗ F) post := by
  obtain _ | h := hp
  · omega
  rw [memRegion_split_le (s.sp + 512#64) 24 208 (by decide) (by decide), sepConj_assoc]
  refine Xmss24.sepWP_mem24 fun v0 v1 v2 => ?_
  refine sepWP_of_pre_eq ?_ (lmid s (BitVec.ofNat 64 cap) ptr 2144#64 v0 v1 v2 (h+1) hp0 (by omega)
    (memRegion (s.sp + 512#64 + BitVec.ofNat 64 24) (208-24) ∗ memRegion (s.sp + 720#64) 208 ∗
     (ptr ↦ₛ layerW seed sk tr L leaf msg) ∗ memRegion (ptr + 2144#64) (cap - 2144) ∗
     memRegion (newPtr1 dOff) (off - dOff - cap) ∗ HeapAt off ∗
     LayerKeys s.sp seed sk tr leaf (h+1) ∗ stackFrameAt s.sp 10000 ∗ Xmss16.TreeTyp ∗ WSpares s.sp ∗ F)
    target post pc run al L hL hl hh ?_)
  · simp only [VMo, layerW_length, BitVec.add_assoc, BitVec.reduceAdd]
    frame_perm
  intro s1 pc1 run1 al1 sp1 plen j0 hsel k1
  refine sepWP_of_pre_eq ?_ (xloop hdr hmc hxn seed sk hseed hsk L leaf (h+1) 10000 hL hleaf hp32 hframe
    (by decide) tr
    (((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 432#64) ↦₆₄ ptr) ∗
     ((s.sp + 440#64) ↦₆₄ 2144#64) ∗
     memRegion (s.sp + 512#64 + BitVec.ofNat 64 24) (208-24) ∗
     memRegion (s.sp + 720#64 + BitVec.ofNat 64 32) (208-32) ∗
     ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 (h+1)) ∗ WSpares s.sp ∗ F)
    target post h 0 s1 ptr dOff cap off (layerW seed sk tr L leaf msg)
    (by rw [layerW_length]; exact hv) (by rw [layerW_length]; exact hfit) (by omega)
    pc1 run1 al1 (by rw [k1.1 26#5 (by decide), hl]) hsel
    (by rw [layerW_length]; exact plen) j0 (by rw [k1.1 21#5 (by decide),hh]) ?_)
  · rw [sp1, memRegion_split_le (s.sp + 720#64) 32 208 (by decide) (by decide)]
    simp only [VMo, LayerKeys, layerW_length, BitVec.add_assoc, BitVec.reduceAdd]
    frame_perm
  intro s2 cap2 sigp off2 hv2 pc2 run2 al2 sp2 len2 ptr2 hp2 lay2 k2
  rw [layerW_length] at hv2 len2
  have kl : KeepRegsV KLayer s s2 :=
    (KeepRegsV.mono (by decide) k1).trans (KeepRegsV.mono (by decide) k2)
  obtain ⟨ca,_,_,cb,oc,oc',_⟩ := hv2
  have ho : dOff ≤ off2 := by omega
  have hhi : off2 ≤ dOff + 6*xl (h+1) := by unfold xl; omega
  refine SepWP.weaken_pre ?_ (hnext s2 sigp off2
    (memRegion (sigp + BitVec.ofNat 64 (xl (h+1))) (cap2 - xl (h+1)) ∗
     memRegion (newPtr1 dOff) (off2 - dOff - cap2))
    ho hhi pc2 run2 al2 (sp2.trans sp1) len2 ptr2 hp2 lay2 kl)
  have eq : layerW seed sk tr L leaf msg ++
      xauthF seed sk (BitVec.ofNat 32 L) tr leaf 0 (h+1) = xs seed sk tr L leaf (h+1) msg := by
    rw [xauthF_eq]; rfl
  rw [sp1, eq]
  unfold Signed WScratch WSpares LayerKeys VMo
  rw [xl_eq, memRegion_split_le (s.sp + 512#64) 24 208 (by decide) (by decide),
    memRegion_split_le (s.sp + 720#64) 32 208 (by decide) (by decide), m24 (s.sp + 512#64),
    m24 (s.sp + 400#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, xl, layerW_length]
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 424#64) (BitVec.ofNat 64 cap))
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 432#64) ptr)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 440#64) 2144#64)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 512#64) (BitVec.ofNat 64 cap2))
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 520#64) sigp)
  sep_frame_apply entails_frame_left (pointsTo64_entails_memRegion (s.sp + 528#64) (BitVec.ofNat 64 (2144+32*(h+1))))
  refine Entails.of_eq ?_
  simp only [Tables, HeapAt, Xmss16.TreeTyp]
  frame_perm

end Harness.Shake.Sign32

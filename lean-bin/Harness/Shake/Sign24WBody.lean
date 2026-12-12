/- One WOTS+ chain: derive the secret, read the actual digit, and perform its many hashes. -/
import Harness.Shake.Sign24WPush
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start24

namespace Harness.Shake.Sign24

arm64_proof_prelude

abbrev KW : List (BitVec 5) := [19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 29#5]

def WRegs (s : State) (L c len : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = s.sp + 440#64 ∧ s.readReg64 (.gpr 20#5) = s.sp + 384#64 ∧
  s.readReg64 (.gpr 22#5) = s.sp + 856#64 ∧ s.readReg64 (.gpr 29#5) = s.sp + 648#64 ∧
  s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 L ∧ s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 L ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c ∧ s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 len

theorem WRegs.step {s t : State} {L c len d m : Nat} (h : WRegs s L c len) (k : KeepRegsV KW s t)
    (sp : t.sp = s.sp) (he : t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 L)
    (hi : t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d)
    (hl : t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 m) : WRegs t L d m := by
  obtain ⟨x,y,z,p,l,_⟩ := h
  refine ⟨?_,?_,?_,?_,?_,he,hi,hl⟩
  · rw [k.1 19#5 (by decide), x, sp]
  · rw [k.1 20#5 (by decide), y, sp]
  · rw [k.1 22#5 (by decide), z, sp]
  · rw [k.1 29#5 (by decide), p, sp]
  · rw [k.1 25#5 (by decide), l]

def WData (sp : BitVec 64) (seed sk : List (BitVec 8)) (tr dp : BitVec 64)
    (ds : List Nat) (leaf : Nat) : SepProp :=
  ((sp + 96#64) ↦₆₄ tr) ∗ ((sp + 104#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
  ((sp + 240#64) ↦ₛ seed) ∗ ((sp + 112#64) ↦ₛ sk) ∗
  ((sp + 80#64) ↦₆₄ dp) ∗ (dp ↦ₛ WDig.enc ds) ∗ memRegion (sp + 408#64) 28 ∗
  memRegion (sp + 440#64) 208 ∗ memRegion (sp + 856#64) 24 ∗ Tables ∗ rc

theorem call512 (sp : BitVec 64) : stackFrameAt sp 1008 =
    stackFrameAt sp 512 ∗ stackFrameAt (sp - BitVec.ofNat 64 512) 496 :=
  stackFrameAt_split sp 512 496 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem wbody (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (tr dp w : BitVec 64) (L leaf len c : Nat) (hc : c < 2 ^ 32) (ds : List Nat) (hd : c < ds.length)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (pc : s.pc = 0x22d5cc#64) (run : s.status = .Running) (al : s.spAligned = true)
    (r : WRegs s L c len)
    (hnext : ∀ sf : State, sf.pc = 0x22d780#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegsV KWd s sf →
      SepWP Harness.Text.textProg target sf
        (WData s.sp seed sk tr dp ds leaf ∗ memRegion (s.sp + 648#64) 208 ∗
         ((s.sp + 384#64) ↦ₛ wval seed sk L leaf tr c (BitVec.ofNat 32 ds[c])) ∗
         ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 len) ∗ stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (WData s.sp seed sk tr dp ds leaf ∗ memRegion (s.sp + 648#64) 208 ∗
       memRegion (s.sp + 384#64) 24 ∗ ((s.sp + 88#64) ↦₆₄ w) ∗ stackFrameAt s.sp 1008 ∗ F) post := by
  obtain ⟨h19,h20,h22,hcp,hl,he,hc',hlen⟩ := r
  refine sepWP_of_pre_eq ?_ (wprf hth s seed sk hseed hsk tr w L leaf c len hc
    (((s.sp + 80#64) ↦₆₄ dp) ∗ (dp ↦ₛ WDig.enc ds) ∗ memRegion (s.sp + 408#64) 28 ∗
     memRegion (s.sp + 440#64) 208 ∗ memRegion (s.sp + 856#64) 24 ∗ F)
    target post pc run al he hc' hlen ?_)
  · unfold WData; frame_perm
  intro s1 pc1 run1 al1 sp1 ht k1
  refine sepWP_of_pre_eq ?_ (wdigit hmc hs s1 seed sk hseed tr dp L leaf c hc (BitVec.ofNat 32 ds[c])
    (((s.sp + 112#64) ↦ₛ sk) ∗ ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 len) ∗
     (dp ↦ₛ WDig.enc (ds.take c)) ∗
     ((dp + BitVec.ofNat 64 (4 * (c+1))) ↦ₛ WDig.enc (ds.drop (c+1))) ∗
     stackFrameAt (s.sp - BitVec.ofNat 64 512) 496 ∗ F)
    target post pc1 run1 al1 (by rw [k1.1 19#5 (by decide), h19, sp1])
    (by rw [k1.1 20#5 (by decide), h20, sp1]) ht (by rw [k1.1 22#5 (by decide), h22, sp1])
    (by rw [k1.1 29#5 (by decide), hcp, sp1]) (by rw [k1.1 25#5 (by decide), hl])
    (by rw [k1.1 28#5 (by decide), hc']) ?_)
  · unfold WHMem; rw [sp1, WDig.enc_focus dp ds c hd, call512]; frame_perm
  intro s2 pc2 run2 al2 sp2 k2
  refine sepWP_of_pre_eq ?_ (hnext s2 pc2 run2 al2 (sp2.trans sp1)
    ((KeepRegsV.mono (by decide) k1).trans k2))
  unfold WData WHMem
  rw [sp1, WDig.enc_focus dp ds c hd, call512]
  frame_perm

end Harness.Shake.Sign24

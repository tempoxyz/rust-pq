/- A complete iteration of the WOTS+ signature loop, including the growing vector. -/
import Harness.Shake.Sign32WBody
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

abbrev WInv (sp : BitVec 64) (seed sk : List (BitVec 8)) (tree dp hpv : BitVec 64) (ds : List Nat)
    (leaf n : Nat) (w : BitVec 64) (off0 cap off : Nat) (ptr : BitVec 64) (data : List (BitVec 8))
    (F : SepProp) : SepProp :=
  WData sp seed sk tree dp ds leaf ∗ memRegion (sp + 720#64) 208 ∗ memRegion (sp + 448#64) 32 ∗
  ((sp + 104#64) ↦₆₄ w) ∗ stackFrameAt sp 1008 ∗
  (VMo (sp + 424#64) off0 cap ptr off data ∗
   ((sp + 440#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((sp + 72#64) ↦₆₄ ptr) ∗
   ((sp + 80#64) ↦₆₄ hpv) ∗ ((sp + 88#64) ↦₆₄ BitVec.ofNat 64 n) ∗ F)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 32000000 in
theorem wchainD (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (L leaf c n : Nat) (hL : L < 2 ^ 32) (hc : c < n) (hn : n < 2 ^ 32)
    (tree hpv dp w : BitVec 64) (ds : List Nat) (hd : c < ds.length)
    (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8))
    (hv : VIo off0 cap data.length off ptr) (hfit : off0 + 4 * (data.length + 32) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (pc : s.pc = 0x22fec8#64) (run : s.status = .Running) (al : s.spAligned = true)
    (r : WRegs s L c data.length)
    (hnext : ∀ (sf : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIo off0 cap' (data.length+32) off' ptr' →
      sf.pc = (if c+1 = n then 0x2300e0#64 else 0x22fec8#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      WRegs sf L (c+1) (data.length+32) → sf.readReg64 (.gpr 21#5) = hpv → KeepRegsV KW s sf →
      SepWP Harness.Text.textProg target sf
        (WInv s.sp seed sk tree dp hpv ds leaf n (BitVec.ofNat 64 data.length) off0 cap' off' ptr'
          (data ++ wval seed sk L leaf tree c (BitVec.ofNat 32 ds[c])) F) post) :
    SepWP Harness.Text.textProg target s
      (WInv s.sp seed sk tree dp hpv ds leaf n w off0 cap off ptr data F) post := by
  refine wbody hmc hs hth s seed sk hseed hsk tree dp w L leaf data.length c (by omega) ds hd
    _ target post pc run al r ?_
  intro s1 pc1 run1 al1 sp1 k1
  have len := wval_length seed sk L leaf tree c (BitVec.ofNat 32 ds[c])
  have hl : s1.readReg64 (.gpr 26#5) = BitVec.ofNat 64 L := by
    rw [k1.1 26#5 (by decide)]; exact r.2.2.2.2.1
  refine sepWP_of_pre_eq ?_ (wpush hdr hmc s1 ptr off0 cap off data _ len hv hfit hpv L hL
    (WData s.sp seed sk tree dp ds leaf ∗
     memRegion (s.sp + 720#64 + BitVec.ofNat 64 32) (208-32) ∗
     stackFrameAt (s.sp - 112#64) 896 ∗ ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 n) ∗ F)
    target post pc1 run1 al1 hl ?_)
  · rw [sp1, memRegion_split_le (s.sp + 720#64) 32 208 (by decide) (by decide), sf1008]
    frame_perm
  intro s2 cap2 ptr2 off2 hv2 pc2 run2 al2 sp2 hlen hp2 hl2 k2
  have kk := k1.trans k2
  have col : s2.readReg64 (.gpr 29#5) = BitVec.ofNat 64 c := by
    rw [kk.1 29#5 (by decide)]; exact r.2.2.2.2.2.2.1
  have sp2' := sp2.trans sp1
  refine sepWP_of_pre_eq ?_ (wtail s2 c n data.length hc (by omega) (by omega)
    (BitVec.ofNat 64 data.length)
    (VMo (s.sp + 424#64) off0 cap2 ptr2 off2
      (data ++ wval seed sk L leaf tree c (BitVec.ofNat 32 ds[c])) ∗
     ((s.sp + 72#64) ↦₆₄ ptr2) ∗ ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
     ((s.sp + 80#64) ↦₆₄ hpv) ∗
     ((s.sp + 448#64) ↦ₛ wval seed sk L leaf tree c (BitVec.ofNat 32 ds[c])) ∗
     ((s.sp + 720#64) ↦ₛ wval seed sk L leaf tree c (BitVec.ofNat 32 ds[c])) ∗
     stackFrameAt s.sp 112 ∗ WData s.sp seed sk tree dp ds leaf ∗
     memRegion (s.sp + 720#64 + BitVec.ofNat 64 32) (208-32) ∗
     stackFrameAt (s.sp - 112#64) 896 ∗ F)
    target post pc2 run2 al2 hlen col ?_)
  · rw [sp2', sp1]; frame_perm
  intro s3 pc3 run3 al3 sp3 len3 col3 k3
  have sp3' := sp3.trans sp2'
  have k : KeepRegsV KW s s3 := (KeepRegsV.mono (by decide) kk).trans (KeepRegsV.mono (by decide) k3)
  refine SepWP.weaken_pre ?_ (hnext s3 cap2 ptr2 off2 hv2 pc3 run3 al3 sp3'
    (r.step k sp3' (by rw [k3.1 28#5 (by decide), hl2]) col3 len3)
    (by rw [k3.1 21#5 (by decide), hp2]) k)
  unfold WInv
  rw [sp2', List.length_append, len, memRegion_split_le (s.sp + 720#64) 32 208 (by decide) (by decide), sf1008]
  sep_frame_apply entails_frame_left (pointsToBytes_entails_memRegion_of_length (a := s.sp + 448#64) len)
  sep_frame_apply entails_frame_left (pointsToBytes_entails_memRegion_of_length (a := s.sp + 720#64) len)
  exact Entails.of_eq (by first | frame_perm | (simp only [WData, Tables, VMo, HeapAt] <;> frame_perm))

end Harness.Shake.Sign32

/- Algorithm 10 on the linked bytes: digits, WOTS+ chains, authentication path, and branch to the layer test. -/
import Harness.Shake.Sign32Attach
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.SignWide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem signLayer (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x22600c#64 WDig32.wdig32Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x231414#64 (Xmss32.xmss32Spec z))
    (s : State) (seed sk msg : List (BitVec 8)) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (hm : msg.length = 32) (tr : BitVec 64) (L leaf hp off0 : Nat) (hL : L < 2^32)
    (hleaf : leaf < 2^32) (hp0 : 0 < hp) (hp32 : hp < 32) (hframe : Xmss32.frameN hp ≤ 10000)
    (hfit : off0 + 1800 + 4 * xl hp ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (pc : s.pc = 0x22fe8c#64) (run : s.status = .Running) (al : s.spAligned = true)
    (r : LayerRegs s L)
    (hnext : ∀ (sf : State) (sigp : BitVec 64) (off' : Nat) (J : SepProp),
      off0 ≤ off' → off' ≤ off0 + 1800 + 6*xl hp →
      sf.pc = 0x230188#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (xl hp) → sf.readReg64 (.gpr 28#5) = sigp →
      sf.readReg64 (.gpr 21#5) = BitVec.ofNat 64 hp →
      sf.readReg64 (.gpr 26#5) = BitVec.ofNat 64 L → KeepRegsV KLayer s sf →
      SepWP Harness.Text.textProg target sf
        (Signed s.sp seed sk tr L leaf hp msg sigp off' ∗ ((s.sp + 368#64) ↦ₛ msg) ∗ J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (WScratch s.sp ∗ LayerKeys s.sp seed sk tr leaf hp ∗
       ((s.sp + 368#64) ↦ₛ msg) ∗ HeapAt off0 ∗ stackFrameAt s.sp 10000 ∗ Xmss16.TreeTyp ∗ F) post := by
  refine sepWP_of_pre_eq ?_ (launch hdr hmc hs hth hwd s seed sk msg hseed hsk hm tr L leaf hp off0 hL
    (by unfold xl at hfit; omega) (stackFrameAt (s.sp - BitVec.ofNat 64 1008) (10000-1008) ∗
      Xmss16.TreeTyp ∗ F) target post pc run al r ?_)
  · rw [stackSplit s.sp 10000 1008 (by decide) (by decide)]; frame_perm
  intro s1 cap1 ptr1 dOff off1 J1 hlo hhi hv pc1 run1 al1 sp1 hl1 hh1 k1
  refine sepWP_of_pre_eq ?_ (attach hdr hmc hxn s1 seed sk msg hseed hsk tr L leaf hp hL hleaf hp0 hp32 hframe
    ptr1 cap1 dOff off1 hv (by omega) (((s.sp + 368#64) ↦ₛ msg) ∗ J1 ∗ F)
    target post pc1 run1 al1 hl1 hh1 ?_)
  · rw [sp1, stackSplit s.sp 10000 1008 (by decide) (by decide)]; frame_perm
  intro s2 sigp off2 J2 hlow hupp pc2 run2 al2 sp2 len2 ptr2 hp2 l2 k2
  have hcode := sign32_hasCode
  have k12 := k1.trans k2
  wp_sym_step
  refine sepWP_of_pre_eq ?_ (hnext _ sigp off2 (J2 ∗ J1) (by omega) (by omega)
    (by simp [wp_norm]) (by simp [wp_norm,run2])
    (by unfold State.spAligned at *;simpa [wp_norm] using al2)
    (by simp [wp_norm,sp2,sp1]) (by simp [wp_norm,len2]) (by simp [wp_norm,ptr2])
    (by simp [wp_norm,hp2]) (by simp [wp_norm,l2]) ⟨fun x hx => ?_,trivial, by simpa only [wp_norm] using k12.2.2⟩)
  · rw [sp1]; frame_perm
  · have e := k12.1 x hx
    simp only [KLayer, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h|h|h|h|h|h <;> subst h <;> simpa only [wp_norm] using e

end Harness.Shake.Sign32

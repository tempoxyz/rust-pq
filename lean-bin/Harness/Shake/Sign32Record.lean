/- Append one XMSS signature to the growing hypertree signature and advance the address. -/
import Harness.Shake.Sign32Advance
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.Sign16 (VJ VJg shr_ofNat and_mask mod_lt32)

def Journal (sp : BitVec 64) (cap : Nat) (ptr : BitVec 64) (data : List (BitVec 8)) : SepProp :=
  VJ (sp + 344#64) cap ptr data ∗
  ((sp + 24#64) ↦₆₄ ptr) ∗ ((sp + 48#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((sp + 360#64) ↦₆₄ BitVec.ofNat 64 data.length)

def Counters (sp : BitVec 64) (d hp t leaf : Nat) : SepProp :=
  ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((sp + 40#64) ↦₆₄ BitVec.ofNat 64 (2^hp-1)) ∗
  ((sp + 64#64) ↦₃₂ BitVec.ofNat 32 d) ∗ ((sp + 112#64) ↦₆₄ BitVec.ofNat 64 t) ∗
  ((sp + 120#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗ ((sp + 80#64) ↦₆₄ BitVec.ofNat 64 hp)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem recordLayer (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State) (ptr sigp : BitVec 64) (cap off L d hp t leaf : Nat)
    (msg next data sig : List (BitVec 8)) (hm : msg.length = 32) (hn : next.length = 32)
    (hsg : sig.length = xl hp) (hv : VJg (xl hp) cap data.length)
    (hfit : off + 2 * (data.length + xl hp) ≤ 0x1000000)
    (ht : t < 2^64) (hp32 : hp < 32) (hL : L+1 < 2^32) (hd : d < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (pc : s.pc = 0x2301dc#64) (run : s.status = .Running) (al : s.spAligned = true)
    (hxg : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (xl hp))
    (hptr : s.readReg64 (.gpr 28#5) = sigp)
    (hnext : ∀ (sf : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat) (J : SepProp),
      VJg (xl hp) cap' (data.length + xl hp) → off ≤ off' → off' ≤ off + 2 * (data.length + xl hp) →
      sf.pc = (if L+1=d then 0x2304c0#64 else 0x22fe8c#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (L+1) →
      sf.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (data.length + xl hp) →
      sf.readReg64 (.gpr 27#5) = 1#64 → KeepRegsV KLayer s sf →
      SepWP Harness.Text.textProg target sf
        (Journal s.sp cap' ptr' (data ++ sig) ∗ HeapAt off' ∗ J ∗ (sigp ↦ₛ sig) ∗
         ((s.sp + 368#64) ↦ₛ next) ∗ ((s.sp + 720#64) ↦ₛ next) ∗
         ((s.sp + 104#64) ↦₃₂ BitVec.ofNat 32 (L+1)) ∗ Counters s.sp d hp (t >>> hp) (t % 2^hp) ∗
         stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Journal s.sp cap ptr data ∗ HeapAt off ∗ (sigp ↦ₛ sig) ∗
       ((s.sp + 368#64) ↦ₛ msg) ∗ ((s.sp + 720#64) ↦ₛ next) ∗
       ((s.sp + 104#64) ↦₃₂ BitVec.ofNat 32 (L+1)) ∗ Counters s.sp d hp t leaf ∗ stackFrameAt s.sp 112 ∗ F) post := by
  obtain ⟨r0, r1, r2, r3, _, hr⟩ := exists_unpack64_of_length_32 hn
  obtain ⟨q0, q1, q2, q3, _, hq⟩ := exists_unpack64_of_length_32 hm
  refine sepWP_of_pre_eq ?_ (lpushJ hdr hmc s ptr cap off (xl hp) data sig hsg
    (by unfold xl; omega) hv hfit sigp r0 r1 r2 r3 q0 q1 q2 q3
    (((s.sp + 104#64) ↦₃₂ BitVec.ofNat 32 (L+1)) ∗ Counters s.sp d hp t leaf ∗ F)
    target post pc run al hxg hptr ?_)
  · unfold Journal
    rw [hq (s.sp + 368#64), hr (s.sp + 720#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    frame_perm
  intro s1 cap1 ptr1 off1 J hv1 hlo hhi pc1 run1 al1 sp1 hlen hg k1
  have lt := mod_lt32 t hp hp32
  have maskv := and_mask t hp ht (by omega)
  refine sepWP_of_pre_eq ?_ (advance s1 data.length (xl hp) L d hp (BitVec.ofNat 64 t)
    (BitVec.ofNat 64 (2^hp-1)) (BitVec.ofNat 64 leaf) (by omega) hL hd (by omega)
    (by rw [maskv, BitVec.toNat_ofNat]; omega)
    (VJ (s.sp + 344#64) cap1 ptr1 (data ++ sig) ∗ HeapAt off1 ∗ J ∗ (sigp ↦ₛ sig) ∗
     ((s.sp + 368#64) ↦ₛ next) ∗ ((s.sp + 720#64) ↦ₛ next) ∗
     ((s.sp + 24#64) ↦₆₄ ptr1) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
     stackFrameAt s.sp 112 ∗ F)
    target post pc1 run1 al1 hlen hg ?_)
  · unfold Counters
    rw [sp1, hr (s.sp + 368#64), hr (s.sp + 720#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    frame_perm
  intro s2 pc2 run2 al2 sp2 hl2 hlen2 h27 k2
  refine sepWP_of_pre_eq ?_ (hnext s2 cap1 ptr1 off1 J hv1 hlo hhi pc2 run2 al2 (sp2.trans sp1)
    hl2 hlen2 h27 ((KeepRegsV.mono (by decide) k1).trans k2))
  unfold Journal Counters
  rw [sp1, maskv, shr_ofNat t hp ht, List.length_append, hsg]
  frame_perm

end Harness.Shake.Sign32

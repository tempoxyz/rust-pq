/- One invocation of the linked XMSS signer followed by the conditional recovery and append. -/
import Harness.Shake.Sign32Connect
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.Sign16 (VJg)

abbrev need (hp M : Nat) := 3600 + 6 * xl hp + 2 * M

theorem LayerRegs.step {s sf : State} {L : Nat} (h : LayerRegs s L) (k : KeepRegsV KLayer s sf)
    (sp : sf.sp = s.sp) (h28 : sf.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (L+1))
    (h27 : sf.readReg64 (.gpr 27#5) = 1#64) : LayerRegs sf (L+1) := by
  obtain ⟨a,b,c,d,_⟩ := h
  refine ⟨?_,?_,?_,?_,h28,h27⟩
  · rw [k.1 19#5 (by decide), a, sp]
  · rw [k.1 20#5 (by decide), b, sp]
  · rw [k.1 22#5 (by decide), c, sp]
  · rw [k.1 25#5 (by decide), d, sp]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem layer (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x22600c#64 WDig32.wdig32Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x231414#64 (Xmss32.xmss32Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x231500#64 Xpk32.xpk32Spec)
    (s : State) (seed sk msg data : List (BitVec 8))
    (hseed : seed.length = 32) (hsk : sk.length = 32) (hm : msg.length = 32)
    (ptr : BitVec 64) (z : BitVec 32) (t leaf hp L d off cap M : Nat)
    (ht : t < 2^64) (hleaf : leaf < 2^32) (hp0 : 0 < hp) (hp32 : hp < 32)
    (hframe : Xmss32.frameN hp ≤ 10000) (hL : L < d) (hd : d < 2^32)
    (hv : VJg (xl hp) cap data.length) (hM : data.length + xl hp ≤ M)
    (hfit : off + need hp M ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (pc : s.pc = 0x22fe8c#64) (run : s.status = .Running) (al : s.spAligned = true)
    (r : LayerRegs s L)
    (hnext : ∀ (sf : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat) (w : BitVec 32) (J : SepProp),
      VJg (xl hp) cap' (data.length + xl hp) → off ≤ off' → off' ≤ off + need hp M →
      sf.pc = (if L+1=d then 0x2304c0#64 else 0x22fe8c#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (data.length + xl hp) →
      LayerRegs sf (L+1) → KeepRegsV KLayer s sf →
      SepWP Harness.Text.textProg target sf
        (LInv s.sp seed sk (nextRoot seed sk msg t L leaf hp d)
          (data ++ xs seed sk (BitVec.ofNat 64 t) L leaf hp msg)
          (t >>> hp) (t % 2^hp) hp d off' cap' ptr' w ∗ J ∗ F) post) :
    SepWP Harness.Text.textProg target s (LInv s.sp seed sk msg data t leaf hp d off cap ptr z ∗ F) post := by
  refine sepWP_of_pre_eq ?_ (signLayer hdr hmc hs hth hwd hxn s seed sk msg hseed hsk hm
    (BitVec.ofNat 64 t) L leaf hp off (by omega) hleaf hp0 hp32 hframe (by unfold need at hfit;omega)
    (Journal s.sp cap ptr data ∗ Control s.sp z d hp ∗ F)
    target post pc run al r ?_)
  · unfold LInv; frame_perm
  intro s1 sigp off1 J1 lo hi pc1 run1 al1 sp1 len1 ptr1 hp1 lay1 k1
  refine sepWP_of_pre_eq ?_ (connect hdr hmc hxpk s1 seed sk msg data hseed hm
    ptr sigp z t leaf hp L d off1 cap ht hp0 hp32 (by omega) hd hv (by unfold need at hfit;omega)
    (J1 ∗ F) target post pc1 run1 al1 len1 ptr1 hp1 lay1 ?_)
  · rw [sp1]; frame_perm
  intro s2 cap2 ptr2 off2 w J2 hv2 lo2 hi2 pc2 run2 al2 sp2 l2 len2 one2 k2
  have k := k1.trans k2
  refine sepWP_of_pre_eq ?_ (hnext s2 cap2 ptr2 off2 w (J2 ∗ J1) hv2 (by omega) (by unfold need; omega)
    pc2 run2 al2 (sp2.trans sp1) len2 (r.step k (sp2.trans sp1) l2 one2) k)
  rw [sp1, sepConj_assoc J2]

end Harness.Shake.Sign32

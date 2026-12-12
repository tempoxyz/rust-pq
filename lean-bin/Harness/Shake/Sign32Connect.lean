/- The register and stack invariant across a complete hypertree iteration. -/
import Harness.Shake.Sign32Record
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.SignWide
open Harness.Shake.Sign16 (VJg)

def RestSlots (sp : BitVec 64) : SepProp :=
  memRegion (sp + 424#64) 8 ∗
  memRegion (sp + 432#64) 8 ∗
  memRegion (sp + 440#64) 8 ∗
  memRegion (sp + 88#64) 8 ∗
  memRegion (sp + 96#64) 8 ∗
  memRegion (sp + 72#64) 8 ∗
  memRegion (sp + 104#64 + BitVec.ofNat 64 4) (8-4) ∗ memRegion (sp + 400#64) 24 ∗
  memRegion (sp + 480#64) 28 ∗ memRegion (sp + 448#64) 32 ∗
  memRegion (sp + 512#64) 208 ∗ memRegion (sp + 720#64 + BitVec.ofNat 64 32) (208-32) ∗ memRegion (sp + 928#64) 32

theorem slots (sp : BitVec 64) :
    WScratch sp = memRegion (sp + 104#64) 4 ∗ memRegion (sp + 720#64) 32 ∗ RestSlots sp := by
  unfold WScratch RestSlots
  rw [memRegion_split_le (sp + 720#64) 32 208 (by decide) (by decide)]
  rw [memRegion_split_le (sp + 104#64) 4 8 (by decide) (by decide)]
  frame_perm

def Control (sp : BitVec 64) (z : BitVec 32) (d hp : Nat) : SepProp :=
  (sp ↦₃₂ z) ∗ ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
  ((sp + 40#64) ↦₆₄ BitVec.ofNat 64 (2^hp-1)) ∗ ((sp + 64#64) ↦₃₂ BitVec.ofNat 32 d)

def LInv (sp : BitVec 64) (seed sk msg data : List (BitVec 8))
    (t leaf hp d off cap : Nat) (ptr : BitVec 64) (z : BitVec 32) : SepProp :=
  WScratch sp ∗ LayerKeys sp seed sk (BitVec.ofNat 64 t) leaf hp ∗
  ((sp + 368#64) ↦ₛ msg) ∗ HeapAt off ∗ stackFrameAt sp 10000 ∗ Xmss16.TreeTyp ∗
  (Journal sp cap ptr data ∗ Control sp z d hp)

abbrev nextRoot (seed sk msg : List (BitVec 8)) (t L leaf hp d : Nat) :=
  recovered seed msg (xs seed sk (BitVec.ofNat 64 t) L leaf hp msg) (BitVec.ofNat 64 t) L leaf hp d

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem connect (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hxpk : subroutine_ok Harness.Text.textProg 0x231500#64 Xpk32.xpk32Spec)
    (s : State) (seed sk msg data : List (BitVec 8)) (hseed : seed.length = 32) (hm : msg.length = 32)
    (ptr sigp : BitVec 64) (z : BitVec 32) (t leaf hp L d off cap : Nat)
    (ht : t < 2^64) (hp0 : 0 < hp) (hp32 : hp < 32) (hL : L+1 < 2^32) (hd : d < 2^32)
    (hv : VJg (xl hp) cap data.length)
    (hfit : off + 1800 + 2*(data.length+xl hp) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (pc : s.pc = 0x230188#64) (run : s.status = .Running) (al : s.spAligned = true)
    (len : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (xl hp)) (ph : s.readReg64 (.gpr 28#5) = sigp)
    (hh : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 hp)
    (hl : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 L)
    (hnext : ∀ (sf : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat) (w : BitVec 32) (J : SepProp),
      VJg (xl hp) cap' (data.length + xl hp) → off ≤ off' → off' ≤ off + 1800 + 2*(data.length+xl hp) →
      sf.pc = (if L+1=d then 0x2304c0#64 else 0x22fe8c#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (L+1) →
      sf.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (data.length + xl hp) →
      sf.readReg64 (.gpr 27#5) = 1#64 → KeepRegsV KLayer s sf →
      SepWP Harness.Text.textProg target sf
        (LInv s.sp seed sk (nextRoot seed sk msg t L leaf hp d)
          (data ++ xs seed sk (BitVec.ofNat 64 t) L leaf hp msg)
          (t >>> hp) (t % 2^hp) hp d off' cap' ptr' w ∗ J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Signed s.sp seed sk (BitVec.ofNat 64 t) L leaf hp msg sigp off ∗
       ((s.sp + 368#64) ↦ₛ msg) ∗ Journal s.sp cap ptr data ∗ Control s.sp z d hp ∗ F) post := by
  unfold Signed
  rw [slots, sepConj_assoc, sepConj_assoc]
  refine open4 fun y => ?_
  let sig := xs seed sk (BitVec.ofNat 64 t) L leaf hp msg
  have hlx : sig.length = xl hp := xl_eq _ _ _ _ _ _ _
  refine sepWP_of_pre_eq ?_ (recover hxpk s (BitVec.ofNat 64 t) sigp z y seed msg sig L leaf hp d off
    hseed hm hlx hp0 hp32 hL hd (by omega)
    (RestSlots s.sp ∗ ((s.sp + 128#64) ↦ₛ sk) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
     stackFrameAt (s.sp - BitVec.ofNat 64 1936) (10000-1936) ∗ Journal s.sp cap ptr data ∗
     ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
     ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 (2^hp-1)) ∗ F)
    target post pc run al hl hh len ph ?_)
  · unfold Control LayerKeys sig
    rw [stackSplit s.sp 10000 1936 (by decide) (by decide)]
    frame_perm
  intro s1 off1 w hlo hhi pc1 run1 al1 sp1  k1
  have hnextlen : (nextRoot seed sk msg t L leaf hp d).length = 32 := recovered_length _ _ _ _ _ _ _ _ hm
  let loose := memRegion (0x244638#64 + BitVec.ofNat 64 off) (off1-off)
  refine sepWP_of_pre_eq ?_ (recordLayer hdr hmc s1 ptr sigp cap off1 L d hp t leaf
    msg (nextRoot seed sk msg t L leaf hp d) data sig hm hnextlen hlx hv (by omega) ht hp32 hL hd
    (RestSlots s.sp ∗ ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 128#64) ↦ₛ sk) ∗
     (s.sp ↦₃₂ w) ∗ Tables ∗ Xmss16.TreeTyp ∗ rc ∗
     stackFrameAt (s.sp - BitVec.ofNat 64 112) (1936-112) ∗
     stackFrameAt (s.sp - BitVec.ofNat 64 1936) (10000-1936) ∗ loose ∗ F)
    target post pc1 run1 al1 (by rw [k1.1 27#5 (by decide), len])
    (by rw [k1.1 28#5 (by decide), ph]) ?_)
  · rw [sp1, stackSplit s.sp 1936 112 (by decide) (by decide)]
    unfold Counters nextRoot sig loose
    frame_perm
  intro s2 cap2 ptr2 off2 J2 hv2 lo2 hi2 pc2 run2 al2 sp2 hl2 len2 h27 k2
  refine SepWP.weaken_pre ?_ (hnext s2 cap2 ptr2 off2 w
    (J2 ∗ (sigp ↦ₛ sig) ∗ loose) hv2 (by omega) (by omega) pc2 run2 al2 (sp2.trans sp1)
    hl2 len2 h27 ((KeepRegsV.mono (by decide) k1).trans k2))
  unfold LInv LayerKeys Control Counters
  rw [slots, sp1, stackSplit s.sp 10000 1936 (by decide) (by decide),
    stackSplit s.sp 1936 112 (by decide) (by decide)]
  sep_frame_apply entails_frame_left (pointsToBytes_entails_memRegion_of_length (a := s.sp + 720#64) hnextlen)
  sep_frame_apply entails_frame_left (pointsTo32_entails_memRegion (s.sp + 104#64) (BitVec.ofNat 32 (L+1)))
  refine Entails.of_eq ?_
  simp only [sig, loose, Tables, Xmss16.TreeTyp, HeapAt, RestSlots, Journal, Sign16.VJ]
  frame_perm

end Harness.Shake.Sign32

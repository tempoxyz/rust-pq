import Harness.Sha2.Vfy24Code
import Harness.Sha2.Vfy24Context
import Harness.Sha2.Xpk24Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk24Ok
import Harness.Sha2.Kg24Ok
import Harness.Sha2.SeedCtx24Ok
import Harness.Shake.Vfy24Blk
import Harness.Shake.Params16
import Harness.Sha2.HMsg24Ok
import Harness.Shake.Vfy16Main
import Harness.Shake.Xmss16Node
import Harness.Shake.Vfy24Args
import Harness.Shake.Vfy16Ok
import Harness.Alloc.GrowOneU8
import Harness.Alloc.DoReserve1
import Harness.MemOpsProof
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24 Harness.Shake
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)

open Harness.Shake.Vfy16 (subN ult_false w32_of w64_of32)

open Harness.Shake.Vfy16 (PrmR lsl_lsr mask_eq neg_sh ForsTyp treeB leafB)


open Harness.Shake.Vfy16 (umaddl_ka mulN addN z32 beqN call_withContext)
open Harness.Shake.Xmss16 (Saved)

/-- Exact-length requests, with a read-only parameter record and the
public key and signature at their linked harness offsets. The caller
owns the frame outside the listed input, table and scratch regions. -/
def vfy24Spec : Arm64.Spec (_root_.Spec.Params × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (p,P,msgp,ctxp,msg,ctx,sig,pk,off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = P ∧
       s0.readReg64 (.gpr 1#5) = msgp ∧
       s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length ∧
       s0.readReg64 (.gpr 3#5) = BitVec.ofNat 64 p.sigBytes ∧
       s0.readReg64 (.gpr 4#5) = ctxp ∧
       s0.readReg64 (.gpr 5#5) = BitVec.ofNat 64 ctx.length ∧
       Profile p ∧
       pk.length = 48 ∧
       sig.length = p.sigBytes ∧
       ctx.length < 256 ∧
       msg.length < 2^24 ∧
       off+wcBudget ctx.length msg.length+14500+1400*p.d ≤ 0x1000000⌝ ∗
       PrmR P 24 p.m p.h p.d p.hp p.a p.k ∗
       (msgp ↦ₛ msg) ∗
       (ctxp ↦ₛ ctx) ∗
       (0x1244642#64 ↦ₛ pk) ∗
       (0x1244672#64 ↦ₛ sig) ∗
       Constants ∗
       HeapAt off ∗
       stackFrameAt s0.sp 10448
  post := fun (p,_,_,_,msg,ctx,sig,pk,_) s0 sf =>
    ⌜sf.readReg64 .x0 = (if _root_.Spec.slhVerify p msg sig ctx pk then 1#64 else 0#64)⌝ ∗
      stackFrameAt s0.sp 96 ∗ anyHeap

theorem frame (sp : BitVec 64) :
    stackFrameAt sp 10448 = stackFrameAt sp 96 ∗
      memRegion (sp - 400#64) 304 ∗ stackFrameAt (sp - 400#64) 10048 := by
  rw [show 10448 = 96 + (304+10048) from rfl,
      stackFrameAt_split sp 96 (304+10048),stackFrameAt_split _ 304 10048,
      stackFrameAt_eq_memRegion _ 304]
  rw [show sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 304 = sp - 400#64 by bv_omega]

set_option maxHeartbeats 32000000 in
theorem vfy24_ok : subroutine_ok Harness.Text.textProg 0x23389c#64 vfy24Spec := by
  have hw := Shake.withContext_ok MemOpsProof.memcpy_ok
    (Alloc.goU8_ok MemOpsProof.memcpy_ok) (Alloc.dr1_ok MemOpsProof.memcpy_ok)
  apply subroutine_ok_of_sepWP_init
  rintro ⟨p,P,msgp,ctxp,msg,ctx,sig,pk,off⟩ R s0 hp hr hm ha
  simp only [vfy24Spec] at hm
  rw [sepConj_assoc,satisfies_pure_sepConj] at hm
  obtain ⟨⟨x0,x1,x2,x3,x4,x5,v,hpk,hs,hc,hml,hb⟩,mem⟩ := hm
  refine ⟨_,mem,?_⟩
  rw [frame]
  refine Harness.Sha2.Sched.pre_eq ?_ (enter s0 p v P msgp ctxp msg ctx
    (memRegion (s0.sp - 400#64) 304 ∗
       stackFrameAt (s0.sp - 400#64) 10048 ∗
       HeapAt off ∗
       (msgp ↦ₛ msg) ∗
       (ctxp ↦ₛ ctx) ∗
       (0x1244642#64 ↦ₛ pk) ∗
       (0x1244672#64 ↦ₛ sig) ∗
       Constants) _ _ hp hr ha x0 x1 x2 x3 x4 x5 ?_)
  · frame_perm
  intro s sp sr sa ss r0 r1 r2 r3 r4 r5 r19 r20 r21 r22 r23 r25 r26 r28 cs
  refine Harness.Sha2.Sched.pre_eq ?_ (context s MemOpsProof.memset_ok MemOpsProof.memcpy_ok
    MemOpsProof.memcmp_ok hw p v P msgp ctxp msg ctx pk sig off hpk hs hc hml hb
    (Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))) _ _ sp sr sa r0 r1 r2 r3 r4 r5 r19 r20 r21 r22 r23 r25 r26 r28 ?_)
  · rw [ss];frame_perm
  intro q qp qr qa qs res cq
  have orig : q.sp + 400#64 = s0.sp := by rw [qs,ss]; bv_omega
  refine Harness.Sha2.Sched.pre_eq ?_ (vepi q (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))
    anyHeap _ qp qr qa ?_)
  · rw [orig];ac_rfl
  intro t _ _ ts t0 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 ct
  refine ⟨fun h => Satisfies.mono (sepConj_mono_left ?_) h,ts.trans orig,
    ⟨t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29,ct.trans (cq.trans cs)⟩⟩
  simp only [vfy24Spec]
  rw [orig]
  exact Entails.pure_right (t0.trans res)
    (sepConj_mono_left (Shake.Xmss16.saved_frame _ _ _ _ _ _ _ _ _ _ _ _ _))

end Harness.Sha2.Vfy24

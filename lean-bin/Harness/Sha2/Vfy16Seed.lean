import Harness.Sha2.Vfy16Code
import Harness.Sha2.Vfy16CheckTail
import Harness.Sha2.Xpk16Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk16Ok
import Harness.Sha2.Kg16Ok
import Harness.Sha2.SeedCtx16Ok
import Harness.Shake.Vfy16Blk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)

open Harness.Shake.Vfy16 (subN ult_false w32_of w64_of32)

set_option maxHeartbeats 24000000 in
theorem seed (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (hcp : MemcmpOk)
    (p : _root_.Spec.Params) (v : Profile p) (dp z : BitVec 64)
    (seed root sigF md htsig : List (BitVec 8)) (t l off : Nat) (hseed : seed.length = 16) (hroot : root.length = 16)
    (hsig : htsig.length = p.d * p.xmssSigBytes) (hr : htsig.length < 2^64)
    (fs : sigF.length = p.forsSigBytes) (mdlen : md.length = p.mdBytes)
    (ht : t < 2^64) (hl : l < 2^32)
    (budget : off+9500+1200*p.d ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216568#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (lr : s.readReg64 .lr = 0x2336ec#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 176#64))
    (x1 : s.readReg64 (.gpr 1#5) = 0x1244642#64)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 p.forsSigBytes)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 l)
    (x26 : s.readReg64 (.gpr 26#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 p.hp).toNat % 64))
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (p.forsSigBytes+16))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.sigBytes)
    (next : ∀ q : State, q.pc = 0x233574#64 → q.status = .Running → q.spAligned = true → q.sp = s.sp →
      q.readReg64 (.gpr 0#5) = (if _root_.Spec.htVerify p (_root_.Spec.forsPkFromSig p sigF md seed (Shake.VfySpec.forsAdrs t l)) htsig seed t l root then 1#64 else 0#64) → calleeSavedVRegs q = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target q (anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 80#64) ↦₆₄ dp) ∗
       ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 p.mdBytes) ∗
       (s.sp ↦₆₄ z) ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 t) ∗
       ((s.sp + 152#64) ↦₃₂ 0#32) ∗
       ((s.sp + 156#64) ↦₃₂ 3#32) ∗
       ((s.sp + 160#64) ↦₃₂ BitVec.ofNat 32 l) ∗
       (0x1244642#64 ↦ₛ seed) ∗
       memRegion (s.sp + 176#64) 112 ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       TreeTyp ∗
       PairLen ∗
       stackFrameAt s.sp 9936 ∗
       (0x1244672#64 ↦ₛ sigF) ∗
       (dp ↦ₛ md) ∗
       memRegion (s.sp + 288#64) 16 ∗
       HeapAt off ∗
       RootBuf s.sp root ∗
       memRegion (s.sp + 304#64) 16 ∗
       ((0x1244672#64 + BitVec.ofNat 64 p.forsSigBytes) ↦ₛ htsig) ∗ F) post := by
  have st : stackFrameAt s.sp 9936 = stackFrameAt s.sp 368 ∗ stackFrameAt (s.sp - 368#64) 9568 :=
    stackFrameAt_split s.sp 368 9568
  refine Harness.Sha2.Sched.pre_eq ?_ (Kg16.call_seed (SeedCtx16.seed_ctx_ok hms hmc)
    s (s.sp + 176#64) 0x1244642#64 s.sp seed hseed
    (((s.sp + 80#64) ↦₆₄ dp) ∗
       ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 p.mdBytes) ∗
       (s.sp ↦₆₄ z) ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 t) ∗
       ((s.sp + 152#64) ↦₃₂ 0#32) ∗
       ((s.sp + 156#64) ↦₃₂ 3#32) ∗
       ((s.sp + 160#64) ↦₃₂ BitVec.ofNat 32 l) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       TreeTyp ∗
       PairLen ∗
       stackFrameAt (s.sp - 368#64) 9568 ∗
       (0x1244672#64 ↦ₛ sigF) ∗
       (dp ↦ₛ md) ∗
       memRegion (s.sp + 288#64) 16 ∗
       HeapAt off ∗
       RootBuf s.sp root ∗
       memRegion (s.sp + 304#64) 16 ∗
       ((0x1244672#64 + BitVec.ofNat 64 p.forsSigBytes) ↦ₛ htsig) ∗
       F) 0x2336ec#64 target post hpc hrun hal rfl lr x0 x1 ?_)
  · rw [st];frame_perm
  intro u up ur ua us cu
  refine Harness.Sha2.Sched.pre_eq ?_ (checkTail u p v dp t l z
    (XEnv (s.sp + 176#64) seed ∗
       (0x1244672#64 ↦ₛ sigF) ∗
       (dp ↦ₛ md) ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 t) ∗
       ((s.sp + 152#64) ↦₃₂ 0#32) ∗
       ((s.sp + 156#64) ↦₃₂ 3#32) ∗
       ((s.sp + 160#64) ↦₃₂ BitVec.ofNat 32 l) ∗
       memRegion (s.sp + 288#64) 16 ∗
       HeapAt off ∗
       RootBuf s.sp root ∗
       memRegion (s.sp + 304#64) 16 ∗
       ((0x1244672#64 + BitVec.ofNat 64 p.forsSigBytes) ↦ₛ htsig) ∗
       stackFrameAt s.sp 9936 ∗
       (0x1244642#64 ↦ₛ seed) ∗
       (((s.sp + 176#64) + 96#64) ↦ₛ seed) ∗
       ((s.sp + 176#64) ↦ₛ List.replicate 64 0#8) ∗
       F) target post up ur ua
    (cu.1.trans x19) (cu.2.1.trans x20) (cu.2.2.1.trans x21) (cu.2.2.2.1.trans x22) (cu.2.2.2.2.1.trans x23) (cu.2.2.2.2.2.1.trans x24) (cu.2.2.2.2.2.2.1.trans x25) (cu.2.2.2.2.2.2.2.1.trans x26) (cu.2.2.2.2.2.2.2.2.1.trans x27) (cu.2.2.2.2.2.2.2.2.2.1.trans x28) (cu.2.2.2.2.2.2.2.2.2.2.1.trans x29) ?_)
  · rw [us,Kg16.seedBytes_split (s.sp + 176#64) seed,st]
    simp only [XEnv,sepConj_assoc];frame_perm
  intro w wp wr wa ws wl u0 u1 u2 u3 u4 u5 u6 u7 u19 u20 u23 u24 u25 u26 u28 u29 cw
  rw [us] at ws u0 u7 ⊢
  have sl : p.sigBytes - (p.forsSigBytes+16) = htsig.length := by rw [hsig,form p v];omega
  rw [sl] at u29
  refine Harness.Sha2.Sched.pre_eq ?_ (recover w hms hmc hcp p v dp seed root sigF md htsig
    t l off hseed hroot hsig hr fs mdlen ht hl budget
    (((s.sp + 80#64) ↦₆₄ dp) ∗
       ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 p.mdBytes) ∗
       (0x1244642#64 ↦ₛ seed) ∗
       (((s.sp + 176#64) + 96#64) ↦ₛ seed) ∗
       ((s.sp + 176#64) ↦ₛ List.replicate 64 0#8) ∗
       F)
    target post wp wr wa wl (by rw [ws];exact u0) u1 u2 u3 u4 u5 u6 (by rw [ws];exact u7)
    u19 u20 u23 u24 u25 u26 u28 u29 ?_)
  · rw [ws];frame_perm
  intro q qp qr qa qs bit cq
  rw [ws] at qs
  refine SepWP.weaken_pre ?_ (next q qp qr qa qs bit (cq.trans (cw.trans (KeepRegsV.of_calleeSaved (rs := []) (by simp) cu).2.2)))
  refine discard (Q := anyHeap ∗
       ((s.sp + 80#64) ↦₆₄ dp) ∗
       ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 p.mdBytes) ∗
       (0x1244642#64 ↦ₛ seed) ∗
       (((s.sp + 176#64) + 96#64) ↦ₛ seed) ∗
       ((s.sp + 176#64) ↦ₛ List.replicate 64 0#8)) ?_
  simp only [sepConj_assoc] <;> try frame_perm

end Harness.Sha2.Vfy16

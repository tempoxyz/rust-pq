import Harness.Sha2.Vfy24Code
import Harness.Sha2.Vfy24Verdict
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
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)

open Harness.Shake.Vfy16 (subN ult_false w32_of w64_of32)

open Harness.Shake.Vfy16 (PrmR lsl_lsr mask_eq neg_sh ForsTyp treeB leafB)


open Harness.Shake.Vfy16 (umaddl_ka mulN addN z32 beqN call_withContext)
open Harness.Shake.Xmss16 (Saved)

set_option maxHeartbeats 24000000 in
theorem internal (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (hcp : MemcmpOk) (p : _root_.Spec.Params) (v : Profile p)
    (P pm z : BitVec 64) (r seed root msg sigF htsig : List (BitVec 8)) (off : Nat) (z16 z24 z104 z112 : BitVec 64) (z120 z124 z128 : BitVec 32) (z56 z64 z72 : BitVec 64)
    (hrlen : r.length = 24) (hm0 : 0 < msg.length) (hml : msg.length < 2^32)
    (hseed : seed.length = 24) (hroot : root.length = 24)
    (hsig : htsig.length = p.d * p.xmssSigBytes) (hr : htsig.length < 2^64)
    (fs : sigF.length = p.forsSigBytes)
    (budget : off+14500+1400*p.d ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233928#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (p.k*(p.a+1)))
    (x24 : s.readReg64 (.gpr 24#5) = P)
    (x25 : s.readReg64 (.gpr 25#5) = 24#64)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (p.d*p.xmssSigBytes))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.sigBytes)
    (next : ∀ q : State, q.pc = 0x2338f0#64 → q.status = .Running → q.spAligned = true → q.sp = s.sp →
      q.readReg64 (.gpr 0#5) = (if verdict p r seed root msg sigF htsig then 1#64 else 0#64) → calleeSavedVRegs q = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target q (anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 p.m) ∗
       ((s.sp + 40#64) ↦₆₄ pm) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 msg.length) ∗
       (0x124465a#64 ↦ₛ root) ∗
       ((s.sp + 56#64) ↦₆₄ z56) ∗
       ((s.sp + 64#64) ↦₆₄ z64) ∗
       ((s.sp + 72#64) ↦₆₄ z72) ∗
       ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       (s.sp ↦₆₄ z) ∗
       ((s.sp + 16#64) ↦₆₄ z16) ∗
       ((s.sp + 24#64) ↦₆₄ z24) ∗
       ((s.sp + 104#64) ↦₆₄ z104) ∗
       ((s.sp + 112#64) ↦₆₄ z112) ∗
       ((s.sp + 120#64) ↦₃₂ z120) ∗
       ((s.sp + 124#64) ↦₃₂ z124) ∗
       ((s.sp + 128#64) ↦₃₂ z128) ∗
       memRegion (s.sp + 136#64) 120 ∗
       C512.stateMem true 0x2002b0#64 _root_.Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* _root_.Spec.SHA512.K) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       ForsTyp ∗
       (0x124468a#64 ↦ₛ sigF) ∗
       memRegion (s.sp + 256#64) 24 ∗
       memRegion (s.sp + 280#64) 24 ∗
       ((0x124468a#64 + BitVec.ofNat 64 p.forsSigBytes) ↦ₛ htsig) ∗
       memRegion (s.sp + 80#64) 24 ∗
       (0x1244672#64 ↦ₛ r) ∗
       (0x1244642#64 ↦ₛ seed) ∗
       (pm ↦ₛ msg) ∗
       stackFrameAt s.sp 10048 ∗
       HeapAt off ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (arguments s p v P pm root msg z56 z64 z72
    hroot (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       (s.sp ↦₆₄ z) ∗
       ((s.sp + 16#64) ↦₆₄ z16) ∗
       ((s.sp + 24#64) ↦₆₄ z24) ∗
       ((s.sp + 104#64) ↦₆₄ z104) ∗
       ((s.sp + 112#64) ↦₆₄ z112) ∗
       ((s.sp + 120#64) ↦₃₂ z120) ∗
       ((s.sp + 124#64) ↦₃₂ z124) ∗
       ((s.sp + 128#64) ↦₃₂ z128) ∗
       memRegion (s.sp + 136#64) 120 ∗
       C512.stateMem true 0x2002b0#64 _root_.Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* _root_.Spec.SHA512.K) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       ForsTyp ∗
       (0x124468a#64 ↦ₛ sigF) ∗
       memRegion (s.sp + 256#64) 24 ∗
       memRegion (s.sp + 280#64) 24 ∗
       ((0x124468a#64 + BitVec.ofNat 64 p.forsSigBytes) ↦ₛ htsig) ∗
       memRegion (s.sp + 80#64) 24 ∗
       (0x1244672#64 ↦ₛ r) ∗
       (0x1244642#64 ↦ₛ seed) ∗
       (pm ↦ₛ msg) ∗
       stackFrameAt s.sp 10048 ∗
       HeapAt off ∗
       F) target post hpc hrun hal x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 ?_)
  · frame_perm
  intro u up ur ua us lr u0 u1 u2 u3 u4 u5 u6 u19 u20 u21 u22 u23 u24 u28 u29 cu
  rw [← us] at u0
  refine Harness.Sha2.Sched.pre_eq ?_ (verifyHash u hms hmc hcp p v P pm z
    r seed root msg sigF htsig off z16 z24 z104 z112 z120 z124 z128
    hrlen hm0 hml hseed hroot hsig hr fs budget
    (((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 p.m) ∗
       ((s.sp + 40#64) ↦₆₄ pm) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 msg.length) ∗
       F) target post up ur ua lr u0 u1 u2 u3 u4 u5 u6 u19 u20 u21 u22 u23 u24 u28 u29 ?_)
  · rw [us];frame_perm
  intro q qp qr qa qs res cq
  rw [us] at qs
  refine SepWP.weaken_pre ?_ (next q qp qr qa qs res (cq.trans cu))
  refine discard (Q := anyHeap ∗
       ((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 p.m) ∗
       ((s.sp + 40#64) ↦₆₄ pm) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 msg.length)) ?_
  simp only [sepConj_assoc] <;> try frame_perm

end Harness.Sha2.Vfy24

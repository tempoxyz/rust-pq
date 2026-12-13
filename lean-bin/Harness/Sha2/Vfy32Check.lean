import Harness.Sha2.Vfy32Code
import Harness.Sha2.Vfy32Digest
import Harness.Sha2.Xpk32Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk32Ok
import Harness.Sha2.Kg32Ok
import Harness.Sha2.SeedCtx32Ok
import Harness.Shake.Vfy32Blk
import Harness.Shake.Params16
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)

open Harness.Shake.Vfy16 (subN ult_false w32_of w64_of32)

open Harness.Shake.Vfy16 (PrmR lsl_lsr mask_eq neg_sh ForsTyp treeB leafB)


set_option maxHeartbeats 32000000 in
theorem verifyDigest (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (hcp : MemcmpOk) (p : _root_.Spec.Params) (v : Profile p)
    (P dp z : BitVec 64) (seed root sigF htsig dg : List (BitVec 8)) (off : Nat) (z16 z24 z112 z120 : BitVec 64) (z128 z132 z136 : BitVec 32)
    (hseed : seed.length = 32) (hroot : root.length = 32)
    (hsig : htsig.length = p.d * p.xmssSigBytes) (hr : htsig.length < 2^64)
    (fs : sigF.length = p.forsSigBytes) (size : dg.length = p.m)
    (budget : off+9500+1800*p.d ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233dac#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a)
    (x23 : s.readReg64 (.gpr 23#5) = P)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 p.forsSigBytes)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.sigBytes)
    (next : ∀ q : State, q.pc = 0x233cbc#64 → q.status = .Running → q.spAligned = true → q.sp = s.sp →
      q.readReg64 (.gpr 0#5) = (if _root_.Spec.htVerify p (_root_.Spec.forsPkFromSig p sigF (dg.take p.mdBytes) seed (Shake.VfySpec.forsAdrs (treeB p dg) (leafB p dg))) htsig seed (treeB p dg) (leafB p dg) root then 1#64 else 0#64) → calleeSavedVRegs q = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target q (anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((s.sp + 96#64) ↦₆₄ dp) ∗
       ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       (dp ↦ₛ dg) ∗
       ((s.sp + 16#64) ↦₆₄ z16) ∗
       ((s.sp + 24#64) ↦₆₄ z24) ∗
       ((s.sp + 112#64) ↦₆₄ z112) ∗
       ((s.sp + 120#64) ↦₆₄ z120) ∗
       ((s.sp + 128#64) ↦₃₂ z128) ∗
       ((s.sp + 132#64) ↦₃₂ z132) ∗
       ((s.sp + 136#64) ↦₃₂ z136) ∗
       ForsTyp ∗
       (s.sp ↦₆₄ z) ∗
       (0x1244642#64 ↦ₛ seed) ∗
       memRegion (s.sp + 144#64) 128 ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (0x2002b0#64 ↦₆₄ᵣ* Spec.SHA512.H0) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       stackFrameAt s.sp 10096 ∗
       (0x12446a2#64 ↦ₛ sigF) ∗
       memRegion (s.sp + 272#64) 32 ∗
       HeapAt off ∗
       RootBuf s.sp root ∗
       memRegion (s.sp + 304#64) 32 ∗
       ((0x12446a2#64 + BitVec.ofNat 64 p.forsSigBytes) ↦ₛ htsig) ∗ F) post := by
  have hm : p.mdBytes ≤ p.m := by rw [v.valid.m_eq];omega
  have mi : (dg.take p.mdBytes).length = p.mdBytes := by simp only [List.length_take];omega
  refine Harness.Sha2.Sched.pre_eq ?_ (decode s p v P dp dg  z16 z24 z112 z120 z128 z132 z136
    size ((s.sp ↦₆₄ z) ∗
       (0x1244642#64 ↦ₛ seed) ∗
       memRegion (s.sp + 144#64) 128 ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (0x2002b0#64 ↦₆₄ᵣ* Spec.SHA512.H0) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       stackFrameAt s.sp 10096 ∗
       (0x12446a2#64 ↦ₛ sigF) ∗
       memRegion (s.sp + 272#64) 32 ∗
       HeapAt off ∗
       RootBuf s.sp root ∗
       memRegion (s.sp + 304#64) 32 ∗
       ((0x12446a2#64 + BitVec.ofNat 64 p.forsSigBytes) ↦ₛ htsig) ∗
       F) target post hpc hrun hal x19 x20 x21 x22 x23 x24 x28 x29 ?_)
  · try ac_rfl
  intro u up ur ua us lr u0 u1 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 cu
  rw [← us] at u0
  have hT := Shake.VfySpec.treeB_lt p v.valid dg
  have hL := Shake.VfySpec.leafB_lt p v.valid dg
  refine Harness.Sha2.Sched.pre_eq ?_ (Vfy32.seed u hms hmc hcp p v dp z seed root sigF
    (dg.take p.mdBytes) htsig (treeB p dg) (leafB p dg) off hseed hroot hsig hr fs mi hT hL budget
    (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((s.sp + 96#64) ↦₆₄ dp) ∗
       ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       ((s.sp + 132#64) ↦₃₂ 0#32) ∗
       ((s.sp + 136#64) ↦₃₂ 0#32) ∗
       ForsTyp ∗
       ((dp + BitVec.ofNat 64 p.mdBytes) ↦ₛ (dg.drop p.mdBytes)) ∗
       F) target post up ur ua lr u0 u1 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 ?_)
  · rw [us,pointsToBytes_partition dp dg p.mdBytes (by omega),
      pointsTo64_split32 (s.sp + 120#64) 0x300000000#64]
    simp only [BitVec.add_assoc,BitVec.reduceAdd,BitVec.reduceExtractLsb'];frame_perm
  intro q qp qr qa qs res cq
  rw [us] at qs
  refine SepWP.weaken_pre ?_ (next q qp qr qa qs res (cq.trans cu))
  refine discard (Q := anyHeap ∗
       ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((s.sp + 96#64) ↦₆₄ dp) ∗
       ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       ((s.sp + 132#64) ↦₃₂ 0#32) ∗
       ((s.sp + 136#64) ↦₃₂ 0#32) ∗
       ForsTyp ∗
       ((dp + BitVec.ofNat 64 p.mdBytes) ↦ₛ (dg.drop p.mdBytes))) ?_
  simp only [sepConj_assoc] <;> try frame_perm

end Harness.Sha2.Vfy32

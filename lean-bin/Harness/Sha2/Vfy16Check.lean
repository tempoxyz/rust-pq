import Harness.Sha2.Vfy16Code
import Harness.Sha2.Vfy16Digest
import Harness.Sha2.Xpk16Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk16Ok
import Harness.Sha2.Kg16Ok
import Harness.Sha2.SeedCtx16Ok
import Harness.Shake.Vfy16Blk
import Harness.Shake.Params16
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)

open Harness.Shake.Vfy16 (subN ult_false w32_of w64_of32)

open Harness.Shake.Vfy16 (PrmR lsl_lsr mask_eq neg_sh ForsTyp treeB leafB)


set_option maxHeartbeats 32000000 in
theorem verifyDigest (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (hcp : MemcmpOk) (p : _root_.Spec.Params) (v : Profile p)
    (P dp z : BitVec 64) (seed root sigF htsig dg : List (BitVec 8)) (off : Nat) (z80 z88 z32 z40 z144 z152 : BitVec 64) (z160 z164 z168 z28 : BitVec 32)
    (hseed : seed.length = 16) (hroot : root.length = 16)
    (hsig : htsig.length = p.d * p.xmssSigBytes) (hr : htsig.length < 2^64)
    (fs : sigF.length = p.forsSigBytes) (size : dg.length = p.m)
    (budget : off+9500+1200*p.d ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233614#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 p.forsSigBytes)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.zeroExtend 64 (root[11]! ++ root[10]!))
    (x25 : s.readReg64 (.gpr 25#5) = P)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 (root[9]! ++ root[8]!))
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 (root[15]! ++ root[14]!))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.sigBytes)
    (next : ∀ q : State, q.pc = 0x233574#64 → q.status = .Running → q.spAligned = true → q.sp = s.sp →
      q.readReg64 (.gpr 0#5) = (if _root_.Spec.htVerify p (_root_.Spec.forsPkFromSig p sigF (dg.take p.mdBytes) seed (Shake.VfySpec.forsAdrs (treeB p dg) (leafB p dg))) htsig seed (treeB p dg) (leafB p dg) root then 1#64 else 0#64) → calleeSavedVRegs q = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target q (anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((s.sp + 128#64) ↦₆₄ dp) ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       (dp ↦ₛ dg) ∗
       ((s.sp + 80#64) ↦₆₄ z80) ∗
       ((s.sp + 88#64) ↦₆₄ z88) ∗
       ((s.sp + 32#64) ↦₆₄ z32) ∗
       ((s.sp + 40#64) ↦₆₄ z40) ∗
       ((s.sp + 144#64) ↦₆₄ z144) ∗
       ((s.sp + 152#64) ↦₆₄ z152) ∗
       ((s.sp + 160#64) ↦₃₂ z160) ∗
       ((s.sp + 164#64) ↦₃₂ z164) ∗
       ((s.sp + 168#64) ↦₃₂ z168) ∗
       ((s.sp + 28#64) ↦₃₂ z28) ∗
       ForsTyp ∗
       (s.sp ↦₆₄ z) ∗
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
       memRegion (s.sp + 288#64) 16 ∗
       HeapAt off ∗
       ((s.sp + 48#64) ↦₃₂ BitVec.zeroExtend 32 (root[5]! ++ root[4]!)) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.zeroExtend 32 (root[7]! ++ root[6]!)) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.zeroExtend 64 (root[1]! ++ root[0]!)) ∗
       ((s.sp + 64#64) ↦₆₄ BitVec.zeroExtend 64 (root[3]! ++ root[2]!)) ∗
       ((s.sp + 76#64) ↦₃₂ BitVec.zeroExtend 32 (root[13]! ++ root[12]!)) ∗
       memRegion (s.sp + 304#64) 16 ∗
       ((0x1244672#64 + BitVec.ofNat 64 p.forsSigBytes) ↦ₛ htsig) ∗ F) post := by
  have hm : p.mdBytes ≤ p.m := by rw [v.valid.m_eq];omega
  have mi : (dg.take p.mdBytes).length = p.mdBytes := by simp only [List.length_take];omega
  refine Harness.Sha2.Sched.pre_eq ?_ (decode s p v P dp dg (root[9]! ++ root[8]!) (root[11]! ++ root[10]!) (root[15]! ++ root[14]!) z80 z88 z32 z40 z144 z152 z160 z164 z168 z28
    size ((s.sp ↦₆₄ z) ∗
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
       memRegion (s.sp + 288#64) 16 ∗
       HeapAt off ∗
       ((s.sp + 48#64) ↦₃₂ BitVec.zeroExtend 32 (root[5]! ++ root[4]!)) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.zeroExtend 32 (root[7]! ++ root[6]!)) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.zeroExtend 64 (root[1]! ++ root[0]!)) ∗
       ((s.sp + 64#64) ↦₆₄ BitVec.zeroExtend 64 (root[3]! ++ root[2]!)) ∗
       ((s.sp + 76#64) ↦₃₂ BitVec.zeroExtend 32 (root[13]! ++ root[12]!)) ∗
       memRegion (s.sp + 304#64) 16 ∗
       ((0x1244672#64 + BitVec.ofNat 64 p.forsSigBytes) ↦ₛ htsig) ∗
       F) target post hpc hrun hal x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 ?_)
  · try ac_rfl
  intro u up ur ua us lr u0 u1 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 cu
  rw [← us] at u0
  have hT := Shake.VfySpec.treeB_lt p v.valid dg
  have hL := Shake.VfySpec.leafB_lt p v.valid dg
  refine Harness.Sha2.Sched.pre_eq ?_ (Vfy16.seed u hms hmc hcp p v dp z seed root sigF
    (dg.take p.mdBytes) htsig (treeB p dg) (leafB p dg) off hseed hroot hsig hr fs mi hT hL budget
    (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((s.sp + 128#64) ↦₆₄ dp) ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       ((s.sp + 164#64) ↦₃₂ 0#32) ∗
       ((s.sp + 168#64) ↦₃₂ 0#32) ∗
       ForsTyp ∗
       ((dp + BitVec.ofNat 64 p.mdBytes) ↦ₛ (dg.drop p.mdBytes)) ∗
       F) target post up ur ua lr u0 u1 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 ?_)
  · rw [us,pointsToBytes_partition dp dg p.mdBytes (by omega),
      pointsTo64_split32 (s.sp + 152#64) 0x300000000#64]
    simp only [BitVec.add_assoc,BitVec.reduceAdd,BitVec.reduceExtractLsb',RootBuf];frame_perm
  intro q qp qr qa qs res cq
  rw [us] at qs
  refine SepWP.weaken_pre ?_ (next q qp qr qa qs res (cq.trans cu))
  refine discard (Q := anyHeap ∗
       ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((s.sp + 128#64) ↦₆₄ dp) ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       ((s.sp + 164#64) ↦₃₂ 0#32) ∗
       ((s.sp + 168#64) ↦₃₂ 0#32) ∗
       ForsTyp ∗
       ((dp + BitVec.ofNat 64 p.mdBytes) ↦ₛ (dg.drop p.mdBytes))) ?_
  simp only [sepConj_assoc] <;> try frame_perm

end Harness.Sha2.Vfy16

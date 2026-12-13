import Harness.Sha2.Vfy16Code
import Harness.Sha2.Vfy16MessageCall
import Harness.Sha2.Xpk16Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk16Ok
import Harness.Sha2.Kg16Ok
import Harness.Sha2.SeedCtx16Ok
import Harness.Shake.Vfy16Blk
import Harness.Shake.Params16
import Harness.Sha2.HMsg16Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)

open Harness.Shake.Vfy16 (subN ult_false w32_of w64_of32)

open Harness.Shake.Vfy16 (PrmR lsl_lsr mask_eq neg_sh ForsTyp treeB leafB)


set_option maxHeartbeats 25000000 in
theorem verifyHash (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (hcp : MemcmpOk) (p : _root_.Spec.Params) (v : Profile p)
    (P pm z : BitVec 64) (r seed root msg sigF htsig : List (BitVec 8)) (off : Nat) (z80 z88 z32 z40 z144 z152 : BitVec 64) (z160 z164 z168 z28 : BitVec 32)
    (hrlen : r.length = 16) (hm0 : 0 < msg.length) (hml : msg.length < 2^32)
    (hseed : seed.length = 16) (hroot : root.length = 16)
    (hsig : htsig.length = p.d * p.xmssSigBytes) (hr : htsig.length < 2^64)
    (fs : sigF.length = p.forsSigBytes)
    (budget : off+14500+1200*p.d ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215d24#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (lr : s.readReg64 .lr = 0x233614#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 120#64))
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 p.m)
    (x2 : s.readReg64 (.gpr 2#5) = 0x1244662#64)
    (x3 : s.readReg64 (.gpr 3#5) = 0x1244642#64)
    (x4 : s.readReg64 (.gpr 4#5) = 0x1244652#64)
    (x5 : s.readReg64 (.gpr 5#5) = pm)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 msg.length)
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
      q.readReg64 (.gpr 0#5) = (if _root_.Spec.htVerify p (_root_.Spec.forsPkFromSig p sigF ((_root_.Spec.Hmsg p r seed root msg).take p.mdBytes) seed (Shake.VfySpec.forsAdrs (treeB p (_root_.Spec.Hmsg p r seed root msg)) (leafB p (_root_.Spec.Hmsg p r seed root msg)))) htsig seed (treeB p (_root_.Spec.Hmsg p r seed root msg)) (leafB p (_root_.Spec.Hmsg p r seed root msg)) root then 1#64 else 0#64) → calleeSavedVRegs q = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target q (anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((s.sp ↦₆₄ z) ∗
       ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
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
       memRegion (s.sp + 176#64) 112 ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       TreeTyp ∗
       PairLen ∗
       ForsTyp ∗
       (0x1244672#64 ↦ₛ sigF) ∗
       memRegion (s.sp + 288#64) 16 ∗
       ((s.sp + 48#64) ↦₃₂ BitVec.zeroExtend 32 (root[5]! ++ root[4]!)) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.zeroExtend 32 (root[7]! ++ root[6]!)) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.zeroExtend 64 (root[1]! ++ root[0]!)) ∗
       ((s.sp + 64#64) ↦₆₄ BitVec.zeroExtend 64 (root[3]! ++ root[2]!)) ∗
       ((s.sp + 76#64) ↦₃₂ BitVec.zeroExtend 32 (root[13]! ++ root[12]!)) ∗
       memRegion (s.sp + 304#64) 16 ∗
       ((0x1244672#64 + BitVec.ofNat 64 p.forsSigBytes) ↦ₛ htsig) ∗
       memRegion (s.sp + 120#64) 24 ∗
       (0x1244662#64 ↦ₛ r) ∗
       (0x1244642#64 ↦ₛ seed) ∗
       (0x1244652#64 ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       SF256.stateMem true 0x200290#64 _root_.Spec.SHA256.H0 ∗
       KTab ∗
       stackFrameAt s.sp 9936 ∗
       HeapAt off ∗ F) post := by
  have splitStackH : stackFrameAt s.sp 9936 = stackFrameAt s.sp 1280 ∗ stackFrameAt (s.sp - 1280#64) 8656 := stackFrameAt_split s.sp 1280 8656
  refine Harness.Sha2.Sched.pre_eq ?_ (callMessage hms hmc s p v (s.sp + 120#64)
    0x1244662#64 0x1244642#64 0x1244652#64 pm r seed root msg off hseed hroot hrlen hm0 hml (by omega)
    ((s.sp ↦₆₄ z) ∗
       ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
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
       memRegion (s.sp + 176#64) 112 ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       TreeTyp ∗
       PairLen ∗
       ForsTyp ∗
       (0x1244672#64 ↦ₛ sigF) ∗
       memRegion (s.sp + 288#64) 16 ∗
       ((s.sp + 48#64) ↦₃₂ BitVec.zeroExtend 32 (root[5]! ++ root[4]!)) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.zeroExtend 32 (root[7]! ++ root[6]!)) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.zeroExtend 64 (root[1]! ++ root[0]!)) ∗
       ((s.sp + 64#64) ↦₆₄ BitVec.zeroExtend 64 (root[3]! ++ root[2]!)) ∗
       ((s.sp + 76#64) ↦₃₂ BitVec.zeroExtend 32 (root[13]! ++ root[12]!)) ∗
       memRegion (s.sp + 304#64) 16 ∗
       ((0x1244672#64 + BitVec.ofNat 64 p.forsSigBytes) ↦ₛ htsig) ∗
       stackFrameAt (s.sp - 1280#64) 8656 ∗
       F)
    0x233614#64 target post hpc hrun hal lr x0 x1 x2 x3 x4 x5 x6 ?_)
  · rw [splitStackH];frame_perm
  intro u up ur ua us cu cap dp last hl
  refine Harness.Sha2.Sched.pre_eq ?_ (verifyDigest u hms hmc hcp p v P dp z seed root sigF htsig
    (_root_.Spec.Hmsg p r seed root msg) last z80 z88 z32 z40 z144 z152 z160 z164 z168 z28
    hseed hroot hsig hr fs (hLength p v ..) (by omega)
    (((s.sp + 120#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       (0x1244662#64 ↦ₛ r) ∗
       (0x1244652#64 ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       anyHeap ∗
       SF256.stateMem true 0x200290#64 _root_.Spec.SHA256.H0 ∗
       F) target post up ur ua
    (cu.1.trans x19) (cu.2.1.trans x20) (cu.2.2.1.trans x21) (cu.2.2.2.1.trans x22) (cu.2.2.2.2.1.trans x23) (cu.2.2.2.2.2.1.trans x24) (cu.2.2.2.2.2.2.1.trans x25) (cu.2.2.2.2.2.2.2.1.trans x26) (cu.2.2.2.2.2.2.2.2.1.trans x27) (cu.2.2.2.2.2.2.2.2.2.1.trans x28) (cu.2.2.2.2.2.2.2.2.2.2.1.trans x29) ?_)
  · rw [us,splitStackH];simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro q qp qr qa qs res cq
  rw [us] at qs
  refine SepWP.weaken_pre ?_ (next q qp qr qa qs res (cq.trans (KeepRegsV.of_calleeSaved (rs := []) (by simp) cu).2.2))
  refine discard (Q := anyHeap ∗
       ((s.sp + 120#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       (0x1244662#64 ↦ₛ r) ∗
       (0x1244652#64 ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       anyHeap ∗
       SF256.stateMem true 0x200290#64 _root_.Spec.SHA256.H0) ?_
  simp only [sepConj_assoc] <;> try frame_perm

end Harness.Sha2.Vfy16

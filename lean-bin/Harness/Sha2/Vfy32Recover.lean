import Harness.Sha2.Vfy32Code
import Harness.Sha2.Vfy32Forest
import Harness.Sha2.Xpk32Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk32Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)
theorem discard {P Q F : SepProp} (h : P = Q ∗ F) : P ⊢ anyHeap ∗ F := by
  rw [h];exact sepConj_mono_left (entails_anyHeap Q)

set_option maxHeartbeats 32000000 in
theorem recover (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (hcp : MemcmpOk)
    (p : _root_.Spec.Params) (v : Profile p) (dp : BitVec 64)
    (seed root sigF md htsig : List (BitVec 8)) (t l off : Nat) (hseed : seed.length = 32) (hroot : root.length = 32)
    (hsig : htsig.length = p.d * p.xmssSigBytes) (hr : htsig.length < 2^64)
    (fs : sigF.length = p.forsSigBytes) (mdlen : md.length = p.mdBytes)
    (ht : t < 2^64) (hl : l < 2^32)
    (budget : off+9500+1800*p.d ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224dc0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (lr : s.readReg64 .lr = 0x233ebc#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 272#64))
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 p.a)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 p.k)
    (x3 : s.readReg64 (.gpr 3#5) = 0x12446a2#64)
    (x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 p.forsSigBytes)
    (x5 : s.readReg64 (.gpr 5#5) = dp)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 p.mdBytes)
    (x7 : s.readReg64 (.gpr 7#5) = (s.sp + 144#64))
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 t)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 p.forsSigBytes)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 l)
    (x26 : s.readReg64 (.gpr 26#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 p.hp).toNat % 64))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 htsig.length)
    (next : ∀ q : State, q.pc = 0x233cbc#64 → q.status = .Running → q.spAligned = true → q.sp = s.sp →
      q.readReg64 (.gpr 0#5) = (if _root_.Spec.htVerify p (_root_.Spec.forsPkFromSig p sigF md seed (Shake.VfySpec.forsAdrs t l)) htsig seed t l root then 1#64 else 0#64) → calleeSavedVRegs q = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target q (anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 272#64) 32 ∗
       (0x12446a2#64 ↦ₛ sigF) ∗
       (dp ↦ₛ md) ∗
       ((s.sp + 112#64) ↦₆₄ BitVec.ofNat 64 t) ∗
       ((s.sp + 120#64) ↦₃₂ 0#32) ∗
       ((s.sp + 124#64) ↦₃₂ 3#32) ∗
       ((s.sp + 128#64) ↦₃₂ BitVec.ofNat 32 l) ∗
       XEnv (s.sp + 144#64) seed ∗
       stackFrameAt s.sp 10096 ∗
       (s.sp ↦₆₄ (s.sp + 112#64)) ∗
       HeapAt off ∗
       RootBuf s.sp root ∗
       memRegion (s.sp + 304#64) 32 ∗
       ((0x12446a2#64 + BitVec.ofNat 64 p.forsSigBytes) ↦ₛ htsig) ∗ F) post := by
  let d := (data s.sp dp p seed sigF md t l)
  have g : Good d 32 := good s.sp dp p v seed sigF md t l hseed fs mdlen
  have he : Fpk32.result d = _root_.Spec.forsPkFromSig p sigF md seed (Shake.VfySpec.forsAdrs t l) :=
    Fpk32.reference p v.family v.n g rfl rfl _
      (Shake.VfySpec.forsAdrs_layer _ _) (Shake.VfySpec.forsAdrs_tree _ _ ht)
      (Shake.VfySpec.forsAdrs_typ _ _) (Shake.VfySpec.forsAdrs_keypair _ _ hl)
  have st : stackFrameAt s.sp 10096 = stackFrameAt s.sp 7088 ∗ stackFrameAt (s.sp - 7088#64) 3008 :=
    stackFrameAt_split s.sp 7088 3008
  refine Harness.Sha2.Sched.pre_eq ?_ (callForest hms hmc s d off g (by omega)
    (stackFrameAt (s.sp - 7088#64) 3008 ∗
       RootBuf s.sp root ∗
       memRegion (s.sp + 304#64) 32 ∗
       ((0x12446a2#64 + BitVec.ofNat 64 p.forsSigBytes) ↦ₛ htsig) ∗
       F) 0x233ebc#64 target post hpc hrun hal lr x0 x1 x2 x3
    (by simp only [d,data,fs,x4]) x5 (by simp only [d,data,mdlen,x6]) x7 ?_)
  · rw [st];simp only [d,data,BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro u up ur ua us cu last bound
  refine Harness.Sha2.Sched.pre_eq ?_ (rootTest u hms hmc hcp p v.family v.n v.valid seed root htsig
    (Fpk32.result d) t l last (s.sp + 112#64) hseed hroot hsig hr (pubLen d) ht hl (by omega)
    ((0x12446a2#64 ↦ₛ sigF) ∗
       (dp ↦ₛ md) ∗
       ((s.sp + 112#64) ↦₆₄ BitVec.ofNat 64 t) ∗
       ((s.sp + 120#64) ↦₃₂ 0#32) ∗
       ((s.sp + 124#64) ↦₃₂ 3#32) ∗
       ((s.sp + 128#64) ↦₃₂ BitVec.ofNat 32 l) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) (last - off) ∗
       F) target post up ur ua
    (cu.1.trans x19) (cu.2.1.trans x20) (cu.2.2.2.2.1.trans x23) (cu.2.2.2.2.2.1.trans x24) (cu.2.2.2.2.2.2.1.trans x25) (cu.2.2.2.2.2.2.2.1.trans x26) (cu.2.2.2.2.2.2.2.2.2.1.trans x28) (cu.2.2.2.2.2.2.2.2.2.2.1.trans x29) ?_)
  · rw [us];simp only [Inv,st,d,data,BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro q qp qr qa qs bit cq
  rw [us] at qs
  rw [he] at bit
  refine SepWP.weaken_pre ?_ (next q qp qr qa qs bit (cq.trans (KeepRegsV.of_calleeSaved (rs := []) (by simp) cu).2.2))
  refine discard (Q := anyHeap ∗
       (0x12446a2#64 ↦ₛ sigF) ∗
       (dp ↦ₛ md) ∗
       ((s.sp + 112#64) ↦₆₄ BitVec.ofNat 64 t) ∗
       ((s.sp + 120#64) ↦₃₂ 0#32) ∗
       ((s.sp + 124#64) ↦₃₂ 3#32) ∗
       ((s.sp + 128#64) ↦₃₂ BitVec.ofNat 32 l) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) (last - off)) ?_
  simp only [sepConj_assoc] <;> try frame_perm

end Harness.Sha2.Vfy32

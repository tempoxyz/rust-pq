/- Visible return convention, including the caller spill slot and bounds for write_all. -/
import Harness.Shake.Sign32HT
import Harness.Shake.Sign32Tail
import Harness.Shake.Sign32Blk3
import Harness.Shake.Sign16Contract
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.Sign16 (VJ)
open Harness.Shake.SignWide

abbrev OutSig := Sign16.OutSig

def Done (s0 : State) (outp : BitVec 64) (sig : List (BitVec 8)) (R0 : SepProp)
    (sf : State) (P : SepProp) : Prop :=
  (sf.mem ⊨ P ∗ R0 → sf.mem ⊨ OutSig outp s0.sp sig ∗ R0) ∧
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf

def InFrame (s0 s : State) : Prop :=
  s.sp + 1056#64 = s0.sp ∧ calleeSavedVRegs s = calleeSavedVRegs s0

theorem InFrame.step {s0 s sf : State} (h : InFrame s0 s) (sp : sf.sp = s.sp)
    (v : calleeSavedVRegs sf = calleeSavedVRegs s) : InFrame s0 sf :=
  ⟨by rw [sp]; exact h.1, v.trans h.2⟩

def SavedAt (s0 : State) : SepProp :=
  Xmss16.Saved s0.sp
    (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))

def ReturnArea (s0 : State) (sp outp fp : BitVec 64) (R fs : List (BitVec 8)) : SepProp :=
  SavedAt s0 ∗ ((sp + 56#64) ↦₆₄ outp) ∗ memRegion outp 24 ∗
  ((sp + 192#64) ↦ₛ R) ∗ (fp ↦ₛ fs)

abbrev mOut (sp outp : BitVec 64) (RF ht : List (BitVec 8)) (R fs : List (BitVec 8))
    (fp : BitVec 64) (offB capJ' : Nat) (ptrJ' : BitVec 64) (Rest : SepProp) : SepProp :=
  ((sp + 720#64) ↦₆₄ BitVec.ofNat 64 (rnc1 RF.length ht.length RF.length)) ∗
  ((sp + 728#64) ↦₆₄ newPtr1 (offB + 64 + fs.length)) ∗
  (outp ↦₆₄ BitVec.ofNat 64 (rnc1 RF.length ht.length RF.length)) ∗
  ((outp + 8#64) ↦₆₄ newPtr1 (offB + 64 + fs.length)) ∗
  ((outp + 16#64) ↦₆₄ BitVec.ofNat 64 (RF.length + ht.length)) ∗
  ((newPtr1 (offB + 64 + fs.length) ↦ₛ (RF ++ ht)) ∗
   memRegion (newPtr1 (offB + 64 + fs.length) + BitVec.ofNat 64 (RF.length + ht.length))
     (rnc1 RF.length ht.length RF.length - (RF.length + ht.length)) ∗
   HeapAt (offB + 64 + fs.length + rnc1 RF.length ht.length RF.length) ∗
   (fp ↦ₛ fs) ∗ ((sp + 192#64) ↦ₛ R) ∗
   VJ (sp + 344#64) capJ' ptrJ' ht ∗
   ((sp + 360#64) ↦₆₄ BitVec.ofNat 64 ht.length) ∗
   ((sp + 56#64) ↦₆₄ outp) ∗ stackFrameAt sp 112 ∗
   (((sp + 736#64) ↦₆₄ BitVec.ofNat 64 RF.length) ∗
    (newPtr1 (offB + 32) ↦ₛ RF) ∗ (newPtr1 offB ↦ₛ R) ∗ Rest))

theorem mout_sig (b x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp outp : BitVec 64)
    (RF ht R fs : List (BitVec 8)) (fp : BitVec 64) (offB capJ' : Nat) (ptrJ' : BitVec 64)
    (Rest : SepProp) (hbo : offB ≤ 0x1000000) (hfs : fs.length < 65536)
    (hsize : 0 < RF.length + ht.length ∧ RF.length + ht.length < 65536) :
    (Xmss16.Saved b x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
      mOut sp outp RF ht R fs fp offB capJ' ptrJ' Rest) ⊢ OutSig outp b (RF ++ ht) := by
  simp only [OutSig, Sign16.OutSig]
  refine Entails.sepExists_right (BitVec.ofNat 64 (rnc1 RF.length ht.length RF.length))
    (Entails.sepExists_right (newPtr1 (offB + 64 + fs.length)) (Entails.sepExists_right x20 (Entails.sepExists_right
      (((b - 96#64) ↦₆₄ x29) ∗ ((b - 88#64) ↦₆₄ x30) ∗ ((b - 80#64) ↦₆₄ x28) ∗
        ((b - 72#64) ↦₆₄ x27) ∗ ((b - 64#64) ↦₆₄ x26) ∗ ((b - 56#64) ↦₆₄ x25) ∗
        ((b - 48#64) ↦₆₄ x24) ∗ ((b - 40#64) ↦₆₄ x23) ∗ ((b - 32#64) ↦₆₄ x22) ∗
        ((b - 24#64) ↦₆₄ x21) ∗ ((b - 8#64) ↦₆₄ x19) ∗
        ((sp + 720#64) ↦₆₄ BitVec.ofNat 64 (rnc1 RF.length ht.length RF.length)) ∗
        ((sp + 728#64) ↦₆₄ newPtr1 (offB + 64 + fs.length)) ∗
        memRegion (newPtr1 (offB + 64 + fs.length) + BitVec.ofNat 64 (RF.length + ht.length))
          (rnc1 RF.length ht.length RF.length - (RF.length + ht.length)) ∗
        HeapAt (offB + 64 + fs.length + rnc1 RF.length ht.length RF.length) ∗
        (fp ↦ₛ fs) ∗ ((sp + 192#64) ↦ₛ R) ∗
        VJ (sp + 344#64) capJ' ptrJ' ht ∗
        ((sp + 360#64) ↦₆₄ BitVec.ofNat 64 ht.length) ∗
        ((sp + 56#64) ↦₆₄ outp) ∗ stackFrameAt sp 112 ∗
        ((sp + 736#64) ↦₆₄ BitVec.ofNat 64 RF.length) ∗
        (newPtr1 (offB + 32) ↦ₛ RF) ∗ (newPtr1 offB ↦ₛ R) ∗ Rest) ?_)))
  rw [List.length_append]
  refine Entails.pure_right ⟨?_, hsize.1, hsize.2, ?_⟩ (Entails.of_eq ?_)
  · have hcap := (rnc1_h RF.length ht.length).2
    rw [BitVec.toNat_ofNat]
    omega
  · simp only [newPtr1, BitVec.toNat_add, BitVec.toNat_ofNat, Arm64.USER_VA_LIMIT]; omega
  · simp only [mOut, Xmss16.Saved]; frame_perm


set_option maxRecDepth 48000 in
set_option maxHeartbeats 48000000 in
theorem leave (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s0 s : State) (outp fp ptr : BitVec 64)
    (cap off : Nat) (R fs hs : List (BitVec 8)) (hR : R.length = 32)
    (hfs : 32 ≤ fs.length) (hhs : 0 < hs.length) (htotal : 32 + fs.length + hs.length < 65536)
    (hfit : off + 3*fs.length + hs.length + 136 ≤ 0x1000000)
    (F R0 : SepProp)
    (pc : s.pc = 0x2304c0#64) (run : s.status = .Running) (frame : InFrame s0 s)
    (al : s.spAligned = true) (h23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs.length)
    (h24 : s.readReg64 (.gpr 24#5) = fp)
    (hlen : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hs.length) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s
      (memRegion (s.sp + 720#64) 24 ∗ Journal s.sp cap ptr hs ∗ ReturnArea s0 s.sp outp fp R fs ∗
       HeapAt off ∗ stackFrameAt s.sp 112 ∗ F) (Done s0 outp (R ++ fs ++ hs) R0) := by
  refine Xmss24.sepWP_mem24 fun a b c => ?_
  unfold ReturnArea
  wp_reframe [memRegion outp 24]
  refine Xmss24.sepWP_mem24 fun o0 o1 o2 => ?_
  refine sepWP_of_pre_eq ?_ (sign32_tail hdr hmc s R fs hs hR hfs (by omega) hhs (by omega)
    cap ptr fp outp a b c o0 o1 o2 (BitVec.ofNat 64 hs.length) off hfit
    (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))
    (((s.sp + 24#64) ↦₆₄ ptr) ∗ F)
    (Done s0 outp (R ++ fs ++ hs) R0) pc run al h23 h24 ?_)
  · rw [frame.1]
    simp only [Journal, Sign16.VJ, SavedAt, Xmss16.Saved, HeapAt, BitVec.add_assoc, BitVec.reduceAdd]
    frame_perm
  intro sf pcf runf spf r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 v
  rw [frame.1] at spf ⊢
  refine ⟨fun mem => ?_,spf,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,v.trans frame.2⟩
  refine Satisfies.mono (sepConj_mono_left
    (mout_sig s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) s.sp outp (R ++ fs) hs R fs fp off cap ptr
      (((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 hs.length) ∗ ((s.sp + 24#64) ↦₆₄ ptr) ∗ F)
      (by omega) (by omega) (by rw [List.length_append, hR]; omega))) mem

end Harness.Shake.Sign32

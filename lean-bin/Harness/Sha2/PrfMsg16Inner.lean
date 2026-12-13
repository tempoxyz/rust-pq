import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16Initial
import Harness.Sha2.HMsg16Rounds
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 21000000 in
theorem inner (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (p : BitVec 64) (len off : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) (input : List (BitVec 8)) (hl : input.length = 16 + len)
    (hf : off+2048 ≤ 0x1000000) (hm : len < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2155a0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = 16#64)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (next : ∀ t : State, t.pc = 0x215908#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 (b2 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 (b9 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 25#5) = BitVec.zeroExtend 64 (b10 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 28#5) = BitVec.zeroExtend 64 (b11 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 24#5) = BitVec.zeroExtend 64 (b12 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 21#5) = BitVec.zeroExtend 64 (b13 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 (b14 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 19#5) = BitVec.zeroExtend 64 (b15 ^^^ 0x5c#8) →
      t.readReg64 (.gpr 22#5) = 0x200708#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 40#64) ↦₃₂ BitVec.zeroExtend 32 b14) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.zeroExtend 32 b15) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 96#64) ↦₆₄ p) ∗
       ((s.sp + 8#64) ↦₃₂ BitVec.zeroExtend 32 (b6 ^^^ 0x5c#8)) ∗
       ((s.sp + 12#64) ↦₃₂ BitVec.zeroExtend 32 (b3 ^^^ 0x5c#8)) ∗
       ((s.sp + 16#64) ↦₃₂ BitVec.zeroExtend 32 (b8 ^^^ 0x5c#8)) ∗
       ((s.sp + 20#64) ↦₃₂ BitVec.zeroExtend 32 (b7 ^^^ 0x5c#8)) ∗
       ((s.sp + 24#64) ↦₃₂ BitVec.zeroExtend 32 (b5 ^^^ 0x5c#8)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (b1 ^^^ 0x5c#8)) ∗
       ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (b4 ^^^ 0x5c#8)) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (b0 ^^^ 0x5c#8)) ∗
       (0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 64#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 72#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ShiftTables ∗
       memRegion (s.sp + 176#64) 256 ∗
       ((s.sp + 112#64) ↦ₛ enc32 (Spec.SHA256.compress Spec.SHA256.H0 (mask 54#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]))) ∗
       ((s.sp + 144#64) ↦ₛ (SF256.sha256From (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x36#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])) 64 input)) ∗
       (p ↦ₛ input) ∗
       KTab ∗
       stackFrameAt s.sp 720 ∗
       HeapPost off ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 8#64) 48 ∗
       memRegion (s.sp + 64#64) 16 ∗
       ((s.sp + 96#64) ↦₆₄ p) ∗
       memRegion (s.sp + 112#64) 32 ∗
       memRegion (s.sp + 176#64) 256 ∗
       (0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ShiftTables ∗
       KTab ∗
       memRegion (s.sp + 144#64) 32 ∗
       (p ↦ₛ input) ∗
       stackFrameAt s.sp 720 ∗
       HeapAt off ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (beginInner s hms p len b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    (memRegion (s.sp + 144#64) 32 ∗
       (p ↦ₛ input) ∗
       stackFrameAt s.sp 720 ∗
       HeapAt off ∗ F) target post hpc hrun hal x20 x21 ?_)
  · frame_perm
  intro u up ur ua us ul u0 u1 u2 u3 u4 u27 u26 u25 u28 u24 u21 u29 u19 u22 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (Buf.call256 (Buf.from256 hms hmc) u (s.sp + 144#64) (s.sp + 112#64) (Spec.SHA256.compress Spec.SHA256.H0 (mask 54#8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])) 64 p input off
    (SF256.compress_length _ _) (by omega) hf
    (((s.sp + 40#64) ↦₃₂ BitVec.zeroExtend 32 b14) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.zeroExtend 32 b15) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 96#64) ↦₆₄ p) ∗
       ((s.sp + 8#64) ↦₃₂ BitVec.zeroExtend 32 (b6 ^^^ 0x5c#8)) ∗
       ((s.sp + 12#64) ↦₃₂ BitVec.zeroExtend 32 (b3 ^^^ 0x5c#8)) ∗
       ((s.sp + 16#64) ↦₃₂ BitVec.zeroExtend 32 (b8 ^^^ 0x5c#8)) ∗
       ((s.sp + 20#64) ↦₃₂ BitVec.zeroExtend 32 (b7 ^^^ 0x5c#8)) ∗
       ((s.sp + 24#64) ↦₃₂ BitVec.zeroExtend 32 (b5 ^^^ 0x5c#8)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (b1 ^^^ 0x5c#8)) ∗
       ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (b4 ^^^ 0x5c#8)) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (b0 ^^^ 0x5c#8)) ∗
       (0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 64#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 72#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ShiftTables ∗
       memRegion (s.sp + 176#64) 256 ∗ F) 0x215908#64 target post up ur ua ul u0 u1 u2 u3 (by rw [hl];exact u4) ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts ct
  rw [us] at ts ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts (ct.2.2.2.2.2.2.2.2.1.trans u27) (ct.2.2.2.2.2.2.2.1.trans u26) (ct.2.2.2.2.2.2.1.trans u25) (ct.2.2.2.2.2.2.2.2.2.1.trans u28) (ct.2.2.2.2.2.1.trans u24) (ct.2.2.1.trans u21) (ct.2.2.2.2.2.2.2.2.2.2.1.trans u29) (ct.1.trans u19) (ct.2.2.2.1.trans u22) (ct.2.2.2.2.2.2.2.2.2.2.2.trans cu))
  · frame_perm

end Harness.Sha2.PrfMsg16

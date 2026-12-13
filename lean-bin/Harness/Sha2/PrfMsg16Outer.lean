import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16Feed
import Harness.Sha2.PrfMsg16ORun
import Harness.Sha2.HMsg16Rounds
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

private theorem hiAdd (a b c d : BitVec 8) :
    BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.setWidth 64 c <<< 16) ||| BitVec.setWidth 32 d <<< 24 |||
       BitVec.setWidth 32 b <<< 8 ||| BitVec.setWidth 32 a))) =
      a ++ b ++ c ++ d := by unfold Arm64.rev32_64;bv_slice

private theorem hiLast (a b c d : BitVec 8) :
    BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.setWidth 64
        (BitVec.setWidth 32 (BitVec.setWidth 64 c <<< 16) ||| BitVec.setWidth 32 d <<< 24 |||
        BitVec.setWidth 32 b <<< 8) ||| BitVec.setWidth 64 a)))) =
      a ++ b ++ c ++ d := by unfold Arm64.rev32_64;bv_slice

set_option maxHeartbeats 33000000 in
theorem makeOuter (s : State) (hms : MemsetOk) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8)
    (z432 z436 z440 z444 : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215920#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 (b2 ^^^ 0x5c#8))
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 (b9 ^^^ 0x5c#8))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.zeroExtend 64 (b10 ^^^ 0x5c#8))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.zeroExtend 64 (b11 ^^^ 0x5c#8))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.zeroExtend 64 (b12 ^^^ 0x5c#8))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.zeroExtend 64 (b13 ^^^ 0x5c#8))
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 (b14 ^^^ 0x5c#8))
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.zeroExtend 64 (b15 ^^^ 0x5c#8))
    (x22 : s.readReg64 (.gpr 22#5) = 0x200708#64)
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 496#64))
    (x23 : s.readReg64 (.gpr 23#5) = (s.sp + 432#64))
    (next : ∀ t : State, t.pc = 0x2159a8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = (s.sp + 496#64) →
      t.readReg64 (.gpr 19#5) = 48#64 →
      t.readReg64 (.gpr 22#5) = 0x200708#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 8#64) ↦₃₂ BitVec.zeroExtend 32 (b6 ^^^ 0x5c#8)) ∗
       ((s.sp + 12#64) ↦₃₂ BitVec.zeroExtend 32 (b3 ^^^ 0x5c#8)) ∗
       ((s.sp + 16#64) ↦₃₂ BitVec.zeroExtend 32 (b8 ^^^ 0x5c#8)) ∗
       ((s.sp + 20#64) ↦₃₂ BitVec.zeroExtend 32 (b7 ^^^ 0x5c#8)) ∗
       ((s.sp + 24#64) ↦₃₂ BitVec.zeroExtend 32 (b5 ^^^ 0x5c#8)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (b1 ^^^ 0x5c#8)) ∗
       ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (b4 ^^^ 0x5c#8)) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (b0 ^^^ 0x5c#8)) ∗
       ((s.sp + 432#64) ↦₃₂ ((b0 ^^^ 92#8) ++ (b1 ^^^ 92#8) ++ (b2 ^^^ 92#8) ++ (b3 ^^^ 92#8))) ∗
       ((s.sp + 436#64) ↦₃₂ ((b4 ^^^ 92#8) ++ (b5 ^^^ 92#8) ++ (b6 ^^^ 92#8) ++ (b7 ^^^ 92#8))) ∗
       ((s.sp + 440#64) ↦₃₂ ((b8 ^^^ 92#8) ++ (b9 ^^^ 92#8) ++ (b10 ^^^ 92#8) ++ (b11 ^^^ 92#8))) ∗
       ((s.sp + 444#64) ↦₃₂ ((b12 ^^^ 92#8) ++ (b13 ^^^ 92#8) ++ (b14 ^^^ 92#8) ++ (b15 ^^^ 92#8))) ∗
       ((s.sp + 448#64) ↦ₛ List.replicate 48 0x5c#8) ∗
       ((s.sp + 496#64) ↦ₛ List.replicate 192 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 8#64) ↦₃₂ BitVec.zeroExtend 32 (b6 ^^^ 0x5c#8)) ∗
       ((s.sp + 12#64) ↦₃₂ BitVec.zeroExtend 32 (b3 ^^^ 0x5c#8)) ∗
       ((s.sp + 16#64) ↦₃₂ BitVec.zeroExtend 32 (b8 ^^^ 0x5c#8)) ∗
       ((s.sp + 20#64) ↦₃₂ BitVec.zeroExtend 32 (b7 ^^^ 0x5c#8)) ∗
       ((s.sp + 24#64) ↦₃₂ BitVec.zeroExtend 32 (b5 ^^^ 0x5c#8)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (b1 ^^^ 0x5c#8)) ∗
       ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (b4 ^^^ 0x5c#8)) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (b0 ^^^ 0x5c#8)) ∗
       ((s.sp + 432#64) ↦₃₂ z432) ∗
       ((s.sp + 436#64) ↦₃₂ z436) ∗
       ((s.sp + 440#64) ↦₃₂ z440) ∗
       ((s.sp + 444#64) ↦₃₂ z444) ∗
       memRegion (s.sp + 448#64) 48 ∗
       ((s.sp + 496#64) ↦ₛ List.replicate 192 0#8) ∗ F) post := by
  have hcode := prfMsg16_hasCode
  wp_sym_steps 34
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memset hms _ (s.sp + 448#64) 0x5c#8 48 (by decide)
    (((s.sp + 8#64) ↦₃₂ BitVec.zeroExtend 32 (b6 ^^^ 0x5c#8)) ∗
       ((s.sp + 12#64) ↦₃₂ BitVec.zeroExtend 32 (b3 ^^^ 0x5c#8)) ∗
       ((s.sp + 16#64) ↦₃₂ BitVec.zeroExtend 32 (b8 ^^^ 0x5c#8)) ∗
       ((s.sp + 20#64) ↦₃₂ BitVec.zeroExtend 32 (b7 ^^^ 0x5c#8)) ∗
       ((s.sp + 24#64) ↦₃₂ BitVec.zeroExtend 32 (b5 ^^^ 0x5c#8)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (b1 ^^^ 0x5c#8)) ∗
       ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (b4 ^^^ 0x5c#8)) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (b0 ^^^ 0x5c#8)) ∗
       ((s.sp + 432#64) ↦₃₂ ((b0 ^^^ 92#8) ++ (b1 ^^^ 92#8) ++ (b2 ^^^ 92#8) ++ (b3 ^^^ 92#8))) ∗
       ((s.sp + 436#64) ↦₃₂ ((b4 ^^^ 92#8) ++ (b5 ^^^ 92#8) ++ (b6 ^^^ 92#8) ++ (b7 ^^^ 92#8))) ∗
       ((s.sp + 440#64) ↦₃₂ ((b8 ^^^ 92#8) ++ (b9 ^^^ 92#8) ++ (b10 ^^^ 92#8) ++ (b11 ^^^ 92#8))) ∗
       ((s.sp + 444#64) ↦₃₂ ((b12 ^^^ 92#8) ++ (b13 ^^^ 92#8) ++ (b14 ^^^ 92#8) ++ (b15 ^^^ 92#8))) ∗
       ((s.sp + 496#64) ↦ₛ List.replicate 192 0#8) ∗ F) 0x2159a8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
    simp only [BitVec.zeroExtend_eq_setWidth,hiAdd,hiLast]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta xts ct _
  have ts : t.sp = s.sp := by simp only [wp_norm,xts]
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ?_ ?_ ?_ ?_)
  · frame_perm
  · simp only [wp_norm,ct.2.1,x20]
  · simp only [wp_norm,ct.1]
  · simp only [wp_norm,ct.2.2.2.1,x22]
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.2.2.2.2]

end Harness.Sha2.PrfMsg16

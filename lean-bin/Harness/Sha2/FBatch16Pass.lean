import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16Call
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem first (s : State) (d : Info) (hms : MemsetOk) (hmc : MemcpyOk)
    (a m : Nat) (g : Valid d 16) (hm : m ≤ 128) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21b218#64) (hrun : s.status = .Running) (hal : s.spAligned = true)

    (next : ∀ t : State, t.pc = 0x21b24c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 240#64) →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 240#64) ↦ₛ rows (stage d 6#32) a m) ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 240#64) ↦ₛ rows (raw d) a m) ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) post := by
  have hcode := fBatch16_hasCode
  wp_sym_steps 13
  refine Harness.Sha2.Sched.pre_eq ?_ (callBatch _ d hms hmc s.sp 0x21b24c#64 a m hm
    (raw d) (stage d 6#32) (raw_len g) (firstPass g a m lim)
    (((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ?_ ?_ ?_)
  · frame_perm
  · simp only [wp_norm,ct.1]
  · simp only [wp_norm,ct.2.1]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

set_option maxHeartbeats 16000000 in
theorem second (s : State) (d : Info) (hms : MemsetOk) (hmc : MemcpyOk)
    (a m z : Nat) (hm : m ≤ 128) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21b290#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (_x19 : s.readReg64 (.gpr 19#5) = (s.sp + 240#64))
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m)
    (x22 : s.readReg64 (.gpr 22#5) = 3#64)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z)
    (next : ∀ t : State, t.pc = 0x21b2c0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 22#5) = 3#64 →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z →
      t.readReg64 (.gpr 24#5) = (s.sp + 240#64) →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 240#64) ↦ₛ rows (hashed d) a m) ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 240#64) ↦ₛ rows (stage d 3#32) a m) ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) post := by
  have hcode := fBatch16_hasCode
  wp_sym_steps 12
  refine Harness.Sha2.Sched.pre_eq ?_ (callBatch _ d hms hmc s.sp 0x21b2c0#64 a m hm
    (stage d 3#32) (hashed d) (stage_len d 3#32) (secondPass d a m lim)
    (((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp only [wp_norm,ct.2.1,x20]
  · simp only [wp_norm,ct.2.2.2.1,x22]
  · simp only [wp_norm,ct.2.2.2.2.1,x23]
  · simp only [wp_norm,ct.2.2.2.2.2.1]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2


end Harness.Sha2.FBatch16

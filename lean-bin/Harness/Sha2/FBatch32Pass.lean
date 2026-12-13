import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Call
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem first (s : State) (d : Info) (hms : MemsetOk) (hmc : MemcpyOk)
    (a m : Nat) (g : Valid d 32) (hm : m ≤ 128) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228ee4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m)
    (next : ∀ t : State, t.pc = 0x228f14#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 256#64) →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 22#5) = d.seed →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 64#64) ↦₆₄ d.seed) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 256#64) ↦ₛ rows (stage d 6#32) a m) ∗
       ((s.sp + 8448#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8960#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 64#64) ↦₆₄ d.seed) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 256#64) ↦ₛ rows (raw d) a m) ∗
       ((s.sp + 8448#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8960#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post := by
  have hcode := fBatch32_hasCode
  wp_sym_steps 12
  refine Harness.Sha2.Sched.pre_eq ?_ (callBatch _ d hms hmc s.sp 0x228f14#64 a m hm
    (raw d) (stage d 6#32) (raw_len g) (firstPass g a m lim)
    (((s.sp + 64#64) ↦₆₄ d.seed) ∗ F) target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ?_ ?_ ?_ ?_)
  · frame_perm
  · simp only [wp_norm,ct.1]
  · simp only [wp_norm,ct.2.2.1,x21]
  · simp only [wp_norm,ct.2.2.2.1]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

set_option maxHeartbeats 16000000 in
theorem second (s : State) (d : Info) (hms : MemsetOk) (hmc : MemcpyOk)
    (a m : Nat) (hm : m ≤ 128) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228f58#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (_x19 : s.readReg64 (.gpr 19#5) = (s.sp + 256#64))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m)
    (x22 : s.readReg64 (.gpr 22#5) = d.seed)
    (x25 : s.readReg64 (.gpr 25#5) = 3#64)
    (next : ∀ t : State, t.pc = 0x228f84#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 22#5) = d.seed →
      t.readReg64 (.gpr 24#5) = (s.sp + 256#64) →
      t.readReg64 (.gpr 25#5) = 3#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 64#64) ↦₆₄ d.seed) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 256#64) ↦ₛ rows (hashed d) a m) ∗
       ((s.sp + 8448#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8960#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 64#64) ↦₆₄ d.seed) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 256#64) ↦ₛ rows (stage d 3#32) a m) ∗
       ((s.sp + 8448#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8960#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post := by
  have hcode := fBatch32_hasCode
  wp_sym_steps 11
  refine Harness.Sha2.Sched.pre_eq ?_ (callBatch _ d hms hmc s.sp 0x228f84#64 a m hm
    (stage d 3#32) (hashed d) (stage_len d 3#32) (secondPass d a m lim)
    (((s.sp + 64#64) ↦₆₄ d.seed) ∗ F) target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  · simp only [wp_norm,ct.2.2.1,x21]
  · simp only [wp_norm,ct.2.2.2.1,x22]
  · simp only [wp_norm,ct.2.2.2.2.2.1]
  · simp only [wp_norm,ct.2.2.2.2.2.2.1,x25]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2


end Harness.Sha2.FBatch32

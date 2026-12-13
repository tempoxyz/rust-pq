import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Tags
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

/- The same start/end arrays drive both invocations of chain_blocks_portable. -/
set_option maxHeartbeats 18000000 in
theorem applyBoth (s : State) (d : Info) (hms : MemsetOk) (hmc : MemcpyOk)
    (a z m : Nat) (g : Valid d 32) (hz : z ≤ 7) (size : m = 2^z) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228ee4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m)
    (next : ∀ t : State, t.pc = 0x228f84#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 22#5) = d.seed →
      t.readReg64 (.gpr 24#5) = (s.sp + 256#64) →
      t.readReg64 (.gpr 25#5) = 3#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 64#64) ↦₆₄ d.seed) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 256#64) ↦ₛ rows (hashed d) a m) ∗
       ((s.sp + 8448#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8960#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 64#64) ↦₆₄ d.seed) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 256#64) ↦ₛ rows (raw d) a m) ∗
       ((s.sp + 8448#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8960#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post := by
  have hm : m ≤ 128 := by rw [size];exact wide hz
  refine Harness.Sha2.Sched.pre_eq ?_ (FBatch32.first s d hms hmc a m g hm lim
    (((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗ F) target post hpc hrun hal x21 ?_)
  · frame_perm
  intro u up ur ua us u19 u21 u22 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (replaceType u d a z m hz size
    (((s.sp + 64#64) ↦₆₄ d.seed) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 8448#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8960#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) target post up ur ua
    (by rw [us];exact u19) u21 u22 ?_)
  · rw [us];frame_perm
  intro v vp vr va vs v19 v21 v22 v25 cv
  refine Harness.Sha2.Sched.pre_eq ?_ (FBatch32.second v d hms hmc a m hm lim
    (((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗ F) target post vp vr va
    (by rw [vs];exact v19) v21 v22 v25 ?_)
  · rw [vs,us];frame_perm
  intro t tp tr ta ts t21 t22 t24 t25 ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans (vs.trans us))
    t21 t22 (by rw [vs,us] at t24;exact t24) t25
    (ct.trans (cv.trans cu)))
  rw [vs,us];frame_perm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 18000000 in
theorem leaves (s : State) (d : Info) (hms : MemsetOk) (hmc : MemcpyOk)
    (a z m : Nat) (g : Valid d 32) (hz : z ≤ 7) (size : m = 2^z) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228db8#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Regs s d a m 0)
    (next : ∀ t : State, t.pc = 0x228f84#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 22#5) = d.seed →
      t.readReg64 (.gpr 24#5) = (s.sp + 256#64) →
      t.readReg64 (.gpr 25#5) = 3#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shifts s.sp d ∗
       (d.skp ↦ₛ d.sk) ∗
       ((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 64#64) ↦₆₄ d.seed) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 256#64) ↦ₛ rows (hashed d) a m) ∗
       ((s.sp + 8448#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8960#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Shifts s.sp d ∗
       Stride s.sp m ∗
       (d.skp ↦ₛ d.sk) ∗
       ((s.sp + 256#64) ↦ₛ List.replicate (64*m) 0#8) ∗
       ((s.sp + 8448#64) ↦ₛ List.replicate 512 0#8) ∗
       ((s.sp + 8960#64) ↦ₛ List.replicate 512 0#8) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       ((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 64#64) ↦₆₄ d.seed) ∗ F) post := by
  have hm : m ≤ 128 := by rw [size];exact wide hz
  have hl : 0 < m := by rw [size];exact Nat.two_pow_pos _
  refine Harness.Sha2.Sched.pre_eq ?_ (prepare s d hmc hms a m g hl hm lim
    (((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       ((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 64#64) ↦₆₄ d.seed) ∗ F)
    target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ru cu
  obtain ⟨u19, u21, u22, u23, u24, u25, u26, u28, u29⟩ := ru
  refine Harness.Sha2.Sched.pre_eq ?_ (applyBoth u d hms hmc a z m g hz size lim
    (Shifts s.sp d ∗ (d.skp ↦ₛ d.sk) ∗ F) target post up ur ua u21 ?_)
  · rw [us,Stride];simp only [emp_sepConj];frame_perm
  intro t tp tr ta ts t21 t22 t24 t25 ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us)
    t21 t22 (by rw [us] at t24;exact t24) t25 (ct.trans cu))
  rw [us];frame_perm

end Harness.Sha2.FBatch32

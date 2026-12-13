import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch24Tags
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

/- The same start/end arrays drive both invocations of chain_blocks_portable. -/
set_option maxHeartbeats 18000000 in
theorem applyBoth (s : State) (d : Info) (hms : MemsetOk) (hmc : MemcpyOk)
    (a z m : Nat) (g : Valid d 24) (hz : z ≤ 7) (size : m = 2^z) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222868#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 m)
    (next : ∀ t : State, t.pc = 0x222904#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = 3#64 →
      t.readReg64 (.gpr 24#5) = d.seed →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 m →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 88#64) ↦₆₄ d.ap) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 56#64) ↦₆₄ d.seed) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 224#64) ↦ₛ rows (hashed d) a m) ∗
       ((s.sp + 8416#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8928#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 88#64) ↦₆₄ d.ap) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 56#64) ↦₆₄ d.seed) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 224#64) ↦ₛ rows (raw d) a m) ∗
       ((s.sp + 8416#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8928#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post := by
  have hm : m ≤ 128 := by rw [size];exact wide hz
  refine Harness.Sha2.Sched.pre_eq ?_ (FBatch24.first s d hms hmc a m g hm lim
    (((s.sp + 88#64) ↦₆₄ d.ap) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗ F) target post hpc hrun hal x28 ?_)
  · frame_perm
  intro u up ur ua us u20 u24 u28 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (replaceType u d a z m hz size
    (((s.sp + 56#64) ↦₆₄ d.seed) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 8416#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8928#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) target post up ur ua
    (by rw [us];exact u20) u24 u28 ?_)
  · rw [us];frame_perm
  intro v vp vr va vs v19 v20 v24 v28 cv
  refine Harness.Sha2.Sched.pre_eq ?_ (FBatch24.second v d hms hmc a m hm lim
    (((s.sp + 88#64) ↦₆₄ d.ap) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗ F) target post vp vr va
    v19 (by rw [vs];exact v20) v24 v28 ?_)
  · rw [vs,us];frame_perm
  intro t tp tr ta ts t19 t24 t28 ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans (vs.trans us))
    t19 t24 t28
    (ct.trans (cv.trans cu)))
  rw [vs,us];frame_perm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 18000000 in
theorem leaves (s : State) (d : Info) (hms : MemsetOk) (hmc : MemcpyOk)
    (a z m : Nat) (g : Valid d 24) (hz : z ≤ 7) (size : m = 2^z) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222748#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Regs s d a m 0)
    (next : ∀ t : State, t.pc = 0x222904#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = 3#64 →
      t.readReg64 (.gpr 24#5) = d.seed →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 m →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shifts s.sp d ∗
       (d.skp ↦ₛ d.sk) ∗
       ((s.sp + 88#64) ↦₆₄ d.ap) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 56#64) ↦₆₄ d.seed) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 224#64) ↦ₛ rows (hashed d) a m) ∗
       ((s.sp + 8416#64) ↦ₛ enc32 (lanes a 0 m)) ∗
       ((s.sp + 8928#64) ↦ₛ enc32 (lanes a 1 m)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Shifts s.sp d ∗
       Stride s.sp m ∗
       (d.skp ↦ₛ d.sk) ∗
       ((s.sp + 224#64) ↦ₛ List.replicate (64*m) 0#8) ∗
       ((s.sp + 8416#64) ↦ₛ List.replicate 512 0#8) ∗
       ((s.sp + 8928#64) ↦ₛ List.replicate 512 0#8) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       ((s.sp + 88#64) ↦₆₄ d.ap) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 56#64) ↦₆₄ d.seed) ∗ F) post := by
  have hm : m ≤ 128 := by rw [size];exact wide hz
  have hl : 0 < m := by rw [size];exact Nat.two_pow_pos _
  refine Harness.Sha2.Sched.pre_eq ?_ (prepare s d hmc hms a m g hl hm lim
    (((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       ((s.sp + 88#64) ↦₆₄ d.ap) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 56#64) ↦₆₄ d.seed) ∗ F)
    target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ru cu
  obtain ⟨u19, u20, u21, u22, u23, u24, u26, u28, u29⟩ := ru
  refine Harness.Sha2.Sched.pre_eq ?_ (applyBoth u d hms hmc a z m g hz size lim
    (Shifts s.sp d ∗ (d.skp ↦ₛ d.sk) ∗ F) target post up ur ua u28 ?_)
  · rw [us,Stride];simp only [emp_sepConj];frame_perm
  intro t tp tr ta ts t19 t24 t28 ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us)
    t19 t24 t28 (ct.trans cu))
  rw [us];frame_perm

end Harness.Sha2.FBatch24

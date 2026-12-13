import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16ParentLevels
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

namespace Reduce

theorem zeroHeight (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21baf4#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (x23 : s.readReg64 (.gpr 23#5) = 0#64)
    (next : ∀ t : State, t.pc = 0x21bd28#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 56#64) ↦₆₄ 1#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 56#64) ↦₆₄ 1#64) ∗ F) post := by
  have hcode := fBatch16_hasCode
  wp_sym_steps 2
  refine next _ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 12000000 in
theorem prime (s : State) (z : Nat) (hp : 0 < z) (hz : z ≤ 7)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21baf4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = 3#64)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z)
    (next : ∀ t : State, t.pc = 0x21bb34#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 8432#64) →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2^z) →
      t.readReg64 (.gpr 22#5) = 3#64 →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z →
      t.readReg64 (.gpr 26#5) = (s.sp + 8944#64) →
      t.readReg64 (.gpr 27#5) = 1#64 →
      t.readReg64 (.gpr 29#5) = 176#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ (s.sp + 9472#64)) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2^z)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 16#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2^z)) ∗ F) post := by
  have hcode := fBatch16_hasCode
  have safe : BitVec.setWidth 64 (BitVec.ofNat 32 z) ≠ 0#64 := by
    intro h;have := congrArg BitVec.toNat h;simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat] at this;omega
  simp only [memRegion_eight, sepExists_sepConj_left]
  refine SepWP.exists_elim fun z16 => ?_
  wp_sym_steps 2
  try simp only [wp_norm,beq_iff_eq]
  wp_sym_steps 11
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm];try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm,x22]
  · simp [wp_norm,x23]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

end Reduce

end Harness.Sha2.FBatch16

import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Tick
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
import Harness.Sha2.SkBlocks32Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Sha2.SkBlocks32
arm64_proof_prelude

set_option maxHeartbeats 18000000 in
theorem padLane (s : State) (d : Info) (_hms : MemsetOk) (a m j : Nat)
    (hm : m ≤ 128) (hj : j < m) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228e84#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Target s d a m j)
    (next : ∀ t : State, t.pc = (if j+1 = m then 0x228ee4#64 else 0x228db8#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d a m (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Stride s.sp m ∗
       ((s.sp + 8448#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ BitVec.ofNat 32 (a+j+0)) ∗
       ((s.sp + 8960#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ BitVec.ofNat 32 (a+j+1)) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 54#64) ↦₈ 128#8) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 55#64) ↦ₛ List.replicate 7 0#8) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 62#64) ↦₈ 3#8) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 63#64) ↦₈ 176#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Stride s.sp m ∗
       ((s.sp + 8448#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ 0#32) ∗
       ((s.sp + 8960#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ 0#32) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 54#64) ↦₈ 0#8) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 55#64) ↦ₛ List.replicate 7 0#8) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 63#64) ↦₈ 0#8) ∗ F) post := by
  exact store s d a m j hm hj lim F target post hpc hrun hal r next

end Harness.Sha2.FBatch32

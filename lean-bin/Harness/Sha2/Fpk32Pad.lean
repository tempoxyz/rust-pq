import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Tick
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
import Harness.Sha2.SkBlocks32Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.ThashVals16 Harness.Sha2.SkBlocks32
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem padLane (s : State) (d : Args) (_hms : MemsetOk) (i : Nat)
    (g : Good d 32) (hi : i < d.k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22588c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Target s d i)
    (next : ∀ t : State, t.pc = (if i+1 = d.k then 0x2258f0#64 else 0x2257ac#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d (i+1) →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Stride s.sp d ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (d.index i+0)) ∗
       ((s.sp + 2628#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (d.index i+1)) ∗
       (((s.sp + 248#64 + BitVec.ofNat 64 (64*i)) + 54#64) ↦₈ 128#8) ∗
       (((s.sp + 248#64 + BitVec.ofNat 64 (64*i)) + 55#64) ↦ₛ List.replicate 7 0#8) ∗
       (((s.sp + 248#64 + BitVec.ofNat 64 (64*i)) + 62#64) ↦₈ 3#8) ∗
       (((s.sp + 248#64 + BitVec.ofNat 64 (64*i)) + 63#64) ↦₈ 176#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Stride s.sp d ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗
       ((s.sp + 2628#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗
       (((s.sp + 248#64 + BitVec.ofNat 64 (64*i)) + 54#64) ↦₈ 0#8) ∗
       (((s.sp + 248#64 + BitVec.ofNat 64 (64*i)) + 55#64) ↦ₛ List.replicate 7 0#8) ∗
       (((s.sp + 248#64 + BitVec.ofNat 64 (64*i)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 248#64 + BitVec.ofNat 64 (64*i)) + 63#64) ↦₈ 0#8) ∗ F) post := by
  exact store s d i g hi F target post hpc hrun hal r next

end Harness.Sha2.Fpk32

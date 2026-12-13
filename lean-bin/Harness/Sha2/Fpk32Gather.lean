import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Prime
import Harness.Sha2.Fpk32Collect
import Harness.Sha2.Fpk32First
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem gatherCore (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk)
    (g : Good d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22591c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 248#64))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x224e8c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Pull t d → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 248#64) ↦ₛ output d) ∗
       ((s.sp + 2768#64) ↦ₛ leaves d d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (2768+32*d.k)) (32*(35-d.k)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 248#64) ↦ₛ output d) ∗
       memRegion (s.sp + 2768#64) 1120 ∗ F) post := by
  have hk := g.kp
  rw [memRegion_split' (b := (s.sp + 2768#64)) (n := 32) (k := 1088)
    (b' := (s.sp + 2800#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (prime s d hms (((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 248#64) ↦ₛ output d) ∗
       memRegion (s.sp + 2768#64) 32 ∗
       F) target post hpc hrun hal x20 x25 x28 ?_)
  · frame_perm
  intro u up ur ua us u19 u20 u21 u25 u28 cu
  rw [← us] at u19 u20 u21
  have el := payload s.sp d 0 (by omega)
  rw [el]
  refine Harness.Sha2.Sched.pre_eq ?_ (firstMove u d (leaf d 0) (leaf_length d 0) g
    (memRegion (s.sp + 2800#64) 1088 ∗
       ((s.sp + 248#64) ↦ₛ (output d).take (64*0+22)) ∗
       (((s.sp + 248#64) + BitVec.ofNat 64 (64*0+22+32)) ↦ₛ (output d).drop (64*0+22+32)) ∗
       F) target post up ur ua u19 u20 u21 u25 u28 ?_)
  · rw [us];try frame_perm
  intro v vp vr va vs rv cv
  refine Harness.Sha2.Sched.pre_eq ?_ (collect d g hmc (d.k-1) 1 v F target post
    (by decide) (by omega) ?_ vr va rv ?_)
  · rw [vs,us,el]
    have e1 : leaves d 1 = leaf d 0 := by simp [leaves,List.range_one]
    rw [e1]
    simp only [Nat.reduceMul,Nat.reduceSub,Nat.reduceAdd]
    ac_rfl
  · rw [ite_eq_right (by omega : 1 ≠ d.k)]
    exact vp
  · rw [vs,us]
    intro t tp tr ta ts rt ct
    exact next t tp tr ta ts rt (ct.trans (cv.trans cu))

set_option maxHeartbeats 16000000 in
theorem gather (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk)
    (g : Good d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22591c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 248#64))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x224e8c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 248#64) ↦ₛ output d) ∗
       ((s.sp + 2768#64) ↦ₛ leaves d d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (2768+32*d.k)) (32*(35-d.k)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 248#64) ↦ₛ output d) ∗
       memRegion (s.sp + 2768#64) 1120 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (gatherCore s d hms hmc g F target post hpc hrun hal x20 x25 x28 ?_)
  · try frame_perm
  intro u up ur ua us ru cu
  obtain ⟨u19, u20, u25, u28⟩ := ru
  exact next u up ur ua us u25 u28 cu

end Harness.Sha2.Fpk32

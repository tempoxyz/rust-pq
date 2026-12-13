import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

private theorem power : ∀ z, z ≤ 7 →
    (1#64 <<< ((BitVec.ofNat 64 z).toNat % 64)) = BitVec.ofNat 64 (2^z) := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem startCount (s : State) (d : Info) (i z : Nat) (hms : MemsetOk) (hz : z ≤ 7)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222678#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = d.tree)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 z)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 i)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 d.kp)
    (next : ∀ t : State, t.pc = 0x222694#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = d.tree →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 z →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 i →
      t.readReg64 (.gpr 24#5) = BitVec.setWidth 64 d.kp →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (2^z) →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 8416#64) ↦ₛ List.replicate 512 0#8) ∗
       memRegion (s.sp + 8928#64) 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 8416#64) 512 ∗
       memRegion (s.sp + 8928#64) 512 ∗ F) post := by
  have hcode := fBatch24_hasCode

  wp_sym_steps 7
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memset hms _ (s.sp + 8416#64) 0#8 512 (by decide)
    (memRegion (s.sp + 8928#64) 512 ∗ F) 0x222694#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by simpa only [wp_norm] using ts)
    ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp only [wp_norm,ct.2.1,x20]
  · simp only [wp_norm,ct.2.2.1,x21]
  · simp only [wp_norm,ct.2.2.2.2.1,x23]
  · simp only [wp_norm,ct.2.2.2.2.2.1,x24]
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.2.2.1,power z hz]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem clearCount (s : State) (d : Info) (i z : Nat) (hms : MemsetOk) (hz : z ≤ 7)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222678#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = d.tree)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 z)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 i)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 d.kp)
    (next : ∀ t : State, t.pc = 0x2226a8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = d.tree →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 z →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 i →
      t.readReg64 (.gpr 24#5) = BitVec.setWidth 64 d.kp →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (2^z) →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 8416#64) ↦ₛ List.replicate 512 0#8) ∗
       ((s.sp + 8928#64) ↦ₛ List.replicate 512 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 8416#64) 512 ∗
       memRegion (s.sp + 8928#64) 512 ∗ F) post := by
  have hcode := fBatch24_hasCode
  refine startCount s d i z hms hz F target post hpc hrun hal x20 x21 x23 x24 ?_
  intro u up ur ua us u20 u21 u23 u24 u28 cu
  wp_sym_steps 5
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memset hms _ (s.sp + 8928#64) 0#8 512 (by decide)
    (((s.sp + 8416#64) ↦ₛ List.replicate 512 0#8) ∗ F) 0x2226a8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp [wp_norm]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *;simpa [wp_norm] using ua
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by simpa only [wp_norm] using ts.trans us)
    ?_ ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp only [wp_norm,ct.2.1,u20]
  · simp only [wp_norm,ct.2.2.1,u21]
  · simp only [wp_norm,ct.2.2.2.2.1,u23]
  · simp only [wp_norm,ct.2.2.2.2.2.1,u24]
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.2.2.1,u28]
  · simpa only [wp_norm] using ((KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2).trans (by simpa only [wp_norm] using cu)

end Harness.Sha2.FBatch24

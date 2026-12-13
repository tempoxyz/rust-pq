import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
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
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

private theorem power : ∀ z, z ≤ 7 →
    (1#64 <<< ((BitVec.ofNat 64 z).toNat % 64)) = BitVec.ofNat 64 (2^z) := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem startCount (s : State) (d : Info) (i z : Nat) (hms : MemsetOk) (hz : z ≤ 7)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21b044#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = d.tree)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 z)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 d.kp)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 i)
    (next : ∀ t : State, t.pc = 0x21b06c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = d.tree →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 z →
      t.readReg64 (.gpr 21#5) = BitVec.setWidth 64 d.kp →
      t.readReg64 (.gpr 22#5) = (s.sp + 8432#64) →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 i →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2^z)) ∗
       ((s.sp + 8432#64) ↦ₛ List.replicate 512 0#8) ∗
       memRegion (s.sp + 8944#64) 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 8432#64) 512 ∗
       memRegion (s.sp + 8944#64) 512 ∗ F) post := by
  have hcode := fBatch16_hasCode
  simp only [memRegion_eight, sepExists_sepConj_left]
  refine SepWP.exists_elim fun z56 => ?_
  wp_sym_steps 10
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memset hms _ (s.sp + 8432#64) 0#8 512 (by decide)
    (((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2^z)) ∗ memRegion (s.sp + 8944#64) 512 ∗ F) 0x21b06c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try simp only [power z hz]
    try frame_perm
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
  · simp only [wp_norm,ct.1,x19]
  · simp only [wp_norm,ct.2.1,x20]
  · simp only [wp_norm,ct.2.2.1,x21]
  · simp only [wp_norm,ct.2.2.2.1]
  · simp only [wp_norm,ct.2.2.2.2.2.1,x24]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem clearCount (s : State) (d : Info) (i z : Nat) (hms : MemsetOk) (hz : z ≤ 7)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21b044#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = d.tree)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 z)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 d.kp)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 i)
    (next : ∀ t : State, t.pc = 0x21b088#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = d.tree →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 z →
      t.readReg64 (.gpr 21#5) = BitVec.setWidth 64 d.kp →
      t.readReg64 (.gpr 22#5) = (s.sp + 8432#64) →
      t.readReg64 (.gpr 23#5) = (s.sp + 8944#64) →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 i →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2^z)) ∗
       ((s.sp + 8432#64) ↦ₛ List.replicate 512 0#8) ∗
       ((s.sp + 8944#64) ↦ₛ List.replicate 512 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 8432#64) 512 ∗
       memRegion (s.sp + 8944#64) 512 ∗ F) post := by
  have hcode := fBatch16_hasCode
  refine startCount s d i z hms hz F target post hpc hrun hal x19 x20 x21 x24 ?_
  intro u up ur ua us u19 u20 u21 u22 u24 cu
  wp_sym_steps 7
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memset hms _ (s.sp + 8944#64) 0#8 512 (by decide)
    (((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2^z)) ∗ ((s.sp + 8432#64) ↦ₛ List.replicate 512 0#8) ∗ F) 0x21b088#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
    ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp only [wp_norm,ct.1,u19]
  · simp only [wp_norm,ct.2.1,u20]
  · simp only [wp_norm,ct.2.2.1,u21]
  · simp only [wp_norm,ct.2.2.2.1,u22]
  · simp only [wp_norm,ct.2.2.2.2.1]
  · simp only [wp_norm,ct.2.2.2.2.2.1,u24]
  · simpa only [wp_norm] using ((KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2).trans (by simpa only [wp_norm] using cu)

end Harness.Sha2.FBatch16

import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Blocks
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

theorem zero64 (p : BitVec 64) :
    (p ↦ₛ List.replicate 64 0#8) = (p ↦₆₄ 0#64) ∗
       ((p + 8#64) ↦₆₄ 0#64) ∗
       ((p + 16#64) ↦₆₄ 0#64) ∗
       ((p + 24#64) ↦₆₄ 0#64) ∗
       ((p + 32#64) ↦₆₄ 0#64) ∗
       ((p + 40#64) ↦₆₄ 0#64) ∗
       ((p + 48#64) ↦₆₄ 0#64) ∗
       ((p + 56#64) ↦₆₄ 0#64) := by
  rw [show List.replicate 64 0#8 = unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64))))))) from rfl]
  simp only [pointsToBytes_append, unpack64_length, BitVec.add_assoc, BitVec.reduceAdd,
    ← pointsTo64_eq_pointsToBytes]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 24000000 in
theorem openBlock (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (hms : MemsetOk)
    (f : Fits i z) (hz : z ≤ 7)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2283c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = 0x228ce8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = BitVec.setWidth 64 d.kp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 z →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 i →
      t.readReg64 (.gpr 27#5) = d.tree →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((s.sp ↦₆₄ 0#64) ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 64#64) ↦₆₄ d.seed) ∗
       ((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 152#64) ↦₆₄ d.skp) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       ((s.sp + 256#64) ↦ₛ List.replicate 8192 0#8) ∗
       d.A ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 8 ∗
       memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 288#64) 8 ∗
       memRegion (s.sp + 296#64) 8 ∗
       memRegion (s.sp + 304#64) 8 ∗
       memRegion (s.sp + 312#64) 8 ∗
       memRegion (s.sp + 320#64) 8128 ∗
       d.A ∗ F) post := by
  have hcode := fBatch32_hasCode
  have hi := f.bound
  obtain ⟨x0,x1,x2,x3,x4,x5⟩ := r
  have l : ((d.ap + 8#64) ↦₃₂ 0#32) =
      ((d.ap + 8#64) ↦₈ 0#8) ∗ ((d.ap + 9#64) ↦₈ 0#8) ∗
      ((d.ap + 10#64) ↦₈ 0#8) ∗ ((d.ap + 11#64) ↦₈ 0#8) := by
    rw [pointsTo32_eq_pointsToBytes,show unpack32 0#32 = [0#8,0#8,0#8,0#8] from rfl]
    simp only [pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,BitVec.reduceAdd]
  simp only [Info.A,l,sepConj_assoc] at next ⊢
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z312 => ?_
  refine SepWP.exists_elim fun z304 => ?_
  refine SepWP.exists_elim fun z296 => ?_
  refine SepWP.exists_elim fun z288 => ?_
  refine SepWP.exists_elim fun z280 => ?_
  refine SepWP.exists_elim fun z272 => ?_
  refine SepWP.exists_elim fun z264 => ?_
  refine SepWP.exists_elim fun z256 => ?_
  refine SepWP.exists_elim fun z184 => ?_
  refine SepWP.exists_elim fun z152 => ?_
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z64 => ?_
  refine SepWP.exists_elim fun z16 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  wp_sym_steps 19
  refine Harness.Sha2.Sched.pre_eq ?_ (Blocks.ms_gen hms _ (s.sp + 256#64) 1 (by decide)
    ((s.sp ↦₆₄ 0#64) ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 64#64) ↦₆₄ d.seed) ∗
       ((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 152#64) ↦₆₄ d.skp) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       d.A ∗ F) 0x22840c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Info.A,l,Blocks.Z,Nat.mul_one,Nat.reduceSub,zero64,BitVec.add_assoc,BitVec.reduceAdd]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua us cu
  have p : u.readReg64 (.gpr 21#5) = (s.sp + 256#64) := by simp only [wp_norm,cu.2.2.1]

  refine Blocks.allRows hms u (s.sp + 256#64) _ target post up ur ua p ?_
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by simpa only [wp_norm] using ts.trans us)
    ?_ ?_ ?_ ?_ ?_)
  · simp only [Info.A,l,Blocks.Z,Nat.reduceMul,Nat.sub_self,memRegion_zero,sepConj_emp]
    try frame_perm
  · rw [ct.1 19#5 (by decide)];simp only [wp_norm,cu.1]
  · rw [ct.1 20#5 (by decide)];simp only [wp_norm,cu.2.1,Shake.Fpk16.swN z (by omega)]
  · rw [ct.1 24#5 (by decide)];simp only [wp_norm,cu.2.2.2.2.2.1,Shake.Fpk16.swN i (by omega)]
  · rw [ct.1 27#5 (by decide)];simp only [wp_norm,cu.2.2.2.2.2.2.2.2.1]
  · simpa only [wp_norm] using ct.2.2.trans (KeepRegsV.of_calleeSaved (rs := []) (by simp) cu).2.2

end Harness.Sha2.FBatch32

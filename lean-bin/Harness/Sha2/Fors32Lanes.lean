import Harness.Sha2.Fors32Code
import Harness.Sha2.FBatch32Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors32Children
import Harness.Sha2.ThashVals16NeonA
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.FTreeReverse
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors32
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32 Harness.Sha2.FBatch32 Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem lanesA (s : State) (d : Info) (out : BitVec 64) (h i : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224afc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = d.seed)
    (x20 : s.readReg64 (.gpr 20#5) = d.ap)
    (x21 : s.readReg64 (.gpr 21#5) = 0#64)
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (x23 : s.readReg64 (.gpr 23#5) = (s.sp + 32#64))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 h)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 i)
    (x26 : s.readReg64 (.gpr 26#5) = d.tree)
    (next : ∀ t : State, t.pc = 0x224b70#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = (s.sp + 160#64) →
      t.readReg64 (.gpr 1#5) = d.seed →
      t.readReg64 (.gpr 2#5) = (s.sp + 32#64) →
      t.readReg64 (.gpr 8#5) = 0x200000#64 →
      t.readReg64 (.gpr 9#5) = 0x200000#64 →
      t.readReg64 (.gpr 10#5) = (s.sp + 33#64) →
      t.readReg64 (.gpr 19#5) = d.seed →
      t.readReg64 (.gpr 21#5) = 0#64 →
      t.readReg64 (.gpr 22#5) = out →
      t.readReg64 (.gpr 23#5) = (s.sp + 32#64) →
      t.readReg64 (.gpr 24#5) = BitVec.setWidth 64 h →
      t.readVReg128 0#5 = 0#64 ++ d.kp ++ 3#32 →
      t.readVReg128 1#5 = 0#64 ++ d.kp ++ d.kp →
      t.readVReg128 2#5 = ((rev64 d.tree) >>> 40) ++ ((rev64 d.tree) >>> 32) →
      t.readVReg128 3#5 = ((rev64 d.tree) >>> 24) ++ ((rev64 d.tree) >>> 16) →
      t.readVReg128 4#5 = (be32 i >>> 24) ++ (be32 i >>> 16) ++ (be32 i >>> 8) ++ be32 i →
      t.readVReg128 5#5 = ((rev64 d.tree) >>> 8) ++ (rev64 d.tree) →
      t.readVReg128 6#5 = ((rev64 d.tree) >>> 56) ++ ((rev64 d.tree) >>> 48) →
      KeepRegs [27#5, 28#5] s t → SepWP Harness.Text.textProg target t
      (d.A ∗ Tables ∗ Tab2 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (d.A ∗ Tables ∗ Tab2 ∗ F) post := by
  have hcode := fors32_hasCode
  have hor : (s.sp + 32#64) ||| 1#64 = (s.sp + 33#64) := by
    have a := hal; simp only [State.spAligned,beq_iff_eq] at a
    have a' := congrArg BitVec.toNat a
    rw [BitVec.toNat_and,show (15#64).toNat = 2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod] at a'
    have b : ((s.sp + 32#64)) &&& 1#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and,BitVec.toNat_add]
      change ((s.sp.toNat + 32) % 2^64 &&& 1) = 0
      rw [Nat.and_one_is_mod,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
      change s.sp.toNat % 16 = 0 at a'
      omega
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ b,BitVec.add_assoc]
    rfl
  simp only [Info.A,Tables,Tab2,sepConj_assoc] at next ⊢
  wp_sym_steps 29
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]
    clear next hcode hpc hrun hal x19 x20 x21 x22 x23 x24 x25 x26 hor
    vq2
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]
    clear next hcode hpc hrun hal x19 x20 x21 x22 x23 x24 x25 x26 hor
    vq2
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]; exact Vec.ush2d (rev64 d.tree) 32 40
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]; exact Vec.ush2d (rev64 d.tree) 16 24
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]; simp only [Vec.rvbe,Int.reduceToNat];lanes2
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]; exact Vec.ush2d0 (rev64 d.tree) 8
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]; exact Vec.ush2d (rev64 d.tree) 48 56
  · refine ⟨fun j hj => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Fors32

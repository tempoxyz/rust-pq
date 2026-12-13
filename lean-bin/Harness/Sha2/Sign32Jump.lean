import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
theorem issue (s : State) (md ptr aux : BitVec 64) (a k len : Nat) (leaf mask : BitVec 64) (ha : a ≤ 14) (hk : k ≤ 35)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223e04#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (len))
    (x23 : s.readReg64 (.gpr 23#5) = ptr)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (x28 : s.readReg64 (.gpr 28#5) = aux)
    (x29 : s.readReg64 (.gpr 29#5) = md)
    (next : ∀ t : State, t.pc = 0x224dc0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = (s.sp + 528#64) →
      t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 3#5) = ptr →
      t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 5#5) = md →
      t.readReg64 (.gpr 6#5) = aux →
      t.readReg64 (.gpr 7#5) = (s.sp + 376#64) →
      t.readReg64 (.gpr 30#5) = 0x223338#64 →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 29#5) = md →
      t.readReg64 (.gpr 28#5) = aux →
      t.readReg64 (.gpr 19#5) = leaf →
      t.readReg64 (.gpr 23#5) = mask →
      KeepRegsV [20#5, 21#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ leaf) ∗
       ((s.sp + 32#64) ↦₆₄ mask) ∗
       ((s.sp + 536#64) ↦₆₄ ptr) ∗
       (s.sp ↦₆₄ (s.sp + 344#64)) ∗
       ((s.sp + 200#64) ↦₆₄ ptr) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ leaf) ∗
       ((s.sp + 32#64) ↦₆₄ mask) ∗
       ((s.sp + 536#64) ↦₆₄ ptr) ∗
       memRegion s.sp 8 ∗
       memRegion (s.sp + 200#64) 8 ∗ F) post := by
  have hcode := sign32_hasCode
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z200 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  wp_sym_steps 3
  wp_sym_steps 11
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  all_goals try rfl
  all_goals try (simp [wp_norm] <;> assumption)
  all_goals try (apply BitVec.eq_of_toNat_eq; simp only [wp_norm, BitVec.toNat_ofNat, BitVec.toNat_setWidth];omega)
  refine ⟨fun r h => ?_,trivial,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]

end Harness.Sha2.Sign32

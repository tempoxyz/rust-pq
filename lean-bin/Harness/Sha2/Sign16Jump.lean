import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
theorem issue (s : State) (md ptr aux : BitVec 64) (a k len : Nat) (leaf mask par height : BitVec 64) (ha : a ≤ 14) (hk : k ≤ 35)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21549c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (len))
    (x24 : s.readReg64 (.gpr 24#5) = ptr)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k)
    (x28 : s.readReg64 (.gpr 28#5) = md)
    (next : ∀ t : State, t.pc = 0x2169bc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = (s.sp + 520#64) →
      t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 3#5) = ptr →
      t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 5#5) = md →
      t.readReg64 (.gpr 6#5) = aux →
      t.readReg64 (.gpr 7#5) = (s.sp + 384#64) →
      t.readReg64 (.gpr 30#5) = 0x214540#64 →
      t.readReg64 (.gpr 24#5) = ptr →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 28#5) = md →
      t.readReg64 (.gpr 29#5) = aux →
      t.readReg64 (.gpr 19#5) = leaf →
      t.readReg64 (.gpr 20#5) = height →
      t.readReg64 (.gpr 22#5) = mask →
      t.readReg64 (.gpr 25#5) = par →
      KeepRegsV [21#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ aux) ∗
       ((s.sp + 24#64) ↦₆₄ par) ∗
       ((s.sp + 32#64) ↦₆₄ leaf) ∗
       ((s.sp + 40#64) ↦₆₄ mask) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 208#64) ↦₆₄ height) ∗
       ((s.sp + 544#64) ↦₆₄ ptr) ∗
       (s.sp ↦₆₄ (s.sp + 352#64)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ aux) ∗
       ((s.sp + 24#64) ↦₆₄ par) ∗
       ((s.sp + 32#64) ↦₆₄ leaf) ∗
       ((s.sp + 40#64) ↦₆₄ mask) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 208#64) ↦₆₄ height) ∗
       ((s.sp + 544#64) ↦₆₄ ptr) ∗
       memRegion s.sp 8 ∗ F) post := by
  have hcode := sign16_hasCode
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z0 => ?_
  wp_sym_steps 6
  wp_sym_steps 11
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  all_goals try rfl
  all_goals try (simp [wp_norm] <;> assumption)
  all_goals try (apply BitVec.eq_of_toNat_eq; simp only [wp_norm, BitVec.toNat_ofNat, BitVec.toNat_setWidth];omega)
  refine ⟨fun r h => ?_,trivial,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst r;simp [wp_norm]
  · simp [wp_norm]

end Harness.Sha2.Sign16

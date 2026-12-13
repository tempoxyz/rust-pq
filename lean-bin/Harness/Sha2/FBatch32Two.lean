import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32TagMath
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem two (s : State) (p : BitVec 64) (k : Nat) (hk : k < 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228f2c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = p + 73#64)
    (x9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (2*(k+1)))
    (x25 : s.readReg64 (.gpr 25#5) = 3#64)
    (next : ∀ t : State, t.pc = (if k = 0 then 0x228f3c#64 else 0x228f2c#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 8#5) = p+128#64+73#64 →
      t.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (2*k) →
      KeepRegsV [19#5, 21#5, 22#5, 25#5] s t →
      SepWP Harness.Text.textProg target t
      (((p + 9#64) ↦₈ 3#8) ∗
       ((p + 73#64) ↦₈ 3#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((p + 9#64) ↦₈ 6#8) ∗
       ((p + 73#64) ↦₈ 6#8) ∗ F) post := by
  have hcode := fBatch32_hasCode
  have sub : BitVec.ofNat 64 (2*(k+1)) - 2#64 = BitVec.ofNat 64 (2*k) := by
    rw [Nat.mul_succ,BitVec.ofNat_add,BitVec.add_sub_cancel]
  have ez : BitVec.ofNat 64 (2*(k+1)) = 2#64 ↔ k = 0 := by
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat, show (2#64).toNat = 2 from rfl];omega
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm,ez]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm];try bv_omega
  · simp [wp_norm]
  · refine ⟨fun r h => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.FBatch32

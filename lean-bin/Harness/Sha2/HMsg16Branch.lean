import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16Counter
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem again (s : State) (m i : Nat)
    (hi : i ≤ 1) (hm : m ≤ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216440#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (32*i))
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 i)
    (next : ∀ t : State, t.pc = (if 32*(i+1) < m then 0x216398#64 else 0x216498#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (32*(i+1)) →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (i+1) →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 25#5, 28#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 456#64) ↦₆₄ BitVec.ofNat 64 (32*(i+1))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 456#64) ↦₆₄ BitVec.ofNat 64 (32*i)) ∗ F) post := by
  have hcode := hMsg16_hasCode
  have hw : BitVec.setWidth 32 (BitVec.ofNat 64 i) = BitVec.ofNat 32 i := by
    apply BitVec.eq_of_toNat_eq;simp
  have hc : (BitVec.ofNat 32 i + 1#32).ult (BitVec.ofNat 32 i) = false := by
    simp only [BitVec.ult,BitVec.toNat_add,BitVec.toNat_ofNat];simp;omega
  have hi' : BitVec.setWidth 64 (BitVec.ofNat 32 i + 1#32) = BitVec.ofNat 64 (i+1) := by
    apply BitVec.eq_of_toNat_eq;simp;omega
  have hl : BitVec.ofNat 64 (32*i) + 32#64 = BitVec.ofNat 64 (32*(i+1)) := by
    rw [show 32*(i+1) = 32*i+32 by omega, BitVec.ofNat_add]
  wp_sym_steps 4
  simp only [hl]
  by_cases lt : 32*(i+1) < m
  · have hb : (BitVec.ofNat 64 (32*(i+1))).ult (BitVec.ofNat 64 m) = true := by
      rw [SF256.ult_iff _ _ (by omega) (by omega)];simpa using lt
    wp_sym_steps 2
    refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm,lt]
    · simp [wp_norm,hrun]
    · unfold State.spAligned at *;simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · exact ⟨by intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm], trivial, by simp [wp_norm]⟩
  · have hb : (BitVec.ofNat 64 (32*(i+1))).ult (BitVec.ofNat 64 m) = false := by
      rw [SF256.ult_iff _ _ (by omega) (by omega)];simpa using lt
    wp_sym_steps 3
    refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm,lt]
    · simp [wp_norm,hrun]
    · unfold State.spAligned at *;simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · exact ⟨by intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm], trivial, by simp [wp_norm]⟩

end Harness.Sha2.HMsg16

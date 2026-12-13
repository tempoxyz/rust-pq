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

private theorem aligned (s : State) (hal : s.spAligned = true) :
    (s.sp + 256#64) ||| 9#64 = (s.sp + 256#64) + 9#64 := by
  have h : s.sp.toNat % 16 = 0 := by
    have eq : s.sp &&& 15#64 = 0#64 := eq_of_beq hal
    have hh := congrArg BitVec.toNat eq
    rw [BitVec.toNat_and, show (15#64).toNat = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at hh
    exact hh
  have e : (s.sp + 256#64) &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,show (15#64).toNat = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  symm
  apply BitVec.add_eq_or_of_and_eq_zero
  rw [show 9#64 = 15#64 &&& 9#64 from rfl,← BitVec.and_assoc,e]
  rfl

theorem single (s : State) (d : Info) (a : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228f40#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 256#64))
    (x21 : s.readReg64 (.gpr 21#5) = 1#64)
    (x25 : s.readReg64 (.gpr 25#5) = 3#64)
    (next : ∀ t : State, t.pc = 0x228f58#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 21#5, 22#5, 25#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 256#64) ↦ₛ rows (stage d 3#32) a 1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 256#64) ↦ₛ rows (stage d 6#32) a 1) ∗ F) post := by
  have hcode := fBatch32_hasCode
  have once (b : BitVec 32) : rows (stage d b) a 1 = stage d b a := by
    rw [rows_cons]
    exact List.append_nil _
  rw [once,typed] at next ⊢
  wp_sym_steps 3
  simp only [aligned s hal, BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 3
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_)
  · rfl
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨fun r h => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.FBatch32

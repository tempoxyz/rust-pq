import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32Words64
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

def Duo (s : State) (d : Info) (p : BitVec 64) (j ti : Nat) (l r : Parts) : Prop :=
  s.readReg64 (.gpr 29#5) = 0x200808#64 ∧
      s.readReg64 (.gpr 20#5) = (s.sp + 13568#64) ∧
      s.readReg64 (.gpr 24#5) = (s.sp + 14208#64) ∧
      s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 j ∧
      s.readReg64 (.gpr 19#5) = p ∧
      s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 (be32 (BitVec.ofNat 32 ti)) ∧
      s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (l.lo.extractLsb' 0 8) ∧
      s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (l.lo.extractLsb' 8 8) ∧
      s.readReg64 (.gpr 26#5) = l.m2 ∧
      s.readReg64 (.gpr 27#5) = middleWord l r ∧
      s.readReg64 (.gpr 25#5) = p+2#64

theorem src (s : State) (j : Nat) (hj : j < 64) :
    (s.sp + 9472#64) + (BitVec.ofNat 64 j <<< 6) = (s.sp + BitVec.ofNat 64 (9472+64*j)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega : j < 2^64),
    Nat.mod_eq_of_lt (by omega : 9472+64*j < 2^64)]
  omega
theorem srcAlign (s : State) (j : Nat) (hal : s.spAligned = true) :
    (s.sp + BitVec.ofNat 64 (9472+64*j)) ||| 2#64 = (s.sp + BitVec.ofNat 64 (9472+64*j)) + 2#64 := by
  let out := (s.sp + BitVec.ofNat 64 (9472+64*j))
  have ho : out = (s.sp + BitVec.ofNat 64 (9472+64*j)) := rfl
  have eq : s.sp &&& 15#64 = 0#64 := eq_of_beq hal
  have h : s.sp.toNat % 16 = 0 := by
    have hv := congrArg BitVec.toNat eq
    rw [BitVec.toNat_and,show (15#64).toNat = 2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod] at hv
    exact hv
  have clean : out &&& 15#64 = 0#64 := by
    rw [ho]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64).toNat = 2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  have al : out ||| 2#64 = out+2#64 := by
    symm
    apply BitVec.add_eq_or_of_and_eq_zero
    rw [show 2#64 = 15#64 &&& 2#64 from rfl,← BitVec.and_assoc,clean]
    rfl
  exact al

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem guardIndex (s : State) (d : Info) (a m j : Nat)
    (lim : a+m < 2^32) (hj : j < m)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2298ac#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Step s d m j)
    (next : ∀ t : State, t.pc = 0x2298b8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (a+j) →
      Work t d j → t.readReg64 (.gpr 16#5) = (s.sp + 9472#64) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗ F) post := by
  have hcode := fBatch32_hasCode
  obtain ⟨x29, x20, x24, x22, x21, x16⟩ := r
  have lim0 : a+j < 2^32 := by omega
  have h := Shake.Fpk16.add_ult a j lim0
  have v := Shake.Fpk16.add32_val a j lim0
  wp_sym_steps 3
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm,Shake.Fpk24.w32_of j (by omega),h]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp only [wp_norm,Shake.Fpk24.w32_of j (by omega),v]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm,x16]
  · simp [wp_norm]

end Reduce

end Harness.Sha2.FBatch32

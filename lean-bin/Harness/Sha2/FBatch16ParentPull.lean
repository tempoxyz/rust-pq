import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16ParentCompress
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

namespace Reduce

def Cursor (s : State) (z h m j l : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = (s.sp + 8432#64) ∧
      s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 l ∧
      s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m ∧
      s.readReg64 (.gpr 22#5) = 3#64 ∧
      s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z ∧
      s.readReg64 (.gpr 24#5) = (s.sp + BitVec.ofNat 64 (9456+16*j)) ∧
      s.readReg64 (.gpr 25#5) = (s.sp + BitVec.ofNat 64 (240+64*j+22)) ∧
      s.readReg64 (.gpr 26#5) = (s.sp + 8944#64) ∧
      s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (h+1) ∧
      s.readReg64 (.gpr 29#5) = 176#64

theorem select (s : State) (h m z : Nat) (hh : h < 7)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bce8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 8432#64))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m)
    (x22 : s.readReg64 (.gpr 22#5) = 3#64)
    (x26 : s.readReg64 (.gpr 26#5) = (s.sp + 8944#64))
    (x29 : s.readReg64 (.gpr 29#5) = 176#64)
    (next : ∀ t : State, t.pc = 0x21bd04#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Cursor t z h m 0 m → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗ F) post := by
  have hcode := fBatch16_hasCode
  wp_sym_steps 7
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,Nat.mul_zero,Nat.add_zero,Shake.Fpk24.w64_of32 (h+1) (by omega)] <;>
      first | assumption | rfl
  · simp [wp_norm]

set_option maxHeartbeats 18000000 in
theorem copyHash (s : State) (d : Info) (h a m z : Nat) (hmc : MemcpyOk) (j l : Nat) (hl : l < 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bd04#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Cursor s z h m j (l+1))
    (next : ∀ t : State, t.pc = (if l = 0 then 0x21bd24#64 else 0x21bd04#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Cursor t z h m (j+1) l → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + BitVec.ofNat 64 (240+64*j+22)) ↦ₛ node d (h+1) (a+j)) ∗
       ((s.sp + BitVec.ofNat 64 (9456+16*j)) ↦ₛ node d (h+1) (a+j)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + BitVec.ofNat 64 (240+64*j+22)) ↦ₛ node d (h+1) (a+j)) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9456+16*j)) 16 ∗ F) post := by
  have hcode := fBatch16_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x29⟩ := r
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (SF256.call_memcpy_n hmc _ (s.sp + BitVec.ofNat 64 (9456+16*j)) (s.sp + BitVec.ofNat 64 (240+64*j+22))
    (node d (h+1) (a+j)) 16 (node_len ..) (by decide) F 0x21bd14#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua us cu _
  have sp : u.sp = s.sp := by simpa only [wp_norm] using us
  have u19 : u.readReg64 (.gpr 19#5) = (s.sp + 8432#64) := by simp only [wp_norm,cu.1,x19]
  have u20 : u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (l+1) := by simp only [wp_norm,cu.2.1,x20]
  have u21 : u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m := by simp only [wp_norm,cu.2.2.1,x21]
  have u22 : u.readReg64 (.gpr 22#5) = 3#64 := by simp only [wp_norm,cu.2.2.2.1,x22]
  have u23 : u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z := by simp only [wp_norm,cu.2.2.2.2.1,x23]
  have u24 : u.readReg64 (.gpr 24#5) = (s.sp + BitVec.ofNat 64 (9456+16*j)) := by simp only [wp_norm,cu.2.2.2.2.2.1,x24]
  have u25 : u.readReg64 (.gpr 25#5) = (s.sp + BitVec.ofNat 64 (240+64*j+22)) := by simp only [wp_norm,cu.2.2.2.2.2.2.1,x25]
  have u26 : u.readReg64 (.gpr 26#5) = (s.sp + 8944#64) := by simp only [wp_norm,cu.2.2.2.2.2.2.2.1,x26]
  have u27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (h+1) := by simp only [wp_norm,cu.2.2.2.2.2.2.2.2.1,x27]
  have u29 : u.readReg64 (.gpr 29#5) = 176#64 := by simp only [wp_norm,cu.2.2.2.2.2.2.2.2.2.2.1,x29]
  have dec : BitVec.ofNat 64 (l+1) - 1#64 = BitVec.ofNat 64 l := by rw [BitVec.ofNat_add,BitVec.add_sub_cancel]
  have p1 : (s.sp + BitVec.ofNat 64 (9456+16*j)) + 16#64 = (s.sp + BitVec.ofNat 64 (9456+16*(j+1))) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]; congr 2 <;> omega
  have p2 : (s.sp + BitVec.ofNat 64 (240+64*j+22)) + 64#64 = (s.sp + BitVec.ofNat 64 (240+64*(j+1)+22)) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add];congr 2 <;> omega
  have stop : BitVec.ofNat 64 (l+1) = 1#64 ↔ l = 0 := by
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,show (1#64).toNat = 1 from rfl];omega
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm,stop]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *;simpa [wp_norm] using ua
  · simp [wp_norm,sp]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,sp] <;>
      first | assumption | rfl | exact dec | exact p1 | exact p2
  · simp only [wp_norm]
    simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) cu).2.2

end Reduce

end Harness.Sha2.FBatch16

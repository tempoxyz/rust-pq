import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentGather
import Harness.Sha2.Fpk16ParentCompress
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Release
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


namespace Path

def Header (s : State) (d : Args) (j : Nat) : Prop :=
  s.readReg64 (.gpr 21#5) = (s.sp + 2784#64) ∧
  s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16*(d.a+1)) ∧
  s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (64*d.k) ∧
  s.readReg64 (.gpr 27#5) = (s.sp + 544#64) ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k ∧
  s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k ∧
  s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j ∧
  s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a ∧
  s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (31+16*j)
set_option maxHeartbeats 16000000 in
theorem restore (s : State) (d : Args) (j : Nat)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217368#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = (s.sp + 2784#64))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16*(d.a+1)))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (64*d.k))
    (x27 : s.readReg64 (.gpr 27#5) = (s.sp + 544#64))
    (next : ∀ t : State, t.pc = 0x216d78#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 21#5) = (s.sp + 2784#64) →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16*(d.a+1)) →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (64*d.k) →
      t.readReg64 (.gpr 27#5) = (s.sp + 544#64) →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (j+1) →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (31+16*j) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗ F) post := by
  have hcode := fpk16_hasCode
  have hk := g.km
  wp_sym_steps 6
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  all_goals simp [wp_norm,x21,x24,x25,x27,Shake.Fpk16.w64_of32 d.k (by omega)]

set_option maxHeartbeats 16000000 in
theorem latch (s : State) (d : Args) (j : Nat)
    (g : Good d 16) (hj : j < d.a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216d78#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = (s.sp + 2784#64))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16*(d.a+1)))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (64*d.k))
    (x27 : s.readReg64 (.gpr 27#5) = (s.sp + 544#64))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (j+1))
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (31+16*j))
    (next : ∀ t : State, t.pc = (if j+1 = d.a then 0x216b68#64 else 0x216d84#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Header t d (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗ F) post := by
  have hcode := fpk16_hasCode
  have ha := g.am
  wp_sym_steps 3
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat]
    split <;> split <;> first | rfl | omega
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm,x21,x24,x25,x27,x28,x29,x19,x20]
    bv_omega
  · simp [wp_norm]
set_option maxHeartbeats 16000000 in
theorem rejoin (s : State) (d : Args) (j : Nat)
    (g : Good d 16) (hj : j < d.a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = stop d.k) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Pull s d j d.k)
    (next : ∀ t : State, t.pc = (if j+1 = d.a then 0x216b68#64 else 0x216d84#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Header t d (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗ F) post := by
  obtain ⟨x21,x24,x25,x27,x28,x29,done⟩ := r
  have hk := g.kp
  obtain ⟨x19,x20,x22⟩ := done (by omega)
  unfold stop at hpc
  split at hpc
  · exact latch s d j g hj F target post hpc hrun hal x21 x24 x25 x27 x28 x29 x19 x20 x22 next
  refine restore s d j g F target post hpc hrun hal x21 x24 x25 x27 ?_
  intro u up ur ua us u21 u24 u25 u27 u28 u29 u19 u20 u22 cu
  rw [← us] at u21 u27 ⊢
  refine latch u d j g hj F target post up ur ua u21 u24 u25 u27 u28 u29 u19 u20 u22 ?_
  rw [us]
  intro t tp tr ta ts rt ct
  exact next t tp tr ta ts rt (ct.trans cu)

end Path

end Harness.Sha2.Fpk16

import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16Enter
import Harness.Sha2.HMsg16Frame
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem parkAt (s0 : State) (p : BitVec 64) (hp : p = s0.sp - 560#64) :
    Park s0 = (((p + 464#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
       ((p + 472#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
       ((p + 480#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗
       ((p + 488#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗
       ((p + 496#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
       ((p + 504#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
       ((p + 512#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
       ((p + 520#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
       ((p + 528#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
       ((p + 536#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
       ((p + 544#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
       ((p + 552#64) ↦₆₄ s0.readReg64 (.gpr 19#5))) := by
  unfold Park
  rw [show s0.sp - 96#64 = p + 464#64 by bv_omega,
    show s0.sp - 88#64 = p + 472#64 by bv_omega,
    show s0.sp - 80#64 = p + 480#64 by bv_omega,
    show s0.sp - 72#64 = p + 488#64 by bv_omega,
    show s0.sp - 64#64 = p + 496#64 by bv_omega,
    show s0.sp - 56#64 = p + 504#64 by bv_omega,
    show s0.sp - 48#64 = p + 512#64 by bv_omega,
    show s0.sp - 40#64 = p + 520#64 by bv_omega,
    show s0.sp - 32#64 = p + 528#64 by bv_omega,
    show s0.sp - 24#64 = p + 536#64 by bv_omega,
    show s0.sp - 16#64 = p + 544#64 by bv_omega,
    show s0.sp - 8#64 = p + 552#64 by bv_omega]

set_option maxHeartbeats 16000000 in
theorem returnMask (s0 s : State) (vec ptr : BitVec 64) (m : Nat)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2164d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = (s0.sp - 560#64)) (cv : calleeSavedVRegs s = calleeSavedVRegs s0)
    (x19 : s.readReg64 (.gpr 19#5) = vec)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m)
    (x21 : s.readReg64 (.gpr 21#5) = 0#64)
    (next : ∀ t : State, t.sp = s0.sp → CalleeSavedPreserved s0 t →
       post t ((vec ↦₆₄ BitVec.ofNat 64 m) ∗
       ((vec + 8#64) ↦₆₄ ptr) ∗
       ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 m) ∗ Park s0 ∗ memRegion ((s0.sp - 560#64) + 176#64) 24 ∗ F)) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s
      (memRegion vec 24 ∗ Park s0 ∗
       (((s0.sp - 560#64) + 176#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       (((s0.sp - 560#64) + 184#64) ↦₆₄ ptr) ∗
       (((s0.sp - 560#64) + 192#64) ↦₆₄ 0#64) ∗ F) post := by
  have hcode := hMsg16_hasCode
  rw [Mgf.mr24]
  simp only [sepExists_sepConj_left]
  refine SepWP.exists_elim fun z0 => SepWP.exists_elim fun z1 => SepWP.exists_elim fun z2 => ?_
  rw [parkAt s0 s.sp hsp,← hsp] at next ⊢
  simp only [sepConj_assoc] at next
  have fin : s.sp + 560#64 = s0.sp := by bv_omega
  clear hsp
  have e1 : s.sp + 464#64 + 8#64 = s.sp + 472#64 := by rw [BitVec.add_assoc];rfl
  have e2 : s.sp + 464#64 + 16#64 = s.sp + 480#64 := by rw [BitVec.add_assoc];rfl
  have e3 : s.sp + 464#64 + 24#64 = s.sp + 488#64 := by rw [BitVec.add_assoc];rfl
  have e4 : s.sp + 464#64 + 32#64 = s.sp + 496#64 := by rw [BitVec.add_assoc];rfl
  have e5 : s.sp + 464#64 + 40#64 = s.sp + 504#64 := by rw [BitVec.add_assoc];rfl
  have e6 : s.sp + 464#64 + 48#64 = s.sp + 512#64 := by rw [BitVec.add_assoc];rfl
  have e7 : s.sp + 464#64 + 56#64 = s.sp + 520#64 := by rw [BitVec.add_assoc];rfl
  have e8 : s.sp + 464#64 + 64#64 = s.sp + 528#64 := by rw [BitVec.add_assoc];rfl
  have e9 : s.sp + 464#64 + 72#64 = s.sp + 536#64 := by rw [BitVec.add_assoc];rfl
  have e10 : s.sp + 464#64 + 80#64 = s.sp + 544#64 := by rw [BitVec.add_assoc];rfl
  have e11 : s.sp + 464#64 + 88#64 = s.sp + 552#64 := by rw [BitVec.add_assoc];rfl
  have e12 : s.sp + 464#64 + 96#64 = s.sp + 560#64 := by rw [BitVec.add_assoc];rfl
  wp_sym_steps 1
  wp_sym_steps 12
  refine SepWP.weaken_pre (P' := (vec ↦₆₄ BitVec.ofNat 64 m) ∗
       ((vec + 8#64) ↦₆₄ ptr) ∗
       ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 m) ∗ ((s.sp + 464#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
       ((s.sp + 472#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
       ((s.sp + 480#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗
       ((s.sp + 488#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗
       ((s.sp + 496#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
       ((s.sp + 504#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
       ((s.sp + 512#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
       ((s.sp + 520#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
       ((s.sp + 528#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
       ((s.sp + 536#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
       ((s.sp + 544#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
       ((s.sp + 552#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗ memRegion (s.sp + 176#64) 24 ∗ F) ?_
    (SepWP.done (by simp [wp_norm]) (by simp [wp_norm,hrun]) (next _ ?_ ?_))
  · have c := Mgf.cells24 (s.sp + 176#64) (BitVec.ofNat 64 m) ptr 0#64
    simp only [BitVec.add_assoc s.sp,BitVec.reduceAdd] at c
    refine Mgf.ent1 (by sep_focus) c ?_
    exact Entails.of_eq (by frame_perm)
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> exact cv

end Harness.Sha2.HMsg16

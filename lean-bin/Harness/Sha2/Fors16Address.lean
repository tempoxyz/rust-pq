import Harness.Sha2.Fors16Code
import Harness.Sha2.FBatch16Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors16Children
import Harness.Shake.Xmss16Chain
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors16
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16 Harness.Sha2.FBatch16
arm64_proof_prelude

theorem stackPart (sp : BitVec 64) (z : Nat) (hz : z < 32) :
    stackFrameAt sp (size z) = stackFrameAt sp 416 ∗ stackFrameAt (sp - BitVec.ofNat 64 416) (size z - 416) := by
  have e : size z = 416 + (size z - 416) := by unfold size; omega
  conv => lhs; rw [e]
  exact stackFrameAt_split sp 416 _ (by unfold size;omega)

theorem a64 (d : Info) :
    d.A = (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₆₄ (3#32 ++ 0#32)) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) := by
  rw [Info.A,← Shake.Xmss16.merge32 (d.ap+8#64) 0#32 3#32]
  simp only [BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]

theorem flatten (s : State) (d : Info) (i z : Nat) :
    Ad (s.sp + 32#64) 0#32 d.tree 3#32 d.kp (BitVec.ofNat 32 (z+1)) (BitVec.ofNat 32 i) =
    ((s.sp + 32#64) ↦₆₄ d.tree) ∗
       ((s.sp + 40#64) ↦₆₄ (3#32 ++ 0#32)) ∗
       ((s.sp + 48#64) ↦₃₂ d.kp) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (z+1)) ∗
       ((s.sp + 56#64) ↦₃₂ BitVec.ofNat 32 i) := by
  rw [Ad,← Shake.Xmss16.merge32 (s.sp+40#64) 0#32 3#32]
  simp only [BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem pointAt (s : State) (d : Info) (out : BitVec 64) (i z : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216970#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Hold s d out i (z+1))
    (next : ∀ t : State, t.pc = 0x219664#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → t.readReg64 .lr = 0x2169a4#64 →
      t.readReg64 (.gpr 0#5) = out →
      t.readReg64 (.gpr 1#5) = d.seed →
      t.readReg64 (.gpr 2#5) = s.sp + 32#64 →
      t.readReg64 (.gpr 3#5) = s.sp →
      t.readReg64 (.gpr 4#5) = s.sp + 16#64 → KeepRegs [25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (Ad (s.sp + 32#64) 0#32 d.tree 3#32 d.kp (BitVec.ofNat 32 (z+1)) (BitVec.ofNat 32 i) ∗
       d.A ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 32#64) 28 ∗
       d.A ∗ F) post := by
  have hcode := fors16_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24⟩ := r
  rw [a64, memRegion_split' (b := (s.sp + 32#64)) (N := 28) (n := 8) (k := 20)
      (b' := (s.sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 40#64)) (N := 20) (n := 8) (k := 12)
      (b' := (s.sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 48#64)) (N := 12) (n := 4) (k := 8)
      (b' := (s.sp + 52#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 52#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z56 => ?_
  refine SepWP.exists_elim fun z52 => ?_
  refine SepWP.exists_elim fun z48 => ?_
  refine SepWP.exists_elim fun z40 => ?_
  refine SepWP.exists_elim fun z32 => ?_
  simp only [flatten,a64] at next
  simp only [sepConj_assoc] at next ⊢
  wp_sym_steps 13
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,BitVec.truncate_eq_setWidth,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun j hj => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Fors16

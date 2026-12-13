import Harness.Sha2.Fors16Code
import Harness.Sha2.FBatch16Math
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors16Gate
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors16
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16 Harness.Sha2.FBatch16
arm64_proof_prelude

def Body (z : Nat) : Prop :=
  ∀ (s : State) (d : Info) (out : BitVec 64) (i : Nat) (_g : Valid d 16) (_f : Fits i z) (_hz : z < 32) (post : State → SepProp → Prop),
    s.pc = (if z < 8 then 0x21690c#64 else 0x216910#64) → s.status = .Running → s.spAligned = true → d.Reg out i z s →
    (∀ t : State, t.pc = s.readReg64 .lr → t.status = .Running → t.sp = s.sp →
      CalleeSavedPreserved s t →
      post t (d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗ Kg16.PairLen ∗
       stackFrameAt s.sp (size z) ∗
       (out ↦ₛ node d z i))) →
    SepWP Harness.Text.textProg (s.readReg64 .lr) s (d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗ Kg16.PairLen ∗
       stackFrameAt s.sp (size z) ∗
       memRegion out 16) post

def Saved (sp : BitVec 64) (s : State) : SepProp :=
    ((sp + 64#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
       memRegion (sp + 72#64) 8 ∗
       ((sp + 80#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
       ((sp + 88#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
       ((sp + 96#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
       ((sp + 104#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
       ((sp + 112#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
       ((sp + 120#64) ↦₆₄ s.readReg64 (.gpr 19#5))

theorem freeSaved (sp : BitVec 64) (s : State) :
    Saved sp s ⊢ memRegion (sp + 64#64) 64 := by
  rw [Saved,memRegion_split' (b := (sp + 64#64)) (N := 64) (n := 8) (k := 56)
      (b' := (sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 72#64)) (N := 56) (n := 8) (k := 48)
      (b' := (sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 80#64)) (N := 48) (n := 8) (k := 40)
      (b' := (sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 88#64)) (N := 40) (n := 8) (k := 32)
      (b' := (sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 96#64)) (N := 32) (n := 8) (k := 24)
      (b' := (sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 104#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 112#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  repeat' first | apply sepConj_mono | exact Entails.refl _ | apply pointsTo64_entails_memRegion

theorem start (s : State) (d : Info) (out : BitVec 64) (i z : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216910#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = 0x216924#64 → t.status = .Running → t.spAligned = true →
      t.sp = (s.sp - 128#64) → d.Reg out i z t → KeepRegs [25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (Saved (s.sp - 128#64) s ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion ((s.sp - 128#64) + 64#64) 64 ∗ F) post := by
  have hcode := fors16_hasCode
  rw [memRegion_split' (b := ((s.sp - 128#64) + 64#64)) (N := 64) (n := 8) (k := 56)
      (b' := ((s.sp - 128#64) + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 128#64) + 72#64)) (N := 56) (n := 8) (k := 48)
      (b' := ((s.sp - 128#64) + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 128#64) + 80#64)) (N := 48) (n := 8) (k := 40)
      (b' := ((s.sp - 128#64) + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 128#64) + 88#64)) (N := 40) (n := 8) (k := 32)
      (b' := ((s.sp - 128#64) + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 128#64) + 96#64)) (N := 32) (n := 8) (k := 24)
      (b' := ((s.sp - 128#64) + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 128#64) + 104#64)) (N := 24) (n := 8) (k := 16)
      (b' := ((s.sp - 128#64) + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 128#64) + 112#64)) (N := 16) (n := 8) (k := 8)
      (b' := ((s.sp - 128#64) + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z112 => ?_
  refine SepWP.exists_elim fun z104 => ?_
  refine SepWP.exists_elim fun z96 => ?_
  refine SepWP.exists_elim fun z88 => ?_
  refine SepWP.exists_elim fun z80 => ?_
  refine SepWP.exists_elim fun z72 => ?_
  refine SepWP.exists_elim fun z64 => ?_
  wp_sym_steps 5
  refine SepWP.weaken_pre ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · unfold Saved
    refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s.sp - 128#64) + 72#64) z72) ?_
    exact Entails.of_eq (by rw [show s.sp - 128#64 + 64#64 = s.sp - 64#64 by bv_omega, show s.sp - 128#64 + 80#64 = s.sp - 48#64 by bv_omega, show s.sp - 128#64 + 88#64 = s.sp - 40#64 by bv_omega, show s.sp - 128#64 + 96#64 = s.sp - 32#64 by bv_omega, show s.sp - 128#64 + 104#64 = s.sp - 24#64 by bv_omega, show s.sp - 128#64 + 112#64 = s.sp - 16#64 by bv_omega, show s.sp - 128#64 + 120#64 = s.sp - 8#64 by bv_omega];frame_perm)
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simp only [wp_norm];exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simpa only [Info.Reg,wp_norm] using r
  · refine ⟨fun j hj => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

theorem stepSize (sp : BitVec 64) (z : Nat) (hz : z+1 < 32) (h : 7 ≤ z) :
    stackFrameAt sp (size (z+1)) =
      memRegion (sp - 128#64) 64 ∗ memRegion ((sp - 128#64) + 64#64) 64 ∗
      stackFrameAt (sp - 128#64) (size z) := by
  have e : size (z+1) = 128 + size z := by unfold size;omega
  rw [e,stackFrameAt_split sp 128 (size z) (by unfold size;omega)]
  rw [stackFrameAt_eq_memRegion sp 128 (by decide)]
  rw [memRegion_split' (b := sp - 128#64) (N := 128) (n := 64) (k := 64)
    (b' := (sp - 128#64) + 64#64) rfl rfl (by decide), sepConj_assoc]

end Harness.Sha2.Fors16

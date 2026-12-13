import Harness.Sha2.Fors32Code
import Harness.Sha2.FBatch32Math
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors32Gate
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors32
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32 Harness.Sha2.FBatch32
arm64_proof_prelude

def Body (z : Nat) : Prop :=
  ∀ (s : State) (d : Info) (out : BitVec 64) (i : Nat) (_g : Valid d 32) (_f : Fits i z) (_hz : z < 32) (post : State → SepProp → Prop),
    s.pc = (if z < 8 then 0x224a78#64 else 0x224a7c#64) → s.status = .Running → s.spAligned = true → d.Reg out i z s →
    (∀ t : State, t.pc = s.readReg64 .lr → t.status = .Running → t.sp = s.sp →
      CalleeSavedPreserved s t →
      post t (d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗ ThashVals16.Tab2 ∗
       stackFrameAt s.sp (size z) ∗
       (out ↦ₛ node d z i))) →
    SepWP Harness.Text.textProg (s.readReg64 .lr) s (d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗ ThashVals16.Tab2 ∗
       stackFrameAt s.sp (size z) ∗
       memRegion out 32) post

def Saved (sp : BitVec 64) (s : State) : SepProp :=
    ((sp + 224#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
       ((sp + 232#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
       ((sp + 240#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
       ((sp + 248#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
       ((sp + 256#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
       ((sp + 264#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
       ((sp + 272#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
       ((sp + 280#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
       ((sp + 288#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
       ((sp + 296#64) ↦₆₄ s.readReg64 (.gpr 19#5))

theorem freeSaved (sp : BitVec 64) (s : State) :
    Saved sp s ⊢ memRegion (sp + 224#64) 80 := by
  rw [Saved,memRegion_split' (b := (sp + 224#64)) (N := 80) (n := 8) (k := 72)
      (b' := (sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 232#64)) (N := 72) (n := 8) (k := 64)
      (b' := (sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 240#64)) (N := 64) (n := 8) (k := 56)
      (b' := (sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 248#64)) (N := 56) (n := 8) (k := 48)
      (b' := (sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 256#64)) (N := 48) (n := 8) (k := 40)
      (b' := (sp + 264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 264#64)) (N := 40) (n := 8) (k := 32)
      (b' := (sp + 272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 272#64)) (N := 32) (n := 8) (k := 24)
      (b' := (sp + 280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 280#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 288#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 288#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 296#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  repeat' first | apply sepConj_mono | exact Entails.refl _ | apply pointsTo64_entails_memRegion

theorem start (s : State) (d : Info) (out : BitVec 64) (i z : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224a7c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = 0x224a94#64 → t.status = .Running → t.spAligned = true →
      t.sp = (s.sp - 304#64) → d.Reg out i z t → KeepRegs [27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (Saved (s.sp - 304#64) s ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion ((s.sp - 304#64) + 224#64) 80 ∗ F) post := by
  have hcode := fors32_hasCode
  rw [memRegion_split' (b := ((s.sp - 304#64) + 224#64)) (N := 80) (n := 8) (k := 72)
      (b' := ((s.sp - 304#64) + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 304#64) + 232#64)) (N := 72) (n := 8) (k := 64)
      (b' := ((s.sp - 304#64) + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 304#64) + 240#64)) (N := 64) (n := 8) (k := 56)
      (b' := ((s.sp - 304#64) + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 304#64) + 248#64)) (N := 56) (n := 8) (k := 48)
      (b' := ((s.sp - 304#64) + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 304#64) + 256#64)) (N := 48) (n := 8) (k := 40)
      (b' := ((s.sp - 304#64) + 264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 304#64) + 264#64)) (N := 40) (n := 8) (k := 32)
      (b' := ((s.sp - 304#64) + 272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 304#64) + 272#64)) (N := 32) (n := 8) (k := 24)
      (b' := ((s.sp - 304#64) + 280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 304#64) + 280#64)) (N := 24) (n := 8) (k := 16)
      (b' := ((s.sp - 304#64) + 288#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s.sp - 304#64) + 288#64)) (N := 16) (n := 8) (k := 8)
      (b' := ((s.sp - 304#64) + 296#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z296 => ?_
  refine SepWP.exists_elim fun z288 => ?_
  refine SepWP.exists_elim fun z280 => ?_
  refine SepWP.exists_elim fun z272 => ?_
  refine SepWP.exists_elim fun z264 => ?_
  refine SepWP.exists_elim fun z256 => ?_
  refine SepWP.exists_elim fun z248 => ?_
  refine SepWP.exists_elim fun z240 => ?_
  refine SepWP.exists_elim fun z232 => ?_
  refine SepWP.exists_elim fun z224 => ?_
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · unfold Saved
    frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simp only [wp_norm];exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simpa only [Info.Reg,wp_norm] using r
  · refine ⟨fun j hj => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

theorem stepSize (sp : BitVec 64) (z : Nat) (hz : z+1 < 32) (h : 7 ≤ z) :
    stackFrameAt sp (size (z+1)) =
      memRegion (sp - 304#64) 224 ∗ memRegion ((sp - 304#64) + 224#64) 80 ∗
      stackFrameAt (sp - 304#64) (size z) := by
  have e : size (z+1) = 304 + size z := by unfold size;omega
  rw [e,stackFrameAt_split sp 304 (size z) (by unfold size;omega)]
  rw [stackFrameAt_eq_memRegion sp 304 (by decide)]
  rw [memRegion_split' (b := sp - 304#64) (N := 304) (n := 224) (k := 80)
    (b' := (sp - 304#64) + 224#64) rfl rfl (by decide), sepConj_assoc]

end Harness.Sha2.Fors32

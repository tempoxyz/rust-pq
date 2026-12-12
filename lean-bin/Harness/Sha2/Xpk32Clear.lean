import Harness.Sha2.Xpk32Code
import Harness.Sha2.Xpk32Math
import Harness.Sha2.Kg32Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk32Space
import Harness.Sha2.Sha512FromFin
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Sha512FromBase
import Harness.Sha2.Sha512CompressOk
import Harness.Shake.Xmss24Chain
import Harness.Sha2.Xpk32Marshal
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

theorem clearOdd (hms : MemsetOk) (s : State) (q : BitVec 64) (j r extra : Nat) (h i : BitVec 32) (w0 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227650#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (curr : Carry s q j r extra h i w0)
    (next : ∀ t : State, t.pc = 0x227664#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Carry t q j r extra h i w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 423#64) ↦ₛ List.replicate 39 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 423#64) 39 ∗ F) post := by
  have hcode := xpk32_hasCode
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29⟩ := curr
  wp_sym_steps 5
  refine call_memset hms _ (s.sp + 423#64) 0#8 39 (by decide) F 0x227664#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts cs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, cv⟩ := cs
  simp only [wp_norm] at ts cv c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29
  exact next t tp tr ta ts cv ⟨c19.trans d19, c20.trans d20, c21.trans d21, c22.trans d22, c23.trans d23, c24.trans d24, c25.trans d25, c26.trans d26, c27.trans d27, c28.trans d28, c29.trans d29⟩

theorem clearEven (hms : MemsetOk) (s : State) (q : BitVec 64) (j r extra : Nat) (h i : BitVec 32) (w0 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227858#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (curr : Carry s q j r extra h i w0)
    (next : ∀ t : State, t.pc = 0x22786c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Carry t q j r extra h i w0 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 423#64) ↦ₛ List.replicate 39 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 423#64) 39 ∗ F) post := by
  have hcode := xpk32_hasCode
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29⟩ := curr
  wp_sym_steps 5
  refine call_memset hms _ (s.sp + 423#64) 0#8 39 (by decide) F 0x22786c#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts cs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, cv⟩ := cs
  simp only [wp_norm] at ts cv c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29
  exact next t tp tr ta ts cv ⟨c19.trans d19, c20.trans d20, c21.trans d21, c22.trans d22, c23.trans d23, c24.trans d24, c25.trans d25, c26.trans d26, c27.trans d27, c28.trans d28, c29.trans d29⟩

theorem join_even (s : State) (q : BitVec 64) (j r extra : Nat) (h i : BitVec 32) (w0 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227970#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (curr : Carry s q j r extra h i w0)
    (next : ∀ t : State, t.pc = 0x227768#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s → Carry t q j r extra h i w0 → SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := xpk32_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := curr
  wp_sym_steps 1
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> assumption

end Harness.Sha2.Xpk32

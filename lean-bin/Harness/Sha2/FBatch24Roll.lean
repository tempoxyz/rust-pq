import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch24Wide
import Harness.Sha2.FBatch24Rounds
import Harness.Sha2.Sha256FromRem
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24
arm64_proof_prelude

namespace Reduce

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem loadIv (s : State) (d : Info) (m j : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222d40#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Work s d j)
    (next : ∀ t : State, t.pc = 0x222d68#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Finish t d m j → RoundState t (iv d) → t.readReg64 (.gpr 9#5) = 0#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Spilled s.sp d ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Spilled s.sp d ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post := by
  have hcode := fBatch24_hasCode
  obtain ⟨x29, x25, x23, x27, x19⟩ := r
  simp only [Spilled] at next ⊢
  wp_sym_steps 10
  refine C512.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> assumption
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> assumption
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem roll (s : State) (d : Info) (m j : Nat) (wl : List (BitVec 64)) (hw : wl.length = 80)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222d40#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Work s d j)
    (next : ∀ t : State, t.pc = 0x222df4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Finish t d m j → RoundState t (rounds wl (iv d) 80) →
      t.readReg64 (.gpr 14#5) = (rounds wl (iv d) 80).2.1 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Spilled s.sp d ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((s.sp + 12512#64) ↦ₛ enc64 wl) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Spilled s.sp d ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((s.sp + 12512#64) ↦ₛ enc64 wl) ∗ F) post := by
  refine C512.pre_eq ?_ (loadIv s d m j
    ((0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ ((s.sp + 12512#64) ↦ₛ enc64 wl) ∗ F) target post hpc hrun hal r ?_)
  · try frame_perm
  intro u up ur ua us fu ru uc cu
  refine C512.pre_eq ?_ (roundLoop (s.sp + 12512#64) wl hw (iv d) 80 0 u
    (Spilled s.sp d ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) target post rfl (by decide) up ur ua fu.1 ?_ uc ru ?_)
  · rw [cells_enc64];simp only [Nat.mul_zero,BitVec.add_zero];try frame_perm
  · rw [← us];exact fu.2.1
  intro t tp tr ta ts rt tb _ ct
  refine C512.pre_eq ?_ (next t tp tr ta (ts.trans us) ?_ rt tb (ct.2.2.trans cu))
  · rw [cells_enc64];simp only [Nat.mul_zero,BitVec.add_zero];try frame_perm
  · obtain ⟨u29, u25, u23, u27, u19, u28, u2, u3⟩ := fu
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ct.2.1];exact u29
    · rw [(ct.1 25#5 (by decide)),ts];exact u25
    · rw [(ct.1 23#5 (by decide)),ts];exact u23
    · rw [(ct.1 27#5 (by decide))];exact u27
    · rw [(ct.1 19#5 (by decide))];exact u19
    · rw [(ct.1 28#5 (by decide))];exact u28
    · rw [(ct.1 2#5 (by decide))];exact u2
    · rw [(ct.1 3#5 (by decide))];exact u3

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem cpSchedule (s : State) (d : Info) (hmc : MemcpyOk) (j : Nat) (wl : List (BitVec 64)) (hw : wl.length = 80)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222d28#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Work s d j)
    (next : ∀ t : State, t.pc = 0x222d40#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Work t d j → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 12512#64) ↦ₛ enc64 wl) ∗
       ((s.sp + 13152#64) ↦ₛ enc64 wl) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 12512#64) 640 ∗
       ((s.sp + 13152#64) ↦ₛ enc64 wl) ∗ F) post := by
  have hcode := fBatch24_hasCode
  wp_sym_steps 6
  refine SF256.call_memcpy_n hmc _ (s.sp + 12512#64) (s.sp + 13152#64) (enc64 wl) 640 (by rw [enc64_length,hw])
    (by decide) F 0x222d40#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  have te : t.sp = s.sp := by simp only [wp_norm,ts]
  obtain ⟨x29, x25, x23, x27, x19⟩ := r
  refine next t tp tr ta te ⟨?_, ?_, ?_, ?_, ?_⟩ ?_
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.2.2.2.1,x29]
  · simp only [wp_norm,ct.2.2.2.2.2.2.1,x25,te]
  · simp only [wp_norm,ct.2.2.2.2.1,x23,te]
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.2.1,x27]
  · simp only [wp_norm,ct.1,x19]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

end Reduce

end Harness.Sha2.FBatch24

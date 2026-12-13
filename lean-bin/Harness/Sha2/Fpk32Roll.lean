import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Wide
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk32Wide
import Harness.Sha2.Sha512FromPro
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem loadIv (s : State) (d : Args) (out : BitVec 64) (i : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2254c8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Work s out)
    (next : ∀ t : State, t.pc = 0x2254f8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Finish t d i out → RoundState t (iv d) → t.readReg64 (.gpr 10#5) = 0#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗ F) post := by
  have hcode := fpk32_hasCode
  obtain ⟨x20, x22, x26, x29⟩ := r
  simp only [Spilled] at next ⊢
  wp_sym_steps 12
  refine C512.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> assumption
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem roll (s : State) (d : Args) (out : BitVec 64) (i : Nat) (wl : List (BitVec 64))
    (hw : wl.length = 80)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2254c8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Work s out)
    (next : ∀ t : State, t.pc = 0x225584#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Finish t d i out → RoundState t (rounds wl (iv d) 80) →
      t.readReg64 (.gpr 13#5) = (rounds wl (iv d) 80).2.1 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((s.sp + 3888#64) ↦ₛ enc64 wl) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((s.sp + 3888#64) ↦ₛ enc64 wl) ∗ F) post := by
  refine C512.pre_eq ?_ (loadIv s d out i ((0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((s.sp + 3888#64) ↦ₛ enc64 wl) ∗
       F)
    target post hpc hrun hal r ?_)
  · try frame_perm
  intro u up ur ua us fu ru uc cu
  refine C512.pre_eq ?_ (roundLoop (s.sp + 3888#64) wl hw (iv d) 80 0 u
    (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       F) target post rfl (by decide) up ur ua fu.1 ?_ uc ru ?_)
  · rw [cells_enc64];simp only [Nat.mul_zero,BitVec.add_zero];try frame_perm
  · rw [← us];exact fu.2.1
  intro t tp tr ta ts rt tb _ ct
  refine C512.pre_eq ?_ (next t tp tr ta (ts.trans us) ?_ rt tb (ct.2.2.trans cu))
  · rw [cells_enc64];simp only [Nat.mul_zero,BitVec.add_zero];try frame_perm
  · obtain ⟨u20, u22, u26, u29, u28, u19, u2, u3, u4, u5⟩ := fu
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(ct.1 20#5 (by decide))];exact u20
    · rw [(ct.1 22#5 (by decide)),ts];exact u22
    · rw [(ct.1 26#5 (by decide)),ts];exact u26
    · rw [ct.2.1];exact u29
    · rw [(ct.1 28#5 (by decide))];exact u28
    · rw [(ct.1 19#5 (by decide))];exact u19
    · rw [(ct.1 2#5 (by decide))];exact u2
    · rw [(ct.1 3#5 (by decide))];exact u3
    · rw [(ct.1 4#5 (by decide))];exact u4
    · rw [(ct.1 5#5 (by decide))];exact u5

set_option maxHeartbeats 16000000 in
theorem cpSchedule (s : State) (hmc : MemcpyOk) (out : BitVec 64) (wl : List (BitVec 64))
    (hw : wl.length = 80)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2254b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Work s out)
    (next : ∀ t : State, t.pc = 0x2254c8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Work t out → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 3888#64) ↦ₛ enc64 wl) ∗
       ((s.sp + 4528#64) ↦ₛ enc64 wl) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 3888#64) 640 ∗
       ((s.sp + 4528#64) ↦ₛ enc64 wl) ∗ F) post := by
  have hcode := fpk32_hasCode
  wp_sym_steps 5
  refine SF.call_memcpy_n hmc _ (s.sp + 3888#64) (s.sp + 4528#64) (enc64 wl) 640 (by rw [enc64_length,hw])
    (by decide) F 0x2254c8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  have te : t.sp = s.sp := by simp only [wp_norm,ts]
  obtain ⟨x20, x22, x26, x29⟩ := r
  refine next t tp tr ta te ⟨?_, ?_, ?_, ?_⟩ ?_
  · simp only [wp_norm,ct.2.1,x20]
  · simp only [wp_norm,ct.2.2.2.1,x22,te]
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.1,x26,te]
  · simp only [wp_norm,ct.2.2.2.2.2.2.2.2.2.2.1,x29]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

end Harness.Sha2.Fpk32

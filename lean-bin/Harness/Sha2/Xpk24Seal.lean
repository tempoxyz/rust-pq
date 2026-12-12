import Harness.Sha2.Xpk24Code
import Harness.Sha2.Xpk24Math
import Harness.Sha2.Kg24Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk24Space
import Harness.Sha2.Sha512FromFin
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Sha512FromBase
import Harness.Sha2.Sha512CompressOk
import Harness.Shake.Xmss24Chain
import Harness.Sha2.Xpk24Marshal
import Harness.Sha2.Xpk24Form
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

theorem seal_block (s : State) (q seed : BitVec 64) (j r extra : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2206a8#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (cursor : Cursor s q j r extra)
    (next : ∀ t : State, t.pc = 0x220dcc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x2206d4#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 4592#64) →
      t.readReg64 (.gpr 1#5) = seed →
      t.readReg64 (.gpr 2#5) = (s.sp + 304#64) →
      t.readReg64 (.gpr 3#5) = 128#64 →
      t.readReg64 (.gpr 4#5) = 0#64 →
      Cursor t q j r extra →
      SepWP Harness.Text.textProg target t
      (((s.sp + 32#64) ↦₆₄ seed) ∗
       ((s.sp + 374#64) ↦₈ 128#8) ∗
       ((s.sp + 430#64) ↦₁₆ 0x3006#16) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄ seed) ∗
       memRegion (s.sp + 374#64) 1 ∗
       memRegion (s.sp + 430#64) 2 ∗ F) post := by
  have hcode := xpk24_hasCode
  obtain ⟨x19, x22, x24, x25⟩ := cursor
  simp only [memRegion_one,memRegion_two,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun zz => ?_
  refine SepWP.exists_elim fun z => ?_
  wp_sym_steps 11
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> assumption

theorem compress_pair (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (q seed : BitVec 64) (j r extra : Nat) (pk ac l rr : List (BitVec 8))
    (ha : ac.length = 22) (hl : l.length = 24) (hr : rr.length = 24) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2206a8#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (cursor : Cursor s q j r extra)
    (next : ∀ t : State, t.pc = 0x2206d4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Cursor t q j r extra →
      SepWP Harness.Text.textProg target t
      (((s.sp + 32#64) ↦₆₄ seed) ∗
       memRegion (s.sp + 304#64) 128 ∗
       ((s.sp + 4592#64) ↦ₛ C512.enc64 (Spec.SHA512.compress (seedSt512 pk) (pairBlk ac l rr))) ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄ seed) ∗
       memRegion (s.sp + 374#64) 1 ∗
       memRegion (s.sp + 430#64) 2 ∗
       ((s.sp + 304#64) ↦ₛ ac) ∗
       ((s.sp + 326#64) ↦ₛ l) ∗
       ((s.sp + 350#64) ↦ₛ rr) ∗
       ((s.sp + 375#64) ↦ₛ List.replicate 55 0#8) ∗
       memRegion (s.sp + 4592#64) 64 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗ F) post := by
  have len := pairBlk_length ac l rr ha hl hr
  refine seal_block s q seed j r extra _ target post hpc hrun hal cursor ?_
  intro t tp tr ta ts tv tl t0 t1 t2 t3 t4 tc
  refine Harness.Sha2.Sched.pre_eq ?_ (SF.call_c512 (C512.c512_ok hms hmc) t (s.sp + 4592#64) seed (s.sp + 304#64)
    (seedSt512 pk) (pairBlk ac l rr) 0 (by omega) (by omega) (seedSt512_length pk)
    (((s.sp + 32#64) ↦₆₄ seed) ∗ F) 0x2206d4#64 target post tp tr ta tl t0 t1 t2 (by rw [len];exact t3) t4 ?_)
  · rw [ts,packed _ _ _ _ ha hl hr];frame_perm
  intro u upc ur ua us cs
  have uc := keep_cursor tc cs
  have uv := (KeepRegsV.of_calleeSaved (rs := []) (by simp) cs).2.2
  rw [ts] at us ⊢
  rw [List.drop_zero,List.take_of_length_le (by omega : (pairBlk ac l rr).length ≤ 128)]
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.weaken_pre (sepConj_mono_left
    (Q := ((s.sp + 32#64) ↦₆₄ seed) ∗ ((s.sp + 4592#64) ↦ₛ C512.enc64 (Spec.SHA512.compress (seedSt512 pk) (pairBlk ac l rr))) ∗ (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗ F)
    (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 304#64)) len)) ?_)
  · frame_perm
  refine Harness.Sha2.Sched.pre_eq ?_ (next u upc ur ua us (uv.trans tv) uc)
  frame_perm

end Harness.Sha2.Xpk24

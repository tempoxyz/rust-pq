import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16Epi
import Harness.Sha2.FBatch16Enter
import Harness.Sha2.FBatch16Tier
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

theorem allocation (sp : BitVec 64) :
    stackFrameAt sp 12416 =
      stackFrameAt sp 96 ∗
       memRegion (sp - 11600#64) 11504 ∗
       stackFrameAt (sp - 11600#64) 816 := by
  rw [stackFrameAt_split sp 11600 816 (by decide),
    stackFrameAt_split sp 96 11504 (by decide),
    stackFrameAt_eq_memRegion _ 11504 (by decide),
    show sp - 96#64 - 11504#64 = sp - 11600#64 by bv_omega,sepConj_assoc]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem writeRoot (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bd28#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x21bd3c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((out ↦ₛ node d z i) ∗
       memRegion s.sp 9456 ∗
       memRegion (s.sp + 9456#64) 2048 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 16 ∗
       memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 16#64) 9440 ∗
       Tier s.sp d z i 1 ∗ F) post := by
  have hcode := fBatch16_hasCode
  rw [rootTier]
  wp_sym_steps 5
  refine Harness.Sha2.Sched.pre_eq ?_ (SF256.call_memcpy_n hmc _ out (s.sp + 9456#64)
    (node d z i) 16 (node_len ..) (by decide)
    (memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 16#64) 9440 ∗
       memRegion (s.sp + 9472#64) 2032 ∗ F) 0x21bd3c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  refine SepWP.weaken_pre ?_ (next t tp tr ta (by simpa only [wp_norm] using ts)
    (by simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2))
  rw [memRegion_split' (b := s.sp) (N := 9456) (n := 8) (k := 9448)
      (b' := (s.sp + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 8#64)) (N := 9448) (n := 8) (k := 9440)
      (b' := (s.sp + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 9456#64)) (N := 2048) (n := 16) (k := 2032)
      (b' := (s.sp + 9472#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 8#64) out) ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length
    (a := (s.sp + 9456#64)) (node_len d z i)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.FBatch16

import Harness.Keep
import Harness.Sha2.Xpk32Code
import Harness.Sha2.Xpk32Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Sha2.Xpk32Fields
import Harness.Sha2.Xpk32Pad
import Harness.Sha2.SkBlocks32Body
import Harness.Sha2.Xpk32Pack
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.ThashVals16 Harness.Sha2.SkBlocks32
arm64_proof_prelude

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem makeBlock (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (sigp : BitVec 64)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (sig : List (BitVec 8)) (hs : 2144 ≤ sig.length) (hL : sig.length < 2^32) (k : Nat) (hk : k < 67)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2274bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Regs s sigp sig.length tree kp k)
    (next : ∀ (t : State), t.pc = (if k+1 = 67 then 0x2275ac#64 else 0x2274bc#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp sig.length tree kp (k+1) →
      SepWP Harness.Text.textProg target t
      (Slots s.sp sig.length layer tree kp ∗
       ((sigp + BitVec.ofNat 64 (32 * k)) ↦ₛ chunk sig k) ∗
       ((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) ↦ₛ sigBlock layer tree kp sig k) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Slots s.sp sig.length layer tree kp ∗
       ((sigp + BitVec.ofNat 64 (32 * k)) ↦ₛ chunk sig k) ∗
       ((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) ↦ₛ List.replicate 64 0#8) ∗ F) post := by
  have hx := chunk_length sig hs k hk
  refine Harness.Sha2.Sched.pre_eq ?_ (fields_bytes s sigp sig.length layer tree kp k hk hs hL
    ((((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 22#64) ↦ₛ List.replicate 32 0#8) ∗ ((sigp + BitVec.ofNat 64 (32 * k)) ↦ₛ chunk sig k) ∗ (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 54#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 55#64) ↦ₛ List.replicate 7 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 63#64) ↦₈ 0#8) ∗ F)
    target post hpc hrun hal r ?_)
  · rw [rep64_split, blk_split _ _ _ _ rfl (by simp) (by simp),show List.replicate 22 0#8 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] from rfl]
    frame_perm
  intro t tp tr ta ts tv tl t0 t1 t2 tc
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.weaken_pre (sepConj_mono_left
    (pointsToBytes_entails_memRegion ((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 22#64) (List.replicate 32 0#8)))
    (call_memcpy32 hmc t ((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 22#64) (sigp + BitVec.ofNat 64 (32 * k)) (chunk sig k) hx
      (Slots s.sp sig.length layer tree kp ∗ ((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) ↦ₛ adc layer tree 0#32 kp (BitVec.ofNat 32 k) 0#32) ∗ (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 54#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 55#64) ↦ₛ List.replicate 7 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 63#64) ↦₈ 0#8) ∗ F)
      0x227568#64 target post tp tr ta tl t0 t1 t2 ?_))
  · frame_perm
  intro u up ur ua us cs _
  have uv := (KeepRegsV.of_calleeSaved (rs := []) (by simp) cs).2.2
  have rc := copy_more tc cs us
  rw [ts] at us
  refine Harness.Sha2.Sched.pre_eq ?_ (pad_bytes hms u sigp sig.length tree kp k hk
    (Slots s.sp sig.length layer tree kp ∗ ((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) ↦ₛ adc layer tree 0#32 kp (BitVec.ofNat 32 k) 0#32) ∗ (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 22#64) ↦ₛ chunk sig k) ∗ ((sigp + BitVec.ofNat 64 (32 * k)) ↦ₛ chunk sig k) ∗ F)
    target post up ur ua rc ?_)
  · rw [us]; frame_perm
  intro v vp vr va vs vv rs
  rw [us] at vs ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next v vp vr va vs (vv.trans (uv.trans tv)) rs)
  unfold sigBlock shortBlk
  rw [blk_split _ _ _ _ (adc_length ..) hx (by simp)]
  frame_perm

theorem body (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (sigp : BitVec 64)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (sig : List (BitVec 8)) (hs : 2144 ≤ sig.length) (hL : sig.length < 2^32) (k : Nat) (hk : k < 67)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2274bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Regs s sigp sig.length tree kp k)
    (next : ∀ (t : State), t.pc = (if k+1 = 67 then 0x2275ac#64 else 0x2274bc#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp sig.length tree kp (k+1) →
      SepWP Harness.Text.textProg target t
      (Slots s.sp sig.length layer tree kp ∗
       (sigp ↦ₛ sig) ∗
       ((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) ↦ₛ sigBlock layer tree kp sig k) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Slots s.sp sig.length layer tree kp ∗
       (sigp ↦ₛ sig) ∗
       ((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) ↦ₛ List.replicate 64 0#8) ∗ F) post := by
  have split := pointsToBytes_focus sigp sig (32*k) 32 (by omega)
  rw [show ProofLib.ByteSlice.slice sig (32*k) 32 = chunk sig k from rfl] at split
  refine Harness.Sha2.Sched.pre_eq ?_ (makeBlock hmc hms s sigp layer tree kp sig hs hL k hk
    ((sigp ↦ₛ sig.take (32*k)) ∗
       ((sigp + BitVec.ofNat 64 (32*k+32)) ↦ₛ sig.drop (32*k+32)) ∗ F) target post hpc hrun hal r ?_)
  · rw [split];frame_perm
  intro v vp vr va vs vv rs
  refine Harness.Sha2.Sched.pre_eq ?_ (next v vp vr va vs vv rs)
  rw [split];frame_perm

end Harness.Sha2.Xpk32

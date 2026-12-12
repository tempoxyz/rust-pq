import Harness.Sha2.Xpk32Body
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs
arm64_proof_prelude

/-- Prefix of complete F blocks; the as-yet untouched suffix is all zero. -/
theorem loop (hmc : MemcpyOk) (hms : MemsetOk) (sigp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig : List (BitVec 8)) (hs : 2144 ≤ sig.length) (hL : sig.length < 2^32) (left : Nat) :
    ∀ (k : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    k + left = 67 →
    s.pc = (if k = 67 then 0x2275ac#64 else 0x2274bc#64) →
    s.status = .Running → s.spAligned = true → Regs s sigp sig.length tree kp k →
    (∀ (t : State), t.pc = 0x2275ac#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp sig.length tree kp 67 →
      SepWP Harness.Text.textProg target t
      (Slots s.sp sig.length layer tree kp ∗
       (sigp ↦ₛ sig) ∗
       ((s.sp + 336#64) ↦ₛ sigBlocks layer tree kp sig 67) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (Slots s.sp sig.length layer tree kp ∗
       (sigp ↦ₛ sig) ∗
       ((s.sp + 336#64) ↦ₛ sigBlocks layer tree kp sig k) ∗
       ((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) ↦ₛ List.replicate (64*(67-k)) 0#8) ∗ F) post := by
  induction left with
  | zero =>
    intro k s F target post hl hp hr ha r next
    rw [Nat.add_zero] at hl
    subst k
    simp only [ite_true] at hp
    simp only [Nat.sub_self,Nat.mul_zero,List.replicate_zero,pointsToBytes_nil,emp_sepConj]
    exact next s hp hr ha rfl rfl r
  | succ left ih =>
    intro k s F target post hl hp hr ha r next
    have hk : k < 67 := by omega
    rw [ite_eq_right (by omega : k ≠ 67)] at hp
    have more : 64 * (67 - k) = 64 + 64 * (67 - (k+1)) := by omega
    have add : (s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + BitVec.ofNat 64 64 = (s.sp + 336#64 + BitVec.ofNat 64 (64 * (k+1))) := by
      rw [BitVec.add_assoc (s.sp + 336#64), ← BitVec.ofNat_add]; congr 2
    rw [more,pointsToBytes_replicate_split,add]
    refine Harness.Sha2.Sched.pre_eq ?_ (body hmc hms s sigp layer tree kp sig hs hL k hk
      (((s.sp + 336#64) ↦ₛ sigBlocks layer tree kp sig k) ∗ ((s.sp + 336#64 + BitVec.ofNat 64 (64 * (k+1))) ↦ₛ List.replicate (64*(67-(k+1))) 0#8) ∗ F) target post hp hr ha r ?_)
    · frame_perm
    intro u up ur ua us uv ru
    refine Harness.Sha2.Sched.pre_eq ?_ (ih (k+1) u F target post (by omega) up ur ua ru ?_)
    · rw [us]
      have combine : ((s.sp + 336#64) ↦ₛ sigBlocks layer tree kp sig (k+1)) =
          (((s.sp + 336#64) ↦ₛ sigBlocks layer tree kp sig k) ∗ ((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) ↦ₛ sigBlock layer tree kp sig k)) := by
        have bl := blocks_len layer tree kp sig hs k (by omega)
        unfold sigBlocks at bl ⊢
        rw [List.range_succ,List.flatMap_append,pointsToBytes_append,bl]
        simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [combine] <;> ac_rfl
    · rw [us]
      intro t tp tr ta ts tv rt
      exact next t tp tr ta ts (tv.trans uv) rt

theorem fill (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (sigp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig : List (BitVec 8)) (hs : 2144 ≤ sig.length) (hL : sig.length < 2^32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2274bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Regs s sigp sig.length tree kp 0)
    (next : ∀ (t : State), t.pc = 0x2275ac#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp sig.length tree kp 67 →
      SepWP Harness.Text.textProg target t
      (Slots s.sp sig.length layer tree kp ∗
       (sigp ↦ₛ sig) ∗
       ((s.sp + 336#64) ↦ₛ sigBlocks layer tree kp sig 67) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Slots s.sp sig.length layer tree kp ∗
       (sigp ↦ₛ sig) ∗
       ((s.sp + 336#64) ↦ₛ List.replicate 4288 0#8) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (loop hmc hms sigp layer tree kp sig hs hL 67 0 s F target post
    rfl hpc hrun hal r next)
  simp only [sigBlocks,List.range_zero,List.flatMap_nil,pointsToBytes_nil,emp_sepConj,
    Nat.mul_zero,BitVec.add_zero,Nat.sub_zero,Nat.reduceMul]

end Harness.Sha2.Xpk32

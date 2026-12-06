/-
`xmss_pk_from_sig::<24>`'s frame: the climb's registers (`0x22b2f4`), the copy of the root to `out`
(`0x22b464`), the epilogue (`0x22b474`).
-/
import Harness.Shake.Xpk24Climb
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps

namespace Harness.Shake.Xpk24

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- `0x22b2f4`: `h' = 0` skips the climb; otherwise its registers — the count `h'`, height 1,
`TREE`'s type word, the path offset 1224 and the pair output `sp + 392`. -/
theorem xinit (s : State) (hp : Nat) (hhp : hp < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b2f4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = (if hp = 0 then 0x22b464#64 else 0x22b41c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      (hp ≠ 0 → s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 hp ∧
        s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (0 + 1) ∧ s'.readReg64 (.gpr 19#5) = 2#64 ∧
        s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (1224 + 24 * 0) ∧
        s'.readReg64 (.gpr 28#5) = s.sp + 392#64 ∧ s'.readReg64 (.gpr 23#5) = 0#64) →
      KeepRegsV [20#5, 21#5, 24#5, 26#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ Xmss16.TreeTyp ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ Xmss16.TreeTyp ∗ F) post := by
  have hcode := xpk24_hasCode
  simp only [Xmss16.TreeTyp] at hnext ⊢
  have hz : (BitVec.zeroExtend 64 (BitVec.ofNat 32 hp) == 0#64) = decide (hp = 0) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; subst h; rfl
  by_cases h0 : hp = 0
  · subst h0
    wp_sym_steps 2
    refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
      (fun h => absurd rfl h) ?_
    refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
  · wp_sym_steps 2
    try rw [hz]
    try simp only [h0, decide_false, Bool.false_eq_true, ite_false]
    wp_sym_steps 8
    refine hnext _ (by simp [wp_norm, h0]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
      (fun _ => ⟨?_, by simp [wp_norm], by simp [wp_norm], by simp [wp_norm], by simp [wp_norm],
        by simp [wp_norm]⟩) ?_
    · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp; omega
    refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

/-- The epilogue: close the frame, restore, return. -/
theorem pepi (s : State) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b474#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 928#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Xmss16.Saved (s.sp + 928#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Xmss16.Saved (s.sp + 928#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := xpk24_hasCode
  have hS : Xmss16.Saved (s.sp + 928#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 =
      (((s.sp + 832#64) ↦₆₄ x29) ∗ ((s.sp + 840#64) ↦₆₄ x30) ∗ ((s.sp + 848#64) ↦₆₄ x28) ∗ ((s.sp + 856#64) ↦₆₄ x27) ∗ ((s.sp + 864#64) ↦₆₄ x26) ∗ ((s.sp + 872#64) ↦₆₄ x25) ∗ ((s.sp + 880#64) ↦₆₄ x24) ∗ ((s.sp + 888#64) ↦₆₄ x23) ∗ ((s.sp + 896#64) ↦₆₄ x22) ∗ ((s.sp + 904#64) ↦₆₄ x21) ∗ ((s.sp + 912#64) ↦₆₄ x20) ∗ ((s.sp + 920#64) ↦₆₄ x19)) := by
    simp only [Xmss16.Saved, sepConj_assoc]
    rw [show s.sp + 928#64 - 96#64 = s.sp + 832#64 from by bv_omega, show s.sp + 928#64 - 88#64 = s.sp + 840#64 from by bv_omega, show s.sp + 928#64 - 80#64 = s.sp + 848#64 from by bv_omega, show s.sp + 928#64 - 72#64 = s.sp + 856#64 from by bv_omega, show s.sp + 928#64 - 64#64 = s.sp + 864#64 from by bv_omega, show s.sp + 928#64 - 56#64 = s.sp + 872#64 from by bv_omega, show s.sp + 928#64 - 48#64 = s.sp + 880#64 from by bv_omega, show s.sp + 928#64 - 40#64 = s.sp + 888#64 from by bv_omega, show s.sp + 928#64 - 32#64 = s.sp + 896#64 from by bv_omega, show s.sp + 928#64 - 24#64 = s.sp + 904#64 from by bv_omega, show s.sp + 928#64 - 16#64 = s.sp + 912#64 from by bv_omega, show s.sp + 928#64 - 8#64 = s.sp + 920#64 from by bv_omega]
  rw [hS]
  wp_sym_steps 8
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hS]; try ac_rfl
  all_goals simp [wp_norm, hrun]


set_option maxHeartbeats 16000000 in
/-- `0x22b464`: the root copied to `out = [sp + 16]`, then the epilogue. -/
theorem xexit (hmc : MemcpyOk) (s : State) (out : BitVec 64) (node : List (BitVec 8))
    (hnode : node.length = 24) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b464#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 928#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Xmss16.Saved (s.sp + 928#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        ((out ↦ₛ node) ∗ ((s.sp + 336#64) ↦ₛ node) ∗ ((s.sp + 16#64) ↦₆₄ out) ∗ F))) :
    SepWP Harness.Text.textProg x30 s
      (memRegion out 24 ∗ ((s.sp + 336#64) ↦ₛ node) ∗ ((s.sp + 16#64) ↦₆₄ out) ∗
       Xmss16.Saved (s.sp + 928#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := xpk24_hasCode
  wp_sym_steps 4
  rw [← hnode]
  refine call_memcpy hmc _ out (s.sp + 336#64) node (by omega)
    (((s.sp + 16#64) ↦₆₄ out) ∗ Xmss16.Saved (s.sp + 928#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)
    0x22b474#64 x30 post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hnode]) ?_
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← hspf]
  refine sepWP_of_pre_eq ?_ (pepi sf x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
    ((out ↦ₛ node) ∗ ((sf.sp + 336#64) ↦ₛ node) ∗ ((sf.sp + 16#64) ↦₆₄ out) ∗ F) post hpcf hrunf half ?_)
  · ac_rfl
  intro s' hpc' hrun' hsp' e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 ev
  rw [hspf] at hsp' ⊢
  exact hnext s' hpc' hrun' hsp' e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 (ev.trans cv)

end Harness.Shake.Xpk24

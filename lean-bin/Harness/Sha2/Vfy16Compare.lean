import Harness.Sha2.Vfy16Code
import Harness.Shake.Vfy16Init
import Harness.Shake.VfyMemcmp
import Harness.Shake.Vfy16Cmp
import Harness.Perm
import Harness.Sha2.SchedLoop
import Harness.Keep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs
arm64_proof_prelude

def RootBuf (sp : BitVec 64) (root : List (BitVec 8)) : SepProp :=
  ((sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (root[15]! ++ root[14]!)) ∗
       ((sp + 32#64) ↦₆₄ BitVec.zeroExtend 64 (root[9]! ++ root[8]!)) ∗
       ((sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 (root[11]! ++ root[10]!)) ∗
       ((sp + 48#64) ↦₃₂ BitVec.zeroExtend 32 (root[5]! ++ root[4]!)) ∗
       ((sp + 52#64) ↦₃₂ BitVec.zeroExtend 32 (root[7]! ++ root[6]!)) ∗
       ((sp + 56#64) ↦₆₄ BitVec.zeroExtend 64 (root[1]! ++ root[0]!)) ∗
       ((sp + 64#64) ↦₆₄ BitVec.zeroExtend 64 (root[3]! ++ root[2]!)) ∗
       ((sp + 76#64) ↦₃₂ BitVec.zeroExtend 32 (root[13]! ++ root[12]!))

open Harness.Shake.Vfy16 (rootw cmp_eq)
abbrev KM : List (BitVec 5) :=
  [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 32000000 in
/-- `0x233840`: the root, reassembled from its spilled halfwords, against the node at
`sp + 0x90`; `x0 = 1` exactly when they are equal. -/
theorem vcmp (s : State) (node : List (BitVec 8)) (hnode : node.length = 16)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233840#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x233574#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 0#5) =
        (if node = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] then 1#64
          else 0#64) →
      KeepRegsV KM s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 32#64) ↦₆₄ BitVec.zeroExtend 64 (c9 ++ c8)) ∗
         ((s.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 (c11 ++ c10)) ∗
         ((s.sp + 48#64) ↦₃₂ BitVec.zeroExtend 32 (c5 ++ c4)) ∗
         ((s.sp + 52#64) ↦₃₂ BitVec.zeroExtend 32 (c7 ++ c6)) ∗
         ((s.sp + 56#64) ↦₆₄ BitVec.zeroExtend 64 (c1 ++ c0)) ∗
         ((s.sp + 64#64) ↦₆₄ BitVec.zeroExtend 64 (c3 ++ c2)) ∗
         ((s.sp + 76#64) ↦₃₂ BitVec.zeroExtend 32 (c13 ++ c12)) ∗
         ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (c15 ++ c14)) ∗
         ((s.sp + 288#64) ↦ₛ node) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄ BitVec.zeroExtend 64 (c9 ++ c8)) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 (c11 ++ c10)) ∗
       ((s.sp + 48#64) ↦₃₂ BitVec.zeroExtend 32 (c5 ++ c4)) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.zeroExtend 32 (c7 ++ c6)) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.zeroExtend 64 (c1 ++ c0)) ∗
       ((s.sp + 64#64) ↦₆₄ BitVec.zeroExtend 64 (c3 ++ c2)) ∗
       ((s.sp + 76#64) ↦₃₂ BitVec.zeroExtend 32 (c13 ++ c12)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 (c15 ++ c14)) ∗
       ((s.sp + 288#64) ↦ₛ node) ∗ F) post := by
  have hcode := vfy16_hasCode
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩ :=
    Shake.Climb16.len16 node hnode
  rw [Shake.Climb16.split16 (s.sp + 288#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    show s.sp + 288#64 + 8#64 = s.sp + 296#64 from by bv_omega]
  wp_sym_steps 16
  rw [rootw c0 c1 c2 c3 c4 c5 c6 c7, rootw c8 c9 c10 c11 c12 c13 c14 c15]
  rw [cmp_eq]
  refine Harness.Sha2.Sched.pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) ?_)
  · rw [Shake.Climb16.split16 (s.sp + 288#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
      show s.sp + 288#64 + 8#64 = s.sp + 296#64 from by bv_omega]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KM, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

theorem compareRoot (_hmc : MemcmpOk) (s : State) (node root : List (BitVec 8))
    (hnode : node.length = 16) (hroot : root.length = 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233840#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x233574#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = (if node = root then 1#64 else 0#64) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 288#64) ↦ₛ node) ∗
       RootBuf s.sp root ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 288#64) ↦ₛ node) ∗
       RootBuf s.sp root ∗ F) post := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, rfl⟩ := Shake.Climb16.len16 root hroot
  refine Harness.Sha2.Sched.pre_eq ?_ (vcmp s node hnode c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    F target post hpc hrun hal ?_)
  · unfold RootBuf
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    frame_perm
  intro t tp tr ta ts h0 ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts h0 ct.2.2)
  unfold RootBuf
  simp only [List.getElem!_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  frame_perm

end Harness.Sha2.Vfy16

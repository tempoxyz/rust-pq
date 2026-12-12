/-
sk_blocks::<32> (0x22620c): the 67 type-byte stores (0x22681c..0x226940), the copy to out and the
epilogue (0x226940..0x226964).
-/
import Harness.Sha2.SkBlocks32Tail
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SkBlocks32
open Harness.Sha2.Kg32 Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

/-- The type byte of each of the 67 blocks at S + 112. -/
def By (S : BitVec 64) (v : BitVec 8) : SepProp :=
  ((S + 137#64) ↦₈ v) ∗
  ((S + 201#64) ↦₈ v) ∗
  ((S + 265#64) ↦₈ v) ∗
  ((S + 329#64) ↦₈ v) ∗
  ((S + 393#64) ↦₈ v) ∗
  ((S + 457#64) ↦₈ v) ∗
  ((S + 521#64) ↦₈ v) ∗
  ((S + 585#64) ↦₈ v) ∗
  ((S + 649#64) ↦₈ v) ∗
  ((S + 713#64) ↦₈ v) ∗
  ((S + 777#64) ↦₈ v) ∗
  ((S + 841#64) ↦₈ v) ∗
  ((S + 905#64) ↦₈ v) ∗
  ((S + 969#64) ↦₈ v) ∗
  ((S + 1033#64) ↦₈ v) ∗
  ((S + 1097#64) ↦₈ v) ∗
  ((S + 1161#64) ↦₈ v) ∗
  ((S + 1225#64) ↦₈ v) ∗
  ((S + 1289#64) ↦₈ v) ∗
  ((S + 1353#64) ↦₈ v) ∗
  ((S + 1417#64) ↦₈ v) ∗
  ((S + 1481#64) ↦₈ v) ∗
  ((S + 1545#64) ↦₈ v) ∗
  ((S + 1609#64) ↦₈ v) ∗
  ((S + 1673#64) ↦₈ v) ∗
  ((S + 1737#64) ↦₈ v) ∗
  ((S + 1801#64) ↦₈ v) ∗
  ((S + 1865#64) ↦₈ v) ∗
  ((S + 1929#64) ↦₈ v) ∗
  ((S + 1993#64) ↦₈ v) ∗
  ((S + 2057#64) ↦₈ v) ∗
  ((S + 2121#64) ↦₈ v) ∗
  ((S + 2185#64) ↦₈ v) ∗
  ((S + 2249#64) ↦₈ v) ∗
  ((S + 2313#64) ↦₈ v) ∗
  ((S + 2377#64) ↦₈ v) ∗
  ((S + 2441#64) ↦₈ v) ∗
  ((S + 2505#64) ↦₈ v) ∗
  ((S + 2569#64) ↦₈ v) ∗
  ((S + 2633#64) ↦₈ v) ∗
  ((S + 2697#64) ↦₈ v) ∗
  ((S + 2761#64) ↦₈ v) ∗
  ((S + 2825#64) ↦₈ v) ∗
  ((S + 2889#64) ↦₈ v) ∗
  ((S + 2953#64) ↦₈ v) ∗
  ((S + 3017#64) ↦₈ v) ∗
  ((S + 3081#64) ↦₈ v) ∗
  ((S + 3145#64) ↦₈ v) ∗
  ((S + 3209#64) ↦₈ v) ∗
  ((S + 3273#64) ↦₈ v) ∗
  ((S + 3337#64) ↦₈ v) ∗
  ((S + 3401#64) ↦₈ v) ∗
  ((S + 3465#64) ↦₈ v) ∗
  ((S + 3529#64) ↦₈ v) ∗
  ((S + 3593#64) ↦₈ v) ∗
  ((S + 3657#64) ↦₈ v) ∗
  ((S + 3721#64) ↦₈ v) ∗
  ((S + 3785#64) ↦₈ v) ∗
  ((S + 3849#64) ↦₈ v) ∗
  ((S + 3913#64) ↦₈ v) ∗
  ((S + 3977#64) ↦₈ v) ∗
  ((S + 4041#64) ↦₈ v) ∗
  ((S + 4105#64) ↦₈ v) ∗
  ((S + 4169#64) ↦₈ v) ∗
  ((S + 4233#64) ↦₈ v) ∗
  ((S + 4297#64) ↦₈ v) ∗
  ((S + 4361#64) ↦₈ v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem tailB1 (s : State) (S : BitVec 64) (hsp : s.sp = S) (a out : BitVec 64) (t v : BitVec 8) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22681c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x226940#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S → s'.readReg64 (.gpr 0#5) = out → s'.readReg64 (.gpr 1#5) = S + 128#64 →
      s'.readReg64 (.gpr 2#5) = 4288#64 → KeepRegs KR s s' →
      SepWP Harness.Text.textProg target s'
        (((S + 24#64) ↦₆₄ a) ∗ ((S + 32#64) ↦₆₄ (S + 128#64 + 4096#64)) ∗ ((S + 40#64) ↦₆₄ out) ∗ ((a + 12#64) ↦₈ t) ∗ By S t ∗ F)
        post) :
    SepWP Harness.Text.textProg target s
      (((S + 24#64) ↦₆₄ a) ∗ ((S + 32#64) ↦₆₄ (S + 128#64 + 4096#64)) ∗ ((S + 40#64) ↦₆₄ out) ∗ ((a + 12#64) ↦₈ t) ∗ By S v ∗ F)
      post := by
  subst hsp
  have hcode := skb_hasCode
  simp only [By, sepConj_assoc]
  wp_sym_steps 73
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [By, sepConj_assoc, wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KR, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

/-- The twelve saved-register cells at the top of the 4512-byte frame. -/
def SvT (S v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64) : SepProp :=
  ((S + 4416#64) ↦₆₄ v29) ∗ ((S + 4424#64) ↦₆₄ v30) ∗ ((S + 4432#64) ↦₆₄ v28) ∗
  ((S + 4440#64) ↦₆₄ v27) ∗ ((S + 4448#64) ↦₆₄ v26) ∗ ((S + 4456#64) ↦₆₄ v25) ∗
  ((S + 4464#64) ↦₆₄ v24) ∗ ((S + 4472#64) ↦₆₄ v23) ∗ ((S + 4480#64) ↦₆₄ v22) ∗
  ((S + 4488#64) ↦₆₄ v21) ∗ ((S + 4496#64) ↦₆₄ v20) ∗ ((S + 4504#64) ↦₆₄ v19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem tailB2 (hmc : MemcpyOk) (s : State) (S : BitVec 64) (hsp : s.sp = S) (out : BitVec 64) (bs : List (BitVec 8))
    (hbs : bs.length = 4288)
    (v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x226940#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = out) (hx1 : s.readReg64 (.gpr 1#5) = S + 128#64)
    (hx2 : s.readReg64 (.gpr 2#5) = 4288#64)
    (hnext : ∀ s' : State, s'.pc = v30 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S + 4512#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 →
      s'.readReg64 (.gpr 25#5) = v25 → s'.readReg64 (.gpr 26#5) = v26 →
      s'.readReg64 (.gpr 27#5) = v27 → s'.readReg64 (.gpr 28#5) = v28 →
      s'.readReg64 .fp = v29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        ((out ↦ₛ bs) ∗ ((S + 128#64) ↦ₛ bs) ∗
          SvT S v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 4288 ∗ ((S + 128#64) ↦ₛ bs) ∗
        SvT S v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 ∗ F) post := by
  subst hsp
  have hcode := skb_hasCode
  wp_sym_steps 1
  rw [show (4288 : Nat) = bs.length from hbs.symm]
  refine call_memcpy hmc _ out (s.sp + 128#64) bs (by rw [hbs]; decide) _ 0x226944#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm, hx0]
  · simp [wp_norm, hx1]
  · simp [wp_norm, hx2, hbs]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1 _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs1
  simp only [wp_norm] at hsp1 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [SvT, sepConj_assoc]
  wp_sym_steps 9
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [SvT, sepConj_assoc, wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun1]
  · unfold State.spAligned at *; simp [wp_norm]
    simpa using hal
  · simp [wp_norm]
  all_goals simp [wp_norm, cv]

end Harness.Sha2.SkBlocks32

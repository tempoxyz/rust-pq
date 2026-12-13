import Harness.Sha2.PrfMsg24Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg24Math
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg24
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem half (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) :
    (0x124465a#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]) =
      (0x124465a#64 ↦₁₆ (b1 ++ b0)) ∗
       (0x124465c#64 ↦₁₆ (b3 ++ b2)) ∗
       (0x124465e#64 ↦₁₆ (b5 ++ b4)) ∗
       (0x1244660#64 ↦₁₆ (b7 ++ b6)) ∗
       (0x1244662#64 ↦₁₆ (b9 ++ b8)) ∗
       (0x1244664#64 ↦₁₆ (b11 ++ b10)) ∗
       (0x1244666#64 ↦₁₆ (b13 ++ b12)) ∗
       (0x1244668#64 ↦₁₆ (b15 ++ b14)) ∗
       (0x124466a#64 ↦₁₆ (b17 ++ b16)) ∗
       (0x124466c#64 ↦₁₆ (b19 ++ b18)) ∗
       (0x124466e#64 ↦₁₆ (b21 ++ b20)) ∗
       (0x1244670#64 ↦₁₆ (b23 ++ b22)) := by
  simp only [← pointsToBytes2_eq_pointsTo16, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
    BitVec.reduceAdd, sepConj_assoc]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8000 in
theorem loadPad (s : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (v0 v8 v64 v72 v80 v192 v200 v208 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21d2d8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x220dcc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21d39c#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 320#64) →
      t.readReg64 (.gpr 1#5) = 0x2002b0#64 →
      t.readReg64 (.gpr 2#5) = (s.sp + 64#64) →
      t.readReg64 (.gpr 3#5) = 128#64 →
      t.readReg64 (.gpr 4#5) = 0#64 →
      t.readReg64 (.gpr 22#5) = 0x2002b0#64 →
      t.readReg64 (.gpr 23#5) = 128#64 →
      KeepRegsV [19#5, 20#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5] s t →
      ∀ w0 w8 w64 w72 w80 w192 w200 w208 : BitVec 64,
      unpack64 w64 = [(b0 ^^^ 0x36#8), (b1 ^^^ 0x36#8), (b2 ^^^ 0x36#8), (b3 ^^^ 0x36#8), (b4 ^^^ 0x36#8), (b5 ^^^ 0x36#8), (b6 ^^^ 0x36#8), (b7 ^^^ 0x36#8)] →
      unpack64 w72 = [(b8 ^^^ 0x36#8), (b9 ^^^ 0x36#8), (b10 ^^^ 0x36#8), (b11 ^^^ 0x36#8), (b12 ^^^ 0x36#8), (b13 ^^^ 0x36#8), (b14 ^^^ 0x36#8), (b15 ^^^ 0x36#8)] →
      unpack64 w80 = [(b16 ^^^ 0x36#8), (b17 ^^^ 0x36#8), (b18 ^^^ 0x36#8), (b19 ^^^ 0x36#8), (b20 ^^^ 0x36#8), (b21 ^^^ 0x36#8), (b22 ^^^ 0x36#8), (b23 ^^^ 0x36#8)] →
      unpack64 w192 = [(b0 ^^^ 0x5c#8), (b1 ^^^ 0x5c#8), (b2 ^^^ 0x5c#8), (b3 ^^^ 0x5c#8), (b4 ^^^ 0x5c#8), (b5 ^^^ 0x5c#8), (b6 ^^^ 0x5c#8), (b7 ^^^ 0x5c#8)] →
      unpack64 w200 = [(b8 ^^^ 0x5c#8), (b9 ^^^ 0x5c#8), (b10 ^^^ 0x5c#8), (b11 ^^^ 0x5c#8), (b12 ^^^ 0x5c#8), (b13 ^^^ 0x5c#8), (b14 ^^^ 0x5c#8), (b15 ^^^ 0x5c#8)] →
      unpack64 w208 = [(b16 ^^^ 0x5c#8), (b17 ^^^ 0x5c#8), (b18 ^^^ 0x5c#8), (b19 ^^^ 0x5c#8), (b20 ^^^ 0x5c#8), (b21 ^^^ 0x5c#8), (b22 ^^^ 0x5c#8), (b23 ^^^ 0x5c#8)] →
      SepWP Harness.Text.textProg target t
      ((0x124465a#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]) ∗
       (s.sp ↦₆₄ w0) ∗
       ((s.sp + 8#64) ↦₆₄ w8) ∗
       ((s.sp + 64#64) ↦₆₄ w64) ∗
       ((s.sp + 72#64) ↦₆₄ w72) ∗
       ((s.sp + 80#64) ↦₆₄ w80) ∗
       ((s.sp + 192#64) ↦₆₄ w192) ∗
       ((s.sp + 200#64) ↦₆₄ w200) ∗
       ((s.sp + 208#64) ↦₆₄ w208) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((0x124465a#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]) ∗
       (s.sp ↦₆₄ v0) ∗
       ((s.sp + 8#64) ↦₆₄ v8) ∗
       ((s.sp + 64#64) ↦₆₄ v64) ∗
       ((s.sp + 72#64) ↦₆₄ v72) ∗
       ((s.sp + 80#64) ↦₆₄ v80) ∗
       ((s.sp + 192#64) ↦₆₄ v192) ∗
       ((s.sp + 200#64) ↦₆₄ v200) ∗
       ((s.sp + 208#64) ↦₆₄ v208) ∗ F) post := by
  have hcode := prfMsg24_hasCode
  rw [half] at next ⊢
  simp only [sepConj_assoc] at next ⊢
  wp_sym_steps 49
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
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
  · simp [wp_norm]
  refine ⟨fun r h => ?_,trivial,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  all_goals try rfl
  all_goals
    simp only [unpack64,List.cons.injEq,and_true]
    repeat' apply And.intro
    all_goals bv_slice

end Harness.Sha2.PrfMsg24

import Harness.Sha2.PrfMsg32Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg32Math
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem half (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    (0x1244662#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) =
      (0x1244662#64 ↦₁₆ (b1 ++ b0)) ∗
       (0x1244664#64 ↦₁₆ (b3 ++ b2)) ∗
       (0x1244666#64 ↦₁₆ (b5 ++ b4)) ∗
       (0x1244668#64 ↦₁₆ (b7 ++ b6)) ∗
       (0x124466a#64 ↦₁₆ (b9 ++ b8)) ∗
       (0x124466c#64 ↦₁₆ (b11 ++ b10)) ∗
       (0x124466e#64 ↦₁₆ (b13 ++ b12)) ∗
       (0x1244670#64 ↦₁₆ (b15 ++ b14)) ∗
       (0x1244672#64 ↦₁₆ (b17 ++ b16)) ∗
       (0x1244674#64 ↦₁₆ (b19 ++ b18)) ∗
       (0x1244676#64 ↦₁₆ (b21 ++ b20)) ∗
       (0x1244678#64 ↦₁₆ (b23 ++ b22)) ∗
       (0x124467a#64 ↦₁₆ (b25 ++ b24)) ∗
       (0x124467c#64 ↦₁₆ (b27 ++ b26)) ∗
       (0x124467e#64 ↦₁₆ (b29 ++ b28)) ∗
       (0x1244680#64 ↦₁₆ (b31 ++ b30)) := by
  simp only [← pointsToBytes2_eq_pointsTo16, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
    BitVec.reduceAdd, sepConj_assoc]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8000 in
theorem loadPad (s : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) (v0 v8 v16 v24 v96 v104 v112 v120 v128 v136 v144 v152 v160 v168 v176 v184 v192 v200 v208 v216 v224 v232 v240 v248 v256 v264 v272 v280 v288 v296 v304 v312 v320 v328 v336 v344 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223eec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x220dcc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x223fdc#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 352#64) →
      t.readReg64 (.gpr 1#5) = 0x2002b0#64 →
      t.readReg64 (.gpr 2#5) = (s.sp + 96#64) →
      t.readReg64 (.gpr 3#5) = 128#64 →
      t.readReg64 (.gpr 4#5) = 0#64 →
      t.readReg64 (.gpr 22#5) = 0x2002b0#64 →
      t.readReg64 (.gpr 23#5) = 128#64 →
      KeepRegsV [19#5, 20#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5] s t →
      ∀ w0 w8 w16 w24 w96 w104 w112 w120 w128 w136 w144 w152 w160 w168 w176 w184 w192 w200 w208 w216 w224 w232 w240 w248 w256 w264 w272 w280 w288 w296 w304 w312 w320 w328 w336 w344 : BitVec 64,
      unpack64 w96 = [(b0 ^^^ 0x36#8), (b1 ^^^ 0x36#8), (b2 ^^^ 0x36#8), (b3 ^^^ 0x36#8), (b4 ^^^ 0x36#8), (b5 ^^^ 0x36#8), (b6 ^^^ 0x36#8), (b7 ^^^ 0x36#8)] →
      unpack64 w104 = [(b8 ^^^ 0x36#8), (b9 ^^^ 0x36#8), (b10 ^^^ 0x36#8), (b11 ^^^ 0x36#8), (b12 ^^^ 0x36#8), (b13 ^^^ 0x36#8), (b14 ^^^ 0x36#8), (b15 ^^^ 0x36#8)] →
      unpack64 w112 = [(b16 ^^^ 0x36#8), (b17 ^^^ 0x36#8), (b18 ^^^ 0x36#8), (b19 ^^^ 0x36#8), (b20 ^^^ 0x36#8), (b21 ^^^ 0x36#8), (b22 ^^^ 0x36#8), (b23 ^^^ 0x36#8)] →
      unpack64 w120 = [(b24 ^^^ 0x36#8), (b25 ^^^ 0x36#8), (b26 ^^^ 0x36#8), (b27 ^^^ 0x36#8), (b28 ^^^ 0x36#8), (b29 ^^^ 0x36#8), (b30 ^^^ 0x36#8), (b31 ^^^ 0x36#8)] →
      unpack64 w128 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8] →
      unpack64 w136 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8] →
      unpack64 w144 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8] →
      unpack64 w152 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8] →
      unpack64 w160 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8] →
      unpack64 w168 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8] →
      unpack64 w176 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8] →
      unpack64 w184 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8] →
      unpack64 w192 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8] →
      unpack64 w200 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8] →
      unpack64 w208 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8] →
      unpack64 w216 = [0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8, 0x36#8] →
      unpack64 w224 = [(b0 ^^^ 0x5c#8), (b1 ^^^ 0x5c#8), (b2 ^^^ 0x5c#8), (b3 ^^^ 0x5c#8), (b4 ^^^ 0x5c#8), (b5 ^^^ 0x5c#8), (b6 ^^^ 0x5c#8), (b7 ^^^ 0x5c#8)] →
      unpack64 w232 = [(b8 ^^^ 0x5c#8), (b9 ^^^ 0x5c#8), (b10 ^^^ 0x5c#8), (b11 ^^^ 0x5c#8), (b12 ^^^ 0x5c#8), (b13 ^^^ 0x5c#8), (b14 ^^^ 0x5c#8), (b15 ^^^ 0x5c#8)] →
      unpack64 w240 = [(b16 ^^^ 0x5c#8), (b17 ^^^ 0x5c#8), (b18 ^^^ 0x5c#8), (b19 ^^^ 0x5c#8), (b20 ^^^ 0x5c#8), (b21 ^^^ 0x5c#8), (b22 ^^^ 0x5c#8), (b23 ^^^ 0x5c#8)] →
      unpack64 w248 = [(b24 ^^^ 0x5c#8), (b25 ^^^ 0x5c#8), (b26 ^^^ 0x5c#8), (b27 ^^^ 0x5c#8), (b28 ^^^ 0x5c#8), (b29 ^^^ 0x5c#8), (b30 ^^^ 0x5c#8), (b31 ^^^ 0x5c#8)] →
      unpack64 w256 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8] →
      unpack64 w264 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8] →
      unpack64 w272 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8] →
      unpack64 w280 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8] →
      unpack64 w288 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8] →
      unpack64 w296 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8] →
      unpack64 w304 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8] →
      unpack64 w312 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8] →
      unpack64 w320 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8] →
      unpack64 w328 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8] →
      unpack64 w336 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8] →
      unpack64 w344 = [0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8, 0x5c#8] →
      SepWP Harness.Text.textProg target t
      ((0x1244662#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗
       (s.sp ↦₆₄ w0) ∗
       ((s.sp + 8#64) ↦₆₄ w8) ∗
       ((s.sp + 16#64) ↦₆₄ w16) ∗
       ((s.sp + 24#64) ↦₆₄ w24) ∗
       ((s.sp + 96#64) ↦₆₄ w96) ∗
       ((s.sp + 104#64) ↦₆₄ w104) ∗
       ((s.sp + 112#64) ↦₆₄ w112) ∗
       ((s.sp + 120#64) ↦₆₄ w120) ∗
       ((s.sp + 128#64) ↦₆₄ w128) ∗
       ((s.sp + 136#64) ↦₆₄ w136) ∗
       ((s.sp + 144#64) ↦₆₄ w144) ∗
       ((s.sp + 152#64) ↦₆₄ w152) ∗
       ((s.sp + 160#64) ↦₆₄ w160) ∗
       ((s.sp + 168#64) ↦₆₄ w168) ∗
       ((s.sp + 176#64) ↦₆₄ w176) ∗
       ((s.sp + 184#64) ↦₆₄ w184) ∗
       ((s.sp + 192#64) ↦₆₄ w192) ∗
       ((s.sp + 200#64) ↦₆₄ w200) ∗
       ((s.sp + 208#64) ↦₆₄ w208) ∗
       ((s.sp + 216#64) ↦₆₄ w216) ∗
       ((s.sp + 224#64) ↦₆₄ w224) ∗
       ((s.sp + 232#64) ↦₆₄ w232) ∗
       ((s.sp + 240#64) ↦₆₄ w240) ∗
       ((s.sp + 248#64) ↦₆₄ w248) ∗
       ((s.sp + 256#64) ↦₆₄ w256) ∗
       ((s.sp + 264#64) ↦₆₄ w264) ∗
       ((s.sp + 272#64) ↦₆₄ w272) ∗
       ((s.sp + 280#64) ↦₆₄ w280) ∗
       ((s.sp + 288#64) ↦₆₄ w288) ∗
       ((s.sp + 296#64) ↦₆₄ w296) ∗
       ((s.sp + 304#64) ↦₆₄ w304) ∗
       ((s.sp + 312#64) ↦₆₄ w312) ∗
       ((s.sp + 320#64) ↦₆₄ w320) ∗
       ((s.sp + 328#64) ↦₆₄ w328) ∗
       ((s.sp + 336#64) ↦₆₄ w336) ∗
       ((s.sp + 344#64) ↦₆₄ w344) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((0x1244662#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗
       (s.sp ↦₆₄ v0) ∗
       ((s.sp + 8#64) ↦₆₄ v8) ∗
       ((s.sp + 16#64) ↦₆₄ v16) ∗
       ((s.sp + 24#64) ↦₆₄ v24) ∗
       ((s.sp + 96#64) ↦₆₄ v96) ∗
       ((s.sp + 104#64) ↦₆₄ v104) ∗
       ((s.sp + 112#64) ↦₆₄ v112) ∗
       ((s.sp + 120#64) ↦₆₄ v120) ∗
       ((s.sp + 128#64) ↦₆₄ v128) ∗
       ((s.sp + 136#64) ↦₆₄ v136) ∗
       ((s.sp + 144#64) ↦₆₄ v144) ∗
       ((s.sp + 152#64) ↦₆₄ v152) ∗
       ((s.sp + 160#64) ↦₆₄ v160) ∗
       ((s.sp + 168#64) ↦₆₄ v168) ∗
       ((s.sp + 176#64) ↦₆₄ v176) ∗
       ((s.sp + 184#64) ↦₆₄ v184) ∗
       ((s.sp + 192#64) ↦₆₄ v192) ∗
       ((s.sp + 200#64) ↦₆₄ v200) ∗
       ((s.sp + 208#64) ↦₆₄ v208) ∗
       ((s.sp + 216#64) ↦₆₄ v216) ∗
       ((s.sp + 224#64) ↦₆₄ v224) ∗
       ((s.sp + 232#64) ↦₆₄ v232) ∗
       ((s.sp + 240#64) ↦₆₄ v240) ∗
       ((s.sp + 248#64) ↦₆₄ v248) ∗
       ((s.sp + 256#64) ↦₆₄ v256) ∗
       ((s.sp + 264#64) ↦₆₄ v264) ∗
       ((s.sp + 272#64) ↦₆₄ v272) ∗
       ((s.sp + 280#64) ↦₆₄ v280) ∗
       ((s.sp + 288#64) ↦₆₄ v288) ∗
       ((s.sp + 296#64) ↦₆₄ v296) ∗
       ((s.sp + 304#64) ↦₆₄ v304) ∗
       ((s.sp + 312#64) ↦₆₄ v312) ∗
       ((s.sp + 320#64) ↦₆₄ v320) ∗
       ((s.sp + 328#64) ↦₆₄ v328) ∗
       ((s.sp + 336#64) ↦₆₄ v336) ∗
       ((s.sp + 344#64) ↦₆₄ v344) ∗ F) post := by
  have hcode := prfMsg32_hasCode
  rw [half] at next ⊢
  simp only [sepConj_assoc] at next ⊢
  wp_sym_steps 60
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

end Harness.Sha2.PrfMsg32

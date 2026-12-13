import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16Load
import Harness.Sha2.HMsg16Rounds
import Harness.Sha2.ThashVals16NeonA
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

private theorem isolate0 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)).extractLsb' 0 32 = (b3 ++ b2 ++ b1 ++ b0) := by bv_slice

private theorem isolate4 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)).extractLsb' 32 32 = (b7 ++ b6 ++ b5 ++ b4) := by bv_slice

private theorem isolate8 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)).extractLsb' 64 32 = (b11 ++ b10 ++ b9 ++ b8) := by bv_slice

private theorem isolate12 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)).extractLsb' 96 32 = (b15 ++ b14 ++ b13 ++ b12) := by bv_slice

private theorem four (a b c d : BitVec 8) :
    ((d ++ c ++ b ++ a) &&& 255#32) <<< 24 |||
      (((d ++ c ++ b ++ a) >>> 8) &&& 255#32) <<< 16 |||
      (((d ++ c ++ b ++ a) >>> 16) &&& 255#32) <<< 8 |||
      (((d ++ c ++ b ++ a) >>> 24) &&& 255#32) = a ++ b ++ c ++ d := by bv_slice
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 10000 in
theorem swap (s : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) (v176 v184 v192 v200 v208 v216 v224 v232 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2156f4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (vq : s.readVReg128 0#5 = (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0))
    (next : ∀ t : State, t.pc = 0x215704#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      KeepRegsV [0#5, 1#5, 2#5, 3#5, 4#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 5#5, 20#5, 22#5] s t →
      ∀ w176 w184 w192 w200 w208 w216 w224 w232 : BitVec 64,
      w176 = ((b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3)) →
      w184 = ((b12 ++ b13 ++ b14 ++ b15) ++ (b8 ++ b9 ++ b10 ++ b11)) →
      w192 = ((54#8 ++ 54#8 ++ 54#8 ++ 54#8) ++ (54#8 ++ 54#8 ++ 54#8 ++ 54#8)) →
      w200 = ((54#8 ++ 54#8 ++ 54#8 ++ 54#8) ++ (54#8 ++ 54#8 ++ 54#8 ++ 54#8)) →
      w208 = ((54#8 ++ 54#8 ++ 54#8 ++ 54#8) ++ (54#8 ++ 54#8 ++ 54#8 ++ 54#8)) →
      w216 = ((54#8 ++ 54#8 ++ 54#8 ++ 54#8) ++ (54#8 ++ 54#8 ++ 54#8 ++ 54#8)) →
      w224 = ((54#8 ++ 54#8 ++ 54#8 ++ 54#8) ++ (54#8 ++ 54#8 ++ 54#8 ++ 54#8)) →
      w232 = ((54#8 ++ 54#8 ++ 54#8 ++ 54#8) ++ (54#8 ++ 54#8 ++ 54#8 ++ 54#8)) →
      SepWP Harness.Text.textProg target t
      (((s.sp + 176#64) ↦₆₄ w176) ∗
       ((s.sp + 184#64) ↦₆₄ w184) ∗
       ((s.sp + 192#64) ↦₆₄ w192) ∗
       ((s.sp + 200#64) ↦₆₄ w200) ∗
       ((s.sp + 208#64) ↦₆₄ w208) ∗
       ((s.sp + 216#64) ↦₆₄ w216) ∗
       ((s.sp + 224#64) ↦₆₄ w224) ∗
       ((s.sp + 232#64) ↦₆₄ w232) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 176#64) ↦₆₄ v176) ∗
       ((s.sp + 184#64) ↦₆₄ v184) ∗
       ((s.sp + 192#64) ↦₆₄ v192) ∗
       ((s.sp + 200#64) ↦₆₄ v200) ∗
       ((s.sp + 208#64) ↦₆₄ v208) ∗
       ((s.sp + 216#64) ↦₆₄ v216) ∗
       ((s.sp + 224#64) ↦₆₄ v224) ∗
       ((s.sp + 232#64) ↦₆₄ v232) ∗ F) post := by
  have hcode := prfMsg16_hasCode
  wp_sym_steps 4
  refine next _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  refine ⟨fun r h => ?_,trivial,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  all_goals try rfl
  all_goals try simp only [wp_norm]
  all_goals
    clear next hcode hrun hpc hal
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp only [List.forIn_cons, List.forIn_nil, pure_bind, bind_pure, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
    try simp only [show ∀ n (v : BitVec n), (pure v : Id (BitVec n)) = v from fun _ _ => rfl]
    try simp only [BitVec.shiftLeft_zero,BitVec.ushiftRight_zero,BitVec.zero_or]
    have t0 : BitVec.extractLsb' (n := 128) 0 32 ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) = (b3 ++ b2 ++ b1 ++ b0) := isolate0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    have t4 : BitVec.extractLsb' (n := 128) 32 32 ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) = (b7 ++ b6 ++ b5 ++ b4) := isolate4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    have t8 : BitVec.extractLsb' (n := 128) 64 32 ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) = (b11 ++ b10 ++ b9 ++ b8) := isolate8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    have tc : BitVec.extractLsb' (n := 128) 96 32 ((b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) = (b15 ++ b14 ++ b13 ++ b12) := isolate12 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    simp only [t0,t4,t8,tc,four]
    clear t0 t4 t8 tc vq
    bv_slice

end Harness.Sha2.PrfMsg16

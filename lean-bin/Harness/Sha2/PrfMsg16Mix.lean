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

def mixCols (a b c d : BitVec 128) : BitVec 128 :=
    ((c &&& 4294967295#128) <<< 16 &&& 4294967295#128 &&& 4294967295#128 |||
     ((c >>> 32 &&& 4294967295#128) <<< 24 &&& 4294967295#128 &&& 4294967295#128) <<< 32 |||
     ((c >>> 64 &&& 4294967295#128) <<< 16 &&& 4294967295#128 &&& 4294967295#128) <<< 64 |||
     ((c >>> 96 &&& 4294967295#128) <<< 24 &&& 4294967295#128 &&& 4294967295#128) <<< 96) |||
    ((b &&& 4294967295#128) <<< 24 &&& 4294967295#128 &&& 4294967295#128 |||
     ((b >>> 32 &&& 4294967295#128) <<< 16 &&& 4294967295#128 &&& 4294967295#128) <<< 32 |||
     ((b >>> 64 &&& 4294967295#128) <<< 24 &&& 4294967295#128 &&& 4294967295#128) <<< 64 |||
     ((b >>> 96 &&& 4294967295#128) <<< 16 &&& 4294967295#128 &&& 4294967295#128) <<< 96) |||
    (((a &&& 4294967295#128) <<< 8 &&& 4294967295#128 |||
     ((a >>> 32 &&& 4294967295#128) <<< 8 &&& 4294967295#128) <<< 32 |||
     ((a >>> 64 &&& 4294967295#128) <<< 8 &&& 4294967295#128) <<< 64 |||
     ((a >>> 96 &&& 4294967295#128) <<< 8 &&& 4294967295#128) <<< 96) ||| d)

set_option maxHeartbeats 12000000 in
theorem laneMix (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    mixCols ((BitVec.setWidth 32 b13) ++ (BitVec.setWidth 32 b9) ++ (BitVec.setWidth 32 b5) ++ (BitVec.setWidth 32 b1)) ((BitVec.setWidth 32 b14) ++ (BitVec.setWidth 32 b11) ++ (BitVec.setWidth 32 b6) ++ (BitVec.setWidth 32 b3)) ((BitVec.setWidth 32 b15) ++ (BitVec.setWidth 32 b10) ++ (BitVec.setWidth 32 b7) ++ (BitVec.setWidth 32 b2)) ((BitVec.setWidth 32 b12) ++ (BitVec.setWidth 32 b8) ++ (BitVec.setWidth 32 b4) ++ (BitVec.setWidth 32 b0)) =
    (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) ++ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) := by
  unfold mixCols
  bv_slice
set_option maxHeartbeats 24000000 in
theorem mix (s : State) (a b c d : BitVec 128)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2156dc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (q0 : s.readVReg128 0#5 = a)
    (q1 : s.readVReg128 1#5 = b)
    (q2 : s.readVReg128 2#5 = c)
    (q3 : s.readVReg128 3#5 = d)
    (q5 : s.readVReg128 5#5 = 0x18000000100000001800000010#128)
    (q6 : s.readVReg128 6#5 = 0x10000000180000001000000018#128)
    (next : ∀ t : State, t.pc = 0x2156f4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      KeepRegsV [0#5, 1#5, 2#5, 3#5, 4#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 5#5, 20#5, 22#5] s t →
      t.readVReg128 0#5 = mixCols a b c d →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := prfMsg16_hasCode
  wp_sym_steps 6
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  refine ⟨fun r h => ?_,trivial,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  simp (config := { decide := true }) only [ThashVals16.rv_w, ThashVals16.rv_pc, ite_true, ite_false, q0]
  try simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
  try     simp only [List.forIn_cons, List.forIn_nil, pure_bind, bind_pure, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  try     try simp only [show ∀ n (v : BitVec n), (pure v : Id (BitVec n)) = v from fun _ _ => rfl]
  try     try simp only [BitVec.shiftLeft_zero,BitVec.ushiftRight_zero,BitVec.zero_or]
  rfl

end Harness.Sha2.PrfMsg16

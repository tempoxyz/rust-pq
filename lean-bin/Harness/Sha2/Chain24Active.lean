import Harness.Sha2.Chain24Header
import Harness.Sha2.Chain24Step
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain24
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

open Harness.Sha2.Chain16

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 16000 in
/-- Nonempty range: the remaining block bytes are reversed by word and
parked on the stack for the whole inner loop. -/
theorem active (s : State) (a iv : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 _b20 _b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8)
    (ts u92 u156 : BitVec 32) (u96 u104 u112 u120 u24 u32 u160 u168 u176 u184 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21fcd4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx16 : s.readReg64 (.gpr 16#5) = a)
    (hx7 : s.readReg64 (.gpr 7#5) = iv)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 ts)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.setWidth 64 (0#16 ++ b23 ++ b22))
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.setWidth 64 (b31 ++ b30 ++ b29 ++ b28))
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.setWidth 64 (b35 ++ b34 ++ b33 ++ b32))
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (b27 ++ b26 ++ b25 ++ b24))
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.setWidth 64 (b39 ++ b38 ++ b37 ++ b36))
    (hx0 : s.readReg64 (.gpr 0#5) = BitVec.setWidth 64 (b43 ++ b42 ++ b41 ++ b40))
    (hx17 : s.readReg64 (.gpr 17#5) = BitVec.setWidth 64 (b47 ++ b46 ++ b45 ++ b44))
    (next : ∀ sf : State, sf.pc = 0x21fe38#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 (.gpr 6#5) = BitVec.setWidth 64 ts →
      sf.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (0#16 ++ b23 ++ b22) →
      sf.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (b27 ++ b26 ++ b25 ++ b24) →
      sf.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (b31 ++ b30 ++ b29 ++ b28) →
      sf.readReg64 (.gpr 4#5) = BitVec.setWidth 64 (b39 ++ b38 ++ b37 ++ b36) →
      sf.readReg64 (.gpr 0#5) = BitVec.setWidth 64 (b43 ++ b42 ++ b41 ++ b40) →
      sf.readReg64 (.gpr 17#5) = BitVec.setWidth 64 (b47 ++ b46 ++ b45 ++ b44) →
       KeepRegsV [20#5, 23#5, 24#5] s sf →
      SepWP Harness.Text.textProg target sf
        ((a ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗
       ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗
       ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗
       ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗
       ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗
       ((a + 15#64) ↦₈ b15) ∗
       ((a + 48#64) ↦₈ b48) ∗ ((a + 49#64) ↦₈ b49) ∗ ((a + 50#64) ↦₈ b50) ∗
       ((a + 51#64) ↦₈ b51) ∗ ((a + 52#64) ↦₈ b52) ∗ ((a + 53#64) ↦₈ b53) ∗
       ((a + 54#64) ↦₈ b54) ∗ ((a + 55#64) ↦₈ b55) ∗ ((a + 56#64) ↦₈ b56) ∗
       ((a + 57#64) ↦₈ b57) ∗ ((a + 58#64) ↦₈ b58) ∗ ((a + 59#64) ↦₈ b59) ∗
       ((a + 60#64) ↦₈ b60) ∗ ((a + 61#64) ↦₈ b61) ∗ ((a + 62#64) ↦₈ b62) ∗
       ((a + 63#64) ↦₈ b63) ∗
       ((s.sp + 144#64) ↦₃₂ (b19 ++ b18 ++ b17 ++ b16)) ∗
       ((s.sp + 156#64) ↦₃₂ (b35 ++ b34 ++ b33 ++ b32)) ∗
       ((s.sp + 24#64) ↦₆₄ a) ∗
       ((s.sp + 32#64) ↦₆₄ iv) ∗
       ((s.sp + 160#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 168#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ((s.sp + 176#64) ↦₆₄ (b55 ++ b54 ++ b53 ++ b52 ++ b51 ++ b50 ++ b49 ++ b48)) ∗
       ((s.sp + 184#64) ↦₆₄ (b63 ++ b62 ++ b61 ++ b60 ++ b59 ++ b58 ++ b57 ++ b56)) ∗
       ((s.sp + 92#64) ↦₃₂ (0#16 ++ b17 ++ b16)) ∗
       ((s.sp + 96#64) ↦₆₄ ((b52 ++ b53 ++ b54 ++ b55) ++ (b48 ++ b49 ++ b50 ++ b51))) ∗
       ((s.sp + 104#64) ↦₆₄ ((b60 ++ b61 ++ b62 ++ b63) ++ (b56 ++ b57 ++ b58 ++ b59))) ∗
       ((s.sp + 112#64) ↦₆₄ ((b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3))) ∗
       ((s.sp + 120#64) ↦₆₄ ((b12 ++ b13 ++ b14 ++ b15) ++ (b8 ++ b9 ++ b10 ++ b11))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((a ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗
       ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗
       ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗
       ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗
       ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗
       ((a + 15#64) ↦₈ b15) ∗
       ((a + 48#64) ↦₈ b48) ∗ ((a + 49#64) ↦₈ b49) ∗ ((a + 50#64) ↦₈ b50) ∗
       ((a + 51#64) ↦₈ b51) ∗ ((a + 52#64) ↦₈ b52) ∗ ((a + 53#64) ↦₈ b53) ∗
       ((a + 54#64) ↦₈ b54) ∗ ((a + 55#64) ↦₈ b55) ∗ ((a + 56#64) ↦₈ b56) ∗
       ((a + 57#64) ↦₈ b57) ∗ ((a + 58#64) ↦₈ b58) ∗ ((a + 59#64) ↦₈ b59) ∗
       ((a + 60#64) ↦₈ b60) ∗ ((a + 61#64) ↦₈ b61) ∗ ((a + 62#64) ↦₈ b62) ∗
       ((a + 63#64) ↦₈ b63) ∗
       ((s.sp + 144#64) ↦₃₂ (b19 ++ b18 ++ b17 ++ b16)) ∗
       ((s.sp + 92#64) ↦₃₂ u92) ∗
       ((s.sp + 156#64) ↦₃₂ u156) ∗
       ((s.sp + 96#64) ↦₆₄ u96) ∗
       ((s.sp + 104#64) ↦₆₄ u104) ∗
       ((s.sp + 112#64) ↦₆₄ u112) ∗
       ((s.sp + 120#64) ↦₆₄ u120) ∗
       ((s.sp + 24#64) ↦₆₄ u24) ∗
       ((s.sp + 32#64) ↦₆₄ u32) ∗
       ((s.sp + 160#64) ↦₆₄ u160) ∗
       ((s.sp + 168#64) ↦₆₄ u168) ∗
       ((s.sp + 176#64) ↦₆₄ u176) ∗
       ((s.sp + 184#64) ↦₆₄ u184) ∗ F) post := by
  have hcode := chain_hasCode
  wp_sym_steps 89
  simp only [hz1, hz2, hw32, hw64, h5c]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', List.forIn_cons,
    List.forIn_nil, Id.run_pure, bind_pure, pure_bind, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.zero_add]
  simp only [rvw]
  rw [c60 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63, c68 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63, c60 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, c68 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15]
  refine Sched.pre_eq ?_ (next _ (by simp [wp_norm]) (by simp [wp_norm,hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · refine ⟨fun i hi => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Chain24

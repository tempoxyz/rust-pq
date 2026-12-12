import Harness.Sha2.Chain32Header
import Harness.Sha2.Chain32Step
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain32
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

open Harness.Sha2.Chain16

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 16000 in
/-- Nonempty range: the remaining block bytes are reversed by word and
parked on the stack and in d8 for the whole inner loop. -/
theorem active (s : State) (a iv : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 _b20 _b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8)
    (ts u108 u696 u156 : BitVec 32) (u112 u120 u40 u48 u160 u168 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x226ccc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx7 : s.readReg64 (.gpr 7#5) = a)
    (hx1 : s.readReg64 (.gpr 1#5) = iv)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (0#16 ++ b23 ++ b22))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (b19 ++ b18 ++ b17 ++ b16))
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (b43 ++ b42 ++ b41 ++ b40))
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.setWidth 64 (b47 ++ b46 ++ b45 ++ b44))
    (hx13 : s.readReg64 (.gpr 13#5) = BitVec.setWidth 64 (b51 ++ b50 ++ b49 ++ b48))
    (hx6 : s.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (b55 ++ b54 ++ b53 ++ b52))
    (next : ∀ sf : State, sf.pc = 0x226de8#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 (.gpr 11#5) = BitVec.setWidth 64 ts →
      sf.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (0#16 ++ b23 ++ b22) →
      sf.readReg64 (.gpr 19#5) = BitVec.setWidth 64 (b27 ++ b26 ++ b25 ++ b24) →
      sf.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (b31 ++ b30 ++ b29 ++ b28) →
      sf.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (b35 ++ b34 ++ b33 ++ b32) →
      sf.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (b39 ++ b38 ++ b37 ++ b36) →
      sf.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (b43 ++ b42 ++ b41 ++ b40) →
      sf.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (b55 ++ b54 ++ b53 ++ b52) →
      BitVec.truncate 64 (sf.readVReg128 8#5) = ((b60 ++ b61 ++ b62 ++ b63) ++ (b56 ++ b57 ++ b58 ++ b59)) → Chain16.KeepRegs8 [23#5, 24#5] s sf →
      SepWP Harness.Text.textProg target sf
        ((a ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗
       ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗
       ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗
       ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗
       ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗
       ((a + 15#64) ↦₈ b15) ∗
       ((a + 56#64) ↦₈ b56) ∗ ((a + 57#64) ↦₈ b57) ∗ ((a + 58#64) ↦₈ b58) ∗
       ((a + 59#64) ↦₈ b59) ∗ ((a + 60#64) ↦₈ b60) ∗ ((a + 61#64) ↦₈ b61) ∗
       ((a + 62#64) ↦₈ b62) ∗ ((a + 63#64) ↦₈ b63) ∗
       ((s.sp + 152#64) ↦₃₂ (b27 ++ b26 ++ b25 ++ b24)) ∗
       ((s.sp + 68#64) ↦₃₂ (b31 ++ b30 ++ b29 ++ b28)) ∗
       ((s.sp + 140#64) ↦₃₂ (b35 ++ b34 ++ b33 ++ b32)) ∗
       ((s.sp + 104#64) ↦₃₂ (b39 ++ b38 ++ b37 ++ b36)) ∗
       ((s.sp + 700#64) ↦₃₂ ts) ∗
       ((s.sp + 696#64) ↦₃₂ (b47 ++ b46 ++ b45 ++ b44)) ∗
       ((s.sp + 156#64) ↦₃₂ (b51 ++ b50 ++ b49 ++ b48)) ∗
       ((s.sp + 40#64) ↦₆₄ a) ∗
       ((s.sp + 48#64) ↦₆₄ iv) ∗
       ((s.sp + 160#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 168#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ((s.sp + 108#64) ↦₃₂ (0#16 ++ b17 ++ b16)) ∗
       ((s.sp + 112#64) ↦₆₄ ((b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3))) ∗
       ((s.sp + 120#64) ↦₆₄ ((b12 ++ b13 ++ b14 ++ b15) ++ (b8 ++ b9 ++ b10 ++ b11))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((a ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗
       ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗
       ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗
       ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗
       ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗
       ((a + 15#64) ↦₈ b15) ∗
       ((a + 56#64) ↦₈ b56) ∗ ((a + 57#64) ↦₈ b57) ∗ ((a + 58#64) ↦₈ b58) ∗
       ((a + 59#64) ↦₈ b59) ∗ ((a + 60#64) ↦₈ b60) ∗ ((a + 61#64) ↦₈ b61) ∗
       ((a + 62#64) ↦₈ b62) ∗ ((a + 63#64) ↦₈ b63) ∗
       ((s.sp + 152#64) ↦₃₂ (b27 ++ b26 ++ b25 ++ b24)) ∗
       ((s.sp + 68#64) ↦₃₂ (b31 ++ b30 ++ b29 ++ b28)) ∗
       ((s.sp + 140#64) ↦₃₂ (b35 ++ b34 ++ b33 ++ b32)) ∗
       ((s.sp + 104#64) ↦₃₂ (b39 ++ b38 ++ b37 ++ b36)) ∗
       ((s.sp + 700#64) ↦₃₂ ts) ∗
       ((s.sp + 108#64) ↦₃₂ u108) ∗
       ((s.sp + 696#64) ↦₃₂ u696) ∗
       ((s.sp + 156#64) ↦₃₂ u156) ∗
       ((s.sp + 112#64) ↦₆₄ u112) ∗
       ((s.sp + 120#64) ↦₆₄ u120) ∗
       ((s.sp + 40#64) ↦₆₄ u40) ∗
       ((s.sp + 48#64) ↦₆₄ u48) ∗
       ((s.sp + 160#64) ↦₆₄ u160) ∗
       ((s.sp + 168#64) ↦₆₄ u168) ∗ F) post := by
  have hcode := chain_hasCode
  wp_sym_steps 71
  simp only [hw32, hw64, h5c]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', List.forIn_cons,
    List.forIn_nil, Id.run_pure, bind_pure, pure_bind, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.zero_add]
  simp only [rvw]
  rw [c60 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, c68 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, cv8 b56 b57 b58 b59 b60 b61 b62 b63]
  refine Sched.pre_eq ?_ (next _ (by simp [wp_norm]) (by simp [wp_norm,hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm,tr_app]
  · refine ⟨fun i hi => ?_, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Chain32

import Harness.Sha2.Chain32Header
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain32
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

theorem take20 (b20 b21 b22 b23 : BitVec 8) :
    BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (b23 ++ b22 ++ 0#16 |||
        BitVec.setWidth 32 (BitVec.setWidth 64 b20 ||| BitVec.setWidth 64 (BitVec.zeroExtend 32 b21 <<< 8))) &&&
        1095216660735#64)) = BitVec.setWidth 64 b20 := by bv_lanes

theorem take21 (b20 b21 b22 b23 : BitVec 8) :
    BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (b23 ++ b22 ++ 0#16 |||
        BitVec.setWidth 32 (BitVec.setWidth 64 b20 ||| BitVec.setWidth 64 (BitVec.zeroExtend 32 b21 <<< 8))) &&&
        280375465148160#64)) = BitVec.setWidth 64 (0#16 ++ b21 ++ 0#8) := by bv_lanes

set_option maxHeartbeats 16000000 in
/-- A skipped chain still goes through writeback. All bytes are preserved. -/
theorem skipped (s : State) (bp c3 c5 a iv len : BitVec 64)
    (b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 : BitVec 8) (ts ew u148 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x2269e0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx7 : s.readReg64 (.gpr 7#5) = a)
    (hx1 : s.readReg64 (.gpr 1#5) = iv)
    (hx2 : s.readReg64 (.gpr 2#5) = bp)
    (hx3 : s.readReg64 (.gpr 3#5) = c3)
    (hx5 : s.readReg64 (.gpr 5#5) = c5)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.setWidth 64 (b23 ++ b22 ++ 0#16))
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.zeroExtend 64 b20)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (0#16 ++ b23 ++ b22))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (b19 ++ b18 ++ b17 ++ b16))
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (b43 ++ b42 ++ b41 ++ b40))
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.setWidth 64 (b47 ++ b46 ++ b45 ++ b44))
    (hx13 : s.readReg64 (.gpr 13#5) = BitVec.setWidth 64 (b51 ++ b50 ++ b49 ++ b48))
    (hx6 : s.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (b55 ++ b54 ++ b53 ++ b52))
    (next : ∀ sf : State, sf.pc = (if iv + 1#64 = len then 0x2270a8#64 else 0x226b3c#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 12#5) = bp →
      sf.readReg64 (.gpr 1#5) = iv + 1#64 →
      sf.readReg64 (.gpr 3#5) = c3 →
      sf.readReg64 (.gpr 5#5) = c5 →
      KeepRegsV [23#5, 24#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 152#64) ↦₃₂ (b27 ++ b26 ++ b25 ++ b24)) ∗
       ((s.sp + 68#64) ↦₃₂ (b31 ++ b30 ++ b29 ++ b28)) ∗
       ((s.sp + 140#64) ↦₃₂ (b35 ++ b34 ++ b33 ++ b32)) ∗
       ((s.sp + 104#64) ↦₃₂ (b39 ++ b38 ++ b37 ++ b36)) ∗
       ((s.sp + 144#64) ↦₃₂ ew) ∗
       ((s.sp + 700#64) ↦₃₂ ts) ∗
       ((s.sp + 148#64) ↦₃₂ (b19 ++ b18 ++ b17 ++ b16)) ∗
       ((s.sp + 56#64) ↦₆₄ len) ∗ ((a + 16#64) ↦₈ b16) ∗ ((a + 17#64) ↦₈ b17) ∗ ((a + 18#64) ↦₈ b18) ∗
       ((a + 19#64) ↦₈ b19) ∗ ((a + 20#64) ↦₈ b20) ∗ ((a + 21#64) ↦₈ b21) ∗
       ((a + 22#64) ↦₈ b22) ∗ ((a + 23#64) ↦₈ b23) ∗ ((a + 24#64) ↦₈ b24) ∗
       ((a + 25#64) ↦₈ b25) ∗ ((a + 26#64) ↦₈ b26) ∗ ((a + 27#64) ↦₈ b27) ∗
       ((a + 28#64) ↦₈ b28) ∗ ((a + 29#64) ↦₈ b29) ∗ ((a + 30#64) ↦₈ b30) ∗
       ((a + 31#64) ↦₈ b31) ∗ ((a + 32#64) ↦₈ b32) ∗ ((a + 33#64) ↦₈ b33) ∗
       ((a + 34#64) ↦₈ b34) ∗ ((a + 35#64) ↦₈ b35) ∗ ((a + 36#64) ↦₈ b36) ∗
       ((a + 37#64) ↦₈ b37) ∗ ((a + 38#64) ↦₈ b38) ∗ ((a + 39#64) ↦₈ b39) ∗
       ((a + 40#64) ↦₈ b40) ∗ ((a + 41#64) ↦₈ b41) ∗ ((a + 42#64) ↦₈ b42) ∗
       ((a + 43#64) ↦₈ b43) ∗ ((a + 44#64) ↦₈ b44) ∗ ((a + 45#64) ↦₈ b45) ∗
       ((a + 46#64) ↦₈ b46) ∗ ((a + 47#64) ↦₈ b47) ∗ ((a + 48#64) ↦₈ b48) ∗
       ((a + 49#64) ↦₈ b49) ∗ ((a + 50#64) ↦₈ b50) ∗ ((a + 51#64) ↦₈ b51) ∗
       ((a + 52#64) ↦₈ b52) ∗ ((a + 53#64) ↦₈ b53) ∗ ((a + 54#64) ↦₈ b54) ∗
       ((a + 55#64) ↦₈ b55) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 152#64) ↦₃₂ (b27 ++ b26 ++ b25 ++ b24)) ∗
       ((s.sp + 68#64) ↦₃₂ (b31 ++ b30 ++ b29 ++ b28)) ∗
       ((s.sp + 140#64) ↦₃₂ (b35 ++ b34 ++ b33 ++ b32)) ∗
       ((s.sp + 104#64) ↦₃₂ (b39 ++ b38 ++ b37 ++ b36)) ∗
       ((s.sp + 144#64) ↦₃₂ ew) ∗
       ((s.sp + 700#64) ↦₃₂ ts) ∗
       ((s.sp + 148#64) ↦₃₂ u148) ∗
       ((s.sp + 56#64) ↦₆₄ len) ∗ ((a + 16#64) ↦₈ b16) ∗ ((a + 17#64) ↦₈ b17) ∗ ((a + 18#64) ↦₈ b18) ∗
       ((a + 19#64) ↦₈ b19) ∗ ((a + 20#64) ↦₈ b20) ∗ ((a + 21#64) ↦₈ b21) ∗
       ((a + 22#64) ↦₈ b22) ∗ ((a + 23#64) ↦₈ b23) ∗ ((a + 24#64) ↦₈ b24) ∗
       ((a + 25#64) ↦₈ b25) ∗ ((a + 26#64) ↦₈ b26) ∗ ((a + 27#64) ↦₈ b27) ∗
       ((a + 28#64) ↦₈ b28) ∗ ((a + 29#64) ↦₈ b29) ∗ ((a + 30#64) ↦₈ b30) ∗
       ((a + 31#64) ↦₈ b31) ∗ ((a + 32#64) ↦₈ b32) ∗ ((a + 33#64) ↦₈ b33) ∗
       ((a + 34#64) ↦₈ b34) ∗ ((a + 35#64) ↦₈ b35) ∗ ((a + 36#64) ↦₈ b36) ∗
       ((a + 37#64) ↦₈ b37) ∗ ((a + 38#64) ↦₈ b38) ∗ ((a + 39#64) ↦₈ b39) ∗
       ((a + 40#64) ↦₈ b40) ∗ ((a + 41#64) ↦₈ b41) ∗ ((a + 42#64) ↦₈ b42) ∗
       ((a + 43#64) ↦₈ b43) ∗ ((a + 44#64) ↦₈ b44) ∗ ((a + 45#64) ↦₈ b45) ∗
       ((a + 46#64) ↦₈ b46) ∗ ((a + 47#64) ↦₈ b47) ∗ ((a + 48#64) ↦₈ b48) ∗
       ((a + 49#64) ↦₈ b49) ∗ ((a + 50#64) ↦₈ b50) ∗ ((a + 51#64) ↦₈ b51) ∗
       ((a + 52#64) ↦₈ b52) ∗ ((a + 53#64) ↦₈ b53) ∗ ((a + 54#64) ↦₈ b54) ∗
       ((a + 55#64) ↦₈ b55) ∗ F) post := by
  have hcode := chain_hasCode
  wp_sym_steps 12
  refine Sched.pre_eq ?_ (wback _ a iv len (b19 ++ b18 ++ b17 ++ b16) b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55
    (((s.sp + 152#64) ↦₃₂ (b27 ++ b26 ++ b25 ++ b24)) ∗
       ((s.sp + 68#64) ↦₃₂ (b31 ++ b30 ++ b29 ++ b28)) ∗
       ((s.sp + 140#64) ↦₃₂ (b35 ++ b34 ++ b33 ++ b32)) ∗
       ((s.sp + 104#64) ↦₃₂ (b39 ++ b38 ++ b37 ++ b36)) ∗
       ((s.sp + 144#64) ↦₃₂ ew) ∗
       ((s.sp + 700#64) ↦₃₂ ts) ∗
       ((s.sp + 56#64) ↦₆₄ len) ∗ F) target post (by simp [wp_norm]) (by simp [wp_norm,hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; frame_perm
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp only [wp_norm]; exact take21 _ _ _ _
  · simp only [wp_norm]; exact take20 _ _ _ _
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  intro sf pc run al sp tick kv
  refine Sched.pre_eq ?_ (next sf pc run al (by simpa only [wp_norm] using sp)
    (by rw [kv.1 12#5 (by decide)]; simp [wp_norm] <;> assumption) tick (by rw [kv.1 3#5 (by decide)]; simp [wp_norm] <;> assumption) (by rw [kv.1 5#5 (by decide)]; simp [wp_norm] <;> assumption)
    ?_)
  · simp only [Chain16.wb_d0,Chain16.wb_d8,Chain16.wb_d16,Chain16.wb_d24,wp_norm]; frame_perm
  · refine ⟨fun r hr => ?_,trivial,?_⟩
    · rw [kv.1 r (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl <;> decide)]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;> simp [wp_norm]
    · rw [kv.2.2]; simp [wp_norm]


end Harness.Sha2.Chain32

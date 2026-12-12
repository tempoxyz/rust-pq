import Harness.Sha2.Chain32Write
import Harness.Sha2.Chain16Head
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain32
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

/-- Counters may come from immutable tables or caller-owned writable slices. -/
def lim (ro : Bool) (p : BitVec 64) (w : BitVec 32) : SepProp :=
  if ro then (p ↦₃₂ᵣ w) else (p ↦₃₂ w)

open Harness.Sha2.Chain16

theorem hiQ (x y : BitVec 8) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.zeroExtend 64 x <<< 16) |||
      BitVec.zeroExtend 32 y <<< 24) = BitVec.setWidth 64 (y ++ x ++ 0#16) := by bv_lanes

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16000 in
/-- Both paths gather the bytes spanning the counter and value before the unsigned comparison. -/
theorem startBlock (rs re : Bool) (s : State) (bp c3 c5 iv a : BitVec 64)
    (b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 : BitVec 8) (ts ew u152 u68 u140 u104 u144 u700 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x226b3c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx12 : s.readReg64 (.gpr 12#5) = bp)
    (hx1 : s.readReg64 (.gpr 1#5) = iv)
    (hx3 : s.readReg64 (.gpr 3#5) = c3)
    (hx5 : s.readReg64 (.gpr 5#5) = c5) (ha : bp + iv <<< 6 = a)
    (next : ∀ sf : State, sf.pc = (if ew.ule ts then 0x2269e0#64 else 0x226ccc#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 7#5) = a →
      sf.readReg64 (.gpr 1#5) = iv →
      sf.readReg64 (.gpr 2#5) = bp →
      sf.readReg64 (.gpr 3#5) = c3 →
      sf.readReg64 (.gpr 5#5) = c5 →
      sf.readReg64 (.gpr 9#5) = BitVec.setWidth 64 (b23 ++ b22 ++ 0#16) →
      sf.readReg64 (.gpr 8#5) = BitVec.zeroExtend 64 b20 →
      sf.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (0#16 ++ b23 ++ b22) →
      sf.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (b19 ++ b18 ++ b17 ++ b16) →
      sf.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (b43 ++ b42 ++ b41 ++ b40) →
      sf.readReg64 (.gpr 11#5) = BitVec.setWidth 64 (b47 ++ b46 ++ b45 ++ b44) →
      sf.readReg64 (.gpr 13#5) = BitVec.setWidth 64 (b51 ++ b50 ++ b49 ++ b48) →
      sf.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (b55 ++ b54 ++ b53 ++ b52) →
      KeepRegsV [23#5, 24#5] s sf →
      SepWP Harness.Text.textProg target sf
        (lim rs (c3 + iv <<< 2) ts ∗ lim re (c5 + iv <<< 2) ew ∗
       ((s.sp + 152#64) ↦₃₂ (b27 ++ b26 ++ b25 ++ b24)) ∗
       ((s.sp + 68#64) ↦₃₂ (b31 ++ b30 ++ b29 ++ b28)) ∗
       ((s.sp + 140#64) ↦₃₂ (b35 ++ b34 ++ b33 ++ b32)) ∗
       ((s.sp + 104#64) ↦₃₂ (b39 ++ b38 ++ b37 ++ b36)) ∗
       ((s.sp + 144#64) ↦₃₂ ew) ∗
       ((s.sp + 700#64) ↦₃₂ ts) ∗
       ((a + 16#64) ↦₈ b16) ∗ ((a + 17#64) ↦₈ b17) ∗ ((a + 18#64) ↦₈ b18) ∗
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
      (lim rs (c3 + iv <<< 2) ts ∗ lim re (c5 + iv <<< 2) ew ∗
       ((s.sp + 152#64) ↦₃₂ u152) ∗
       ((s.sp + 68#64) ↦₃₂ u68) ∗
       ((s.sp + 140#64) ↦₃₂ u140) ∗
       ((s.sp + 104#64) ↦₃₂ u104) ∗
       ((s.sp + 144#64) ↦₃₂ u144) ∗
       ((s.sp + 700#64) ↦₃₂ u700) ∗
       ((a + 16#64) ↦₈ b16) ∗ ((a + 17#64) ↦₈ b17) ∗ ((a + 18#64) ↦₈ b18) ∗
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
  cases rs <;> cases re
  all_goals
    simp only [lim, Bool.false_eq_true,ite_false,ite_true] at next ⊢
    wp_sym_steps 100
    simp only [hw32]
    refine Sched.pre_eq ?_ (next _ ?_ (by simp [wp_norm,hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal)
      (by simp [wp_norm]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · frame_perm
    · by_cases h : ew.ule ts = true <;> simp [wp_norm,h]
    · simp [wp_norm] <;> assumption
    · simp [wp_norm] <;> assumption
    · simp [wp_norm] <;> assumption
    · simp [wp_norm] <;> assumption
    · simp [wp_norm] <;> assumption
    · simp only [wp_norm]; exact hiQ _ _
    · simp [wp_norm] <;> assumption
    · simp only [wp_norm]; exact hd28 _ _
    · simp [wp_norm] <;> assumption
    · simp [wp_norm] <;> assumption
    · simp [wp_norm] <;> assumption
    · simp [wp_norm] <;> assumption
    · simp [wp_norm] <;> assumption
    · refine ⟨fun i hi => ?_, trivial, ?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl | rfl <;> simp [wp_norm]
      · simp [wp_norm]

end Harness.Sha2.Chain32

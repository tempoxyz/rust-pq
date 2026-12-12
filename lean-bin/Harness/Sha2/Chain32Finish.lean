import Harness.Sha2.Chain32Write
import Harness.Sha2.Chain16Tail
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain32
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

theorem maskLow (u : BitVec 16) (a b : BitVec 8) :
    BitVec.setWidth 64 (u ++ a ++ b) &&& 65535#64 = BitVec.setWidth 64 (0#16 ++ a ++ b) := by
  bv_lanes

set_option maxHeartbeats 16000000 in
/-- The last hash wrote some words of the chain to stack slots. Reload them,
write all bytes and reestablish the outer-loop registers. -/
theorem finishBlock (s : State) (bp c3 c5 a iv len : BitVec 64) (h16 : BitVec 16)
    (c20 c21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 d32 d33 d34 d35 d36 d37 d38 d39 d40 d41 d42 d43 d44 d45 d46 d47 d48 d49 d50 d51 d52 d53 d54 d55 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 u37 u38 u39 u40 u41 u42 u43 u44 u45 u46 u47 u48 u49 u50 u51 u52 u53 u54 u55 : BitVec 8) (v : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x227080#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (h16 ++ d23 ++ d22))
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.setWidth 64 (d27 ++ d26 ++ d25 ++ d24))
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (d31 ++ d30 ++ d29 ++ d28))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (d35 ++ d34 ++ d33 ++ d32))
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (d39 ++ d38 ++ d37 ++ d36))
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (d43 ++ d42 ++ d41 ++ d40))
    (hx6 : s.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (d55 ++ d54 ++ d53 ++ d52))
    (next : ∀ sf : State, sf.pc = (if iv + 1#64 = len then 0x2270a8#64 else 0x226b3c#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 12#5) = bp →
      sf.readReg64 (.gpr 1#5) = iv + 1#64 →
      sf.readReg64 (.gpr 3#5) = c3 →
      sf.readReg64 (.gpr 5#5) = c5 →
      KeepRegsV [23#5, 24#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 696#64) ↦₃₂ (d47 ++ d46 ++ d45 ++ d44)) ∗
       ((s.sp + 156#64) ↦₃₂ (d51 ++ d50 ++ d49 ++ d48)) ∗
       ((s.sp + 148#64) ↦₃₂ v) ∗
       ((s.sp + 104#64) ↦₃₂ BitVec.setWidth 32 c20) ∗
       ((s.sp + 140#64) ↦₃₂ (0#16 ++ c21 ++ 0#8)) ∗
       ((s.sp + 16#64) ↦₆₄ bp) ∗
       ((s.sp + 24#64) ↦₆₄ c3) ∗
       ((s.sp + 32#64) ↦₆₄ c5) ∗
       ((s.sp + 56#64) ↦₆₄ len) ∗
       ((s.sp + 40#64) ↦₆₄ a) ∗
       ((s.sp + 48#64) ↦₆₄ iv) ∗ ((a + 16#64) ↦₈ (v.extractLsb' 0 8)) ∗ ((a + 17#64) ↦₈ (v.extractLsb' 8 8)) ∗ ((a + 18#64) ↦₈ (v.extractLsb' 16 8)) ∗
       ((a + 19#64) ↦₈ (v.extractLsb' 24 8)) ∗ ((a + 20#64) ↦₈ c20) ∗ ((a + 21#64) ↦₈ c21) ∗
       ((a + 22#64) ↦₈ d22) ∗ ((a + 23#64) ↦₈ d23) ∗ ((a + 24#64) ↦₈ d24) ∗
       ((a + 25#64) ↦₈ d25) ∗ ((a + 26#64) ↦₈ d26) ∗ ((a + 27#64) ↦₈ d27) ∗
       ((a + 28#64) ↦₈ d28) ∗ ((a + 29#64) ↦₈ d29) ∗ ((a + 30#64) ↦₈ d30) ∗
       ((a + 31#64) ↦₈ d31) ∗ ((a + 32#64) ↦₈ d32) ∗ ((a + 33#64) ↦₈ d33) ∗
       ((a + 34#64) ↦₈ d34) ∗ ((a + 35#64) ↦₈ d35) ∗ ((a + 36#64) ↦₈ d36) ∗
       ((a + 37#64) ↦₈ d37) ∗ ((a + 38#64) ↦₈ d38) ∗ ((a + 39#64) ↦₈ d39) ∗
       ((a + 40#64) ↦₈ d40) ∗ ((a + 41#64) ↦₈ d41) ∗ ((a + 42#64) ↦₈ d42) ∗
       ((a + 43#64) ↦₈ d43) ∗ ((a + 44#64) ↦₈ d44) ∗ ((a + 45#64) ↦₈ d45) ∗
       ((a + 46#64) ↦₈ d46) ∗ ((a + 47#64) ↦₈ d47) ∗ ((a + 48#64) ↦₈ d48) ∗
       ((a + 49#64) ↦₈ d49) ∗ ((a + 50#64) ↦₈ d50) ∗ ((a + 51#64) ↦₈ d51) ∗
       ((a + 52#64) ↦₈ d52) ∗ ((a + 53#64) ↦₈ d53) ∗ ((a + 54#64) ↦₈ d54) ∗
       ((a + 55#64) ↦₈ d55) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 696#64) ↦₃₂ (d47 ++ d46 ++ d45 ++ d44)) ∗
       ((s.sp + 156#64) ↦₃₂ (d51 ++ d50 ++ d49 ++ d48)) ∗
       ((s.sp + 148#64) ↦₃₂ v) ∗
       ((s.sp + 104#64) ↦₃₂ BitVec.setWidth 32 c20) ∗
       ((s.sp + 140#64) ↦₃₂ (0#16 ++ c21 ++ 0#8)) ∗
       ((s.sp + 16#64) ↦₆₄ bp) ∗
       ((s.sp + 24#64) ↦₆₄ c3) ∗
       ((s.sp + 32#64) ↦₆₄ c5) ∗
       ((s.sp + 56#64) ↦₆₄ len) ∗
       ((s.sp + 40#64) ↦₆₄ a) ∗
       ((s.sp + 48#64) ↦₆₄ iv) ∗ ((a + 16#64) ↦₈ u16) ∗ ((a + 17#64) ↦₈ u17) ∗ ((a + 18#64) ↦₈ u18) ∗
       ((a + 19#64) ↦₈ u19) ∗ ((a + 20#64) ↦₈ u20) ∗ ((a + 21#64) ↦₈ u21) ∗
       ((a + 22#64) ↦₈ u22) ∗ ((a + 23#64) ↦₈ u23) ∗ ((a + 24#64) ↦₈ u24) ∗
       ((a + 25#64) ↦₈ u25) ∗ ((a + 26#64) ↦₈ u26) ∗ ((a + 27#64) ↦₈ u27) ∗
       ((a + 28#64) ↦₈ u28) ∗ ((a + 29#64) ↦₈ u29) ∗ ((a + 30#64) ↦₈ u30) ∗
       ((a + 31#64) ↦₈ u31) ∗ ((a + 32#64) ↦₈ u32) ∗ ((a + 33#64) ↦₈ u33) ∗
       ((a + 34#64) ↦₈ u34) ∗ ((a + 35#64) ↦₈ u35) ∗ ((a + 36#64) ↦₈ u36) ∗
       ((a + 37#64) ↦₈ u37) ∗ ((a + 38#64) ↦₈ u38) ∗ ((a + 39#64) ↦₈ u39) ∗
       ((a + 40#64) ↦₈ u40) ∗ ((a + 41#64) ↦₈ u41) ∗ ((a + 42#64) ↦₈ u42) ∗
       ((a + 43#64) ↦₈ u43) ∗ ((a + 44#64) ↦₈ u44) ∗ ((a + 45#64) ↦₈ u45) ∗
       ((a + 46#64) ↦₈ u46) ∗ ((a + 47#64) ↦₈ u47) ∗ ((a + 48#64) ↦₈ u48) ∗
       ((a + 49#64) ↦₈ u49) ∗ ((a + 50#64) ↦₈ u50) ∗ ((a + 51#64) ↦₈ u51) ∗
       ((a + 52#64) ↦₈ u52) ∗ ((a + 53#64) ↦₈ u53) ∗ ((a + 54#64) ↦₈ u54) ∗
       ((a + 55#64) ↦₈ u55) ∗ F) post := by
  have hcode := chain_hasCode
  wp_sym_steps 10
  refine Sched.pre_eq ?_ (wback _ a iv len v c20 c21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 d32 d33 d34 d35 d36 d37 d38 d39 d40 d41 d42 d43 d44 d45 d46 d47 d48 d49 d50 d51 d52 d53 d54 d55 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 u37 u38 u39 u40 u41 u42 u43 u44 u45 u46 u47 u48 u49 u50 u51 u52 u53 u54 u55
    (((s.sp + 696#64) ↦₃₂ (d47 ++ d46 ++ d45 ++ d44)) ∗
       ((s.sp + 156#64) ↦₃₂ (d51 ++ d50 ++ d49 ++ d48)) ∗
       ((s.sp + 104#64) ↦₃₂ BitVec.setWidth 32 c20) ∗
       ((s.sp + 140#64) ↦₃₂ (0#16 ++ c21 ++ 0#8)) ∗
       ((s.sp + 16#64) ↦₆₄ bp) ∗
       ((s.sp + 24#64) ↦₆₄ c3) ∗
       ((s.sp + 32#64) ↦₆₄ c5) ∗
       ((s.sp + 56#64) ↦₆₄ len) ∗
       ((s.sp + 40#64) ↦₆₄ a) ∗
       ((s.sp + 48#64) ↦₆₄ iv) ∗ F) target post (by simp [wp_norm]) (by simp [wp_norm,hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; frame_perm
  · simp [wp_norm] <;> first | assumption | exact maskLow _ _ _
  · simp [wp_norm] <;> first | assumption | exact maskLow _ _ _
  · simp [wp_norm] <;> first | assumption | exact maskLow _ _ _
  · simp [wp_norm] <;> first | assumption | exact maskLow _ _ _
  · simp [wp_norm] <;> first | assumption | exact maskLow _ _ _
  · simp [wp_norm] <;> first | assumption | exact maskLow _ _ _
  · simp [wp_norm] <;> first | assumption | exact maskLow _ _ _
  · simp [wp_norm] <;> first | assumption | exact maskLow _ _ _
  · simp [wp_norm] <;> first | assumption | exact maskLow _ _ _
  · simp [wp_norm] <;> first | assumption | exact maskLow _ _ _
  · simp [wp_norm] <;> first | assumption | exact maskLow _ _ _
  · simp [wp_norm] <;> first | assumption | exact maskLow _ _ _
  · simp [wp_norm] <;> first | assumption | exact maskLow _ _ _
  · simp [wp_norm] <;> first | assumption | exact maskLow _ _ _
  intro sf pc run al sp tick kv
  refine Sched.pre_eq ?_ (next sf pc run al (by simpa only [wp_norm] using sp)
    (by rw [kv.1 12#5 (by decide)]; simp [wp_norm] <;> assumption) tick (by rw [kv.1 3#5 (by decide)]; simp [wp_norm] <;> assumption) (by rw [kv.1 5#5 (by decide)]; simp [wp_norm] <;> assumption)
    ?_)
  · simp only [wp_norm]; frame_perm
  · refine ⟨fun r hr => ?_,trivial,?_⟩
    · rw [kv.1 r (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl <;> decide)]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;> simp [wp_norm]
    · rw [kv.2.2]; simp [wp_norm]


end Harness.Sha2.Chain32

import Harness.Sha2.Xmss32Code
import Harness.Sha2.ThashVals32NeonA
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xmss32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem prepD (s : State) (tree : BitVec 64) (h i : BitVec 32)
    (p2 p3 p4 p6 p7 p8 : BitVec 8) (p14 p16 p18 p20 zz : BitVec 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227218#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = rev64 tree)
    (x9 : s.readReg64 (.gpr 9#5) = (rev64 tree >>> 40))
    (x10 : s.readReg64 (.gpr 10#5) = (s.sp + 37#64))
    (x11 : s.readReg64 (.gpr 11#5) = (rev64 tree >>> 56))
    (x12 : s.readReg64 (.gpr 12#5) = (rev64 tree >>> 48))
    (v0 : s.readVReg128 0#5 = 0#64 ++ be32 i ++ be32 h)
    (next : ∀ (sf : State) (d2 d3 d4 d6 d7 d8 : BitVec 8) (d14 d16 d18 d20 : BitVec 16),
      d2 = tree.extractLsb' 48 8 →
      d3 = tree.extractLsb' 40 8 →
      d4 = tree.extractLsb' 32 8 →
      d6 = tree.extractLsb' 16 8 →
      d7 = tree.extractLsb' 8 8 →
      d8 = tree.extractLsb' 0 8 →
      d14 = h.extractLsb' 16 8 ++ h.extractLsb' 24 8 →
      d16 = h.extractLsb' 0 8 ++ h.extractLsb' 8 8 →
      d18 = i.extractLsb' 16 8 ++ i.extractLsb' 24 8 →
      d20 = i.extractLsb' 0 8 ++ i.extractLsb' 8 8 →
      sf.pc = 0x220dcc#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp → sf.readReg64 .lr = 0x227268#64 →
      sf.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) →
      sf.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      sf.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      sf.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) →
      sf.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 4#5) → KeepRegs [19#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 34#64) ↦₈ d2) ∗
       ((s.sp + 35#64) ↦₈ d3) ∗
       ((s.sp + 36#64) ↦₈ d4) ∗
       ((s.sp + 38#64) ↦₈ d6) ∗
       ((s.sp + 39#64) ↦₈ d7) ∗
       ((s.sp + 40#64) ↦₈ d8) ∗
       ((s.sp + 46#64) ↦₁₆ d14) ∗
       ((s.sp + 48#64) ↦₁₆ d16) ∗
       ((s.sp + 50#64) ↦₁₆ d18) ∗
       ((s.sp + 52#64) ↦₁₆ d20) ∗
       ((s.sp + 158#64) ↦₁₆ 0xb006#16) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 34#64) ↦₈ p2) ∗
       ((s.sp + 35#64) ↦₈ p3) ∗
       ((s.sp + 36#64) ↦₈ p4) ∗
       ((s.sp + 38#64) ↦₈ p6) ∗
       ((s.sp + 39#64) ↦₈ p7) ∗
       ((s.sp + 40#64) ↦₈ p8) ∗
       ((s.sp + 46#64) ↦₁₆ p14) ∗
       ((s.sp + 48#64) ↦₁₆ p16) ∗
       ((s.sp + 50#64) ↦₁₆ p18) ∗
       ((s.sp + 52#64) ↦₁₆ p20) ∗
       ((s.sp + 158#64) ↦₁₆ zz) ∗ F) post := by
  have hcode := xmss_hasCode
  wp_sym_steps 20
  refine next _ _ _ _ _ _ _ _ _ _ _ ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_
  · exact Vec.rb1 tree
  · exact Vec.rb2 tree
  · exact Vec.rb3 tree
  · exact Vec.rb5 tree
  · exact Vec.rb6 tree
  · exact Vec.rb7 tree
  all_goals try (simp [wp_norm,hrun]; done)
  all_goals try (unfold State.spAligned at *; simpa [wp_norm] using hal)
  all_goals try
    clear next hcode hpc hrun hal x8 x9 x10 x11 x12 v0
    simp only [be32]
    bv_slice
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Xmss32

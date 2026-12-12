import Harness.Sha2.Xmss24Code
import Harness.Sha2.ThashVals24NeonA
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xmss24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
theorem prepC (s : State) (tree : BitVec 64) (h i : BitVec 32)
    (p1 p5 : BitVec 8) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2201e8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x10 : s.readReg64 (.gpr 10#5) = s.sp + 17#64)
    (v0 : s.readVReg128 0#5 = 0#64 ++ rev64 tree)
    (v1 : s.readVReg128 1#5 = be32 h ++ be32 h ++ be32 h ++ be32 h)
    (v2 : s.readVReg128 2#5 = be32 i ++ be32 i ++ be32 i ++ be32 i)
    (v3 : s.readVReg128 3#5 = 0xffffffe8fffffff0#64 ++ 0xfffffff800000000#64)
    (next : ∀ (sf : State) (a b : BitVec 8), a = tree.extractLsb' 56 8 → b = tree.extractLsb' 24 8 →
      sf.pc = 0x220214#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readVReg128 0#5 = 0#64 ++ be32 i ++ be32 h →
      sf.readReg64 (.gpr 8#5) = rev64 tree →
      sf.readReg64 (.gpr 9#5) = (rev64 tree >>> 40) →
      sf.readReg64 (.gpr 10#5) = (s.sp + 21#64) →
      sf.readReg64 (.gpr 11#5) = (rev64 tree >>> 56) →
      sf.readReg64 (.gpr 12#5) = (rev64 tree >>> 48) →
      sf.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) →
      sf.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      sf.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      sf.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) →
      sf.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 4#5) → KeepRegs [19#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf (((s.sp + 17#64) ↦₈ a) ∗ ((s.sp + 21#64) ↦₈ b) ∗ F) post) :
    SepWP Harness.Text.textProg target s (((s.sp + 17#64) ↦₈ p1) ∗ ((s.sp + 21#64) ↦₈ p5) ∗ F) post := by
  have hcode := xmss_hasCode
  wp_sym_steps 11
  refine next _ _ _ ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_
  · exact Vec.rb0 tree
  · exact Vec.rb4 tree
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, rv_mem, ite_true, ite_false]
    try simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run,
      id_pure, id_bind, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    lanes2
    clear next hcode v0 v1 v2 v3 hpc hrun hal x10
    bv_slice
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Xmss24

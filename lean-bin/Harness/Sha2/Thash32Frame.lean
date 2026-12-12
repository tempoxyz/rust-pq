import Harness.Sha2.Thash32Code
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Kg32Specs
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Thash32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 8000000 in
theorem pro (s : State) (out seed a mp : BitVec 64) (len : Nat)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228138#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = out)
    (x1 : s.readReg64 (.gpr 1#5) = seed)
    (x2 : s.readReg64 (.gpr 2#5) = a)
    (x3 : s.readReg64 (.gpr 3#5) = mp)
    (x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 len)
    (next : ∀ t : State, t.pc = 0x21687c#64 → t.status = .Running → t.spAligned = true → t.sp = (s.sp - 176#64) →
      t.readReg64 .lr = 0x228194#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp - 176#64) + 8#64) →
      t.readReg64 (.gpr 1#5) = 0#64 →
      t.readReg64 (.gpr 2#5) = 22#64 →
      t.readReg64 (.gpr 3#5) = 1#64 →
      t.readReg64 (.gpr 4#5) = 1#64 →
      t.readReg64 (.gpr 19#5) = out →
      t.readReg64 (.gpr 20#5) = seed →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 22#5) = mp →
      t.readReg64 (.gpr 23#5) = a →
      t.readReg64 (.gpr 24#5) = BitVec.setWidth 64 layer →
      t.readReg64 (.gpr 25#5) = BitVec.setWidth 64 w3 →
      t.readReg64 (.gpr 26#5) = tree →
      KeepRegs [27#5,28#5] s t →
      SepWP Harness.Text.textProg target t
      (Ad a layer tree typ kp w2 w3 ∗
       (((s.sp - 176#64) + 8#64) ↦₆₄ 0#64) ∗
       (((s.sp - 176#64) + 16#64) ↦₆₄ 1#64) ∗
       (((s.sp - 176#64) + 24#64) ↦₆₄ 0#64) ∗
       (((s.sp - 176#64) + 96#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
       (((s.sp - 176#64) + 112#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
       (((s.sp - 176#64) + 120#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
       (((s.sp - 176#64) + 128#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
       (((s.sp - 176#64) + 136#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
       (((s.sp - 176#64) + 144#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
       (((s.sp - 176#64) + 152#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
       (((s.sp - 176#64) + 160#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
       (((s.sp - 176#64) + 168#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion ((s.sp - 176#64) + 8#64) 8 ∗
       memRegion ((s.sp - 176#64) + 16#64) 8 ∗
       memRegion ((s.sp - 176#64) + 24#64) 8 ∗
       memRegion ((s.sp - 176#64) + 96#64) 8 ∗
       memRegion ((s.sp - 176#64) + 112#64) 8 ∗
       memRegion ((s.sp - 176#64) + 120#64) 8 ∗
       memRegion ((s.sp - 176#64) + 128#64) 8 ∗
       memRegion ((s.sp - 176#64) + 136#64) 8 ∗
       memRegion ((s.sp - 176#64) + 144#64) 8 ∗
       memRegion ((s.sp - 176#64) + 152#64) 8 ∗
       memRegion ((s.sp - 176#64) + 160#64) 8 ∗
       memRegion ((s.sp - 176#64) + 168#64) 8 ∗
       Ad a layer tree typ kp w2 w3 ∗ F) post := by
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z168 => ?_
  refine SepWP.exists_elim fun z160 => ?_
  refine SepWP.exists_elim fun z152 => ?_
  refine SepWP.exists_elim fun z144 => ?_
  refine SepWP.exists_elim fun z136 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z112 => ?_
  refine SepWP.exists_elim fun z96 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  refine SepWP.exists_elim fun z16 => ?_
  refine SepWP.exists_elim fun z8 => ?_
  have hcode := thash32_hasCode
  simp only [Ad] at next ⊢
  wp_sym_steps 23
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm];try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simp only [wp_norm];exact spAligned_sub _ _ hal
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
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

theorem epi (s0 s : State) (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228350#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hs : s.sp = (s0.sp - 176#64)) (hk : KeepRegs [27#5,28#5] s0 s)
    (next : ∀ t : State, t.pc = s0.readReg64 .lr → t.status = .Running →
      t.sp = s0.sp → CalleeSavedPreserved s0 t →
      post t ((((s0.sp - 176#64) + 96#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
       (((s0.sp - 176#64) + 112#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
       (((s0.sp - 176#64) + 120#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
       (((s0.sp - 176#64) + 128#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
       (((s0.sp - 176#64) + 136#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
       (((s0.sp - 176#64) + 144#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
       (((s0.sp - 176#64) + 152#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
       (((s0.sp - 176#64) + 160#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
       (((s0.sp - 176#64) + 168#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗ F)) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s
      ((((s0.sp - 176#64) + 96#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
       (((s0.sp - 176#64) + 112#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
       (((s0.sp - 176#64) + 120#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
       (((s0.sp - 176#64) + 128#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
       (((s0.sp - 176#64) + 136#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
       (((s0.sp - 176#64) + 144#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
       (((s0.sp - 176#64) + 152#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
       (((s0.sp - 176#64) + 160#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
       (((s0.sp - 176#64) + 168#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗ F) post := by
  have hcode := thash32_hasCode
  rw [← hs]
  have sp : s.sp + 176#64 = s0.sp := by rw [hs];bv_omega
  clear hs
  wp_sym_steps 7
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm,hrun]) ?_
  refine cast (congrArg (post _) ?_) (next _ ?_ ?_ ?_ ?_)
  · have e : s0.sp - 176#64 = s.sp := by bv_omega
    rw [e];try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · simpa only [wp_norm] using sp
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm]
    all_goals first | exact hk.2.2 | exact hk.2.1 | exact hk.1 _ (by decide)

end Harness.Sha2.Thash32

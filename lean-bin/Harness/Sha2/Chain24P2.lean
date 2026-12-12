import Harness.Sha2.Chain24Round
import Harness.Sha2.Chain24Sched
import Harness.MemOps
import Harness.Perm
import Harness.Alloc.FinishGrowOk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain24
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

/-- Copy the expanded message and restore the working registers. -/
theorem p2 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hbs : bs.length = 256)
    (a b c d e f g h : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21ff1c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ sf : State, sf.pc = 0x21ff5c#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 (.gpr 11#5) = 0#64 → RegsC sf (a,b,c,d,e,f,g,h) →
      sf.readReg64 (.gpr 27#5) = BitVec.setWidth 64 a →
      sf.readReg64 (.gpr 28#5) = BitVec.setWidth 64 b →
      sf.readReg64 (.gpr 19#5) = BitVec.setWidth 64 c →
      sf.readReg64 (.gpr 25#5) = BitVec.setWidth 64 d →
      sf.readReg64 (.gpr 5#5) = BitVec.setWidth 64 e →
      sf.readReg64 (.gpr 30#5) = BitVec.setWidth 64 f →
      KeepRegs [20#5, 23#5, 24#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 192#64) ↦ₛ bs) ∗ ((s.sp + 448#64) ↦ₛ bs) ∗
         ((s.sp + 56#64) ↦₃₂ b) ∗
       ((s.sp + 60#64) ↦₃₂ c) ∗
       ((s.sp + 64#64) ↦₃₂ d) ∗
       ((s.sp + 68#64) ↦₃₂ f) ∗
       ((s.sp + 72#64) ↦₃₂ a) ∗
       ((s.sp + 76#64) ↦₃₂ h) ∗
       ((s.sp + 80#64) ↦₃₂ g) ∗
       ((s.sp + 84#64) ↦₃₂ e) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 192#64) 256 ∗ ((s.sp + 448#64) ↦ₛ bs) ∗
       ((s.sp + 56#64) ↦₃₂ b) ∗
       ((s.sp + 60#64) ↦₃₂ c) ∗
       ((s.sp + 64#64) ↦₃₂ d) ∗
       ((s.sp + 68#64) ↦₃₂ f) ∗
       ((s.sp + 72#64) ↦₃₂ a) ∗
       ((s.sp + 76#64) ↦₃₂ h) ∗
       ((s.sp + 80#64) ↦₃₂ g) ∗
       ((s.sp + 84#64) ↦₃₂ e) ∗ F) post := by
  have hcode := chain_hasCode
  wp_sym_steps 4
  rw [show memRegion (s.sp + 192#64) 256 = memRegion (s.sp + 192#64) bs.length by rw [hbs]]
  refine call_memcpy hmc _ (s.sp + 192#64) (s.sp + 448#64) bs (by omega) _ 0x21ff2c#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm,hbs]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1 _
  obtain ⟨_,c20,_,_,c23,c24,_,_,_,_,cfp,cv⟩ := hcs1
  simp only [wp_norm] at hsp1 c20 c23 c24 cfp cv
  wp_sym_steps 12
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm,hrun1,hsp1]
  all_goals first
    | (unfold State.spAligned at *; simpa [wp_norm] using hal1)
    | (unfold RegsC; simp [wp_norm])
    | (refine ⟨fun r hr => ?_, ?_, ?_⟩
       · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
         rcases hr with rfl | rfl | rfl <;> simp [wp_norm] <;> assumption
       · simp [wp_norm]; exact cfp
       · simp [wp_norm]; exact cv)

end Harness.Sha2.Chain24

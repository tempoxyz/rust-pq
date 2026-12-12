import Harness.Sha2.Chain32P2
import Harness.Sha2.Sha256FromL1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain32
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 8000000 in
/-- Schedule and compress one block; the original chaining state is still available for addition. -/
theorem middle (hmc : MemcpyOk) (s : State) (B : List (BitVec 8)) (a b c d e f g h : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x226e94#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (k : s.readReg64 (.gpr 23#5) = 0x200708#64) (wt : s.readReg64 (.gpr 24#5) = (s.sp + 432#64))
    (i0 : s.readReg64 (.gpr 8#5) = 0#64)
    (next : ∀ (sf : State) (r : Spec.SHA256.State),
      rounds (Spec.SHA256.schedule B) (a,b,c,d,e,f,g,h) 64 = r →
      sf.pc = 0x226fa8#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 (.gpr 16#5) = BitVec.setWidth 64 r.1 →
      sf.readReg64 (.gpr 15#5) = BitVec.setWidth 64 r.2.1 →
      sf.readReg64 (.gpr 11#5) = BitVec.setWidth 64 r.2.2.1 →
      sf.readReg64 (.gpr 12#5) = BitVec.setWidth 64 r.2.2.2.1 →
      sf.readReg64 (.gpr 18#5) = BitVec.setWidth 64 r.2.2.2.2.1 →
      sf.readReg64 (.gpr 10#5) = BitVec.setWidth 64 r.2.2.2.2.2.1 →
      sf.readReg64 (.gpr 8#5) = BitVec.setWidth 64 r.2.2.2.2.2.2.1 →
      sf.readReg64 (.gpr 9#5) = BitVec.setWidth 64 r.2.2.2.2.2.2.2 →
      sf.readReg64 (.gpr 3#5) = BitVec.setWidth 64 a →
      sf.readReg64 (.gpr 7#5) = BitVec.setWidth 64 b →
      sf.readReg64 (.gpr 5#5) = BitVec.setWidth 64 c →
      sf.readReg64 (.gpr 4#5) = BitVec.setWidth 64 d →
      sf.readReg64 (.gpr 21#5) = BitVec.setWidth 64 e →
      sf.readReg64 (.gpr 30#5) = BitVec.setWidth 64 f →
      sf.readReg64 (.gpr 22#5) = BitVec.setWidth 64 g →
      sf.readReg64 (.gpr 27#5) = BitVec.setWidth 64 h →
      KeepRegs [23#5, 24#5] s sf →
      SepWP Harness.Text.textProg target sf
        (memRegion (s.sp + 176#64) 256 ∗ memRegion (s.sp + 432#64) 256 ∗ KTab ∗ ((s.sp + 72#64) ↦₃₂ b) ∗
       ((s.sp + 76#64) ↦₃₂ c) ∗
       ((s.sp + 80#64) ↦₃₂ d) ∗
       ((s.sp + 84#64) ↦₃₂ f) ∗
       ((s.sp + 88#64) ↦₃₂ g) ∗
       ((s.sp + 92#64) ↦₃₂ h) ∗
       ((s.sp + 96#64) ↦₃₂ a) ∗
       ((s.sp + 100#64) ↦₃₂ e) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 432#64) ↦ₛ enc32 (Spec.SHA256.blockWords B)) ∗
       ((s.sp + 496#64) ↦ₛ List.replicate 192 0#8) ∗
       memRegion (s.sp + 176#64) 256 ∗ KTab ∗ ((s.sp + 72#64) ↦₃₂ b) ∗
       ((s.sp + 76#64) ↦₃₂ c) ∗
       ((s.sp + 80#64) ↦₃₂ d) ∗
       ((s.sp + 84#64) ↦₃₂ f) ∗
       ((s.sp + 88#64) ↦₃₂ g) ∗
       ((s.sp + 92#64) ↦₃₂ h) ∗
       ((s.sp + 96#64) ↦₃₂ a) ∗
       ((s.sp + 100#64) ↦₃₂ e) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (sched_loop (s.sp + 432#64) (Spec.SHA256.blockWords B)
    (blockWords_length B) 48 0 s (memRegion (s.sp + 176#64) 256 ∗ KTab ∗ ((s.sp + 72#64) ↦₃₂ b) ∗
       ((s.sp + 76#64) ↦₃₂ c) ∗
       ((s.sp + 80#64) ↦₃₂ d) ∗
       ((s.sp + 84#64) ↦₃₂ f) ∗
       ((s.sp + 88#64) ↦₃₂ g) ∗
       ((s.sp + 92#64) ↦₃₂ h) ∗
       ((s.sp + 96#64) ↦₃₂ a) ∗
       ((s.sp + 100#64) ↦₃₂ e) ∗ F)
    _ _ rfl (by decide) hpc hrun hal wt i0 ?_)
  · rw [arr0_eq _ _ (blockWords_length B)]
    simp only [BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]
  intro s2 pc2 run2 al2 sp2 k2
  refine Harness.Sha2.Sched.pre_eq ?_ (p2 hmc s2 (enc32 (Spec.SHA256.schedule B))
    (schedule_enc_length B) a b c d e f g h (KTab ∗ F) _ _ pc2 run2 al2 ?_)
  · rw [sp2, arr48_eq]; frame_perm
  intro s3 pc3 run3 al3 sp3 iz regs t0 t1 t2 t3 t4 t5 t6 t7 h6 k3
  refine Harness.Sha2.Sched.pre_eq ?_ (round_loop (s.sp + 176#64) (Spec.SHA256.schedule B)
    (SF256.schedule_length B) (a,b,c,d,e,f,g,h) 64 0 s3
    (((s.sp + 432#64) ↦ₛ enc32 (Spec.SHA256.schedule B)) ∗ ((s.sp + 72#64) ↦₃₂ b) ∗
       ((s.sp + 76#64) ↦₃₂ c) ∗
       ((s.sp + 80#64) ↦₃₂ d) ∗
       ((s.sp + 84#64) ↦₃₂ f) ∗
       ((s.sp + 88#64) ↦₃₂ g) ∗
       ((s.sp + 92#64) ↦₃₂ h) ∗
       ((s.sp + 96#64) ↦₃₂ a) ∗
       ((s.sp + 100#64) ↦₃₂ e) ∗ F)
    _ _ rfl (by decide) pc3 run3 al3 ((k3.1 23#5 (by decide)).trans ((k2.1 23#5 (by decide)).trans k)) (by rw [h6,sp2]) iz regs ?_)
  · rw [sp2,cellsO_enc32]; simp only [Nat.mul_zero, BitVec.add_zero]; frame_perm
  intro sf pc run al sp r r15 rf k4
  obtain ⟨z0,_,z2,z3,z4,_,z6,z7⟩ := r
  refine SepWP.weaken_pre ?_ (next sf _ rfl pc run al (sp.trans (sp3.trans sp2))
    z0 r15 z2 z3 z4 rf z6 z7
    ((k4.1 3#5 (by decide)).trans t0)
    ((k4.1 7#5 (by decide)).trans t1)
    ((k4.1 5#5 (by decide)).trans t2)
    ((k4.1 4#5 (by decide)).trans t3)
    ((k4.1 21#5 (by decide)).trans t4)
    ((k4.1 30#5 (by decide)).trans t5)
    ((k4.1 22#5 (by decide)).trans t6)
    ((k4.1 27#5 (by decide)).trans t7)
    (((k2.mono (by decide)).trans k3).trans (k4.mono (by decide))))
  rw [cellsO_enc32]
  simp only [Nat.mul_zero, BitVec.add_zero]
  sep_frame_apply Harness.Alloc.entails_frame_left
    (pointsToBytes_entails_memRegion_of_length (a := s.sp + 176#64) (schedule_enc_length B))
  sep_frame_apply Harness.Alloc.entails_frame_left
    (pointsToBytes_entails_memRegion_of_length (a := s.sp + 432#64) (schedule_enc_length B))
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Chain32

import Harness.Sha2.Chain24P2
import Harness.Sha2.Sha256FromL1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain24
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 8000000 in
/-- Schedule and compress one block; the original chaining state is still available for addition. -/
theorem middle (hmc : MemcpyOk) (s : State) (B : List (BitVec 8)) (a b c d e f g h : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21fed8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (k : s.readReg64 (.gpr 23#5) = 0x200708#64) (wt : s.readReg64 (.gpr 24#5) = (s.sp + 448#64))
    (cp : s.readReg64 (.gpr 20#5) = (s.sp + 192#64)) (i0 : s.readReg64 (.gpr 8#5) = 0#64)
    (next : ∀ (sf : State) (r : Spec.SHA256.State),
      rounds (Spec.SHA256.schedule B) (a,b,c,d,e,f,g,h) 64 = r →
      sf.pc = 0x21ffe4#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 (.gpr 16#5) = BitVec.setWidth 64 r.1 →
      sf.readReg64 (.gpr 15#5) = BitVec.setWidth 64 r.2.1 →
      sf.readReg64 (.gpr 9#5) = BitVec.setWidth 64 r.2.2.1 →
      sf.readReg64 (.gpr 10#5) = BitVec.setWidth 64 r.2.2.2.1 →
      sf.readReg64 (.gpr 18#5) = BitVec.setWidth 64 r.2.2.2.2.1 →
      sf.readReg64 (.gpr 8#5) = BitVec.setWidth 64 r.2.2.2.2.2.1 →
      sf.readReg64 (.gpr 27#5) = BitVec.setWidth 64 a →
      sf.readReg64 (.gpr 28#5) = BitVec.setWidth 64 b →
      sf.readReg64 (.gpr 19#5) = BitVec.setWidth 64 c →
      sf.readReg64 (.gpr 25#5) = BitVec.setWidth 64 d →
      sf.readReg64 (.gpr 5#5) = BitVec.setWidth 64 e →
      sf.readReg64 (.gpr 30#5) = BitVec.setWidth 64 f →
      KeepRegs [20#5, 23#5, 24#5] s sf →
      SepWP Harness.Text.textProg target sf
        (memRegion (s.sp + 192#64) 256 ∗ memRegion (s.sp + 448#64) 256 ∗ KTab ∗ ((s.sp + 56#64) ↦₃₂ b) ∗
       ((s.sp + 60#64) ↦₃₂ c) ∗
       ((s.sp + 64#64) ↦₃₂ d) ∗
       ((s.sp + 68#64) ↦₃₂ f) ∗
       ((s.sp + 72#64) ↦₃₂ a) ∗
       ((s.sp + 76#64) ↦₃₂ h) ∗
       ((s.sp + 80#64) ↦₃₂ g) ∗
       ((s.sp + 84#64) ↦₃₂ e) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 448#64) ↦ₛ enc32 (Spec.SHA256.blockWords B)) ∗
       ((s.sp + 512#64) ↦ₛ List.replicate 192 0#8) ∗
       memRegion (s.sp + 192#64) 256 ∗ KTab ∗ ((s.sp + 56#64) ↦₃₂ b) ∗
       ((s.sp + 60#64) ↦₃₂ c) ∗
       ((s.sp + 64#64) ↦₃₂ d) ∗
       ((s.sp + 68#64) ↦₃₂ f) ∗
       ((s.sp + 72#64) ↦₃₂ a) ∗
       ((s.sp + 76#64) ↦₃₂ h) ∗
       ((s.sp + 80#64) ↦₃₂ g) ∗
       ((s.sp + 84#64) ↦₃₂ e) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (sched_loop (s.sp + 448#64) (Spec.SHA256.blockWords B)
    (blockWords_length B) 48 0 s (memRegion (s.sp + 192#64) 256 ∗ KTab ∗ ((s.sp + 56#64) ↦₃₂ b) ∗
       ((s.sp + 60#64) ↦₃₂ c) ∗
       ((s.sp + 64#64) ↦₃₂ d) ∗
       ((s.sp + 68#64) ↦₃₂ f) ∗
       ((s.sp + 72#64) ↦₃₂ a) ∗
       ((s.sp + 76#64) ↦₃₂ h) ∗
       ((s.sp + 80#64) ↦₃₂ g) ∗
       ((s.sp + 84#64) ↦₃₂ e) ∗ F)
    _ _ rfl (by decide) hpc hrun hal wt i0 ?_)
  · rw [arr0_eq _ _ (blockWords_length B)]
    simp only [BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]
  intro s2 pc2 run2 al2 sp2 k2
  refine Harness.Sha2.Sched.pre_eq ?_ (p2 hmc s2 (enc32 (Spec.SHA256.schedule B))
    (schedule_enc_length B) a b c d e f g h (KTab ∗ F) _ _ pc2 run2 al2 ?_)
  · rw [sp2, arr48_eq]; frame_perm
  intro s3 pc3 run3 al3 sp3 iz regs t0 t1 t2 t3 t4 t5 k3
  refine Harness.Sha2.Sched.pre_eq ?_ (round_loop (s.sp + 192#64) (Spec.SHA256.schedule B)
    (SF256.schedule_length B) (a,b,c,d,e,f,g,h) 64 0 s3
    (((s.sp + 448#64) ↦ₛ enc32 (Spec.SHA256.schedule B)) ∗ ((s.sp + 56#64) ↦₃₂ b) ∗
       ((s.sp + 60#64) ↦₃₂ c) ∗
       ((s.sp + 64#64) ↦₃₂ d) ∗
       ((s.sp + 68#64) ↦₃₂ f) ∗
       ((s.sp + 72#64) ↦₃₂ a) ∗
       ((s.sp + 76#64) ↦₃₂ h) ∗
       ((s.sp + 80#64) ↦₃₂ g) ∗
       ((s.sp + 84#64) ↦₃₂ e) ∗ F)
    _ _ rfl (by decide) pc3 run3 al3 ((k3.1 23#5 (by decide)).trans ((k2.1 23#5 (by decide)).trans k)) ((k3.1 20#5 (by decide)).trans ((k2.1 20#5 (by decide)).trans cp)) iz regs ?_)
  · rw [sp2,cellsO_enc32]; simp only [Nat.mul_zero, BitVec.add_zero]; frame_perm
  intro sf pc run al sp r r15 rf k4
  obtain ⟨z0,_,z2,z3,z4,_,z6,z7⟩ := r
  refine SepWP.weaken_pre ?_ (next sf _ rfl pc run al (sp.trans (sp3.trans sp2))
    z0 r15 z2 z3 z4 rf
    ((k4.1 27#5 (by decide)).trans t0)
    ((k4.1 28#5 (by decide)).trans t1)
    ((k4.1 19#5 (by decide)).trans t2)
    ((k4.1 25#5 (by decide)).trans t3)
    ((k4.1 5#5 (by decide)).trans t4)
    ((k4.1 30#5 (by decide)).trans t5)
    (((k2.mono (by decide)).trans k3).trans (k4.mono (by decide))))
  rw [cellsO_enc32]
  simp only [Nat.mul_zero, BitVec.add_zero]
  sep_frame_apply Harness.Alloc.entails_frame_left
    (pointsToBytes_entails_memRegion_of_length (a := s.sp + 192#64) (schedule_enc_length B))
  sep_frame_apply Harness.Alloc.entails_frame_left
    (pointsToBytes_entails_memRegion_of_length (a := s.sp + 448#64) (schedule_enc_length B))
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Chain24

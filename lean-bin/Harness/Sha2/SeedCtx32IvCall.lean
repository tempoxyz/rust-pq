import Harness.Sha2.SeedCtx32Iv
import Harness.Sha2.SeedCtx32Spec
import Harness.Alloc.FinishGrowOk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.SeedCtx32
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

open Harness.Sha2.Kg32

abbrev block512 (seed : List (BitVec 8)) := seed ++ List.replicate 96 0#8

theorem as_words (a : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) (w0 w1 w2 w3 : BitVec 64)
    (hw0 : unpack64 w0 = [b0, b1, b2, b3, b4, b5, b6, b7])
    (hw1 : unpack64 w1 = [b8, b9, b10, b11, b12, b13, b14, b15])
    (hw2 : unpack64 w2 = [b16, b17, b18, b19, b20, b21, b22, b23])
    (hw3 : unpack64 w3 = [b24, b25, b26, b27, b28, b29, b30, b31]) :
    (a ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) =
      (a ↦₆₄ w0) ∗
       ((a + 8#64) ↦₆₄ w1) ∗
       ((a + 16#64) ↦₆₄ w2) ∗
       ((a + 24#64) ↦₆₄ w3) := by
  simp only [pointsTo64_eq_pointsToBytes,hw0,hw1,hw2,hw3,pointsToBytes_cons,pointsToBytes_nil,
    sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
/-- Repack PK.seed, then invoke the linked compressor reading the real read-only IV. -/
theorem ivCall (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (pk : BitVec 64)
    (seed : List (BitVec 8)) (h : seed.length = 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2248dc#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hpk : s.readReg64 (.gpr 20#5) = pk)
    (next : ∀ sf : State, sf.pc = 0x224a20#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 160#64) ↦ₛ C512.enc64 (seedSt512 seed)) ∗ memRegion (s.sp + 32#64) 128 ∗
         (pk ↦ₛ seed) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ (0x2002b0#64 ↦₆₄ᵣ* Spec.SHA512.H0) ∗ stackFrameAt s.sp 1376 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((pk ↦ₛ seed) ∗ memRegion (s.sp + 32#64) 32 ∗ ((s.sp + 64#64) ↦ₛ List.replicate 96 0#8) ∗
       memRegion (s.sp + 160#64) 64 ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ (0x2002b0#64 ↦₆₄ᵣ* Spec.SHA512.H0) ∗ stackFrameAt s.sp 1376 ∗ F) post := by
  have hb : (block512 seed).length = 128 := by simp [block512,h]
  have hc := SF.call_c512_with true (C512.c512With_ok true hms hmc)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31, seed = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] :=
    match seed, h with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31], _ => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31,rfl⟩
  rw [memRegion_split' (b := s.sp + 32#64) (N := 32) (n := 8) (k := 24) (b' := s.sp + 40#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 40#64) (N := 24) (n := 8) (k := 16) (b' := s.sp + 48#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 48#64) (N := 16) (n := 8) (k := 8) (b' := s.sp + 56#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun v3 => ?_
  refine SepWP.exists_elim fun v2 => ?_
  refine SepWP.exists_elim fun v1 => ?_
  refine SepWP.exists_elim fun v0 => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (load512 s pk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 v0 v1 v2 v3
    (((s.sp + 64#64) ↦ₛ List.replicate 96 0#8) ∗ memRegion (s.sp + 160#64) 64 ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ (0x2002b0#64 ↦₆₄ᵣ* Spec.SHA512.H0) ∗ stackFrameAt s.sp 1376 ∗ F)
    _ _ hpc hrun hal hpk ?_)
  · frame_perm
  intro t pc run al sp lr h0 h1 h2 h3 h4 k w0 w1 w2 w3 hw0 hw1 hw2 hw3
  refine Harness.Sha2.Sched.pre_eq ?_ (hc t (s.sp + 160#64) 0x2002b0#64 (s.sp + 32#64)
    Spec.SHA512.H0 (block512 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) 0 (by rw [hb]; decide) (by rw [hb]; decide) rfl
    ((pk ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ F) _ _ _ pc run al lr h0 h1 h2 (by rw [hb]; exact h3) h4 ?_)
  · simp only [C512.stateMem,ite_true,block512,sp]
    rw [pointsToBytes_append, as_words _ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 w0 w1 w2 w3 hw0 hw1 hw2 hw3]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd,BitVec.add_assoc,BitVec.reduceAdd]
    frame_perm
  intro sf pcf runf alf spf cs
  refine SepWP.weaken_pre ?_ (next sf pcf runf alf (spf.trans sp)
    (k.trans (KeepRegsV.of_calleeSaved (by decide) cs)))
  rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hb), sp]
  simp only [C512.stateMem,ite_true,seedSt512]
  sep_frame_apply Harness.Alloc.entails_frame_left
    (pointsToBytes_entails_memRegion_of_length (a := s.sp + 32#64) hb)
  exact Entails.of_eq (by unfold block512; frame_perm)

end Harness.Sha2.SeedCtx32

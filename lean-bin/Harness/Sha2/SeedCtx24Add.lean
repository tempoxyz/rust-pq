import Harness.Sha2.SeedCtx24Rounds
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.SeedCtx24
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

/-- The result of the first compression lives in x21 through x28 during SHA-512. -/
def Fed (s : State) (r : Spec.SHA256.State) : Prop :=
  s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (r.1 + 0x6a09e667#32) ∧
  s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (r.2.1 + 0xbb67ae85#32) ∧
  s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 (r.2.2.1 + 0x3c6ef372#32) ∧
  s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 (r.2.2.2.1 + 0xa54ff53a#32) ∧
  s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (r.2.2.2.2.1 + 0x510e527f#32) ∧
  s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (r.2.2.2.2.2.1 + 0x9b05688c#32) ∧
  s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 (r.2.2.2.2.2.2.1 + 0x1f83d9ab#32) ∧
  s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (r.2.2.2.2.2.2.2 + 0x5be0cd19#32)

theorem Fed.keep {s t : State} {r : Spec.SHA256.State} (f : Fed s r)
    (h : KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s t) : Fed t r := by
  unfold Fed at *
  rw [h.1 21#5 (by decide), h.1 22#5 (by decide), h.1 23#5 (by decide), h.1 24#5 (by decide), h.1 25#5 (by decide), h.1 26#5 (by decide), h.1 27#5 (by decide), h.1 28#5 (by decide)]
  exact f

set_option maxHeartbeats 16000000 in
theorem feed (hms : MemsetOk) (s : State) (r : Spec.SHA256.State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21db7c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hr : RegsC s r) (hc : HC s)
    (h5 : s.readReg64 (.gpr 5#5) = BitVec.setWidth 64 r.2.1)
    (h2 : s.readReg64 (.gpr 2#5) = BitVec.setWidth 64 r.2.2.2.2.2.1)
    (next : ∀ sf : State, sf.pc = 0x21dbbc#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → Fed sf r → KeepRegsV [19#5,20#5] s sf →
      SepWP Harness.Text.textProg target sf
        (memRegion (s.sp + 144#64) 64 ∗ ((s.sp + 40#64) ↦ₛ List.replicate 104 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 144#64) 64 ∗ memRegion (s.sp + 40#64) 104 ∗ F) post := by
  have hcode := seedCtx_hasCode
  obtain ⟨h7,h6,h1,h18,h25,h21,h17,h0⟩ := hr
  obtain ⟨h13,h11,h16,h9,h12,h8,h14,h10⟩ := hc
  rw [memRegion_split' (b := s.sp + 144#64) (N := 64) (n := 8) (k := 56) (b' := s.sp + 152#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 152#64) (N := 56) (n := 8) (k := 48) (b' := s.sp + 160#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 160#64) (N := 48) (n := 8) (k := 40) (b' := s.sp + 168#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 168#64) (N := 40) (n := 8) (k := 32) (b' := s.sp + 176#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 176#64) (N := 32) (n := 8) (k := 24) (b' := s.sp + 184#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 184#64) (N := 24) (n := 8) (k := 16) (b' := s.sp + 192#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 192#64) (N := 16) (n := 8) (k := 8) (b' := s.sp + 200#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun u7 => ?_
  refine SepWP.exists_elim fun u6 => ?_
  refine SepWP.exists_elim fun u5 => ?_
  refine SepWP.exists_elim fun u4 => ?_
  refine SepWP.exists_elim fun u3 => ?_
  refine SepWP.exists_elim fun u2 => ?_
  refine SepWP.exists_elim fun u1 => ?_
  refine SepWP.exists_elim fun u0 => ?_
  wp_sym_steps 16
  wp_reframe [memRegion (s.sp + 40#64) 104]
  refine call_memset hms _ (s.sp + 40#64) 0#8 104 (by decide) _ 0x21dbbc#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf pc run al sp k _
  obtain ⟨c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,_,cv⟩ := k
  simp only [wp_norm] at sp c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cv
  refine SepWP.weaken_pre ?_ (next sf pc run al sp ?_ ?_)
  · rw [memRegion_split' (b := s.sp + 144#64) (N := 64) (n := 8) (k := 56) (b' := s.sp + 152#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 152#64) (N := 56) (n := 8) (k := 48) (b' := s.sp + 160#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 160#64) (N := 48) (n := 8) (k := 40) (b' := s.sp + 168#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 168#64) (N := 40) (n := 8) (k := 32) (b' := s.sp + 176#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 176#64) (N := 32) (n := 8) (k := 24) (b' := s.sp + 184#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 184#64) (N := 24) (n := 8) (k := 16) (b' := s.sp + 192#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 192#64) (N := 16) (n := 8) (k := 8) (b' := s.sp + 200#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 144#64) 0#64)
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 152#64) 0#64)
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 160#64) 0#64)
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 168#64) 0#64)
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 176#64) 0#64)
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 184#64) 0#64)
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 192#64) 0#64)
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp + 200#64) 0#64)
    exact Entails.of_eq (by frame_perm)
  · simp only [Fed, c21,c22,c23,c24,c25,c26,c27,c28,
      wp_norm,true_and]
  · exact ⟨by intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption, trivial,cv⟩

end Harness.Sha2.SeedCtx24

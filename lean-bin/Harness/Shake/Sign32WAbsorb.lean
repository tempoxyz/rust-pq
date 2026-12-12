/- Absorb one chain value and finish SHAKE, with a reusable frame for the signer. -/
import Harness.Shake.Sign32WStart
import Harness.Shake.Sign32Take
import Harness.Shake.Sign32Loops
import Harness.Shake.Xmss24Chain
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

abbrev KWa : List (BitVec 5) := [19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem wabsorb (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (k : Nat) (hA : A.length = 25)
    (hk : k < 136) (m : List (BitVec 8)) (hm : m.length = 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ff64#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = s.sp + 512#64)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 448#64)
    (h22 : s.readReg64 (.gpr 22#5) = s.sp + 928#64)
    (hcopy : s.readReg64 (.gpr 25#5) = s.sp + 720#64)
    (hnext : ∀ sf : State, sf.pc = 0x22ff20#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs KWa s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 928#64) ↦ₛ
           Sponge.finishRef (Sponge.absorbL (A, k) m).1 (Sponge.absorbL (A, k) m).2 32) ∗
         memRegion (s.sp + 448#64) 32 ∗
         memRegion (s.sp + 512#64) 208 ∗ memRegion (s.sp + 720#64) 208 ∗
         rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 512#64) ↦₆₄* A) ∗ ((s.sp + 712#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((s.sp + 448#64) ↦ₛ m) ∗ memRegion (s.sp + 928#64) 32 ∗
       memRegion (s.sp + 720#64) 208 ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := sign32_hasCode
  rw [Xmss24.f512]
  wp_sym_steps 3
  refine sepWP_of_pre_eq ?_ (ps32_loop m hm 31 _ (s.sp + 512#64) (s.sp + 448#64)
    A k 0 (memRegion (s.sp + 928#64) 32 ∗ memRegion (s.sp + 720#64) 208 ∗
      stackFrameAt (s.sp - 176#64) 336 ∗ F)
    target post hA hk rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_ps32, wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, h20]
  · simp [wp_norm, h19]
  intro s1 hpc1 hrun1 hal1 hsp1 hx81 hx201 hx191 hkeep
  simp only [Inv_ps32, wp_norm, List.drop_zero] at hsp1 hkeep ⊢
  have hbuf : s1.readReg64 (.gpr 22#5) = s1.sp + 928#64 := by
    rw [hkeep.1 22#5 (by decide), hsp1]
    simp [wp_norm, h22]
  have hcp : s1.readReg64 (.gpr 25#5) = s1.sp + 720#64 := by
    rw [hkeep.1 25#5 (by decide), hsp1]
    simp [wp_norm, hcopy]
  refine sepWP_of_pre_eq ?_ (takeF hmc s1 (Sponge.absorbL (A,k) m).1
    (Sponge.absorbL_length _ _ hA) (Sponge.absorbL (A,k) m).2 (Sponge.absorbL_pos _ _ hk)
    (((s.sp + 448#64) ↦ₛ m) ∗ stackFrameAt (s.sp - 176#64) 336 ∗ F)
    target post hpc1 hrun1 hal1 hcp hbuf ?_)
  · rw [hsp1]
    first | frame_perm | (simp only [wp_norm]; frame_perm)
  intro s2 hpc2 hrun2 hal2 hsp2 hkeep2
  refine SepWP.weaken_pre ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hsp1)
    (KeepRegs.trans (b := s1) ?_ hkeep2))
  · rw [Xmss24.f512, hsp1]
    sep_frame_apply entails_frame_left (pointsToBytes_entails_memRegion_of_length (a := s.sp + 448#64) hm)
    exact Entails.of_eq (by frame_perm)
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KWa, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;>
        simp [wp_norm, hx201, hx191, h19, h20, hkeep.1 22#5 (by decide), hkeep.1 23#5 (by decide),
          hkeep.1 24#5 (by decide), hkeep.1 25#5 (by decide), hkeep.1 26#5 (by decide),
          hkeep.1 27#5 (by decide), hkeep.1 28#5 (by decide)]
    · simpa only [wp_norm] using hkeep.2.1
    · simpa only [wp_norm] using hkeep.2.2

end Harness.Shake.Sign32

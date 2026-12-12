/- Full compression contract on the shared, pinned program. -/
import Harness.Sha2.Portable.Leave
import Harness.Sha2.Portable.Constants

open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched

namespace Harness.Sha2.Portable
arm64_proof_prelude

/-- Indirect 32-byte result x8, state pointer x0, Rust slice x1:x2, offset x3.
The state and slice are returned unchanged. The read-only K assertion is
provided by `constants_loaded`. The 592 bytes include the complete callee frame. -/
def compressSpec : Spec (BitVec 64 × BitVec 64 × List (BitVec 32) ×
    BitVec 64 × List (BitVec 8) × Nat) where
  pre := fun (out, p, st, data, bs, off) s =>
    ⌜s.readReg64 (.gpr 0#5) = p ∧ s.readReg64 (.gpr 1#5) = data ∧
      s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 bs.length ∧
      s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 off ∧ s.readReg64 (.gpr 8#5) = out ∧
      st.length = 8 ∧ off + 64 ≤ bs.length ∧ bs.length < 2 ^ 64⌝ ∗
    memRegion out 32 ∗ (p ↦ₛ enc32 st) ∗ (data ↦ₛ bs) ∗ portableK ∗ stackFrameAt s.sp 592
  post := fun (out, p, st, data, bs, off) s _ =>
    (out ↦ₛ enc32 (Spec.SHA256.compress st ((bs.drop off).take 64))) ∗
    (p ↦ₛ enc32 st) ∗ (data ↦ₛ bs) ∗ portableK ∗ stackFrameAt s.sp 592

theorem compress_frame (sp : BitVec 64) :
    stackFrameAt sp 592 =
      (memRegion (sp - 320#64) 256 ∗ memRegion (sp - 320#64 + 256#64) 64) ∗
      stackFrameAt (sp - 320#64) 272 := by
  rw [show stackFrameAt sp 592 = _ from stackFrameAt_split sp 320 272,
      stackFrameAt_eq_memRegion sp 320 (by decide), memRegion_split_le _ 256 320 (by decide) (by decide)]

theorem close_compress (s : State) (blk : List (BitVec 8)) :
    ((s.sp - 320#64) ↦ₛ enc32 (Spec.SHA256.schedule blk)) ∗
      ((s.sp - 320#64 + 256#64) ↦₆₄* saves s) ∗ stackFrameAt (s.sp - 320#64) 272 ⊢
    stackFrameAt s.sp 592 := by
  rw [compress_frame, ← sepConj_assoc]
  exact sepConj_mono_left (sepConj_mono (pointsToBytes_entails_memRegion_of_length (schedule_enc_length blk))
    (pointsToWords64_entails_memRegion (saves s) _ (by simp [saves])))

set_option maxHeartbeats 16000000 in
/-- Both this contract and its callee are unconditionally established for
the same `textProg`; clients can apply `SepWP.call_subroutine_frame` directly. -/
theorem compress_portable_ok : subroutine_ok Harness.Text.textProg 0x234638#64 compressSpec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, p, st, data, bs, off⟩ R s0 hpc hrun hpre hal
  simp only [compressSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx8, hst, hoff, hlen⟩, hm⟩ := hpre
  obtain ⟨a,b,c,d,e,f,g,h,rfl⟩ := SF256.list8 st hst
  let frame := s0.sp - 320#64
  let blk := (bs.drop off).take 64
  let input := p ↦ₛ enc32 [a,b,c,d,e,f,g,h]
  rw [compress_frame, memRegion_eq_exists_bytes (frame + 256#64) 64 (by decide),
    memRegion_eq_exists_bytes out 32 (by decide)] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨saveBytes, old, hm⟩ := hm
  have hm2 : s0.mem ⊨ ⌜saveBytes.length = 64⌝ ∗ ⌜old.length = 32⌝ ∗
      ((((frame + 256#64) ↦ₛ saveBytes) ∗ memRegion frame 256 ∗ (data ↦ₛ bs) ∗
        stackFrameAt frame 272 ∗ input ∗ portableK ∗ (out ↦ₛ old)) ∗ R) :=
    Satisfies.mono (Entails.of_eq (by unfold frame input; ac_rfl)) hm
  clear hm
  simp only [satisfies_pure_sepConj] at hm2
  obtain ⟨hsave, ho, hm⟩ := hm2
  obtain ⟨save, hsave8, rfl⟩ := exists_unpackL 8 saveBytes hsave
  rw [← pointsToWords64_eq_pointsToBytes] at hm
  refine ⟨_, hm, ?_⟩
  clear hm
  refine enter s0 p data out off bs.length hoff hlen save hsave8 _ _ _ hpc hrun hal
    hx0 hx1 hx2 hx3 hx8 ?_
  intro s1 hp1 hr1 ha1 hs1 hlr h0 h1 h2 h8 h19 h20 h21 hk1
  let saved := (frame + 256#64) ↦₆₄* saves s0
  refine pre_eq ?_ (call_schedule s1 frame data bs off hoff hlen
    (input ∗ portableK ∗ (out ↦ₛ old) ∗ saved) _ _ _ hp1 hr1 ha1 hlr h0 h1 h2 h8 ?_)
  · rw [hs1]; unfold saved frame; ac_rfl
  intro s2 hp2 hr2 ha2 hs2 hc
  have hk2 := KeepRegs.of_calleeSaved (rs := live) (by decide) hc
  let remain := (data ↦ₛ bs) ∗ stackFrameAt frame 272 ∗ (out ↦ₛ old) ∗ saved
  refine pre_eq ?_ (load_state s2 p a b c d e f g h
    ((frame ↦ₛ enc32 (Spec.SHA256.schedule blk)) ∗ portableK ∗ remain)
    _ _ hp2 hr2 ha2 (hc.2.1.trans h20) ?_)
  · rw [hs1]; unfold remain input blk frame; ac_rfl
  intro s3 hp3 hr3 ha3 hs3 hK hzero hw hi hk3
  have hptr := (hk3.1 21#5 (by decide)).trans ((hk2.1 21#5 (by decide)).trans h21)
  refine pre_eq ?_ (round_loop frame (Spec.SHA256.schedule blk) (SF256.schedule_length blk)
    (a,b,c,d,e,f,g,h) 64 0 s3 (input ∗ remain) _ _ rfl (by decide) hp3 hr3 ha3 hK
    hptr hzero hw ?_)
  · rw [← stateCells]; unfold input; ac_rfl
  intro s4 hp4 hr4 ha4 hs4 hw4 hb hf hk4
  have hs : s4.sp = frame := hs4.trans (hs3.trans (hs2.trans hs1))
  have hkeep := hk2.trans hk3
  have hout := (hk4.1 19#5 (by decide)).trans ((hkeep.1 19#5 (by decide)).trans h19)
  have hk : KeepRegs upper s0 s4 :=
    (hk1.trans (hkeep.mono (by decide))).trans (hk4.mono (by decide))
  refine pre_eq ?_ (leave s0 s4 out a b c d e f g h blk old ho _ rfl
    (input ∗ (data ↦ₛ bs) ∗ portableK ∗ (frame ↦ₛ enc32 (Spec.SHA256.schedule blk)) ∗
      stackFrameAt frame 272) _ _ hp4 hr4 ha4 hout (initial_keep hi hk4) hw4 hb hf hk ?_)
  · rw [← stateCells, hs]; unfold remain saved; ac_rfl
  intro sf hpf hrf hsf hcs
  refine SepWP.done hpf hrf ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, hcs⟩
  · simp only [compressSpec]
    refine Entails.trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (close_compress s0 blk)))))
    rw [hs]; unfold input frame blk; ac_rfl
  · rw [hsf, hs]; exact BitVec.sub_add_cancel _ _

end Harness.Sha2.Portable

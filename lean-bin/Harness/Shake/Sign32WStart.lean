/- Set the WOTS_HASH address and call the linked SHAKE prefix routine. -/
import Harness.Shake.Sign32Code
import Harness.Shake.Sign32Blk
import Harness.Shake.Thash32Ok
import Harness.Shake.Xmss16Wots
import Harness.Perm
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.Xmss16 (Cells sepWP_mem28 at_mem)

abbrev KWh : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem wstart (hs : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 32) (tr : BitVec 64) (L leaf c j : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ff38#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (ht : s.readReg64 (.gpr 21#5) = tr)
    (hl : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 L)
    (hc : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 c)
    (hj : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 j)
    (hnext : ∀ sf : State, sf.pc = 0x22ff64#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs KWh s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 512#64) ↦₆₄* (result seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)).1) ∗
         ((s.sp + 712#64) ↦₆₄ BitVec.ofNat 64 (result seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)).2) ∗
         memRegion (s.sp + 480#64) 28 ∗ ((s.sp + 280#64) ↦ₛ seed) ∗
         ((s.sp + 120#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 480#64) 28 ∗ memRegion (s.sp + 512#64) 208 ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 120#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := sign32_hasCode
  refine sepWP_mem28 fun z0 z1 z2 z3 z4 z5 => ?_
  simp only [Cells, sepConj_assoc]
  wp_sym_steps 11
  rw [show s.sp + 480#64 + 12#64 = s.sp + 480#64 + 8#64 + 4#64 by bv_omega, Xmss16.merge32R]
  refine sepWP_of_pre_eq ?_ (Thash32.call_start hs _ (s.sp + 512#64) (s.sp + 280#64)
    (s.sp + 480#64) seed hseed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf)
    (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)
    (((s.sp + 120#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗ F)
    0x22ff64#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At, tr32, Tables]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine SepWP.weaken_pre ?_ (hnext sf hpcf hrunf half hspf ⟨fun r hr => ?_, cfp, cv⟩)
  · simp only [wp_norm, BitVec.add_assoc, BitVec.reduceAdd]
    sep_frame_apply entails_frame_left (at_mem (s.sp + 480#64) tr (BitVec.ofNat 32 L)
      0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) (BitVec.ofNat 32 j))
    exact Entails.of_eq (by first | frame_perm | (simp only [Tables, At] <;> frame_perm))
  · simp only [KWh, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> assumption

end Harness.Shake.Sign32

/- Initialize the layer controls and scratch slots from the decoded message indices. -/
import Harness.Shake.Sign32Finish
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.SignWide

def InitSlots (sp : BitVec 64) (hp : Nat) : SepProp :=
  memRegion (sp + 24#64) 8 ∗
  memRegion (sp + 32#64) 8 ∗
  memRegion (sp + 40#64) 8 ∗
  memRegion (sp + 48#64) 8 ∗
  memRegion (sp + 120#64) 8 ∗
  ((sp + 72#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗ ((sp + 80#64) ↦₆₄ BitVec.ofNat 64 hp)

theorem and3f (hp : Nat) (hp32 : hp < 32) : BitVec.ofNat 64 hp &&& 0x3f#64 = BitVec.ofNat 64 hp := by
  have h := Sign16.and_mask hp 6 (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (by omega : hp < 2 ^ 6)] at h
  exact h

set_option maxHeartbeats 16000000 in
theorem setup (s : State) (leaf hp : Nat) (hp32 : hp < 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (pc : s.pc = 0x22fe50#64) (run : s.status = .Running) (al : s.spAligned = true)
    (h20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 leaf)
    (h21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 hp)
    (next : ∀ sf : State, sf.pc = 0x22fe8c#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → calleeSavedVRegs sf = calleeSavedVRegs s →
      sf.readReg64 (.gpr 23#5) = s.readReg64 (.gpr 23#5) →
      sf.readReg64 (.gpr 24#5) = s.readReg64 (.gpr 24#5) → LayerRegs sf 0 →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
         ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 (2^hp-1)) ∗
         ((s.sp + 120#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
         ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((s.sp + 24#64) ↦₆₄ 1#64) ∗ ((s.sp + 48#64) ↦₆₄ 0#64) ∗
         ((s.sp + 72#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗ F) post) :
    SepWP Harness.Text.textProg target s (InitSlots s.sp hp ∗ F) post := by
  have hcode := sign32_hasCode
  simp only [InitSlots, sepConj_assoc]
  wp_reframe [memRegion (s.sp + 24#64) 8]
  refine open8 fun u24 => ?_
  wp_reframe [memRegion (s.sp + 32#64) 8]
  refine open8 fun u32 => ?_
  wp_reframe [memRegion (s.sp + 40#64) 8]
  refine open8 fun u40 => ?_
  wp_reframe [memRegion (s.sp + 48#64) 8]
  refine open8 fun u48 => ?_
  wp_reframe [memRegion (s.sp + 120#64) 8]
  refine open8 fun u120 => ?_
  wp_sym_steps 15
  refine sepWP_of_pre_eq ?_ (next _ (by simp [wp_norm]) (by simp [wp_norm, run])
    (by unfold State.spAligned at *; simpa [wp_norm] using al) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [LayerRegs, wp_norm]))
  simp only [wp_norm, h20, h21,  BitVec.not_not, and3f hp hp32]
  frame_perm

end Harness.Shake.Sign32

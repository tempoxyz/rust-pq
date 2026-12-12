/- Forward the n squeezed bytes to H_msg and set up its other arguments. -/
import Harness.Shake.Sign24Take
import Harness.Shake.Xpk24Core
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
open Harness.Shake.Xmss16 (atom_weaken)
open Harness.Shake.Xmss24 (sepWP_mem24 exists_unpack64_of_length_24)

namespace Harness.Shake.Sign24

arm64_proof_prelude

abbrev KpP : List (BitVec 5) := [20#5,22#5,24#5,25#5,26#5,27#5,28#5]

set_option maxHeartbeats 16000000 in
theorem deliver (s : State) (bs : List (BitVec 8)) (hbs : bs.length = 24) (p m : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d0d4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = p)
    (hnext : ∀ sf : State, sf.pc = 0x22d108#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 .x0 = s.sp + 184#64 → sf.readReg64 .x1 = m →
      sf.readReg64 .x2 = s.sp + 160#64 → sf.readReg64 (.gpr 3#5) = 0x1244672#64 →
      sf.readReg64 (.gpr 4#5) = 0x124468a#64 →
      sf.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 22#5) →
      sf.readReg64 (.gpr 6#5) = s.readReg64 (.gpr 20#5) →
      sf.readReg64 (.gpr 23#5) = 0x1244672#64 → KeepRegs KpP s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 160#64) ↦ₛ bs) ∗ ((s.sp + 408#64) ↦ₛ bs) ∗ ((p+8#64) ↦₆₄ᵣ m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 160#64) 24 ∗ ((s.sp + 408#64) ↦ₛ bs) ∗ ((p+8#64) ↦₆₄ᵣ m) ∗ F) post := by
  have hcode := sign24_hasCode
  obtain ⟨w0, w1, w2, _, hw⟩ := exists_unpack64_of_length_24 hbs
  refine sepWP_mem24 fun v0 v1 v2 => ?_
  rw [hw]
  simp only [BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]
  wp_sym_steps 13
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm,hrun])
    (by unfold State.spAligned at *;simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [hw,hw]
    simp only [wp_norm,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]
    all_goals ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KpP,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Sign24

/- Copy a hash result to the chain value, advance the counter, and branch on the digit. -/
import Harness.Shake.Sign24Send
import Harness.Perm
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start24

namespace Harness.Shake.Sign24

arm64_proof_prelude

open Harness.Shake.Xmss24 (sepWP_mem24 exists_unpack64_of_length_24)

abbrev KMv : List (BitVec 5) := [19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
theorem wmove (s : State) (bs : List (BitVec 8)) (hb : bs.length = 24) (tr : BitVec 64)
    (j dg : Nat) (hj : j < dg) (hdg : dg < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d624#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hxj : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 j)
    (hxd : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 dg)
    (hnext : ∀ sf : State,
      sf.pc = (if j+1 = dg then 0x22d780#64 else 0x22d648#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (j+1) →
      sf.readReg64 (.gpr 21#5) = tr → KeepRegsV KMv s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 384#64) ↦ₛ bs) ∗ ((s.sp + 856#64) ↦ₛ bs) ∗ ((s.sp + 96#64) ↦₆₄ tr) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 384#64) 24 ∗ ((s.sp + 856#64) ↦ₛ bs) ∗ ((s.sp + 96#64) ↦₆₄ tr) ∗ F) post := by
  have hcode := sign24_hasCode
  obtain ⟨w0, w1, w2, _, hw⟩ := exists_unpack64_of_length_24 hb
  refine sepWP_mem24 fun v0 v1 v2 => ?_
  rw [hw]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  wp_sym_steps 9
  have hj1 : BitVec.setWidth 32 (BitVec.ofNat 64 j) + 1#32 = BitVec.ofNat 32 (j + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [hj1]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) ?_ (by simp [wp_norm]) ?_)
  · rw [hw, hw]
    simp only [wp_norm, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    all_goals frame_perm
  · have hiff : BitVec.ofNat 32 (j + 1) = BitVec.ofNat 32 dg → j + 1 = dg := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    by_cases h : j + 1 = dg
    · simp [wp_norm, h]
    · simp [wp_norm]; rw [ite_eq_right h, ite_eq_right (fun e => h (hiff e))]
  · apply BitVec.eq_of_toNat_eq
    simp [wp_norm, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KMv, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Sign24

import Harness.Sha2.ThashVals32Code
import Harness.Sha2.ThashVals16NeonA
import Harness.Sha2.Kg32Base
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.ThashVals32
open Harness.Sha2.Kg32 Harness.Adrs
open Harness.Sha2.ThashVals16
arm64_proof_prelude

theorem orOne (x : BitVec 64) (h : (x &&& 15#64) = 0#64) : x + 32#64 ||| 1#64 = x + 33#64 := by
  have h' : (x &&& 15#64).toNat = 0 := by rw [h]; rfl
  rw [BitVec.toNat_and] at h'
  change x.toNat &&& 15 = 0 at h'
  have e : x.toNat &&& 15 = x.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod x.toNat 4
  have h2 : (x + 32#64) &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_add]
    change ((x.toNat + 32) % 2 ^ 64 &&& 1) = 0
    rw [Nat.and_one_is_mod]
    omega
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h2, BitVec.add_assoc]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- 0x227ae0 to 0x227b3c: the address fields loaded, the tree's byte-swap broadcast and shifted. -/
theorem nA (s : State) (a bp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227ae0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx22 : s.readReg64 (.gpr 22#5) = a) (hx23 : s.readReg64 (.gpr 23#5) = s.sp + 32#64)
    (hx21 : s.readReg64 (.gpr 21#5) = bp)
    (hnext : ∀ s' : State, s'.pc = 0x227b3c#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readVReg128 0#5 = (rev64 tree >>> 40) ++ (rev64 tree >>> 32) →
      s'.readVReg128 1#5 = (rev64 tree >>> 24) ++ (rev64 tree >>> 16) →
      s'.readVReg128 3#5 = (rev64 tree >>> 8) ++ rev64 tree →
      s'.readVReg128 4#5 = (rev64 tree >>> 56) ++ (rev64 tree >>> 48) →
      s'.readVReg128 2#5 = 0#64 ++ be32 w2 ++ be32 kp →
      s'.readReg64 (.gpr 21#5) = bp + 22#64 →
      s'.readReg64 (.gpr 9#5) = 0x200000#64 →
      s'.readReg64 (.gpr 12#5) = s.sp + 33#64 →
      s'.readReg64 (.gpr 8#5) = BitVec.zeroExtend 64 typ ||| BitVec.zeroExtend 64 kp <<< 32 →
      s'.readReg64 (.gpr 10#5) = BitVec.zeroExtend 64 w3 →
      KeepRegs [19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗ F) post) :
    SepWP Harness.Text.textProg target s (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗ F) post := by
  have hcode := tv_hasCode
  have hor : s.sp + 32#64 ||| 1#64 = s.sp + 33#64 := by
    have h := hal; simp only [State.spAligned, beq_iff_eq] at h; exact orOne _ h
  simp only [Ad, Tables, Tab2] at hnext ⊢
  wp_sym_steps 5
  rw [join64]
  wp_sym_steps 10
  rw [← join64]
  wp_sym_steps 8
  apply hnext
  all_goals try (simp [wp_norm, hrun]; done)
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false]
    clear hnext hor hx23 hx21 hx22 hpc hal hrun hcode; vq2
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]


end Harness.Sha2.ThashVals32

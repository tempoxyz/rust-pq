import Harness.Sha2.Vfy32Code
import Harness.Shake.Ht32Tail
import Harness.Shake.Ht24Tail
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Shake.Climb32 Harness.Shake.Ht16
arm64_proof_prelude

abbrev KT : List (BitVec 5) := [19#5, 20#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 64000000 in
/-- Copy the recovered n-byte root into the current node and advance
both the layer cursor and the tree address. -/
theorem vtail (s : State) (out node : List (BitVec 8)) (hout : out.length = 32)
    (hnode : node.length = 32) (j d X t hp : Nat) (hj : j + 1 < 2 ^ 32) (hd : d < 2 ^ 32)
    (hX : (j + 1) * X < 2 ^ 64) (ht : t < 2 ^ 64) (hp32 : hp ≤ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233f20#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = s.sp + 304#64)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 j)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (j * X))
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 X)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 t)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 hp)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (2 ^ hp - 1))
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d)
    (hnext : ∀ s' : State, s'.pc = (if j + 1 = d then 0x234064#64 else 0x233ee8#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (j + 1) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 ((j + 1) * X) →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (t % 2 ^ hp) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (t >>> hp) →
      KeepRegsV KT s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 272#64) ↦ₛ out) ∗ ((s.sp + 304#64) ↦ₛ out) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 272#64) ↦ₛ node) ∗ ((s.sp + 304#64) ↦ₛ out) ∗ F) post := by
  have hcode := vfy32_hasCode
  have hleaf := leaf_and64 t hp ht hp32
  have hhi := leaf_hi_zero t hp hp32
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, rfl⟩ := Shake.Climb32.len32 out hout
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, rfl⟩ := Shake.Climb32.len32 node hnode
  rw [Shake.Climb32.split32 (s.sp + 272#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64]
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 81
  rw [pointsTo64_eq_pointsToBytes (s.sp + 272#64),
    pointsTo64_eq_pointsToBytes (s.sp + 280#64), pointsTo64_eq_pointsToBytes (s.sp + 288#64),
    pointsTo64_eq_pointsToBytes (s.sp + 296#64)]
  first | rw [Shake.Ht16.gather_lo] | rw [Shake.Ht16.gather_mid] | rw [Shake.Climb32.gather_lo] | rw [Shake.Climb32.gather_hi]
  first | rw [Shake.Ht16.gather_lo] | rw [Shake.Ht16.gather_mid] | rw [Shake.Climb32.gather_lo] | rw [Shake.Climb32.gather_hi]
  first | rw [Shake.Ht16.gather_lo] | rw [Shake.Ht16.gather_mid] | rw [Shake.Climb32.gather_lo] | rw [Shake.Climb32.gather_hi]
  first | rw [Shake.Ht16.gather_lo] | rw [Shake.Ht16.gather_mid] | rw [Shake.Climb32.gather_lo] | rw [Shake.Climb32.gather_hi]
  rw [succ_ofNat, bne_pc d (j + 1) (by omega) (by omega), tree_lsr64 t hp ht (by omega)]
  refine SepWP.weaken_pre (Entails.of_eq ?_) (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) (by simp [wp_norm])
    ?_ (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [Shake.Climb32.split32 (s.sp + 272#64)]
    simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  · simp only [wp_norm]
    rw [add_ofNat _ _ (by rw [Nat.succ_mul] at hX; exact hX), Nat.succ_mul]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KT, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]


end Harness.Sha2.Vfy32

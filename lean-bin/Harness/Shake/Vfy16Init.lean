/-
`slh_verify_internal::<16>` after `fors_pk_from_sig`: the hypertree loop's setup (`0x22d928`),
for `d > 0`.
-/
import Harness.Shake.Vfy16Code
import Harness.Shake.Vfy16Nat
import Harness.Keep
import Harness.Shake.Fpk16Base
open Arm64 ProofLib

namespace Harness.Shake.Vfy16

arm64_proof_prelude

/-- What the loop setup leaves alone. -/
abbrev KI : List (BitVec 5) := [19#5, 20#5, 21#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
/-- `0x22d928`: `d > 0`, so on to the loop at `0x22d954` with layer 0, offset 0, the hypertree
signature at `0x123003a + |SIG_FORS|`, `PK.seed` in `x22`, the leaf in `x2`. -/
theorem vinit (s : State) (d fs leaf : Nat) (hd : 0 < d) (hd32 : d < 2 ^ 32) (hl : leaf < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d928#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 fs)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 leaf)
    (hnext : ∀ s' : State, s'.pc = 0x22d954#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 leaf →
      s'.readReg64 (.gpr 22#5) = 0x123000a#64 →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 25#5) = s.sp + 128#64 →
      s'.readReg64 (.gpr 26#5) = 0x123003a#64 + BitVec.ofNat 64 fs →
      KeepRegsV KI s s' →
      SepWP Harness.Text.textProg target s' F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := vfy16_hasCode
  have hz : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat]; omega
  wp_sym_steps 1
  try simp only [hz, Bool.false_eq_true, ite_false]
  wp_sym_steps 10
  rw [Fpk16.w32_of leaf hl, Fpk16.w64_of32 leaf hl]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm, BitVec.add_comm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KI, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

end Harness.Shake.Vfy16

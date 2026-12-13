import Harness.Sha2.Vfy32Code
import Harness.Shake.Vfy16Init
import Harness.Shake.VfyMemcmp
import Harness.Shake.Vfy16Cmp
import Harness.Perm
import Harness.Sha2.SchedLoop
import Harness.Keep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs
arm64_proof_prelude


open Harness.Shake.Vfy16 (mask_eq and63 w32_of w64_of32)

abbrev KI : List (BitVec 5) := [19#5, 20#5, 23#5, 28#5, 29#5]

theorem vinit (s : State) (d fs hp leaf : Nat) (hd : 0 < d) (hd32 : d < 2 ^ 32)
    (hhp : hp < 64) (hl : leaf < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233ebc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 fs)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf)
    (hx26 : s.readReg64 (.gpr 26#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 hp).toNat % 64))
    (hnext : ∀ s' : State, s'.pc = 0x233ee8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 leaf →
      s'.readReg64 (.gpr 27#5) = s.sp + 304#64 →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 24#5) = 0x12446a2#64 + BitVec.ofNat 64 fs →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 hp →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (2 ^ hp - 1) →
      KeepRegsV KI s s' →
      SepWP Harness.Text.textProg target s' F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := vfy32_hasCode
  have hz : (BitVec.ofNat 32 d == 0#32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  wp_sym_steps 1
  try simp only [hz, Bool.false_eq_true, ite_false]
  wp_sym_steps 10
  rw [w32_of leaf hl, w64_of32 leaf hl, mask_eq hp hhp, and63 hp hhp]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]; bv_omega) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KI, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]


end Harness.Sha2.Vfy32

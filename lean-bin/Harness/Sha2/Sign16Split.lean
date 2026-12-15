import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Read
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors16Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
import Harness.Sha2.Vfy16Forest
import Harness.Shake.Sign16Blk3
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude


open Harness.Sha2.Vfy16 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')
set_option proofLib.wpAutoFocusInSteps true in
set_option maxHeartbeats 16000000 in
/-- `0x214404`: `md = ⌈ka/8⌉`, `tb = ⌈(h - h')/8⌉`, the check `md + tb ≤ m`, and the tree-index loop's setup. -/
theorem sdigA (s : State) (P dp : BitVec 64) (m h hp a k : Nat)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha : a < 2 ^ 32)
    (hk : k < 2 ^ 32) (htb : 0 < (h - hp + 7) / 8)
    (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 ≤ m) (hm64 : m < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214404#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 25#5) = P)
    (hnext : ∀ s' : State, s'.pc = 0x21444c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (h - hp) →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (Spec.toInt ([] : List (BitVec 8)) % 2 ^ 64) →
      s'.readReg64 (.gpr 10#5) = BitVec.ofNat 64 ((a * k + 7) / 8 + (h - hp + 7) / 8) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 m →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 ((h - hp + 7) / 8) →
      s'.readReg64 (.gpr 13#5) = dp + BitVec.ofNat 64 ((a * k + 7) / 8 + 0) →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 ((a * k + 7) / 8) →
      s'.readReg64 (.gpr 28#5) = dp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp →
      KeepRegsV [25#5, 22#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗ ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 hp) ∗
         ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 a) ∗ ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 k) ∗
         ((s.sp + 336#64) ↦₆₄ dp) ∗ ((s.sp + 344#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗ ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 hp) ∗
       ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 a) ∗ ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 k) ∗
       ((s.sp + 336#64) ↦₆₄ dp) ∗ ((s.sp + 344#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post := by
  have hcode := sign16_hasCode
  wp_sym_steps 14
  simp only [Shake.Vfy16.z32 a ha, Shake.Vfy16.z32 k hk, Shake.Vfy16.z32 hp (by omega), s64 a ha, s64 k hk,
    hd_eq h hp hhp (by omega), Shake.Vfy16.mulN a k (by omega), md_cinc (a * k) (by omega), Shake.Vfy16.addN,
    shr3 _ (by omega : h - hp + 7 < 2 ^ 64)]
  rw [ult_false m _ hm64 (by omega) hm]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 3
  have hz : (BitVec.ofNat 64 ((h - hp + 7) / 8) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  try simp only [hz, Bool.false_eq_true, ite_false]
  wp_sym_steps 1
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm, Spec.toInt]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp [wp_norm] <;> try frame_perm
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm] <;> try frame_perm

abbrev KdB : List (BitVec 5) := [8#5, 9#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
/-- `0x21445c`: `lb = ⌈h'/8⌉`, the check `md + tb + lb ≤ m`, and the leaf-index loop's setup. -/
theorem sdigB (s : State) (dp : BitVec 64) (bytes : List (BitVec 8)) (X m hp : Nat)
    (hp64 : hp + 7 < 2 ^ 64) (hlb : 0 < (hp + 7) / 8) (hm : X + (hp + 7) / 8 ≤ m)
    (hm64 : m < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21445c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 X)
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 m)
    (hx28 : s.readReg64 (.gpr 28#5) = dp)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp)
    (hnext : ∀ s' : State, s'.pc = 0x21447c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 10#5) = dp + BitVec.ofNat 64 (X + 0) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (Spec.toInt ((bytes.drop X).take 0) % 2 ^ 64) →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 ((hp + 7) / 8) →
      KeepRegsV KdB s s' →
      SepWP Harness.Text.textProg target s' F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := sign16_hasCode
  wp_sym_steps 5
  simp only [add7, shr3 _ hp64, Shake.Vfy16.addN]
  rw [ult_false m _ hm64 (by omega) hm]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 2
  have hz : (BitVec.ofNat 64 ((hp + 7) / 8) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  try simp only [hz, Bool.false_eq_true, ite_false]
  wp_sym_steps 1
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, BitVec.add_comm]) (by simp [wp_norm, Spec.toInt]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KdB, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

end Harness.Sha2.Sign16

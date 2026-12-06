/-
`slh_verify_internal::<32>` from `h_msg`'s return to the call of `fors_pk_from_sig`: the digest
split into `md`, the tree index and the leaf index (with the bounds-check panics excluded), the
FORS address at `sp + 0x50`, and the call's arguments.
-/
import Harness.Shake.Vfy32Code
import Harness.Shake.Vfy16Blk
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Adrs
open Harness.Shake.Vfy16 (KA2 KB ult_false lsl_lsr neg_sh ForsTyp mask_eq leaf32 typ_eq subN addN)

namespace Harness.Shake.Vfy32

arm64_proof_prelude

/-- `cmn fs, #c` sets no `HI` when `fs + c` does not wrap (any `c`, so any `n`). -/
theorem hi_falseN (fs c : Nat) (h : fs + c < 2 ^ 64) :
    ConditionHolds .HI (addsPState64 (BitVec.ofNat 64 fs) (BitVec.ofNat 64 c)) = false := by
  rw [conditionHolds_hi_addsPState64]
  have : (BitVec.ofNat 64 fs + BitVec.ofNat 64 c).ult (BitVec.ofNat 64 fs) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [this, Bool.false_and]

/-- What the third block leaves alone. -/
abbrev KC32 : List (BitVec 5) := [5#5, 6#5, 19#5, 20#5, 21#5, 22#5, 23#5, 25#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- `0x22e180`: `md = ⌈ka/8⌉`, `tb = ⌈(h - h')/8⌉`, the check `md + tb ≤ m`, and the first
digest loop's setup. -/
theorem vdigA (s : State) (P dp : BitVec 64) (m h hp a k : Nat)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha : a < 2 ^ 32) (hk : k < 2 ^ 32)
    (htb : 0 < (h - hp + 7) / 8) (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 ≤ m) (hm64 : m < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e180#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = P) (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 k)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hnext : ∀ s' : State, s'.pc = 0x22e1c0#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 m →
      s'.readReg64 (.gpr 5#5) = dp →
      s'.readReg64 (.gpr 6#5) = BitVec.ofNat 64 ((a * k + 7) / 8) →
      s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (h - hp) →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 ((h - hp + 7) / 8) →
      s'.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (Spec.toInt (([] : List (BitVec 8))) % 2 ^ 64) →
      s'.readReg64 (.gpr 11#5) = dp + BitVec.ofNat 64 ((a * k + 7) / 8 + 0) →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 ((h - hp + 7) / 8) →
      KeepRegsV KA2 s s' →
      SepWP Harness.Text.textProg target s'
        (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((s.sp + 64#64) ↦₆₄ dp) ∗
         ((s.sp + 72#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((s.sp + 64#64) ↦₆₄ dp) ∗
       ((s.sp + 72#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post := by
  have hcode := vfy32_hasCode
  wp_sym_steps 11
  have hMD : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (7#32 + BitVec.setWidth 32 (BitVec.ofNat 64 a) * BitVec.setWidth 32 (BitVec.ofNat 64 k)) >>> 3)) =
      BitVec.ofNat 64 ((a * k + 7) / 8) := by
    apply BitVec.eq_of_toNat_eq
    have hak' : a * k < 2 ^ 32 := by omega
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hak']
    omega
  have hD : BitVec.setWidth 64 (BitVec.ofNat 32 h - BitVec.setWidth 32 (BitVec.ofNat 64 hp)) =
      BitVec.ofNat 64 (h - hp) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hp < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : h < 2 ^ 32)]
    omega
  have hD7 : BitVec.setWidth 64 (BitVec.ofNat 32 h - BitVec.setWidth 32 (BitVec.ofNat 64 hp) + 7#32) =
      BitVec.ofNat 64 (h - hp + 7) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hp < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : h < 2 ^ 32)]
    omega
  have hTB : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (h - hp + 7) >>> 3)) =
      BitVec.ofNat 64 ((h - hp + 7) / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega
  simp only [hMD, hD, hD7]
  simp only [hTB, addN]
  rw [ult_false m ((h - hp + 7) / 8 + (a * k + 7) / 8) hm64 (by omega) (by omega)]
  wp_sym_steps 5
  have hz : (BitVec.setWidth 32 (BitVec.ofNat 64 ((h - hp + 7) / 8)) == 0#32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]; omega
  try simp only [hz, Bool.false_eq_true, ite_false]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm, Spec.toInt]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KA2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]


set_option maxHeartbeats 16000000 in
/-- `0x22e1d0`: `lb = ⌈h'/8⌉`, the check `md + tb + lb ≤ m`, the tree
index as the low `h - h'` bits of the first integer, and the second loop's setup. -/
theorem vdigB (s : State) (dp : BitVec 64) (m md tb hd hp T : Nat)
    (hhp : hp + 7 < 2 ^ 32) (hlb : 0 < (hp + 7) / 8) (hmt : md + tb < 2 ^ 32)
    (hm : md + tb + (hp + 7) / 8 ≤ m) (hm64 : m < 2 ^ 64) (hd0 : 0 < hd) (hd64 : hd ≤ 64)
    (hT : T < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e1d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 tb)
    (hx6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 md)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 m)
    (hx5 : s.readReg64 (.gpr 5#5) = dp)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 T)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 hd)
    (hnext : ∀ s' : State, s'.pc = 0x22e200#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (T % 2 ^ hd) →
      s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (Spec.toInt (([] : List (BitVec 8))) % 2 ^ 64) →
      s'.readReg64 (.gpr 9#5) = dp + BitVec.ofNat 64 (md + tb + 0) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 ((hp + 7) / 8) →
      KeepRegsV KB s s' →
      SepWP Harness.Text.textProg target s' F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := vfy32_hasCode
  wp_sym_steps 6
  have hS : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 tb) + BitVec.setWidth 32 (BitVec.ofNat 64 md)) =
      BitVec.ofNat 64 (md + tb) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : tb < 2 ^ 64), Nat.mod_eq_of_lt (by omega : md < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : tb < 2 ^ 32), Nat.mod_eq_of_lt (by omega : md < 2 ^ 32)]
    omega
  have hL : BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 hp) + 7#32) >>> 3)) =
      BitVec.ofNat 64 ((hp + 7) / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hp < 2 ^ 32)]
    omega
  simp only [hS, hL, addN]
  rw [ult_false m (md + tb + (hp + 7) / 8) hm64 (by omega) hm]
  wp_sym_steps 6
  rw [neg_sh hd hd0 hd64, lsl_lsr T hd hT hd0 hd64]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm, Spec.toInt]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KB, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp [wp_norm]
  · simp [wp_norm]


set_option maxHeartbeats 16000000 in
/-- `0x22e210`: the leaf index (the low `h'` bits of the second integer), the FORS address at
`sp + 0x50`, the check `32 + |SIG_FORS| ≤ |SIG|`, and the call of `fors_pk_from_sig`. -/
theorem vdigC (s : State) (u0 u1 u5 : BitVec 64) (u2 u3 u4 : BitVec 32) (L hp t fs sl a k : Nat)
    (hL : L < 2 ^ 64) (hp32 : hp ≤ 32) (hfs : fs + 33 < 2 ^ 64) (hsl : fs + 32 ≤ sl)
    (hsl64 : sl < 2 ^ 64) (ha : a < 2 ^ 32) (hk : k < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e210#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 L)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 t)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 fs)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 sl)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 k)
    (hx27 : s.readReg64 (.gpr 27#5) = 0x123000a#64)
    (hnext : ∀ s' : State, s'.pc = 0x22ca64#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 .lr = 0x22e274#64 →
      s'.readReg64 (.gpr 0#5) = s.sp + 112#64 → s'.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 k → s'.readReg64 (.gpr 3#5) = 0x123006a#64 →
      s'.readReg64 (.gpr 4#5) = BitVec.ofNat 64 fs → s'.readReg64 (.gpr 7#5) = 0x123000a#64 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (L % 2 ^ hp) →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (sl - (fs + 32)) →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (2 ^ hp - 1) →
      KeepRegsV KC32 s s' →
      SepWP Harness.Text.textProg target s'
        (ForsTyp ∗ At (s.sp + 80#64) 0#32 (BitVec.ofNat 64 t) 3#32 (BitVec.ofNat 32 (L % 2 ^ hp)) 0#32 0#32 ∗
          (s.sp ↦₆₄ (s.sp + 80#64)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (ForsTyp ∗ ((s.sp + 80#64) ↦₆₄ u0) ∗ ((s.sp + 88#64) ↦₆₄ u1) ∗ ((s.sp + 96#64) ↦₃₂ u2) ∗
        ((s.sp + 100#64) ↦₃₂ u3) ∗ ((s.sp + 104#64) ↦₃₂ u4) ∗ (s.sp ↦₆₄ u5) ∗ F) post := by
  have hcode := vfy32_hasCode
  simp only [ForsTyp]
  wp_sym_steps 13
  try rw [hi_falseN fs 33 hfs]
  try simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 12
  rw [addN, ult_false sl (fs + 32) hsl64 (by omega) hsl]
  try simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 10
  have hlt : L % 2 ^ hp < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) hp32)
  rw [mask_eq hp (by omega)]
  rw [leaf32 L hp hL hp32, Fpk16.w64_of32 _ hlt, subN sl (fs + 32) hsl hsl64,
    Fpk16.w32_of a ha, Fpk16.w64_of32 a ha, Fpk16.w32_of k hk, Fpk16.w64_of32 k hk]
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [At, ForsTyp, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd, typ_eq]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KC32, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Vfy32

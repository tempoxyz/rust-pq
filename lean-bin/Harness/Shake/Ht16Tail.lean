/-
The hypertree loop of `slh_verify_internal::<16>` (`0x22d954`), after `xmss_pk_from_sig`: the
new node copied from `sp + 0x80` to `sp + 0x70`, the layer counter and signature offset advanced,
the next leaf and tree, and the loop branch.
-/
import Harness.Shake.Vfy16Code
import Harness.Shake.Xpk16Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Fpk16

namespace Harness.Shake.Ht16

arm64_proof_prelude

/-- What the loop tail leaves alone. -/
abbrev KT : List (BitVec 5) := [19#5, 20#5, 22#5, 25#5, 26#5, 27#5, 28#5, 29#5]

/-- The 32-bit `and` with the `h'`-bit mask is the leaf index. -/
theorem leaf_and (t hp : Nat) (ht : t < 2 ^ 64) (hp32 : hp ≤ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 t) &&&
        BitVec.setWidth 32 (BitVec.ofNat 64 (2 ^ hp - 1))) = BitVec.ofNat 64 (t % 2 ^ hp) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 2 ^ hp ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hp32
  have h2 : (2 ^ hp - 1) % 2 ^ 64 = 2 ^ hp - 1 := Nat.mod_eq_of_lt (by
    have : 2 ^ 32 < 2 ^ 64 := by decide
    omega)
  have h3 : (2 ^ hp - 1) % 2 ^ 32 = 2 ^ hp - 1 := Nat.mod_eq_of_lt (by omega)
  have h4 : t % 2 ^ 64 = t := Nat.mod_eq_of_lt ht
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, h2, h3, h4,
    Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hp32)]

theorem tree_lsr (t hp : Nat) (ht : t < 2 ^ 64) (hp64 : hp < 64) :
    BitVec.ofNat 64 t >>> ((BitVec.ofNat 64 hp &&& 63#64).toNat % 64) =
      BitVec.ofNat 64 (t >>> hp) := by
  have e : (BitVec.ofNat 64 hp &&& 63#64).toNat = hp := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [Nat.mod_eq_of_lt (by omega : hp < 18446744073709551616)]
    exact (Nat.and_two_pow_sub_one_eq_mod hp 6).trans (by omega)
  rw [e, Nat.mod_eq_of_lt hp64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ht)).symm

theorem gather_mid (c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8) :
    unpack64 (BitVec.zeroExtend 64 c10 <<< 16 ||| BitVec.zeroExtend 64 c11 <<< 24 |||
        (BitVec.zeroExtend 64 c8 ||| BitVec.zeroExtend 64 c9 <<< 8) |||
      BitVec.setWidth 64
          (BitVec.setWidth 32 (BitVec.zeroExtend 64 c14 <<< 16) ||| BitVec.zeroExtend 32 c15 <<< 24 |||
            (BitVec.zeroExtend 32 c12 ||| BitVec.zeroExtend 32 c13 <<< 8)) <<< 32) =
      [c8, c9, c10, c11, c12, c13, c14, c15] := by
  simp only [unpack64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> gather_byte

theorem succ_ofNat (j : Nat) : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem bne_pc (d j : Nat) (hd : d < 2 ^ 64) (hj : j < 2 ^ 64) (a b : BitVec 64) :
    (if (BitVec.ofNat 64 d != BitVec.ofNat 64 j) = true then a else b) = (if j = d then b else a) := by
  by_cases h : j = d
  · subst h; simp
  · have : BitVec.ofNat 64 d ≠ BitVec.ofNat 64 j := by
      intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    simp [h, this]

theorem add_ofNat (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 64000000 in
/-- `0x22d988`: the node at `sp + 0x80` gathered into `sp + 0x70`, `j + 1`, the next offset,
leaf and tree, and the loop branch on `j + 1 = d`. -/
theorem vtail (s : State) (out node : List (BitVec 8)) (hout : out.length = 16)
    (hnode : node.length = 16) (j d X t hp : Nat) (hj : j + 1 < 2 ^ 32) (hd : d < 2 ^ 32)
    (hX : (j + 1) * X < 2 ^ 64) (ht : t < 2 ^ 64) (hp32 : hp ≤ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d988#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx25 : s.readReg64 (.gpr 25#5) = s.sp + 128#64)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 j)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (j * X))
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 X)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 t)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (2 ^ hp - 1))
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d)
    (hnext : ∀ s' : State, s'.pc = (if j + 1 = d then 0x22da34#64 else 0x22d954#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (j + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ((j + 1) * X) →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (t % 2 ^ hp) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (t >>> hp) →
      KeepRegsV KT s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 112#64) ↦ₛ out) ∗ ((s.sp + 128#64) ↦ₛ out) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 112#64) ↦ₛ node) ∗ ((s.sp + 128#64) ↦ₛ out) ∗ F) post := by
  have hcode := Vfy16.vfy16_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, rfl⟩ := len16 out hout
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, rfl⟩ := len16 node hnode
  rw [split16 (s.sp + 112#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    show s.sp + 112#64 + 8#64 = s.sp + 120#64 from by bv_omega]
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 43
  rw [pointsTo64_eq_pointsToBytes (s.sp + 112#64), gather_lo,
    pointsTo64_eq_pointsToBytes (s.sp + 120#64), gather_mid]
  rw [succ_ofNat, bne_pc d (j + 1) (by omega) (by omega), tree_lsr t hp ht (by omega),
    leaf_and t hp ht hp32]
  refine SepWP.weaken_pre (Entails.of_eq ?_) (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) (by simp [wp_norm])
    ?_ (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [split16 (s.sp + 112#64), show s.sp + 112#64 + 8#64 = s.sp + 120#64 from by bv_omega]
    simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  · simp only [wp_norm]
    rw [add_ofNat _ _ (by rw [Nat.succ_mul] at hX; exact hX), Nat.succ_mul]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KT, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Ht16

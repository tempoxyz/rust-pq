/- Copy, pad and permute the signing sponges at both inlined sites. -/
import Harness.Shake.Sign32Code
import Harness.Shake.Wots32Chain
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

set_option maxHeartbeats 32000000 in
theorem sfin (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (z0 z1 z2 z3 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f89c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22f8f4#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = s.sp + 720#64 →
      KeepRegs [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 720#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 920#64) ↦₆₄ pos) ∗ ((s.sp + 512#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 928#64) ↦₆₄ 0#64) ∗ ((s.sp + 936#64) ↦₆₄ 0#64) ∗ ((s.sp + 944#64) ↦₆₄ 0#64) ∗
         ((s.sp + 952#64) ↦₆₄ 0#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 720#64) 208 ∗ ((s.sp + 512#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 928#64) ↦₆₄ z0) ∗ ((s.sp + 936#64) ↦₆₄ z1) ∗ ((s.sp + 944#64) ↦₆₄ z2) ∗
        ((s.sp + 952#64) ↦₆₄ z3) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := sign32_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [show memRegion (s.sp + 720#64) 208 = memRegion (s.sp + 720#64) (unpackL (A ++ [pos])).length
    by rw [hbs]]
  wp_sym_steps 5
  refine call_memcpy hmc _ (s.sp + 720#64) (s.sp + 512#64) _ (by omega) _ 0x22f8b0#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hbs]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← sponge_bytes _ A hA pos, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  have h19 : sf.readReg64 (.gpr 19#5) = sf.sp + 720#64 := by rw [c19, hspf]
  rw [← hspf]
  rw [sepConj_assoc]
  wp_sym_steps 3
  wp_step
  wp_sym_step
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  try simp only [hc, Bool.false_eq_true, ite_false]
  try rw [← hspf]
  wp_sym_steps 5
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 720#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 720#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 720#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  wp_sym_steps 3
  rw [show sf.sp + 720#64 + 128#64 = sf.sp + 720#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 720#64 + 136#64 = sf.sp + 720#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 720#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 720#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 920#64) ↦₆₄ pos) ∗ ((sf.sp + 512#64) ↦ₛ unpackL (A ++ [pos])) ∗
      ((sf.sp + 928#64) ↦₆₄ 0#64) ∗ ((sf.sp + 936#64) ↦₆₄ 0#64) ∗ ((sf.sp + 944#64) ↦₆₄ 0#64) ∗
      ((sf.sp + 952#64) ↦₆₄ 0#64) ∗ F)
    0x22f8f4#64 target post ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hspf)
    (by rw [d19, h19, hspf]) ⟨fun r hr => ?_, dfp.trans cfp, dv.trans cv⟩)
  · simp only [wp_norm, hspf]; ac_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h
    · exact d20.trans c20
    · exact d21.trans c21
    · exact d22.trans c22
    · exact d23.trans c23
    · exact d24.trans c24
    · exact d25.trans c25
    · exact d26.trans c26
    · exact d27.trans c27
    · exact d28.trans c28

set_option maxHeartbeats 32000000 in
theorem chainFin (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (z0 z1 z2 z3 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ffc8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx25 : s.readReg64 (.gpr 25#5) = s.sp + 720#64)
    (hnext : ∀ s' : State, s'.pc = 0x23001c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 720#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 920#64) ↦₆₄ pos) ∗ ((s.sp + 512#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 928#64) ↦₆₄ 0#64) ∗ ((s.sp + 936#64) ↦₆₄ 0#64) ∗ ((s.sp + 944#64) ↦₆₄ 0#64) ∗
         ((s.sp + 952#64) ↦₆₄ 0#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 720#64) 208 ∗ ((s.sp + 512#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 928#64) ↦₆₄ z0) ∗ ((s.sp + 936#64) ↦₆₄ z1) ∗ ((s.sp + 944#64) ↦₆₄ z2) ∗
        ((s.sp + 952#64) ↦₆₄ z3) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := sign32_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [show memRegion (s.sp + 720#64) 208 = memRegion (s.sp + 720#64) (unpackL (A ++ [pos])).length
    by rw [hbs]]
  wp_sym_steps 4
  refine call_memcpy hmc _ (s.sp + 720#64) (s.sp + 512#64) _ (by omega) _ 0x22ffd8#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hbs]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← sponge_bytes _ A hA pos, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  rw [← hspf] at hx25 ⊢
  have h25 : sf.readReg64 (.gpr 25#5) = sf.sp + 720#64 := by rw [c25, hx25]
  rw [sepConj_assoc]
  wp_sym_steps 3
  wp_step
  wp_sym_step
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  try simp only [hc, Bool.false_eq_true, ite_false]
  try rw [← hspf]
  wp_sym_steps 5
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 720#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 720#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 720#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  wp_sym_steps 3
  rw [show sf.sp + 720#64 + 128#64 = sf.sp + 720#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 720#64 + 136#64 = sf.sp + 720#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 720#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 720#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 920#64) ↦₆₄ pos) ∗ ((sf.sp + 512#64) ↦ₛ unpackL (A ++ [pos])) ∗
      ((sf.sp + 928#64) ↦₆₄ 0#64) ∗ ((sf.sp + 936#64) ↦₆₄ 0#64) ∗ ((sf.sp + 944#64) ↦₆₄ 0#64) ∗
      ((sf.sp + 952#64) ↦₆₄ 0#64) ∗ F)
    0x23001c#64 target post ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hspf)
    ⟨fun r hr => ?_, dfp.trans cfp, dv.trans cv⟩)
  · simp only [wp_norm, hspf]; ac_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h
    · exact d19.trans c19
    · exact d20.trans c20
    · exact d21.trans c21
    · exact d22.trans c22
    · exact d23.trans c23
    · exact d24.trans c24
    · exact d25.trans c25
    · exact d26.trans c26
    · exact d27.trans c27
    · exact d28.trans c28

end Harness.Shake.Sign32

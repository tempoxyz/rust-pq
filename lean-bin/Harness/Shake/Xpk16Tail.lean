/-
`xmss_pk_from_sig::<16>`'s tail: the public-key sponge's `finish` (`0x229234`), the node's sixteen
byte stores into `sp + 384`, the climb, and the copy out.
-/
import Harness.Shake.Xpk16Outer
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16

namespace Harness.Shake.Xpk16

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- The inlined `finish` of the public-key sponge: copy it to `sp + 640`, zero the node at `sp + 384`,
pad, permute. -/
theorem tfin (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (z0 z1 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229234#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x229288#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 640#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 840#64) ↦₆₄ pos) ∗ ((s.sp + 160#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 384#64) ↦₆₄ 0#64) ∗ ((s.sp + 392#64) ↦₆₄ 0#64) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 640#64) 208 ∗ ((s.sp + 160#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 384#64) ↦₆₄ z0) ∗ ((s.sp + 392#64) ↦₆₄ z1) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := xpk16_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  wp_sym_steps 5
  refine call_memcpy hmc _ (s.sp + 640#64) (s.sp + 160#64) _ (by omega) _ 0x229248#64 target post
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
  rw [← hspf] at c19 ⊢
  rw [sepConj_assoc]
  wp_sym_steps 5
  have hc : (199#64).ult pos = false := by
    unfold BitVec.ult; simp only [decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat]; omega
  simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 3
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 640#64) A (pos >>> 3) hi hsh]
  wp_sym_steps 3
  rw [words_update_idx (sf.sp + 640#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  wp_sym_steps 1
  rw [pointsToWords64_focus (sf.sp + 640#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  have e768 : sf.sp + 768#64 = sf.sp + 640#64 + BitVec.ofNat 64 (8 * 16) := by bv_omega
  wp_sym_steps 3
  rw [show sf.sp + 640#64 + 128#64 = sf.sp + 640#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 640#64 + 136#64 = sf.sp + 640#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 640#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 640#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 840#64) ↦₆₄ pos) ∗ ((sf.sp + 160#64) ↦ₛ unpackL (A ++ [pos])) ∗
     ((sf.sp + 384#64) ↦₆₄ 0#64) ∗ ((sf.sp + 392#64) ↦₆₄ 0#64) ∗ F) 0x229288#64
    target post ?_ ?_ ?_ ?_ ?_ ?_)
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


theorem ex32 (y : BitVec 64) : BitVec.extractLsb' 8 8 (BitVec.truncate 32 y) = y.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, hi]
  omega

theorem node_bytes (a l0 l1 : BitVec 64) :
    (a ↦ₛ (unpack64 l0 ++ unpack64 l1)) =
      ((a ↦₈ l0.extractLsb' 0 8) ∗ ((a + 1#64) ↦₈ l0.extractLsb' 8 8) ∗
       ((a + 2#64) ↦₈ l0.extractLsb' 16 8) ∗ ((a + 3#64) ↦₈ l0.extractLsb' 24 8) ∗
       ((a + 4#64) ↦₈ l0.extractLsb' 32 8) ∗ ((a + 5#64) ↦₈ l0.extractLsb' 40 8) ∗
       ((a + 6#64) ↦₈ l0.extractLsb' 48 8) ∗ ((a + 7#64) ↦₈ l0.extractLsb' 56 8) ∗
       ((a + 8#64) ↦₈ l1.extractLsb' 0 8) ∗ ((a + 9#64) ↦₈ l1.extractLsb' 8 8) ∗
       ((a + 10#64) ↦₈ l1.extractLsb' 16 8) ∗ ((a + 11#64) ↦₈ l1.extractLsb' 24 8) ∗
       ((a + 12#64) ↦₈ l1.extractLsb' 32 8) ∗ ((a + 13#64) ↦₈ l1.extractLsb' 40 8) ∗
       ((a + 14#64) ↦₈ l1.extractLsb' 48 8) ∗ ((a + 15#64) ↦₈ l1.extractLsb' 56 8)) := by
  simp only [unpack64, List.cons_append, List.nil_append]
  exact Thash16.bytes16 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

set_option maxHeartbeats 80000000 in
/-- `0x229288`: the node's sixteen bytes stored from the permuted state's first two lanes, then the
`h' = 0` test. -/
theorem tout (s : State) (l0 l1 : BitVec 64) (hp : Nat) (hhp : hp < 2 ^ 32)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229288#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = (if hp = 0 then 0x229434#64 else 0x229300#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 hp →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 640#64) ↦₆₄ l0) ∗ ((s.sp + 648#64) ↦₆₄ l1) ∗
         ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
         ((s.sp + 384#64) ↦ₛ (unpack64 l0 ++ unpack64 l1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 640#64) ↦₆₄ l0) ∗ ((s.sp + 648#64) ↦₆₄ l1) ∗ ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       ((s.sp + 384#64) ↦₈ c0) ∗
       ((s.sp + 385#64) ↦₈ c1) ∗
       ((s.sp + 386#64) ↦₈ c2) ∗
       ((s.sp + 387#64) ↦₈ c3) ∗
       ((s.sp + 388#64) ↦₈ c4) ∗
       ((s.sp + 389#64) ↦₈ c5) ∗
       ((s.sp + 390#64) ↦₈ c6) ∗
       ((s.sp + 391#64) ↦₈ c7) ∗
       ((s.sp + 392#64) ↦₈ c8) ∗
       ((s.sp + 393#64) ↦₈ c9) ∗
       ((s.sp + 394#64) ↦₈ c10) ∗
       ((s.sp + 395#64) ↦₈ c11) ∗
       ((s.sp + 396#64) ↦₈ c12) ∗
       ((s.sp + 397#64) ↦₈ c13) ∗
       ((s.sp + 398#64) ↦₈ c14) ∗
       ((s.sp + 399#64) ↦₈ c15) ∗
       F) post := by
  have hcode := xpk16_hasCode
  have hz : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 hp)) == 0#64) = decide (hp = 0) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; subst h; rfl
  wp_sym_steps 30
  try rw [hz]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [node_bytes]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.zeroExtend_eq_setWidth, Thash16.byte0,
      Thash16.shift_ext, ex32, sepConj_assoc]
  · by_cases h : hp = 0 <;> simp [wp_norm, h]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Xpk16

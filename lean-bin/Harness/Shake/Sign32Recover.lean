/- Recover the public key for the next layer, or forward the top root unchanged. -/
import Harness.Shake.Sign32Layer
import Harness.Shake.Ht32Loop
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

theorem lt_w28 (L : Nat) (hL : L + 1 < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 L) + 1#32 = BitVec.ofNat 32 (L + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem lt_ule (L d : Nat) (hL : L + 1 < 2 ^ 32) (hd : d < 2 ^ 32) :
    (BitVec.ofNat 32 d).ule (BitVec.ofNat 32 (L + 1)) = decide (d ≤ L + 1) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hd]

abbrev KR : List (BitVec 5) := [19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 27#5, 28#5]

abbrev recovered (seed msg sig : List (BitVec 8)) (tr : BitVec 64) (L leaf hp d : Nat) :=
  if L+1<d then
    Xpk32.rootP seed (BitVec.ofNat 32 L) tr (BitVec.ofNat 32 leaf) sig (WDig32.wdig msg) hp
  else msg

theorem recovered_length (seed msg sig : List (BitVec 8)) (tr : BitVec 64)
    (L leaf hp d : Nat) (hm : msg.length = 32) :
    (recovered seed msg sig tr L leaf hp d).length = 32 := by
  unfold recovered
  split
  · exact Xpk32.rootP_length _ _ _ _ _ _ _
  · exact hm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem recover (hxpk : subroutine_ok Harness.Text.textProg 0x231500#64 Xpk32.xpk32Spec)
    (s : State) (tr sigp : BitVec 64) (z y : BitVec 32) (seed msg sig : List (BitVec 8))
    (L leaf hp d off : Nat) (hseed : seed.length = 32) (hm : msg.length = 32) (hlen : sig.length = xl hp)
    (hp0 : 0 < hp) (hp32 : hp < 32) (hL : L + 1 < 2 ^ 32) (hd : d < 2 ^ 32)
    (hfit : off + 1800 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (pc : s.pc = 0x230188#64) (run : s.status = .Running) (al : s.spAligned = true)
    (hl : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 L)
    (hh : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 hp)
    (len : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (xl hp)) (ptr : s.readReg64 (.gpr 28#5) = sigp)
    (hnext : ∀ (sf : State) (off' : Nat) (w : BitVec 32),
      off ≤ off' → off' ≤ off + 1800 →
      sf.pc = 0x2301dc#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      KeepRegsV KR s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 720#64) ↦ₛ recovered seed msg sig tr L leaf hp d) ∗
         ((s.sp + 368#64) ↦ₛ msg) ∗ ((s.sp + 280#64) ↦ₛ seed) ∗ (sigp ↦ₛ sig) ∗
         (s.sp ↦₃₂ w) ∗ ((s.sp + 104#64) ↦₃₂ BitVec.ofNat 32 (L+1)) ∗ ((s.sp + 64#64) ↦₃₂ BitVec.ofNat 32 d) ∗
         ((s.sp + 112#64) ↦₆₄ tr) ∗ ((s.sp + 120#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
         Tables ∗ Xmss16.TreeTyp ∗ rc ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (off'-off) ∗
         HeapAt off' ∗ stackFrameAt s.sp 1936 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 720#64) 32 ∗ ((s.sp + 368#64) ↦ₛ msg) ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ (sigp ↦ₛ sig) ∗
       (s.sp ↦₃₂ z) ∗ ((s.sp + 104#64) ↦₃₂ y) ∗ ((s.sp + 64#64) ↦₃₂ BitVec.ofNat 32 d) ∗
       ((s.sp + 112#64) ↦₆₄ tr) ∗ ((s.sp + 120#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
       Tables ∗ Xmss16.TreeTyp ∗ rc ∗ HeapAt off ∗ stackFrameAt s.sp 1936 ∗ F) post := by
  have hcode := sign32_hasCode
  have e1 : BitVec.setWidth 64 (BitVec.ofNat 32 hp) = BitVec.ofNat 64 hp := s64 _ (by omega)
  by_cases h : L + 1 < d
  · wp_sym_steps 5
    simp only [lt_w28 L hL, lt_ule L d hL hd, show ¬ d ≤ L + 1 by omega, decide_false,
      Bool.false_eq_true, ite_false]
    wp_sym_steps 9
    refine sepWP_of_pre_eq ?_ (Ht32.call_xpk32 hxpk _ (s.sp + 720#64) sigp (s.sp + 368#64)
      (s.sp + 280#64) sig msg seed (BitVec.ofNat 32 L) tr (BitVec.ofNat 32 leaf) hp off
      hseed hm (by rw [hlen]; exact Nat.le_refl _) (by rw [hlen]; unfold xl; omega)
      hp0 (by omega) hfit
      (((s.sp + 104#64) ↦₃₂ BitVec.ofNat 32 (L+1)) ∗ ((s.sp + 64#64) ↦₃₂ BitVec.ofNat 32 d) ∗
       ((s.sp + 112#64) ↦₆₄ tr) ∗ ((s.sp + 120#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗ F)
      0x2301c0#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [wp_norm, tr32, Tables, Xmss16.TreeTyp, HeapAt]
      frame_perm
    · simp [wp_norm]
    · simp [wp_norm, run]
    · unfold State.spAligned at *; simpa [wp_norm] using al
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hh, tr32, e1]
    · simp [wp_norm, tr32]
    · simp [wp_norm, ptr]
    · simp [wp_norm, len, hlen]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    intro s1 pc1 run1 al1 sp1 kk off1 hlo _ hhi
    obtain ⟨c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,cfp,cv⟩ := kk
    simp only [wp_norm, s64 _ hL, tr32, lt_w28 L hL] at sp1 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    wp_sym_step
    refine sepWP_of_pre_eq ?_ (hnext _ off1 (BitVec.ofNat 32 L) hlo hhi (by simp [wp_norm])
      (by simp [wp_norm,run1]) (by unfold State.spAligned at *;simpa [wp_norm] using al1)
      (by simp [wp_norm,sp1]) ⟨fun r hr => ?_, trivial, by simp [wp_norm,cv]⟩)
    · simp only [wp_norm, recovered, h, ite_true]
      all_goals frame_perm
    · simp only [KR, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;>
        simp [wp_norm,c19,c20,c22,c23,c24,c25,c26,c27,c28,cfp]
  · obtain ⟨r0, r1, r2, r3, _, hmsg⟩ := exists_unpack64_of_length_32 hm
    refine Wots32.sepWP_mem32 fun w0 w1 w2 w3 => ?_
    rw [hmsg (s.sp + 368#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    wp_sym_steps 5
    simp only [lt_w28 L hL, lt_ule L d hL hd, show d ≤ L + 1 by omega, decide_true, ite_true]
    wp_sym_steps 6
    refine sepWP_of_pre_eq ?_ (hnext _ off z (Nat.le_refl _) (by omega)
      (by simp [wp_norm]) (by simp [wp_norm,run]) (by unfold State.spAligned at *;simpa [wp_norm] using al)
      (by simp [wp_norm]) ⟨fun r hr => ?_, trivial, by simp [wp_norm]⟩)
    · simp only [recovered, h, ite_false, Nat.sub_self, memRegion_zero, emp_sepConj, hmsg (s.sp + 368#64),
        hmsg (s.sp + 720#64), BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, HeapAt, Tables, Xmss16.TreeTyp]
      all_goals frame_perm
    · simp only [KR, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]

end Harness.Shake.Sign32

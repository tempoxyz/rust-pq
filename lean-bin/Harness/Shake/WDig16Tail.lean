/-
`wots_digits::<16>`'s tail (`0x219810` to `0x219860`): the checksum's three digits pushed into a
fresh `Vec<u32>` grown by `grow_one`, then the test whether the digit `Vec` has room for them.
-/
import Harness.Shake.WDig16Csum
import Harness.Alloc.DoReserve
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Fpk16

namespace Harness.Shake.WDig16

arm64_proof_prelude

theorem region16 (p : BitVec 64) (F : SepProp) :
    memRegion p 16 ∗ F ⊢ ∃∗ a : BitVec 32, ∃∗ b : BitVec 32, ∃∗ c : BitVec 32,
      ((p ↦₃₂ a) ∗ ((p + 4#64) ↦₃₂ b) ∗ ((p + 8#64) ↦₃₂ c) ∗ memRegion (p + 12#64) 4 ∗ F) := by
  rw [show (16 : Nat) = 4 + 12 from rfl, memRegion_split p 4 12 (by decide),
    show (12 : Nat) = 4 + 8 from rfl, memRegion_split _ 4 8 (by decide),
    show (8 : Nat) = 4 + 4 from rfl, memRegion_split _ 4 4 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  refine Entails.trans (mem4_cell p _) (Entails.sepExists_elim fun a => ?_)
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = (memRegion (p + 4#64) 4 ∗ ((p ↦₃₂ a) ∗
    memRegion (p + 8#64) 4 ∗ memRegion (p + 12#64) 4 ∗ F)))) ?_
  refine Entails.trans (mem4_cell _ _) (Entails.sepExists_elim fun b => ?_)
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = (memRegion (p + 8#64) 4 ∗
    (((p + 4#64) ↦₃₂ b) ∗ (p ↦₃₂ a) ∗ memRegion (p + 12#64) 4 ∗ F)))) ?_
  refine Entails.trans (mem4_cell _ _) (Entails.sepExists_elim fun c => ?_)
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = ((p ↦₃₂ a) ∗ ((p + 4#64) ↦₃₂ b) ∗
    ((p + 8#64) ↦₃₂ c) ∗ memRegion (p + 12#64) 4 ∗ F))) ?_
  exact Entails.trans (Entails.sepExists_intro (P := fun c' => (p ↦₃₂ a) ∗ ((p + 4#64) ↦₃₂ b) ∗
      ((p + 8#64) ↦₃₂ c') ∗ memRegion (p + 12#64) 4 ∗ F) c)
    (Entails.trans (Entails.sepExists_intro (P := fun b' => ∃∗ c' : BitVec 32, (p ↦₃₂ a) ∗
      ((p + 4#64) ↦₃₂ b') ∗ ((p + 8#64) ↦₃₂ c') ∗ memRegion (p + 12#64) 4 ∗ F) b)
      (Entails.sepExists_intro (P := fun a' => ∃∗ b' : BitVec 32, ∃∗ c' : BitVec 32, (p ↦₃₂ a') ∗
        ((p + 4#64) ↦₃₂ b') ∗ ((p + 8#64) ↦₃₂ c') ∗ memRegion (p + 12#64) 4 ∗ F) a))

theorem nib (X k : Nat) (hX : X < 2 ^ 16) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 X)) >>> k &&& 15#64) =
      BitVec.ofNat 32 ((X >>> k) % 16) := by
  have h15 : ∀ x : Nat, x &&& 15 = x % 16 := fun x => Nat.and_two_pow_sub_one_eq_mod x 4
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, h15]
  simp only [Nat.mod_eq_of_lt (show X < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt (show X < 4294967296 by omega)]

theorem ule_cap (cap : Nat) (h1 : 32 ≤ cap) (h2 : cap < 2 ^ 28) :
    (BitVec.ofNat 64 cap - 32#64).ule 2#64 = decide (cap - 32 ≤ 2) := by
  simp only [BitVec.ule, BitVec.toNat_sub, BitVec.toNat_ofNat]
  congr 1; apply propext; omega

open Harness.Alloc in
set_option maxHeartbeats 32000000 in
theorem tail1 (hgo : subroutine_ok Harness.Text.textProg 0x218c24#64 growOneSpec)
    (s : State) (ptr1 : BitVec 64) (cap1 off X : Nat) (hX : X < 2 ^ 16) (hoff : off < 2 ^ 32)
    (hfit : r4 off + 16 ≤ 0x1000000) (hc1 : 32 ≤ cap1) (hc2 : cap1 < 2 ^ 28)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219810#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 152#64)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 X)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 ((X >>> 12) % 16))
    (hnext : ∀ s' : State, s'.pc = (if cap1 - 32 ≤ 2 then 0x2198d4#64 else 0x219864#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 1#5) = 32#64 → s'.readReg64 (.gpr 20#5) = newPtr off →
      KeepRegs [19#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        ((newPtr off ↦₃₂ BitVec.ofNat 32 ((X >>> 12) % 16)) ∗
          ((newPtr off + 4#64) ↦₃₂ BitVec.ofNat 32 ((X >>> 8) % 16)) ∗
          ((newPtr off + 8#64) ↦₃₂ BitVec.ofNat 32 ((X >>> 4) % 16)) ∗
          memRegion (newPtr off + 12#64) 4 ∗
          ((s.sp + 152#64) ↦₆₄ 4#64) ∗ ((s.sp + 160#64) ↦₆₄ newPtr off) ∗
          ((s.sp + 168#64) ↦₆₄ 2#64) ∗ memRegion (0x230000#64 + BitVec.ofNat 64 off) (r4 off - off) ∗
          HeapAt (r4 off + 16) ∗ ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗
          ((s.sp + 136#64) ↦₆₄ ptr1) ∗ ((s.sp + 144#64) ↦₆₄ 32#64) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 152#64) ↦₆₄ 0#64) ∗ ((s.sp + 160#64) ↦₆₄ 4#64) ∗ ((s.sp + 168#64) ↦₆₄ 0#64) ∗
        ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗ ((s.sp + 136#64) ↦₆₄ ptr1) ∗
        ((s.sp + 144#64) ↦₆₄ 32#64) ∗ HeapAt off ∗ stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := wdig16_hasCode
  wp_sym_step
  refine sepWP_of_pre_eq ?_ (call_go hgo _ (s.sp + 152#64) 4#64 0 off [] rfl (by omega) hoff
    (by unfold ncOf; simpa using hfit)
    (((s.sp + 168#64) ↦₆₄ 0#64) ∗ ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗
      ((s.sp + 136#64) ↦₆₄ ptr1) ∗ ((s.sp + 144#64) ↦₆₄ 32#64) ∗ F)
    0x219814#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, pointsToBytes_nil, emp_sepConj]
    try rw [show s.sp + 152#64 + 8#64 = s.sp + 160#64 from by bv_omega]
    ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [wp_norm, -reduceStackFrameAt, pointsToBytes_nil, emp_sepConj, ofNat_ncOf, ↓reduceIte,
    BitVec.add_zero, show ¬ (4 < 2 * 0) from by omega]
  rw [← hspf]
  wp_sym_steps 3
  refine SepWP.weaken_pre (Entails.trans (Entails.of_eq (by
      rw [show ∀ A B C D E G H I J K L : SepProp, A ∗ B ∗ C ∗ D ∗ E ∗ G ∗ H ∗ I ∗ J ∗ K ∗ L =
        C ∗ (A ∗ B ∗ D ∗ E ∗ G ∗ H ∗ I ∗ J ∗ K ∗ L) from by intro A B C D E G H I J K L; ac_rfl]))
    (region16 _ _)) ?_
  refine SepWP.exists_elim fun a => SepWP.exists_elim fun b => SepWP.exists_elim fun c => ?_
  wp_sym_steps 20
  rw [tr32 _ (by omega), nib X 8 hX, nib X 4 hX, ule_cap cap1 hc1 hc2]
  refine sepWP_of_pre_eq ?_ (hnext _ (by by_cases h : cap1 - 32 ≤ 2 <;> simp [wp_norm, h])
    (by simp [wp_norm, hrunf]) (by unfold State.spAligned at *; simpa [wp_norm] using half)
    (by simp [wp_norm, hspf]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, hspf]; ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm, c19, c25, c26, c27, c28]
    · simp [wp_norm, cfp]
    · simp [wp_norm, cv]

/-- The saves, below the entry `sp`; `g` is the unused word after `x30`. -/
abbrev Sv (sp x19 x20 x21 x22 x23 x24 x30 g : BitVec 64) : SepProp :=
  ((sp - 64#64) ↦₆₄ x30) ∗ ((sp - 56#64) ↦₆₄ g) ∗ ((sp - 48#64) ↦₆₄ x24) ∗
  ((sp - 40#64) ↦₆₄ x23) ∗ ((sp - 32#64) ↦₆₄ x22) ∗ ((sp - 24#64) ↦₆₄ x21) ∗
  ((sp - 16#64) ↦₆₄ x20) ∗ ((sp - 8#64) ↦₆₄ x19)

theorem region12 (p : BitVec 64) (n : Nat) (hn : 12 ≤ n) (hn2 : n < 2 ^ 32) (F : SepProp) :
    memRegion p n ∗ F ⊢ ∃∗ a : BitVec 32, ∃∗ b : BitVec 32, ∃∗ c : BitVec 32,
      ((p ↦₃₂ a) ∗ ((p + 4#64) ↦₃₂ b) ∗ ((p + 8#64) ↦₃₂ c) ∗ memRegion (p + 12#64) (n - 12) ∗ F) := by
  rw [show n = 4 + (4 + (4 + (n - 12))) by omega, memRegion_split p 4 _ (by omega),
    memRegion_split _ 4 _ (by omega), memRegion_split _ 4 _ (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, show 4 + (4 + (4 + (n - 12))) - 12 = n - 12 by omega]
  refine Entails.trans (mem4_cell p _) (Entails.sepExists_elim fun a => ?_)
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = (memRegion (p + 4#64) 4 ∗ ((p ↦₃₂ a) ∗
    memRegion (p + 8#64) 4 ∗ memRegion (p + 12#64) (n - 12) ∗ F)))) ?_
  refine Entails.trans (mem4_cell _ _) (Entails.sepExists_elim fun b => ?_)
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = (memRegion (p + 8#64) 4 ∗
    (((p + 4#64) ↦₃₂ b) ∗ (p ↦₃₂ a) ∗ memRegion (p + 12#64) (n - 12) ∗ F)))) ?_
  refine Entails.trans (mem4_cell _ _) (Entails.sepExists_elim fun c => ?_)
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = ((p ↦₃₂ a) ∗ ((p + 4#64) ↦₃₂ b) ∗
    ((p + 8#64) ↦₃₂ c) ∗ memRegion (p + 12#64) (n - 12) ∗ F))) ?_
  exact Entails.trans (Entails.sepExists_intro (P := fun c' => (p ↦₃₂ a) ∗ ((p + 4#64) ↦₃₂ b) ∗
      ((p + 8#64) ↦₃₂ c') ∗ memRegion (p + 12#64) (n - 12) ∗ F) c)
    (Entails.trans (Entails.sepExists_intro (P := fun b' => ∃∗ c' : BitVec 32, (p ↦₃₂ a) ∗
      ((p + 4#64) ↦₃₂ b') ∗ ((p + 8#64) ↦₃₂ c') ∗ memRegion (p + 12#64) (n - 12) ∗ F) b)
      (Entails.sepExists_intro (P := fun a' => ∃∗ b' : BitVec 32, ∃∗ c' : BitVec 32, (p ↦₃₂ a') ∗
        ((p + 4#64) ↦₃₂ b') ∗ ((p + 8#64) ↦₃₂ c') ∗ memRegion (p + 12#64) (n - 12) ∗ F) a))

theorem enc3 (ds : List Nat) (a b c : Nat) :
    enc (ds ++ [a, b, c]) = enc ds ++ unpack32 (BitVec.ofNat 32 a) ++ unpack32 (BitVec.ofNat 32 b) ++
      unpack32 (BitVec.ofNat 32 c) := by
  simp [enc, List.flatMap_append]

set_option maxHeartbeats 32000000 in
/-- `0x219864` to the return: `out = (cap, ptr, 35)` with the three checksum digits copied after
the 32 message digits; restore, close the frame. -/
theorem tail3 (s : State) (out ptrF ptr2 w0 w1 w2 : BitVec 64) (ds : List Nat) (capF e0 e1 e2 : Nat)
    (x19 x20 x21 x22 x23 x24 x30 g : BitVec 64)
    (hds : ds.length = 32) (hcap : 35 ≤ capF) (hcap2 : capF < 2 ^ 28)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219864#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx1 : s.readReg64 (.gpr 1#5) = 32#64) (hx19 : s.readReg64 (.gpr 19#5) = out)
    (hx20 : s.readReg64 (.gpr 20#5) = ptr2)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 240#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      KeepRegs [25#5, 26#5, 27#5, 28#5, 29#5] s s' → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Sv (s.sp + 240#64) x19 x20 x21 x22 x23 x24 x30 g ∗
        (out ↦₆₄ BitVec.ofNat 64 capF) ∗ ((out + 8#64) ↦₆₄ ptrF) ∗ ((out + 16#64) ↦₆₄ 35#64) ∗
        (ptrF ↦ₛ enc (ds ++ [e0, e1, e2])) ∗
        memRegion (ptrF + BitVec.ofNat 64 140) (4 * capF - 140) ∗
        (ptr2 ↦₃₂ BitVec.ofNat 32 e0) ∗ ((ptr2 + 4#64) ↦₃₂ BitVec.ofNat 32 e1) ∗
        ((ptr2 + 8#64) ↦₃₂ BitVec.ofNat 32 e2) ∗
        ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 capF) ∗ ((s.sp + 136#64) ↦₆₄ ptrF) ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Sv (s.sp + 240#64) x19 x20 x21 x22 x23 x24 x30 g ∗
        (out ↦₆₄ w0) ∗ ((out + 8#64) ↦₆₄ w1) ∗ ((out + 16#64) ↦₆₄ w2) ∗
        (ptrF ↦ₛ enc ds) ∗ memRegion (ptrF + BitVec.ofNat 64 (4 * ds.length)) (4 * capF - 4 * ds.length) ∗
        (ptr2 ↦₃₂ BitVec.ofNat 32 e0) ∗ ((ptr2 + 4#64) ↦₃₂ BitVec.ofNat 32 e1) ∗
        ((ptr2 + 8#64) ↦₃₂ BitVec.ofNat 32 e2) ∗
        ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 capF) ∗ ((s.sp + 136#64) ↦₆₄ ptrF) ∗ F) post := by
  have hcode := wdig16_hasCode
  rw [hds]
  refine SepWP.weaken_pre (Entails.trans (Entails.of_eq (by
      rw [show ∀ A B C D E G H I J K L M : SepProp, A ∗ B ∗ C ∗ D ∗ E ∗ G ∗ H ∗ I ∗ J ∗ K ∗ L ∗ M =
        G ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ H ∗ I ∗ J ∗ K ∗ L ∗ M) from by intro A B C D E G H I J K L M; ac_rfl]))
    (region12 _ _ (by omega) (by omega) _)) ?_
  refine SepWP.exists_elim fun a => SepWP.exists_elim fun b => SepWP.exists_elim fun c => ?_
  have hS : Sv (s.sp + 240#64) x19 x20 x21 x22 x23 x24 x30 g =
      (((s.sp + 176#64) ↦₆₄ x30) ∗ ((s.sp + 184#64) ↦₆₄ g) ∗ ((s.sp + 192#64) ↦₆₄ x24) ∗
       ((s.sp + 200#64) ↦₆₄ x23) ∗ ((s.sp + 208#64) ↦₆₄ x22) ∗ ((s.sp + 216#64) ↦₆₄ x21) ∗
       ((s.sp + 224#64) ↦₆₄ x20) ∗ ((s.sp + 232#64) ↦₆₄ x19)) := by
    simp only [Sv]
    rw [show s.sp + 240#64 - 64#64 = s.sp + 176#64 from by bv_omega,
      show s.sp + 240#64 - 56#64 = s.sp + 184#64 from by bv_omega,
      show s.sp + 240#64 - 48#64 = s.sp + 192#64 from by bv_omega,
      show s.sp + 240#64 - 40#64 = s.sp + 200#64 from by bv_omega,
      show s.sp + 240#64 - 32#64 = s.sp + 208#64 from by bv_omega,
      show s.sp + 240#64 - 24#64 = s.sp + 216#64 from by bv_omega,
      show s.sp + 240#64 - 16#64 = s.sp + 224#64 from by bv_omega,
      show s.sp + 240#64 - 8#64 = s.sp + 232#64 from by bv_omega]
  rw [hS]
  wp_sym_steps 15
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨fun r hr => ?_, ?_, ?_⟩ ?_)
  · rw [hS]
    rw [enc3, pointsToBytes_append, pointsToBytes_append, pointsToBytes_append]
    simp only [enc_length, List.length_append, unpack32_length, hds, ← pointsTo32_eq_pointsToBytes,
      BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd]
    rw [show 4 * capF - 128 - 12 = 4 * capF - 140 by omega]
    ac_rfl
  all_goals try simp [wp_norm, hrun]
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                 rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm])

/-- The copied buffer: the digits, then the junk the copy carried and the new block's rest. -/
theorem moved (p : BitVec 64) (ds : List Nat) (junk : List (BitVec 8)) (cap nc : Nat)
    (hds : ds.length = 32) (hj : junk.length = 4 * cap - 128) (hc : 32 ≤ cap) (hn : cap ≤ nc)
    (hnc : nc < 2 ^ 28) :
    (p ↦ₛ (enc ds ++ junk)) ∗ memRegion (p + BitVec.ofNat 64 (4 * cap)) (4 * nc - 4 * cap) ⊢
      (p ↦ₛ enc ds) ∗ memRegion (p + BitVec.ofNat 64 128) (4 * nc - 128) := by
  rw [pointsToBytes_append, enc_length, hds, show (4 : Nat) * 32 = 128 from rfl, sepConj_assoc]
  refine sepConj_mono_right ?_
  refine Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length
    (a := p + BitVec.ofNat 64 128) (n := 4 * cap - 128) hj)) ?_
  rw [← memRegion_split' (b := p + BitVec.ofNat 64 128) (b' := p + BitVec.ofNat 64 (4 * cap))
    (n := 4 * cap - 128) (k := 4 * nc - 4 * cap) (N := 4 * nc - 128) (by omega) (by
      have := p.isLt; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega)]
  exact Entails.refl _

open Harness.Alloc in
set_option maxHeartbeats 32000000 in
/-- `0x2198d4`: too little room, so `reserve(3)` moves the digit buffer; back at `0x219864`. -/
theorem tail2 (hdr : subroutine_ok Harness.Text.textProg 0x218c88#64 doReserveSpec)
    (s : State) (ptr1 : BitVec 64) (ds : List Nat) (cap1 off2 : Nat)
    (hds : ds.length = 32) (hc1 : 32 ≤ cap1) (hc2 : cap1 ≤ 34) (hoff : off2 < 2 ^ 32)
    (hfit : r4 off2 + 4 * rnc 32 3 cap1 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2198d4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx1 : s.readReg64 (.gpr 1#5) = 32#64)
    (hnext : ∀ s' : State, s'.pc = 0x219864#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 1#5) = 32#64 → KeepRegs [19#5, 20#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 (rnc 32 3 cap1)) ∗ ((s.sp + 136#64) ↦₆₄ newPtr off2) ∗
          (newPtr off2 ↦ₛ enc ds) ∗
          memRegion (newPtr off2 + BitVec.ofNat 64 128) (4 * rnc 32 3 cap1 - 128) ∗
          memRegion ptr1 (4 * cap1) ∗ memRegion (0x230000#64 + BitVec.ofNat 64 off2) (r4 off2 - off2) ∗
          HeapAt (r4 off2 + 4 * rnc 32 3 cap1) ∗ stackFrameAt s.sp 112 ∗
          ((s.sp + 144#64) ↦₆₄ 32#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗ ((s.sp + 136#64) ↦₆₄ ptr1) ∗
        (ptr1 ↦ₛ enc ds) ∗ memRegion (ptr1 + BitVec.ofNat 64 128) (4 * cap1 - 128) ∗
        HeapAt off2 ∗ stackFrameAt s.sp 112 ∗ ((s.sp + 144#64) ↦₆₄ 32#64) ∗ F) post := by
  have hcode := wdig16_hasCode
  have hrn : rnc 32 3 cap1 = 64 ∨ rnc 32 3 cap1 = 66 ∨ rnc 32 3 cap1 = 68 := by
    unfold rnc; split <;> split <;> omega
  refine SepWP.memRegion_bytes (ptr1 + BitVec.ofNat 64 128) (4 * cap1 - 128) (by omega)
    (F := ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗ ((s.sp + 136#64) ↦₆₄ ptr1) ∗
      (ptr1 ↦ₛ enc ds) ∗ HeapAt off2 ∗ stackFrameAt s.sp 112 ∗ ((s.sp + 144#64) ↦₆₄ 32#64) ∗ F)
    (by ac_rfl) fun junk hj => ?_
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (call_dr hdr _ (s.sp + 128#64) ptr1 cap1 32 3 off2 (enc ds ++ junk)
    (by simp [hds, hj]; omega) (by omega) (by omega) hoff hfit
    (((s.sp + 144#64) ↦₆₄ 32#64) ∗ F) 0x2198e8#64 target post (by simp [wp_norm])
    (by simp [wp_norm, hrun]) (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hx1]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [pointsToBytes_append, enc_length, hds]
    simp only [wp_norm, -reduceStackFrameAt]
    try rw [show s.sp + 128#64 + 8#64 = s.sp + 136#64 from by bv_omega]
    ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [wp_norm, -reduceStackFrameAt]
  try rw [show s.sp + 128#64 + 8#64 = s.sp + 136#64 from by bv_omega]
  rw [← hspf]
  wp_sym_steps 2
  refine SepWP.weaken_pre ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrunf])
    (by unfold State.spAligned at *; simpa [wp_norm] using half) (by simp [wp_norm, hspf])
    (by simp [wp_norm]) ?_)
  · rw [hspf]
    sep_frame_apply entails_frame_left (moved (newPtr off2) ds junk cap1 (rnc 32 3 cap1) hds hj hc1
      (by unfold rnc; split <;> split <;> omega) (by omega))
    sep_frame_apply entails_frame_left (pointsToBytes_entails_memRegion_of_length (a := ptr1)
      (bs := enc ds ++ junk) (n := 4 * cap1) (by simp [hds, hj]; omega))
    sep_entail
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm, c19, c20, c25, c26, c27, c28]
    · simp [wp_norm, cfp]
    · simp [wp_norm, cv]

end Harness.Shake.WDig16

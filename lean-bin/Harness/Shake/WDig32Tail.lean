/-
`wots_digits::<32>`'s tail (`0x222e70` to the return): the checksum's three digits pushed into a fresh
`Vec<u32>` grown by `grow_one`, the room test, `reserve(3)` when needed, and the copy into `out`.
-/
import Harness.Shake.WDig32Csum
import Harness.Shake.WDig16Tail
import Harness.Alloc.DoReserve
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Fpk16
open Harness.Shake.WDig16 (region16 region12 nib enc3 tr32)

namespace Harness.Shake.WDig32

arm64_proof_prelude


theorem lo4 (X : Nat) (hX : X < 2 ^ 16) :
    BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 X)) &&& 15#64 = BitVec.ofNat 64 (X % 16) := by
  have h15 : ∀ x : Nat, x &&& 15 = x % 16 := fun x => Nat.and_two_pow_sub_one_eq_mod x 4
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow, h15]
  omega

theorem ule_cap (cap : Nat) (h1 : 64 ≤ cap) (h2 : cap < 2 ^ 28) :
    (BitVec.ofNat 64 cap - 64#64).ule 2#64 = decide (cap - 64 ≤ 2) := by
  simp only [BitVec.ule, BitVec.toNat_sub, BitVec.toNat_ofNat]
  congr 1; apply propext; omega

open Harness.Alloc in
set_option maxHeartbeats 32000000 in
theorem tail1 (hgo : subroutine_ok Harness.Text.textProg 0x218c24#64 growOneSpec)
    (s : State) (ptr1 : BitVec 64) (cap1 off X : Nat) (hX : X < 2 ^ 16) (hoff : off < 2 ^ 32)
    (hfit : r4 off + 16 ≤ 0x1000000) (hc1 : 64 ≤ cap1) (hc2 : cap1 < 2 ^ 28)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222e70#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 280#64)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 X)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 ((X >>> 8) % 16))
    (hnext : ∀ s' : State, s'.pc = (if cap1 - 64 ≤ 2 then 0x222f34#64 else 0x222ec4#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 1#5) = 64#64 → s'.readReg64 (.gpr 20#5) = newPtr off →
      KeepRegs [19#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        ((newPtr off ↦₃₂ BitVec.ofNat 32 ((X >>> 8) % 16)) ∗
          ((newPtr off + 4#64) ↦₃₂ BitVec.ofNat 32 ((X >>> 4) % 16)) ∗
          ((newPtr off + 8#64) ↦₃₂ BitVec.ofNat 32 (X % 16)) ∗
          memRegion (newPtr off + 12#64) 4 ∗
          ((s.sp + 280#64) ↦₆₄ 4#64) ∗ ((s.sp + 288#64) ↦₆₄ newPtr off) ∗
          ((s.sp + 296#64) ↦₆₄ 2#64) ∗ memRegion (0x230000#64 + BitVec.ofNat 64 off) (r4 off - off) ∗
          HeapAt (r4 off + 16) ∗ ((s.sp + 256#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗
          ((s.sp + 264#64) ↦₆₄ ptr1) ∗ ((s.sp + 272#64) ↦₆₄ 64#64) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 280#64) ↦₆₄ 0#64) ∗ ((s.sp + 288#64) ↦₆₄ 4#64) ∗ ((s.sp + 296#64) ↦₆₄ 0#64) ∗
        ((s.sp + 256#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗ ((s.sp + 264#64) ↦₆₄ ptr1) ∗
        ((s.sp + 272#64) ↦₆₄ 64#64) ∗ HeapAt off ∗ stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := wdig32_hasCode
  wp_sym_step
  refine sepWP_of_pre_eq ?_ (call_go hgo _ (s.sp + 280#64) 4#64 0 off [] rfl (by omega) hoff
    (by unfold ncOf; simpa using hfit)
    (((s.sp + 296#64) ↦₆₄ 0#64) ∗ ((s.sp + 256#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗
      ((s.sp + 264#64) ↦₆₄ ptr1) ∗ ((s.sp + 272#64) ↦₆₄ 64#64) ∗ F)
    0x222e74#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, pointsToBytes_nil, emp_sepConj]
    try rw [show s.sp + 280#64 + 8#64 = s.sp + 288#64 from by bv_omega]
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
  try rw [lo4 X hX]
  rw [tr32 ((X >>> 8) % 16) (by omega), nib X 4 hX, ule_cap cap1 hc1 hc2]
  try rw [tr32 (X % 16) (by omega)]
  refine sepWP_of_pre_eq ?_ (hnext _ (by by_cases h : cap1 - 64 ≤ 2 <;> simp [wp_norm, h])
    (by simp [wp_norm, hrunf]) (by unfold State.spAligned at *; simpa [wp_norm] using half)
    (by simp [wp_norm, hspf]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, hspf]; ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm, c19, c25, c26, c27, c28]
    · simp [wp_norm, cfp]
    · simp [wp_norm, cv]

/-- The saves, below the entry `sp`. -/
abbrev Sv (sp x19 x20 x21 x22 x23 x24 x29 x30 : BitVec 64) : SepProp :=
  ((sp - 64#64) ↦₆₄ x29) ∗ ((sp - 56#64) ↦₆₄ x30) ∗ ((sp - 48#64) ↦₆₄ x24) ∗
  ((sp - 40#64) ↦₆₄ x23) ∗ ((sp - 32#64) ↦₆₄ x22) ∗ ((sp - 24#64) ↦₆₄ x21) ∗
  ((sp - 16#64) ↦₆₄ x20) ∗ ((sp - 8#64) ↦₆₄ x19)

set_option maxHeartbeats 32000000 in
/-- `0x222ec4` to the return: `out = (cap, ptr, 67)` with the three checksum digits copied after
the 64 message digits; restore, close the frame. -/
theorem tail3 (s : State) (out ptrF ptr2 w0 w1 w2 : BitVec 64) (ds : List Nat) (capF e0 e1 e2 : Nat)
    (x19 x20 x21 x22 x23 x24 x29 x30 : BitVec 64)
    (hds : ds.length = 64) (hcap : 67 ≤ capF) (hcap2 : capF < 2 ^ 28)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222ec4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx1 : s.readReg64 (.gpr 1#5) = 64#64) (hx19 : s.readReg64 (.gpr 19#5) = out)
    (hx20 : s.readReg64 (.gpr 20#5) = ptr2) (hx29 : s.readReg64 (.gpr 29#5) = x29)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 368#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      KeepRegs [25#5, 26#5, 27#5, 28#5, 29#5] s s' → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Sv (s.sp + 368#64) x19 x20 x21 x22 x23 x24 x29 x30 ∗
        (out ↦₆₄ BitVec.ofNat 64 capF) ∗ ((out + 8#64) ↦₆₄ ptrF) ∗ ((out + 16#64) ↦₆₄ 67#64) ∗
        (ptrF ↦ₛ enc (ds ++ [e0, e1, e2])) ∗
        memRegion (ptrF + BitVec.ofNat 64 268) (4 * capF - 268) ∗
        (ptr2 ↦₃₂ BitVec.ofNat 32 e0) ∗ ((ptr2 + 4#64) ↦₃₂ BitVec.ofNat 32 e1) ∗
        ((ptr2 + 8#64) ↦₃₂ BitVec.ofNat 32 e2) ∗
        ((s.sp + 256#64) ↦₆₄ BitVec.ofNat 64 capF) ∗ ((s.sp + 264#64) ↦₆₄ ptrF) ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Sv (s.sp + 368#64) x19 x20 x21 x22 x23 x24 x29 x30 ∗
        (out ↦₆₄ w0) ∗ ((out + 8#64) ↦₆₄ w1) ∗ ((out + 16#64) ↦₆₄ w2) ∗
        (ptrF ↦ₛ enc ds) ∗ memRegion (ptrF + BitVec.ofNat 64 (4 * ds.length)) (4 * capF - 4 * ds.length) ∗
        (ptr2 ↦₃₂ BitVec.ofNat 32 e0) ∗ ((ptr2 + 4#64) ↦₃₂ BitVec.ofNat 32 e1) ∗
        ((ptr2 + 8#64) ↦₃₂ BitVec.ofNat 32 e2) ∗
        ((s.sp + 256#64) ↦₆₄ BitVec.ofNat 64 capF) ∗ ((s.sp + 264#64) ↦₆₄ ptrF) ∗ F) post := by
  have hcode := wdig32_hasCode
  rw [hds]
  refine SepWP.weaken_pre (Entails.trans (Entails.of_eq (by
      rw [show ∀ A B C D E G H I J K L M : SepProp, A ∗ B ∗ C ∗ D ∗ E ∗ G ∗ H ∗ I ∗ J ∗ K ∗ L ∗ M =
        G ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ H ∗ I ∗ J ∗ K ∗ L ∗ M) from by intro A B C D E G H I J K L M; ac_rfl]))
    (region12 _ _ (by omega) (by omega) _)) ?_
  refine SepWP.exists_elim fun a => SepWP.exists_elim fun b => SepWP.exists_elim fun c => ?_
  have hS : Sv (s.sp + 368#64) x19 x20 x21 x22 x23 x24 x29 x30 =
      (((s.sp + 304#64) ↦₆₄ x29) ∗ ((s.sp + 312#64) ↦₆₄ x30) ∗ ((s.sp + 320#64) ↦₆₄ x24) ∗
       ((s.sp + 328#64) ↦₆₄ x23) ∗ ((s.sp + 336#64) ↦₆₄ x22) ∗ ((s.sp + 344#64) ↦₆₄ x21) ∗
       ((s.sp + 352#64) ↦₆₄ x20) ∗ ((s.sp + 360#64) ↦₆₄ x19)) := by
    simp only [Sv]
    rw [show s.sp + 368#64 - 64#64 = s.sp + 304#64 from by bv_omega,
      show s.sp + 368#64 - 56#64 = s.sp + 312#64 from by bv_omega,
      show s.sp + 368#64 - 48#64 = s.sp + 320#64 from by bv_omega,
      show s.sp + 368#64 - 40#64 = s.sp + 328#64 from by bv_omega,
      show s.sp + 368#64 - 32#64 = s.sp + 336#64 from by bv_omega,
      show s.sp + 368#64 - 24#64 = s.sp + 344#64 from by bv_omega,
      show s.sp + 368#64 - 16#64 = s.sp + 352#64 from by bv_omega,
      show s.sp + 368#64 - 8#64 = s.sp + 360#64 from by bv_omega]
  rw [hS]
  wp_sym_steps 15
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨fun r hr => ?_, ?_, ?_⟩ ?_)
  · rw [hS]
    rw [enc3, pointsToBytes_append, pointsToBytes_append, pointsToBytes_append]
    simp only [enc_length, List.length_append, unpack32_length, hds, ← pointsTo32_eq_pointsToBytes,
      BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd]
    rw [show 4 * capF - 256 - 12 = 4 * capF - 268 by omega]
    ac_rfl
  all_goals try simp [wp_norm, hrun, hx29]
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                 rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm, hx29])

/-- The copied buffer: the digits, then the junk the copy carried and the new block's rest. -/
theorem moved (p : BitVec 64) (ds : List Nat) (junk : List (BitVec 8)) (cap nc : Nat)
    (hds : ds.length = 64) (hj : junk.length = 4 * cap - 256) (hc : 64 ≤ cap) (hn : cap ≤ nc)
    (hnc : nc < 2 ^ 28) :
    (p ↦ₛ (enc ds ++ junk)) ∗ memRegion (p + BitVec.ofNat 64 (4 * cap)) (4 * nc - 4 * cap) ⊢
      (p ↦ₛ enc ds) ∗ memRegion (p + BitVec.ofNat 64 256) (4 * nc - 256) := by
  rw [pointsToBytes_append, enc_length, hds, show (4 : Nat) * 64 = 256 from rfl, sepConj_assoc]
  refine sepConj_mono_right ?_
  refine Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length
    (a := p + BitVec.ofNat 64 256) (n := 4 * cap - 256) hj)) ?_
  rw [← memRegion_split' (b := p + BitVec.ofNat 64 256) (b' := p + BitVec.ofNat 64 (4 * cap))
    (n := 4 * cap - 256) (k := 4 * nc - 4 * cap) (N := 4 * nc - 256) (by omega) (by
      have := p.isLt; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega)]
  exact Entails.refl _

open Harness.Alloc in
set_option maxHeartbeats 32000000 in
/-- `0x222f34`: too little room, so `reserve(3)` moves the digit buffer; back at `0x222ec4`. -/
theorem tail2 (hdr : subroutine_ok Harness.Text.textProg 0x218c88#64 doReserveSpec)
    (s : State) (ptr1 : BitVec 64) (ds : List Nat) (cap1 off2 : Nat)
    (hds : ds.length = 64) (hc1 : 64 ≤ cap1) (hc2 : cap1 ≤ 66) (hoff : off2 < 2 ^ 32)
    (hfit : r4 off2 + 4 * rnc 64 3 cap1 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222f34#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx1 : s.readReg64 (.gpr 1#5) = 64#64)
    (hnext : ∀ s' : State, s'.pc = 0x222ec4#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 1#5) = 64#64 → KeepRegs [19#5, 20#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 256#64) ↦₆₄ BitVec.ofNat 64 (rnc 64 3 cap1)) ∗ ((s.sp + 264#64) ↦₆₄ newPtr off2) ∗
          (newPtr off2 ↦ₛ enc ds) ∗
          memRegion (newPtr off2 + BitVec.ofNat 64 256) (4 * rnc 64 3 cap1 - 256) ∗
          memRegion ptr1 (4 * cap1) ∗ memRegion (0x230000#64 + BitVec.ofNat 64 off2) (r4 off2 - off2) ∗
          HeapAt (r4 off2 + 4 * rnc 64 3 cap1) ∗ stackFrameAt s.sp 112 ∗
          ((s.sp + 272#64) ↦₆₄ 64#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 256#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗ ((s.sp + 264#64) ↦₆₄ ptr1) ∗
        (ptr1 ↦ₛ enc ds) ∗ memRegion (ptr1 + BitVec.ofNat 64 256) (4 * cap1 - 256) ∗
        HeapAt off2 ∗ stackFrameAt s.sp 112 ∗ ((s.sp + 272#64) ↦₆₄ 64#64) ∗ F) post := by
  have hcode := wdig32_hasCode
  have hrn : rnc 64 3 cap1 = 128 ∨ rnc 64 3 cap1 = 130 ∨ rnc 64 3 cap1 = 132 := by
    unfold rnc; split <;> split <;> omega
  refine SepWP.memRegion_bytes (ptr1 + BitVec.ofNat 64 256) (4 * cap1 - 256) (by omega)
    (F := ((s.sp + 256#64) ↦₆₄ BitVec.ofNat 64 cap1) ∗ ((s.sp + 264#64) ↦₆₄ ptr1) ∗
      (ptr1 ↦ₛ enc ds) ∗ HeapAt off2 ∗ stackFrameAt s.sp 112 ∗ ((s.sp + 272#64) ↦₆₄ 64#64) ∗ F)
    (by ac_rfl) fun junk hj => ?_
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (call_dr hdr _ (s.sp + 256#64) ptr1 cap1 64 3 off2 (enc ds ++ junk)
    (by simp [hds, hj]; omega) (by omega) (by omega) hoff hfit
    (((s.sp + 272#64) ↦₆₄ 64#64) ∗ F) 0x222f48#64 target post (by simp [wp_norm])
    (by simp [wp_norm, hrun]) (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hx1]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [pointsToBytes_append, enc_length, hds]
    simp only [wp_norm, -reduceStackFrameAt]
    try rw [show s.sp + 256#64 + 8#64 = s.sp + 264#64 from by bv_omega]
    ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [wp_norm, -reduceStackFrameAt]
  try rw [show s.sp + 256#64 + 8#64 = s.sp + 264#64 from by bv_omega]
  rw [← hspf]
  wp_sym_steps 2
  refine SepWP.weaken_pre ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrunf])
    (by unfold State.spAligned at *; simpa [wp_norm] using half) (by simp [wp_norm, hspf])
    (by simp [wp_norm]) ?_)
  · rw [hspf]
    sep_frame_apply entails_frame_left (moved (newPtr off2) ds junk cap1 (rnc 64 3 cap1) hds hj hc1
      (by unfold rnc; split <;> split <;> omega) (by omega))
    sep_frame_apply entails_frame_left (pointsToBytes_entails_memRegion_of_length (a := ptr1)
      (bs := enc ds ++ junk) (n := 4 * cap1) (by simp [hds, hj]; omega))
    sep_entail
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm, c19, c20, c25, c26, c27, c28]
    · simp [wp_norm, cfp]
    · simp [wp_norm, cv]

end Harness.Shake.WDig32

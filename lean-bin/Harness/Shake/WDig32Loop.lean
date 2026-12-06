/-
`wots_digits::<32>` (`0x222b40`): the prologue, pushing one base-16 digit into the `Vec<u32>` at
`sp + 0x118` (growing it through `RawVec::grow_one` when full), and the loop over the 32 message bytes.
-/
import Harness.Shake.WDig32Code
import Harness.Shake.WDig16Loop
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Fpk16
open Harness.Shake.WDig16 (VecB VM dig tr32 sub4 digs digs_length digs_take_succ hi_nib lo_nib)

namespace Harness.Shake.WDig32

arm64_proof_prelude


theorem beq64 (len : Nat) (_h : len < 64) :
    (BitVec.ofNat 64 (len + 1) == 64#64) = decide (len + 1 = 64) := by
  by_cases h' : len + 1 = 64
  · rw [h']; simp
  · simp only [h', decide_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    omega

/-- What the store leaves alone. -/
abbrev K_s (s0 s : State) : Prop :=
  KeepRegs [8#5, 19#5, 20#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5] s0 s

set_option maxHeartbeats 16000000 in
/-- `0x222b88`: `bits -= 4`, store `(total >> bits) & 15` at `ptr[len]`, `len += 1`, leave at 64. -/
theorem store (s : State) (ptr w0 : BitVec 64) (w1 : BitVec 32) (bits len t : Nat)
    (hb4 : 4 ≤ bits) (hb : bits < 12) (hlen : len < 64) (ht : t < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222b88#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = ptr)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 bits)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (hnext : ∀ s' : State, s'.pc = (if len + 1 = 64 then 0x222bdc#64 else 0x222ba8#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (len + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (bits - 4) →
      K_s s s' →
      SepWP Harness.Text.textProg target s'
        (((ptr + BitVec.ofNat 64 (4 * len)) ↦₃₂ BitVec.ofNat 32 ((t >>> (bits - 4)) % 16)) ∗
          ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 (len + 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((ptr + BitVec.ofNat 64 (4 * len)) ↦₃₂ w1) ∗ ((s.sp + 296#64) ↦₆₄ w0) ∗ F) post := by
  have hcode := wdig32_hasCode
  rw [← shl2 len (by omega)]
  wp_sym_steps 8
  have hd : (t >>> (bits - 4)) % 16 < 2 ^ 32 := by omega
  rw [dig t bits ht hb4 hb, tr32 _ hd, sub4 bits hb4 hb, shl2 len (by omega), add1, beq64 len hlen]
  refine hnext _ (by by_cases h : len + 1 = 64 <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
/-- `0x222b88` with room in the buffer: the digit appended to the encoded `Vec`. -/
theorem push_room (s : State) (ptr w0 : BitVec 64) (ds : List Nat) (cap bits t : Nat)
    (hb4 : 4 ≤ bits) (hb : bits < 12) (hlt : ds.length < cap) (hl32 : ds.length < 64)
    (hcap : cap < 2 ^ 28) (ht : t < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222b88#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = ptr)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ds.length)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 bits)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (hnext : ∀ s' : State, s'.pc = (if ds.length + 1 = 64 then 0x222bdc#64 else 0x222ba8#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ds.length + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (bits - 4) →
      K_s s s' →
      SepWP Harness.Text.textProg target s'
        ((ptr ↦ₛ enc (ds ++ [(t >>> (bits - 4)) % 16])) ∗
          memRegion (ptr + BitVec.ofNat 64 (4 * (ds.length + 1))) (4 * cap - 4 * (ds.length + 1)) ∗
          ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 (ds.length + 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((ptr ↦ₛ enc ds) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * ds.length)) (4 * cap - 4 * ds.length) ∗
        ((s.sp + 296#64) ↦₆₄ w0) ∗ F) post := by
  rw [memRegion_split' (n := 4) (k := 4 * cap - 4 * (ds.length + 1))
    (b' := ptr + BitVec.ofNat 64 (4 * (ds.length + 1))) (by omega) (addr4 ptr _) (by omega)]
  refine SepWP.weaken_pre (Entails.trans (Entails.of_eq (by
      rw [show ∀ A B C D G : SepProp, A ∗ (B ∗ C) ∗ D ∗ G = B ∗ (D ∗ A ∗ C ∗ G) from by
        intro A B C D G; ac_rfl]))
    (mem4_cell _ _)) ?_
  refine SepWP.exists_elim fun w1 => ?_
  refine store s ptr w0 w1 bits ds.length t hb4 hb hl32 ht _ target post hpc hrun hal
    hx8 hx22 hx23 hx24 ?_
  intro s' hpc' hrun' hal' hsp' h22 h23 hk'
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' h22 h23 hk')
  rw [enc_snoc, pointsToBytes_append, enc_length, ← pointsTo32_eq_pointsToBytes]
  ac_rfl

/-- What `emit` leaves alone. -/
abbrev K_e (s0 s : State) : Prop :=
  KeepRegs [19#5, 20#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5] s0 s

open Harness.Alloc in
set_option maxHeartbeats 32000000 in
/-- `0x222b7c`: push one digit, growing the `Vec` first when it is full. -/
theorem emit (hgo : subroutine_ok Harness.Text.textProg 0x218c24#64 growOneSpec)
    (s : State) (ptr w0 : BitVec 64) (ds : List Nat) (cap off0 g off bits t : Nat)
    (hb4 : 4 ≤ bits) (hb : bits < 12) (ht : t < 2 ^ 32) (hok : VecB ptr ds.length cap off0 g off)
    (hdk : ds.length < 64) (hheap : off0 + 2000 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222b7c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = ptr)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ds.length)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 bits)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (hnext : ∀ (s' : State) (ptr' : BitVec 64) (cap' g' off' : Nat),
      VecB ptr' (ds.length + 1) cap' off0 g' off' →
      s'.pc = (if ds.length + 1 = 64 then 0x222bdc#64 else 0x222ba8#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = ptr' →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ds.length + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (bits - 4) →
      K_e s s' →
      SepWP Harness.Text.textProg target s'
        (VM (s.sp + 280#64) ptr' (ds ++ [(t >>> (bits - 4)) % 16]) cap' off0 g' off' ∗
          ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 (ds.length + 1)) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VM (s.sp + 280#64) ptr ds cap off0 g off ∗ ((s.sp + 296#64) ↦₆₄ w0) ∗
        stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := wdig32_hasCode
  obtain ⟨⟨hlc, hcb0, hoff12, hoff, hcase⟩, hcb⟩ := hok
  have hcap : cap < 2 ^ 23 := by
    rcases hcase with ⟨hc, -⟩ | ⟨-, -, ho⟩ <;> omega
  have hoff0 : off0 ≤ off := by
    rcases hcase with ⟨-, -, ho, -⟩ | ⟨-, -, ho⟩ <;> omega
  have hbeq : (BitVec.ofNat 64 ds.length == BitVec.ofNat 64 cap) = decide (ds.length = cap) := by
    by_cases h : ds.length = cap
    · rw [h]; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      omega
  simp only [VM]
  try rw [show s.sp + 280#64 + 8#64 = s.sp + 288#64 from by bv_omega]
  wp_sym_steps 3
  try rw [hbeq]
  by_cases hfull : ds.length = cap
  · try simp only [hfull, decide_true, ite_true]
    wp_sym_steps 2
    have hfit : r4 off + 4 * ncOf cap ≤ 0x1000000 := by
      unfold r4 ncOf; split <;> omega
    refine sepWP_of_pre_eq ?_ (call_go hgo _ (s.sp + 280#64) ptr cap off (enc ds) (by simp [hfull])
      (by omega) (by omega) hfit
      (memRegion (ptr + BitVec.ofNat 64 (4 * cap)) (4 * cap - 4 * cap) ∗
        memRegion (0x230000#64 + BitVec.ofNat 64 off0) g ∗ ((s.sp + 296#64) ↦₆₄ w0) ∗ F)
      0x222bd4#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
      (by simp [wp_norm]) ?_)
    · simp only [wp_norm, -reduceStackFrameAt]
      try rw [show s.sp + 280#64 + 8#64 = s.sp + 288#64 from by bv_omega]
      ac_rfl
    intro sf hpcf hrunf half hspf hcsf
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
    simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    simp only [wp_norm, -reduceStackFrameAt]
    try rw [show s.sp + 280#64 + 8#64 = s.sp + 288#64 from by bv_omega]
    wp_sym_steps 2
    have hnc : cap < ncOf cap := by unfold ncOf; split <;> omega
    have hnc' : ncOf cap ≤ 2 * cap + 4 := by unfold ncOf; split <;> omega
    have hnc2 : 2 * cap ≤ ncOf cap ∧ 4 ≤ ncOf cap := by unfold ncOf; split <;> omega
    refine sepWP_of_pre_eq ?_ (push_room _ (newPtr off) w0 ds (ncOf cap) bits t hb4 hb
      (by omega) hdk (by omega) ht
      (((s.sp + 280#64) ↦₆₄ BitVec.ofNat 64 (ncOf cap)) ∗ ((s.sp + 288#64) ↦₆₄ newPtr off) ∗
        (ptr ↦ₛ enc ds) ∗ memRegion (0x230000#64 + BitVec.ofNat 64 off) (r4 off - off) ∗
        HeapAt (r4 off + 4 * ncOf cap) ∗ stackFrameAt s.sp 112 ∗
        memRegion (ptr + BitVec.ofNat 64 (4 * cap)) (4 * cap - 4 * cap) ∗
        memRegion (0x230000#64 + BitVec.ofNat 64 off0) g ∗ F)
      target post (by simp [wp_norm]) (by simp [wp_norm, hrunf])
      (by unfold State.spAligned at *; simpa [wp_norm, hspf] using hal) (by simp [wp_norm])
      (by simp [wp_norm, c22, hx22]) (by simp [wp_norm, c23, hx23]) (by simp [wp_norm, c24, hx24]) ?_)
    · simp only [wp_norm, -reduceStackFrameAt, hfull, hspf]; ac_rfl
    intro s' hpc' hrun' hal' hsp' h22 h23 hk'
    have hsp2 : s'.sp = s.sp := by rw [hsp']; simp [wp_norm, hspf]
    refine SepWP.weaken_pre ?_ (hnext s' (newPtr off) (ncOf cap) (r4 off - off0)
      (r4 off + 4 * ncOf cap) ?_ hpc' hrun' hal' hsp2 ?_ h22 h23 ?_)
    · simp only [VM, List.length_append, List.length_singleton, wp_norm, -reduceStackFrameAt,
        hspf, Nat.sub_self, memRegion_zero, hfull]
      try rw [show s.sp + 280#64 + 8#64 = s.sp + 288#64 from by bv_omega]
      sep_frame_apply entails_frame_left (garbage_merge ptr ds cap off0 g off
        ⟨hlc, hcb0, hoff12, hoff, hcase⟩ hfull)
      sep_entail
    · refine ⟨⟨by omega, by omega, by unfold r4; omega, hfit, Or.inr ⟨by omega, ?_, by unfold r4; omega⟩⟩, by omega⟩
      simp only [newPtr]; congr 2; unfold r4; omega
    · rw [hk'.1 8#5 (by simp)]; simp [wp_norm]
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp)] <;>
          simp [wp_norm, c19, c20, c21, c24, c25, c26, c27, c28]
      · rw [hk'.2.1]; simp [wp_norm, cfp]
      · rw [hk'.2.2]; simp [wp_norm, cv]
  · try simp only [hfull, decide_false, ite_false, Bool.false_eq_true]
    refine sepWP_of_pre_eq ?_ (push_room _ ptr w0 ds cap bits t hb4 hb (by omega) hdk (by omega) ht
      (((s.sp + 280#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 288#64) ↦₆₄ ptr) ∗
        memRegion (0x230000#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off ∗ stackFrameAt s.sp 112 ∗ F)
      target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hx8])
      (by simp [wp_norm, hx22]) (by simp [wp_norm, hx23]) (by simp [wp_norm, hx24]) ?_)
    · simp only [wp_norm]; ac_rfl
    · intro s' hpc' hrun' hal' hsp' h22 h23 hk'
      refine sepWP_of_pre_eq ?_ (hnext s' ptr cap g off ⟨⟨by omega, by omega, hoff12, hoff, ?_⟩, by omega⟩ hpc' hrun' hal'
        (by rw [hsp']; simp [wp_norm]) (by rw [hk'.1 8#5 (by simp)]; simp [wp_norm, hx8]) h22 h23
        (KeepRegs.trans ?_ (KeepRegs.mono ?_ hk')))
      · simp only [VM, List.length_append, List.length_singleton, wp_norm]
        try rw [show s.sp + 280#64 + 8#64 = s.sp + 288#64 from by bv_omega]
        ac_rfl
      · rcases hcase with ⟨hc, -⟩ | h
        · omega
        · exact Or.inr h
      · refine ⟨fun r hr => ?_, ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
        · simp [wp_norm]
        · simp [wp_norm]
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with h | h | h | h | h | h | h | h <;> simp [h]



set_option maxHeartbeats 16000000 in
/-- The prologue: open the 304-byte frame, save `x19..x24, x29, x30`, start the digit `Vec` empty. -/
theorem pro (s : State) (out msgp : BitVec 64) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222b40#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = out) (hx1 : s.readReg64 (.gpr 1#5) = msgp)
    (hnext : ∀ s' : State, s'.pc = 0x222ba8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp - 368#64 → s'.readReg64 (.gpr 8#5) = 4#64 → s'.readReg64 (.gpr 19#5) = out →
      s'.readReg64 (.gpr 20#5) = 0#64 → s'.readReg64 (.gpr 21#5) = msgp →
      s'.readReg64 (.gpr 22#5) = 0#64 → s'.readReg64 (.gpr 23#5) = 0#64 →
      s'.readReg64 (.gpr 24#5) = 0#64 → KeepRegs [25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp - 368#64 + 280#64) ↦₆₄ 0#64) ∗
          ((s.sp - 368#64 + 288#64) ↦₆₄ 4#64) ∗
          ((s.sp - 368#64 + 296#64) ↦₆₄ 0#64) ∗
          ((s.sp - 368#64 + 304#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
          ((s.sp - 368#64 + 312#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
          ((s.sp - 368#64 + 320#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
          ((s.sp - 368#64 + 328#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
          ((s.sp - 368#64 + 336#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
          ((s.sp - 368#64 + 344#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
          ((s.sp - 368#64 + 352#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
          ((s.sp - 368#64 + 360#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 368#64 + 280#64) ↦₆₄ a0) ∗
        ((s.sp - 368#64 + 288#64) ↦₆₄ a1) ∗
        ((s.sp - 368#64 + 296#64) ↦₆₄ a2) ∗
        ((s.sp - 368#64 + 304#64) ↦₆₄ a3) ∗
        ((s.sp - 368#64 + 312#64) ↦₆₄ a4) ∗
        ((s.sp - 368#64 + 320#64) ↦₆₄ a5) ∗
        ((s.sp - 368#64 + 328#64) ↦₆₄ a6) ∗
        ((s.sp - 368#64 + 336#64) ↦₆₄ a7) ∗
        ((s.sp - 368#64 + 344#64) ↦₆₄ a8) ∗
        ((s.sp - 368#64 + 352#64) ↦₆₄ a9) ∗
        ((s.sp - 368#64 + 360#64) ↦₆₄ a10) ∗ F) post := by
  have hcode := wdig32_hasCode
  wp_sym_steps 15
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

/-- What the fill leaves alone. -/
abbrev K_f (s0 s : State) : Prop :=
  KeepRegs [8#5, 19#5, 21#5, 22#5, 25#5, 26#5, 27#5, 28#5] s0 s

set_option maxHeartbeats 16000000 in
/-- `0x222ba8` with no bits left: read byte `i` into `total`, then on to the push. -/
theorem fill (s : State) (msgp : BitVec 64) (msg : List (BitVec 8)) (i t : Nat)
    (hl : msg.length = 32) (hi : i < 32) (ht : t < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222ba8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 i)
    (hx21 : s.readReg64 (.gpr 21#5) = msgp)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (hnext : ∀ s' : State, s'.pc = 0x222b7c#64 →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (i + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 8 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((t * 256 + msg[i].toNat) % 2 ^ 32) →
      K_f s s' →
      SepWP Harness.Text.textProg target s' ((msgp ↦ₛ msg) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((msgp ↦ₛ msg) ∗ F) post := by
  have hcode := wdig32_hasCode
  have hult : (31#64).ult (BitVec.ofNat 64 i) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  wp_sym_steps 4
  try simp only [hult, Bool.false_eq_true, ite_false]
  rw [pointsToBytes_focus msgp msg i 1 (by omega)]
  have hsl : ProofLib.ByteSlice.slice msg i 1 = [msg[i]] := by
    unfold ProofLib.ByteSlice.slice; rw [List.drop_eq_getElem_cons (by omega)]; rfl
  rw [hsl, pointsToBytes_singleton]
  wp_sym_steps 1
  rw [← pointsToBytes_singleton, ← hsl, ← pointsToBytes_focus msgp msg i 1 (by omega)]
  wp_sym_steps 4
  rw [orr8 _ t ht]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, add1]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

/-- What one byte leaves alone. -/
abbrev K_b (s0 s : State) : Prop := KeepRegs [19#5, 21#5, 25#5, 26#5, 27#5, 28#5] s0 s

open Harness.Alloc in
set_option maxHeartbeats 32000000 in
/-- One byte: read it, push its high then its low nibble. -/
theorem byte (hgo : subroutine_ok Harness.Text.textProg 0x218c24#64 growOneSpec)
    (s : State) (msgp ptr w0 : BitVec 64) (msg : List (BitVec 8)) (ds : List Nat)
    (i t cap off0 g off : Nat)
    (hl : msg.length = 32) (hi : i < 32) (ht : t < 2 ^ 32) (hds : ds.length = 2 * i)
    (hok : VecB ptr ds.length cap off0 g off) (hheap : off0 + 2000 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222ba8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = ptr)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 i)
    (hx21 : s.readReg64 (.gpr 21#5) = msgp)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ds.length)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (hnext : ∀ (s' : State) (ptr' : BitVec 64) (cap' g' off' : Nat),
      VecB ptr' (ds.length + 2) cap' off0 g' off' →
      s'.pc = (if i + 1 = 32 then 0x222bdc#64 else 0x222ba8#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = ptr' →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (i + 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ds.length + 2) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((t * 256 + msg[i].toNat) % 2 ^ 32) →
      K_b s s' →
      SepWP Harness.Text.textProg target s'
        (VM (s.sp + 280#64) ptr' (ds ++ [msg[i].toNat / 16, msg[i].toNat % 16]) cap' off0 g' off' ∗
          ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 (ds.length + 2)) ∗ stackFrameAt s.sp 112 ∗
          (msgp ↦ₛ msg) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VM (s.sp + 280#64) ptr ds cap off0 g off ∗ ((s.sp + 296#64) ↦₆₄ w0) ∗
        stackFrameAt s.sp 112 ∗ (msgp ↦ₛ msg) ∗ F) post := by
  have hcode := wdig32_hasCode
  have hb := msg[i].isLt
  refine sepWP_of_pre_eq ?_ (fill s msgp msg i t hl hi ht
    (VM (s.sp + 280#64) ptr ds cap off0 g off ∗ ((s.sp + 296#64) ↦₆₄ w0) ∗ stackFrameAt s.sp 112 ∗ F)
    target post hpc hrun hal hx20 hx21 hx23 hx24 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h20 h23 h24 hk1
  refine sepWP_of_pre_eq ?_ (emit hgo s1 ptr w0 ds cap off0 g off 8 _ (by omega) (by omega)
    (Nat.mod_lt _ (by decide)) hok (by omega) hheap ((msgp ↦ₛ msg) ∗ F) target post hpc1 hrun1 hal1
    (by rw [hk1.1 8#5 (by simp), hx8]) (by rw [hk1.1 22#5 (by simp), hx22]) h23 h24 ?_)
  · rw [hsp1]; ac_rfl
  intro s2 ptr2 cap2 g2 off2 hok2 hpc2 hrun2 hal2 hsp2 h8 h22 h23' hk2
  simp only [show ds.length + 1 ≠ 64 by omega, ↓reduceIte] at hpc2
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (emit hgo _ ptr2 (BitVec.ofNat 64 (ds.length + 1)) (ds ++ [msg[i].toNat / 16])
    cap2 off0 g2 off2 4 ((t * 256 + msg[i].toNat) % 2 ^ 32) (by omega) (by omega) (Nat.mod_lt _ (by decide)) (by simpa using hok2)
    (by simp; omega) hheap ((msgp ↦ₛ msg) ∗ F) target post (by simp [wp_norm])
    (by simp [wp_norm, hrun2]) (by unfold State.spAligned at *; simpa [wp_norm] using hal2)
    (by simp [wp_norm, h8]) (by simp [wp_norm, h22]) (by simp [wp_norm, h23'])
    (by simp [wp_norm, hk2.1 24#5 (by simp), h24]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, hsp2, hsp1]
    try rw [hi_nib t _ hb]
  intro s3 ptr3 cap3 g3 off3 hok3 hpc3 hrun3 hal3 hsp3 h8' h22' h23'' hk3
  have hsp3' : s3.sp = s.sp := by rw [hsp3]; simp [wp_norm, hsp2, hsp1]
  refine sepWP_of_pre_eq ?_ (hnext s3 ptr3 cap3 g3 off3 (by simpa using hok3)
    (by rw [hpc3]; simp only [List.length_append, List.length_singleton]
        split <;> split <;> first | rfl | (exfalso; omega))
    hrun3 hal3 hsp3' h8'
    (by rw [hk3.1 20#5 (by simp)]; simp [wp_norm, hk2.1 20#5 (by simp), h20])
    (by rw [h22']; simp)
    (by rw [h23'']) (by rw [hk3.1 24#5 (by simp)]; simp [wp_norm, hk2.1 24#5 (by simp), h24]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, hsp2, hsp1, List.length_append, List.length_singleton,
      List.append_assoc, List.singleton_append]
    try rw [hi_nib t _ hb]
    try rw [lo_nib t _ hb]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;> rw [hk3.1 _ (by simp)] <;>
        simp [wp_norm, hk2.1 _ (by simp : (19#5 : BitVec 5) ∈ [19#5, 20#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5]),
          hk2.1 _ (by simp : (21#5 : BitVec 5) ∈ [19#5, 20#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5]),
          hk2.1 _ (by simp : (25#5 : BitVec 5) ∈ [19#5, 20#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5]),
          hk2.1 _ (by simp : (26#5 : BitVec 5) ∈ [19#5, 20#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5]),
          hk2.1 _ (by simp : (27#5 : BitVec 5) ∈ [19#5, 20#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5]),
          hk2.1 _ (by simp : (28#5 : BitVec 5) ∈ [19#5, 20#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5]),
          hk1.1 _ (by simp : (19#5 : BitVec 5) ∈ [8#5, 19#5, 21#5, 22#5, 25#5, 26#5, 27#5, 28#5]),
          hk1.1 _ (by simp : (21#5 : BitVec 5) ∈ [8#5, 19#5, 21#5, 22#5, 25#5, 26#5, 27#5, 28#5]),
          hk1.1 _ (by simp : (25#5 : BitVec 5) ∈ [8#5, 19#5, 21#5, 22#5, 25#5, 26#5, 27#5, 28#5]),
          hk1.1 _ (by simp : (26#5 : BitVec 5) ∈ [8#5, 19#5, 21#5, 22#5, 25#5, 26#5, 27#5, 28#5]),
          hk1.1 _ (by simp : (27#5 : BitVec 5) ∈ [8#5, 19#5, 21#5, 22#5, 25#5, 26#5, 27#5, 28#5]),
          hk1.1 _ (by simp : (28#5 : BitVec 5) ∈ [8#5, 19#5, 21#5, 22#5, 25#5, 26#5, 27#5, 28#5])]
    · rw [hk3.2.1]; simp [wp_norm, hk2.2.1, hk1.2.1]
    · rw [hk3.2.2]; simp [wp_norm, hk2.2.2, hk1.2.2]

open Harness.Alloc in
set_option maxHeartbeats 16000000 in
/-- The loop from its header `0x222ba8`, `r` bytes still to read. -/
theorem loop (hgo : subroutine_ok Harness.Text.textProg 0x218c24#64 growOneSpec)
    (msgp : BitVec 64) (msg : List (BitVec 8)) (off0 : Nat) (hl : msg.length = 32)
    (hheap : off0 + 2000 ≤ 0x1000000) (r : Nat) :
    ∀ (i t : Nat) (s : State) (ptr w0 : BitVec 64) (cap g off : Nat)
      (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    i + r = 32 → 0 < r → t < 2 ^ 32 → VecB ptr (2 * i) cap off0 g off →
    s.pc = 0x222ba8#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 8#5) = ptr →
    s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 i →
    s.readReg64 (.gpr 21#5) = msgp →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (2 * i) →
    s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0 →
    s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t →
    (∀ (s' : State) (ptr' : BitVec 64) (cap' g' off' : Nat),
      VecB ptr' 64 cap' off0 g' off' →
      s'.pc = 0x222bdc#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = ptr' → K_b s s' →
      SepWP Harness.Text.textProg target s'
        (VM (s.sp + 280#64) ptr' (digs msg) cap' off0 g' off' ∗
          ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 64) ∗ stackFrameAt s.sp 112 ∗
          (msgp ↦ₛ msg) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (VM (s.sp + 280#64) ptr (digs (msg.take i)) cap off0 g off ∗ ((s.sp + 296#64) ↦₆₄ w0) ∗
        stackFrameAt s.sp 112 ∗ (msgp ↦ₛ msg) ∗ F) post := by
  induction r with
  | zero => intro i t s ptr w0 cap g off F target post hr h0; omega
  | succ r ih =>
    intro i t s ptr w0 cap g off F target post hr _ ht hok hpc hrun hal hx8 hx20 hx21 hx22 hx23 hx24
      hnext
    have hlen : (digs (msg.take i)).length = 2 * i := by
      rw [digs_length, List.length_take]; omega
    refine byte hgo s msgp ptr w0 msg (digs (msg.take i)) i t cap off0 g off hl (by omega) ht hlen
      (by rw [hlen]; exact hok) hheap F target post hpc hrun hal hx8 hx20 hx21 (by rw [hlen]; exact hx22)
      hx23 hx24 ?_
    intro s1 ptr1 cap1 g1 off1 hok1 hpc1 hrun1 hal1 hsp1 h8 h20 h22 h23 h24 hk1
    rw [← digs_take_succ msg i (by omega)]
    by_cases hlast : i + 1 = 32
    · simp only [hlast, ↓reduceIte] at hpc1
      have htk : msg.take (i + 1) = msg := by rw [hlast, ← hl, List.take_length]
      rw [htk, hlen, show 2 * i + 2 = 64 by omega]
      rw [hlen, show 2 * i + 2 = 64 by omega] at hok1
      refine sepWP_of_pre_eq ?_ (hnext s1 ptr1 cap1 g1 off1 hok1 hpc1 hrun1 hal1 hsp1 h8 hk1)
      rfl
    · simp only [hlast, ↓reduceIte] at hpc1
      rw [hlen] at hok1 h22 ⊢
      refine sepWP_of_pre_eq ?_ (ih (i + 1) _ s1 ptr1 (BitVec.ofNat 64 (2 * i + 2)) cap1 g1 off1 F target post (by omega)
        (by omega) (Nat.mod_lt _ (by decide)) (by rw [show 2 * (i + 1) = 2 * i + 2 by omega]; exact hok1)
        hpc1 hrun1 hal1 h8 h20 (by rw [hk1.1 21#5 (by simp), hx21])
        (by rw [h22]; congr 1) h23 h24 ?_)
      · rw [hsp1]
      intro s' ptr' cap' g' off' hok' hpc' hrun' hal' hsp' h8' hk'
      refine sepWP_of_pre_eq ?_ (hnext s' ptr' cap' g' off' hok' hpc' hrun' hal' (hsp'.trans hsp1) h8'
        (hk1.trans hk'))
      rw [hsp1]

end Harness.Shake.WDig32

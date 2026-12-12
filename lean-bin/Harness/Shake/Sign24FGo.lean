/-
`slh_sign_internal_with::<Shake, 24>`: the FORS signature as a whole (`0x22d99c` to `0x22d268`):
the empty signature `Vec`, the address fields copied to the stack, the loop over the `k` trees,
and the registers reloaded for the `fors_pk_from_sig` call.
-/
import Harness.Shake.Sign24FLoop
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Alloc
  Harness.Adrs

namespace Harness.Shake.Sign24

arm64_proof_prelude

/-- What the FORS setup leaves alone. -/
abbrev KG : List (BitVec 5) := [25#5, 26#5, 27#5, 28#5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x22d99c`: the signature `Vec` emptied, the tree address and key-pair index saved, and
(with `a ≠ 0`) the digit pointer kept at `sp + 0x58` before the tree loop. -/
theorem forsEnt (s : State) (dp tree u0 u1 u2 u3 u4 u6 r : BitVec 64)
    (layer typ kq w2 w3 u5 : BitVec 32) (n : Nat) (hn : n + 1 < 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d99c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx24 : s.readReg64 (.gpr 24#5) = r)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (n + 1))
    (hnext : ∀ s' : State, s'.pc = 0x22da8c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = dp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ([] : List (BitVec 8)).length →
      (s'.readReg64 (.gpr 21#5)).truncate 32 = layer →
      s'.readReg64 (.gpr 24#5) = 1#64 → s'.readReg64 (.gpr 29#5) = tree →
      KeepRegsV KG s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 656#64) ↦₆₄ dp) ∗ Harness.Shake.Xmss16.Cells (s.sp + 440#64) tree layer typ kq w2 w3 ∗
         ((s.sp + 856#64) ↦₆₄ 0#64) ∗ ((s.sp + 864#64) ↦₆₄ 1#64) ∗ ((s.sp + 872#64) ↦₆₄ 0#64) ∗
         ((s.sp + 48#64) ↦₆₄ r) ∗ ((s.sp + 80#64) ↦₆₄ tree) ∗ ((s.sp + 104#64) ↦₃₂ kq) ∗
         ((s.sp + 88#64) ↦₆₄ dp) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 656#64) ↦₆₄ dp) ∗ Harness.Shake.Xmss16.Cells (s.sp + 440#64) tree layer typ kq w2 w3 ∗
       ((s.sp + 856#64) ↦₆₄ u0) ∗ ((s.sp + 864#64) ↦₆₄ u1) ∗ ((s.sp + 872#64) ↦₆₄ u2) ∗
       ((s.sp + 48#64) ↦₆₄ u3) ∗ ((s.sp + 80#64) ↦₆₄ u4) ∗ ((s.sp + 104#64) ↦₃₂ u5) ∗
       ((s.sp + 88#64) ↦₆₄ u6) ∗ F) post := by
  have hcode := sign24_hasCode
  simp only [Harness.Shake.Xmss16.Cells]
  wp_sym_steps 14
  have hz : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (n + 1))) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    omega
  simp only [hz, Bool.false_eq_true, not_false_eq_true, ite_true]
  wp_sym_steps 2
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  · refine ⟨fun q hq => ?_, trivial, ?_⟩
    · simp only [KG, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

/-- What the FORS exit leaves alone. -/
abbrev KX : List (BitVec 5) := [19#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 4000000 in
/-- `0x22dbbc`: reload the leaf and the subtree height, then on to the
`fors_pk_from_sig` call. -/
theorem forsExit (s : State) (w20 w21 v29 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22dbbc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22d268#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = w20 → s'.readReg64 (.gpr 21#5) = v29 → s'.readReg64 (.gpr 22#5) = w21 →
      KeepRegsV KX s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 56#64) ↦₆₄ w20) ∗ ((s.sp + 40#64) ↦₆₄ w21) ∗ ((s.sp + 72#64) ↦₆₄ v29) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 56#64) ↦₆₄ w20) ∗ ((s.sp + 40#64) ↦₆₄ w21) ∗ ((s.sp + 72#64) ↦₆₄ v29) ∗ F) post := by
  have hcode := sign24_hasCode
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun q hq => ?_, trivial, ?_⟩
  · simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

/-- The digit `Vec`'s three cells and the next eight bytes, the address scratch of the loop. -/
theorem cells32 (sp x y z : BitVec 64) :
    (((sp + 648#64) ↦₆₄ x) ∗ ((sp + 656#64) ↦₆₄ y) ∗ ((sp + 664#64) ↦₆₄ z) ∗
      memRegion (sp + 672#64) 8) ⊢ memRegion (sp + 648#64) 32 := by
  rw [memRegion_split' (b := sp + 648#64) (n := 8) (k := 24) (b' := sp + 656#64) (by omega)
      (by rw [BitVec.add_assoc]; rfl) (by omega),
    memRegion_split' (b := sp + 656#64) (n := 8) (k := 16) (b' := sp + 664#64) (by omega)
      (by rw [BitVec.add_assoc]; rfl) (by omega),
    memRegion_split' (b := sp + 664#64) (n := 8) (k := 8) (b' := sp + 672#64) (by omega)
      (by rw [BitVec.add_assoc]; rfl) (by omega)]
  exact sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono
    (pointsTo64_entails_memRegion _ _) (sepConj_mono_left (pointsTo64_entails_memRegion _ _)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x22d99c` to `0x22d268` (with `a = n + 1 ≠ 0` and `k = m + 1` trees): the whole FORS
signature `forsSigF … 0 k` in a fresh `Vec` at `sp + 0x358`. -/
theorem forsGo (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk)
    (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x22e024#64 (Fors24.fors24Spec z))
    (seed sk : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (s : State) (dp tree u0 u1 u2 u3 u4 u6 r c0 l0 v29 w20 w21 : BitVec 64)
    (layer typ kq w2 w3 u5 : BitVec 32) (ds : List Nat) (n m off0 : Nat)
    (hn : n + 1 < 32) (hdl : ds.length < 2 ^ 32)
    (hds : ∀ j (h : j < ds.length), ds[j] < 2 ^ (n + 1))
    (hm : m < ds.length) (hI : (m + 1) * 2 ^ (n + 1) ≤ 2 ^ 32)
    (hfit : off0 + 4 * ((m + 1) * (24 + 24 * (n + 1))) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d99c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx24 : s.readReg64 (.gpr 24#5) = r)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (m + 1))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (n + 1))
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIo off0 cap' ((m + 1) * (24 + 24 * (n + 1))) off' ptr' →
      s'.pc = 0x22d268#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = dp → s'.readReg64 (.gpr 20#5) = w20 →
      s'.readReg64 (.gpr 21#5) = v29 → s'.readReg64 (.gpr 22#5) = w21 →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ((m + 1) * (24 + 24 * (n + 1))) →
      s'.readReg64 (.gpr 24#5) = ptr' → s'.readReg64 (.gpr 29#5) = tree →
      KeepRegsV [25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 56#64) ↦₆₄ w20) ∗ ((s.sp + 40#64) ↦₆₄ w21) ∗
         (memRegion (s.sp + 648#64) 32 ∗
          VMo (s.sp + 856#64) off0 cap' ptr' off' (forsSigF seed sk layer tree kq typ kq n ds 0 (m + 1)) ∗
          ((s.sp + 872#64) ↦₆₄ BitVec.ofNat 64 ((m + 1) * (24 + 24 * (n + 1)))) ∗
          memRegion (s.sp + 408#64) 24 ∗
          ((s.sp + 240#64) ↦ₛ seed) ∗ ((s.sp + 112#64) ↦ₛ sk) ∗
          ((s.sp + 80#64) ↦₆₄ tree) ∗ ((s.sp + 104#64) ↦₃₂ kq) ∗
          (dp ↦ₛ Sign16.B2.enc ds) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 5968 ∗
          At (s.sp + 440#64) layer tree typ kq w2 w3 ∗
          ((s.sp + 88#64) ↦₆₄ dp) ∗ ((s.sp + 72#64) ↦₆₄ v29) ∗ ((s.sp + 48#64) ↦₆₄ r) ∗ F)) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 656#64) ↦₆₄ dp) ∗ Harness.Shake.Xmss16.Cells (s.sp + 440#64) tree layer typ kq w2 w3 ∗
       ((s.sp + 856#64) ↦₆₄ u0) ∗ ((s.sp + 864#64) ↦₆₄ u1) ∗ ((s.sp + 872#64) ↦₆₄ u2) ∗
       ((s.sp + 48#64) ↦₆₄ u3) ∗ ((s.sp + 80#64) ↦₆₄ u4) ∗ ((s.sp + 104#64) ↦₃₂ u5) ∗
       ((s.sp + 88#64) ↦₆₄ u6) ∗
       (memRegion (s.sp + 672#64) 8 ∗ ((s.sp + 648#64) ↦₆₄ c0) ∗ ((s.sp + 664#64) ↦₆₄ l0) ∗
        ((s.sp + 72#64) ↦₆₄ v29) ∗ ((s.sp + 56#64) ↦₆₄ w20) ∗ ((s.sp + 40#64) ↦₆₄ w21) ∗
        HeapAt off0 ∗ memRegion (s.sp + 408#64) 24 ∗
        ((s.sp + 240#64) ↦ₛ seed) ∗ ((s.sp + 112#64) ↦ₛ sk) ∗
        (dp ↦ₛ Sign16.B2.enc ds) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 5968 ∗ F)) post := by
  refine forsEnt s dp tree u0 u1 u2 u3 u4 u6 r layer typ kq w2 w3 u5 n hn _ target post hpc hrun hal
    hx24 hx26 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 h19 h20 h22 h23 h24 h29 hk1
  have hv0 := (vmo_empty (s.sp + 856#64) off0 (by omega)).1
  rw [← hsp1]
  rw [Harness.Shake.Xmss16.cells_at]
  refine SepWP.weaken_pre ?_ (forsLoop hdr hmc hth hfn seed sk hseed hsk layer tree kq typ kq w2 w3 dp ds n hn hdl hds
    (((s1.sp + 56#64) ↦₆₄ w20) ∗ ((s1.sp + 40#64) ↦₆₄ w21) ∗ ((s1.sp + 72#64) ↦₆₄ v29) ∗
     ((s1.sp + 48#64) ↦₆₄ r) ∗ F) target post m 0 s1 1#64 off0 0 off0 [] hv0 (by simpa using hfit) (by omega) (by simpa using hI)
    hpc1 hrun1 hal1 h19 h29 h20 h22 h23 h24
    (by rw [hk1.1 25#5 (by decide), hx25, Nat.zero_add]) (by rw [hk1.1 26#5 (by decide), hx26]) ?_)
  · rw [(vmo_empty (s1.sp + 856#64) off0 (by omega)).2]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_frame_apply entails_frame_left (cells32 s1.sp c0 dp l0)
    exact Entails.of_eq (by first | frame_perm | (simp only [At, Tables, HeapAt, List.length_nil] <;> frame_perm))
  intro s2 cap2 ptr2 off2 hv2 hpc2 hrun2 hal2 hsp2 h19' h29' h20' h22' h24' hk2
  rw [← hsp2]
  refine sepWP_of_pre_eq ?_ (forsExit s2 w20 w21 v29
    (memRegion (s2.sp + 648#64) 32 ∗
     VMo (s2.sp + 856#64) off0 cap2 ptr2 off2 ([] ++ forsSigF seed sk layer tree kq typ kq n ds 0 (m + 1)) ∗
     ((s2.sp + 872#64) ↦₆₄ BitVec.ofNat 64 (([] : List (BitVec 8)).length + (m + 1) * (24 + 24 * (n + 1)))) ∗
     memRegion (s2.sp + 408#64) 24 ∗
     ((s2.sp + 240#64) ↦ₛ seed) ∗ ((s2.sp + 112#64) ↦ₛ sk) ∗
     ((s2.sp + 80#64) ↦₆₄ tree) ∗ ((s2.sp + 104#64) ↦₃₂ kq) ∗
     (dp ↦ₛ Sign16.B2.enc ds) ∗ Tables ∗ rc ∗ stackFrameAt s2.sp 5968 ∗
     At (s2.sp + 440#64) layer tree typ kq w2 w3 ∗
     ((s2.sp + 88#64) ↦₆₄ dp) ∗ ((s2.sp + 48#64) ↦₆₄ r) ∗ F) target post hpc2 hrun2 hal2 ?_)
  · frame_perm
  intro s3 hpc3 hrun3 hal3 hsp3 h20'' hhp h21'' hk3
  have eS : s2.sp = s.sp := hsp2.trans hsp1
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hv2 h22' ⊢
  rw [eS]
  refine sepWP_of_pre_eq ?_ (hnext s3 cap2 ptr2 off2 hv2 hpc3 hrun3 hal3 (hsp3.trans eS)
    (by rw [hk3.1 19#5 (by decide), h19']) h20'' hhp h21''
    (by rw [hk3.1 23#5 (by decide), h22'])
    (by rw [hk3.1 24#5 (by decide), h24']) (by rw [hk3.1 29#5 (by decide), h29']) ?_)
  · frame_perm
  refine ⟨fun q hq => ?_, trivial, hk3.2.2.trans (hk2.2.2.trans hk1.2.2)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h <;> subst h <;>
    rw [hk3.1 _ (by decide), hk2.1 _ (by decide), hk1.1 _ (by decide)]

end Harness.Shake.Sign24

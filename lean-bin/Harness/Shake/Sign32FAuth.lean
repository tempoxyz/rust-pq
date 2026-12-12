/-
`slh_sign_internal_with::<Shake, 32>`: the FORS authentication path of one tree (`0x2303f0` to
`0x230450`): for each height `j < a`, the sibling node from `fors_node` appended to the signature.
-/
import Harness.Shake.Sign32FPush
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fors32Node
open Harness.Shake.Sign16 (idx_lt xr_val)
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Alloc
  Harness.Adrs

namespace Harness.Shake.Sign32

arm64_proof_prelude

/-- The stack below the signer's frame, split for a callee. -/
theorem sf_split (sp : BitVec 64) (n : Nat) (hn : n ≤ 5968) :
    stackFrameAt sp 5968 = (stackFrameAt sp n ∗ stackFrameAt (sp - BitVec.ofNat 64 n) (5968 - n)) := by
  have := stackFrameAt_split sp n (5968 - n) (by omega)
  rw [show n + (5968 - n) = 5968 by omega] at this
  exact this

theorem sf_split' (sp : BitVec 64) (n : Nat) (hn : n ≤ 5968) (R : SepProp) :
    (stackFrameAt sp n ∗ stackFrameAt (sp - BitVec.ofNat 64 n) (5968 - n) ∗ R) =
      (stackFrameAt sp 5968 ∗ R) := by
  rw [sf_split sp n hn, sepConj_assoc]

/-- What a step of the authentication path keeps. -/
abbrev KA : List (BitVec 5) := [20#5, 22#5, 21#5, 25#5, 26#5, 27#5, 28#5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
theorem authStep (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk)
    (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x230904#64 (Fors32.fors32Spec z))
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (layer : BitVec 32) (tree : BitVec 64) (ty kp w2 w3 : BitVec 32)
    (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8))
    (hv : VIo off0 cap data.length off ptr) (hfit : off0 + 4 * (data.length + 32) ≤ 0x1000000)
    (i d j r : Nat) (hr : 0 < r) (hjr : j + r < 32) (hd : d < 2 ^ (j + r))
    (hI : (i + 1) * 2 ^ (j + r) ≤ 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2303f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 r)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 j)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 i)
    (hx21 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 d)
    (hx22 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 data.length)
    (hx24 : s.readReg64 (.gpr 24#5) = ptr)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIo off0 cap' (data.length + 32) off' ptr' →
      s'.pc = (if r = 1 then 0x230450#64 else 0x2303f0#64) → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (r - 1) →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (j + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (data.length + 32) →
      s'.readReg64 (.gpr 24#5) = ptr' →
      KeepRegsV KA s s' →
      SepWP Harness.Text.textProg target s'
        (VMo (s.sp + 480#64) off0 cap' ptr' off' (data ++ Fors32.forsH seed sk layer tree ty kp j
            (BitVec.ofNat 32 (i * 2 ^ r + (d / 2 ^ j ^^^ 1)))) ∗
         ((s.sp + 496#64) ↦₆₄ BitVec.ofNat 64 (data.length + 32)) ∗ memRegion (s.sp + 720#64) 32 ∗
         ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 128#64) ↦ₛ sk) ∗
         At (s.sp + 928#64) layer tree ty kp w2 w3 ∗
         Tables ∗ rc ∗ stackFrameAt s.sp 5968 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 480#64) off0 cap ptr off data ∗
       ((s.sp + 496#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ memRegion (s.sp + 720#64) 32 ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 128#64) ↦ₛ sk) ∗
       At (s.sp + 928#64) layer tree ty kp w2 w3 ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 5968 ∗ F) post := by
  have hcode := sign32_hasCode
  obtain ⟨hlt, hil⟩ := idx_lt i d j r hr hd hI
  have hd32 : d < 2 ^ 32 := Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) (by omega))
  wp_sym_steps 4
  rw [Fpk16.lsl_val i r (by omega) hil, xr_val d j hd32 (by omega)]
  wp_sym_steps 1
  rw [Fpk16.add_ult _ _ hlt]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 6
  have hfj : Fors32.frameN j ≤ 5968 := by simp only [Fors32.frameN]; omega
  rw [sf_split s.sp (Fors32.frameN j) hfj]
  refine sepWP_of_pre_eq ?_ (Fors32.call_fors32 j (hfn j) _ (s.sp + 720#64) (s.sp + 128#64)
    (s.sp + 280#64) (s.sp + 928#64) sk seed layer tree ty kp w2 w3
    (BitVec.ofNat 32 (i * 2 ^ r + (d / 2 ^ j ^^^ 1))) hseed hsk (by omega)
    (stackFrameAt (s.sp - BitVec.ofNat 64 (Fors32.frameN j)) (5968 - Fors32.frameN j) ∗
     VMo (s.sp + 480#64) off0 cap ptr off data ∗
     ((s.sp + 496#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F)
    0x23041c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm, Fpk16.add32_val _ _ hlt, Fpk16.tr64]
  · simp [wp_norm, Fpk16.tr64]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c23, c21, c22, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [wp_norm]
  rw [sf_split' s.sp (Fors32.frameN j) hfj, sf_split s.sp 112 (by omega), sepConj_assoc]
  refine sepWP_of_pre_eq ?_ (pushB hdr hmc sf ptr off0 cap off data
    (Fors32.forsH seed sk layer tree ty kp j (BitVec.ofNat 32 (i * 2 ^ r + (d / 2 ^ j ^^^ 1))))
    (Fors32.forsH_length seed sk layer tree ty kp j _) hv hfit
    (((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 128#64) ↦ₛ sk) ∗
     At (s.sp + 928#64) layer tree ty kp w2 w3 ∗ Tables ∗ rc ∗
     stackFrameAt (s.sp - BitVec.ofNat 64 112) (5968 - 112) ∗ F)
    target post hpcf hrunf half (by rw [c22, hx22]) (by rw [c24, hx24]) ?_)
  · rw [hspf]; simp only [At, sepConj_assoc]; ac_rfl
  intro s2 cap2 ptr2 off2 hv2 hpc2 hrun2 hal2 hsp2 h22 h24 hk
  have e19 : s2.readReg64 (.gpr 19#5) = BitVec.ofNat 64 r := by
    rw [hk.1 19#5 (by decide), c19, hx19]
  have e29 : s2.readReg64 (.gpr 29#5) = BitVec.ofNat 64 j := by
    have := hk.2.1; simp only [wp_norm] at this; rw [this, cfp, hx29]
  rw [← hspf, ← hsp2]
  wp_sym_steps 5
  have hr32 : BitVec.setWidth 32 (BitVec.ofNat 64 r) = BitVec.ofNat 32 r := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hj32 : BitVec.setWidth 32 (BitVec.ofNat 64 j) = BitVec.ofNat 32 j := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have e1 : BitVec.setWidth 64 (BitVec.ofNat 32 r - 1#32) = BitVec.ofNat 64 (r - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_sub]; omega
  have e2 : BitVec.setWidth 64 (BitVec.ofNat 32 j + 1#32) = BitVec.ofNat 64 (j + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]; omega
  have e3 : BitVec.ofNat 64 data.length + 32#64 = BitVec.ofNat 64 (data.length + 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; omega
  have hc : (BitVec.ofNat 32 r != 1#32) = !decide (r = 1) := by
    by_cases h : r = 1
    · rw [h]; rfl
    · simp only [h, decide_false, Bool.not_false, bne_iff_ne, ne_eq, ← BitVec.toNat_inj,
        BitVec.toNat_ofNat]
      omega
  rw [hr32, hj32, e1, e2, e3, hsp2, hspf]
  refine SepWP.weaken_pre ?_ (hnext _ cap2 ptr2 off2 hv2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [sf_split s.sp 112 (by omega)]
    sep_frame_apply entails_frame_left (pointsToBytes_entails_memRegion_of_length
      (a := s.sp + 720#64) (Fors32.forsH_length seed sk layer tree ty kp j
        (BitVec.ofNat 32 (i * 2 ^ r + (d / 2 ^ j ^^^ 1)))))
    sep_entail
  · simp only [wp_norm, hc]; by_cases h : r = 1 <;> simp [h]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm] using hal2
  · simp [wp_norm, hsp2, hspf]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, h24]
  · refine ⟨fun q hq => ?_, trivial, ?_⟩
    · simp only [KA, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with h | h | h | h | h | h | h <;> subst h <;>
        simp [wp_norm, hk.1 20#5 (by decide), hk.1 22#5 (by decide), hk.1 21#5 (by decide),
          hk.1 25#5 (by decide), hk.1 26#5 (by decide), hk.1 27#5 (by decide),
          hk.1 28#5 (by decide), c20, c21, c23, c25, c26, c27, c28]
    · simp [wp_norm, hk.2.2, cv]

/-- The authentication path the loop appends: siblings at heights `j, j+1, ...` (`r` of them)
of leaf `i * 2^(j+r) + d`. -/
def authPathF (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (ty kp : BitVec 32)
    (i d : Nat) : Nat → Nat → List (BitVec 8)
  | _, 0 => []
  | j, r + 1 => Fors32.forsH seed sk layer tree ty kp j (BitVec.ofNat 32 (i * 2 ^ (r + 1) + (d / 2 ^ j ^^^ 1))) ++
      authPathF seed sk layer tree ty kp i d (j + 1) r

theorem authPathF_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (ty kp : BitVec 32) (i d : Nat) : ∀ j r, (authPathF seed sk layer tree ty kp i d j r).length = 32 * r
  | _, 0 => rfl
  | j, r + 1 => by
    simp only [authPathF, List.length_append, Fors32.forsH_length, authPathF_length _ _ _ _ _ _ i d (j + 1) r]
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem authLoop (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk)
    (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x230904#64 (Fors32.fors32Spec z))
    (seed sk : List (BitVec 8)) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (layer : BitVec 32) (tree : BitVec 64) (ty kp w2 w3 : BitVec 32) (i d : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) :
    ∀ (n j : Nat) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)),
    VIo off0 cap data.length off ptr → off0 + 4 * (data.length + 32 * (n + 1)) ≤ 0x1000000 →
    j + (n + 1) < 32 → d < 2 ^ (j + (n + 1)) → (i + 1) * 2 ^ (j + (n + 1)) ≤ 2 ^ 32 →
    s.pc = 0x2303f0#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (n + 1) →
    s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 j →
    s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 i →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 d →
    s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 data.length → s.readReg64 (.gpr 24#5) = ptr →
    (∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIo off0 cap' (data.length + 32 * (n + 1)) off' ptr' →
      s'.pc = 0x230450#64 → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (j + (n + 1)) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (data.length + 32 * (n + 1)) →
      s'.readReg64 (.gpr 24#5) = ptr' →
      KeepRegsV KA s s' →
      SepWP Harness.Text.textProg target s'
        (VMo (s.sp + 480#64) off0 cap' ptr' off' (data ++ authPathF seed sk layer tree ty kp i d j (n + 1)) ∗
         ((s.sp + 496#64) ↦₆₄ BitVec.ofNat 64 (data.length + 32 * (n + 1))) ∗ memRegion (s.sp + 720#64) 32 ∗
         ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 128#64) ↦ₛ sk) ∗
         At (s.sp + 928#64) layer tree ty kp w2 w3 ∗
         Tables ∗ rc ∗ stackFrameAt s.sp 5968 ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 480#64) off0 cap ptr off data ∗
       ((s.sp + 496#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ memRegion (s.sp + 720#64) 32 ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 128#64) ↦ₛ sk) ∗
       At (s.sp + 928#64) layer tree ty kp w2 w3 ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 5968 ∗ F) post := by
  intro n
  induction n with
  | zero =>
    intro j s ptr off0 cap off data hv hfit hjr hd hI hpc hrun hal hx19 hx29 hx20 hx21 hx22 hx24 hnext
    refine authStep hdr hmc hfn s seed sk hseed hsk layer tree ty kp w2 w3 ptr off0 cap off data hv
      (by omega) i d j 1 (by omega) hjr hd hI F target post hpc hrun hal hx19 hx29 hx20 hx21 hx22 hx24 ?_
    intro s' cap' ptr' off' hv' hpc' hrun' hal' hsp' h19 h29 h22 h24 hk
    have ha : authPathF seed sk layer tree ty kp i d j (0 + 1) =
        Fors32.forsH seed sk layer tree ty kp j (BitVec.ofNat 32 (i * 2 ^ 1 + (d / 2 ^ j ^^^ 1))) := by
      simp [authPathF]
    have := hnext s' cap' ptr' off' (by simpa using hv') (by simpa using hpc') hrun' hal' hsp'
      (by simpa using h29) (by simpa using h22) h24 hk
    rw [ha] at this
    simpa using this
  | succ n ih =>
    intro j s ptr off0 cap off data hv hfit hjr hd hI hpc hrun hal hx19 hx29 hx20 hx21 hx22 hx24 hnext
    refine authStep hdr hmc hfn s seed sk hseed hsk layer tree ty kp w2 w3 ptr off0 cap off data hv
      (by omega) i d j (n + 1 + 1) (by omega) hjr hd hI F target post hpc hrun hal hx19 hx29 hx20 hx21 hx22 hx24 ?_
    intro s' cap' ptr' off' hv' hpc' hrun' hal' hsp' h19 h29 h22 h24 hk
    simp only [show ¬ (n + 1 + 1 = 1) by omega, ite_false] at hpc'
    have hl : (data ++ Fors32.forsH seed sk layer tree ty kp j
        (BitVec.ofNat 32 (i * 2 ^ (n + 1 + 1) + (d / 2 ^ j ^^^ 1)))).length = data.length + 32 := by
      simp [Fors32.forsH_length]
    refine sepWP_of_pre_eq ?_ (ih (j + 1) s' ptr' off0 cap' off' _ (by rw [hl]; exact hv')
      (by rw [hl]; omega) (by omega) (by rw [show j + 1 + (n + 1) = j + (n + 1 + 1) by omega]; exact hd)
      (by rw [show j + 1 + (n + 1) = j + (n + 1 + 1) by omega]; exact hI)
      hpc' hrun' hal' (by simpa using h19) h29 (by rw [hk.1 20#5 (by decide), hx20])
      (by rw [hk.1 22#5 (by decide), hx21]) (by rw [hl]; exact h22) h24 ?_)
    · rw [hsp', hl]
    intro s2 cap2 ptr2 off2 hv2 hpc2 hrun2 hal2 hsp2 h29' h22' h24' hk2
    rw [hl] at hv2 h22'
    have e : data.length + 32 + 32 * (n + 1) = data.length + 32 * (n + 1 + 1) := by omega
    rw [e] at hv2 h22'
    refine sepWP_of_pre_eq ?_ (hnext s2 cap2 ptr2 off2 hv2 hpc2 hrun2 hal2 (by rw [hsp2, hsp'])
      (by rw [h29']; congr 1; omega) h22' h24' (hk.trans hk2))
    rw [hsp', hl, e]
    simp only [authPathF, List.append_assoc]

end Harness.Shake.Sign32

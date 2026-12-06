/-
`fors_pk_from_sig::<16>`'s climb loop (`0x228c8c`): one level of the FORS authentication path
per pass, `thash_pair` over the node and the path block in the order the index bit gives.
-/
import Harness.Shake.Fpk16Gather
import Harness.Shake.Fpk16Base
import Harness.Shake.Xmss16Frame
import Harness.Alloc.FinishGrowOk
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs Harness.Alloc

namespace Harness.Shake.Fpk16

arm64_proof_prelude

theorem lsr1_32 (ti : Nat) (h : ti < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 ti)) >>> 1) =
      BitVec.ofNat 32 (ti / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem lsr1_64 (ti : Nat) (h : ti < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 ti)) >>> 1)) =
      BitVec.ofNat 64 (ti / 2) := by
  rw [lsr1_32 ti h]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem lsb0 (ti : Nat) : (BitVec.ofNat 64 ti).getLsbD 0 = decide (ti % 2 = 1) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_zero]; simp

theorem trunc_ofNat (x : Nat) (h : x < 2 ^ 32) :
    BitVec.truncate 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem len16 (l : List (BitVec 8)) (h : l.length = 16) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8,
      l = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] := by
  match l, h with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15], _ =>
    exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, rfl⟩

theorem split16 (p : BitVec 64) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8) :
    (p ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) =
      (p ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7]) ∗
        ((p + 8#64) ↦ₛ [c8, c9, c10, c11, c12, c13, c14, c15]) := by
  rw [show [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] =
    [c0, c1, c2, c3, c4, c5, c6, c7] ++ [c8, c9, c10, c11, c12, c13, c14, c15] from rfl,
    pointsToBytes_append]; rfl

/-- What the climb loop leaves alone. -/
abbrev K_c (s0 s : State) : Prop :=
  KeepRegs [19#5, 23#5, 25#5, 26#5, 27#5] s0 s

set_option maxHeartbeats 32000000 in
/-- `0x228be0`, after `thash_pair`: the new node gathered into `sp + 0x210`, the counters
advanced, and the loop branch. -/
theorem climb_tail (s : State) (out node : List (BitVec 8)) (hout : out.length = 16)
    (hnode : node.length = 16) (j rem off ti : Nat) (hrem : 0 < rem) (hrem' : rem < 2 ^ 32)
    (hj : j + 2 < 2 ^ 32) (hoff : off + 16 < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228be0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 1))
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 rem)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 off)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x228cd4#64 else 0x228c8c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (off + 16) →
      K_c s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 528#64) ↦ₛ out) ∗ ((s.sp + 544#64) ↦ₛ out) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 528#64) ↦ₛ node) ∗ ((s.sp + 544#64) ↦ₛ out) ∗ F) post := by
  have hcode := fpk16_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, rfl⟩ := len16 out hout
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, rfl⟩ := len16 node hnode
  rw [split16 (s.sp + 528#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    show s.sp + 528#64 + 8#64 = s.sp + 536#64 from by bv_omega]
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 43
  have hbeq : (BitVec.ofNat 64 rem == 1#64) = decide (rem = 1) := by
    by_cases h : rem = 1
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      omega
  rw [hbeq, pointsTo64_eq_pointsToBytes (s.sp + 528#64), gather_lo,
    pointsTo64_eq_pointsToBytes (s.sp + 536#64), gather_hi]
  refine SepWP.weaken_pre (Entails.of_eq ?_) (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) ?_ ?_ ?_ ?_ ?_)
  · rw [split16 (s.sp + 528#64), show s.sp + 528#64 + 8#64 = s.sp + 536#64 from by bv_omega]
    simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  · by_cases h : rem = 1 <;> simp [wp_norm, h]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow]; omega
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]; omega
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

/-- The ADRS at `sp + 0x140` as the code writes it: the layer and type as separate words. -/
abbrev AtF (sp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) :
    SepProp :=
  ((sp + 320#64) ↦₆₄ tree) ∗ ((sp + 328#64) ↦₃₂ layer) ∗ ((sp + 332#64) ↦₃₂ typ) ∗
    ((sp + 336#64) ↦₃₂ kp) ∗ ((sp + 340#64) ↦₃₂ w2) ∗ ((sp + 344#64) ↦₃₂ w3)

theorem at_eq_F (sp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) :
    At (sp + 320#64) layer tree typ kp w2 w3 = AtF sp layer tree typ kp w2 w3 := by
  simp only [At, AtF]
  rw [pointsTo64_split32 (sp + 320#64 + 8#64), lo_append, hi_append]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-- `thash_pair::<16>`'s contract with the output buffer given as any 16 bytes. -/
theorem call_pair16b (h : subroutine_ok Harness.Text.textProg 0x225cd4#64 ThashPair16.thashPair16Spec)
    (s : State) (out src a ap bp : BitVec 64) (seed : List (BitVec 8)) (hseed : seed.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (va vb : List (BitVec 8))
    (hva : va.length = 16) (hvb : vb.length = 16) (junk : List (BitVec 8)) (hjunk : junk.length = 16)
    (sp : BitVec 64) (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hsp : s.sp = sp) (hpc : s.pc = 0x225cd4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = src) (hx2 : s.readReg64 (.gpr 2#5) = a)
    (hx3 : s.readReg64 (.gpr 3#5) = ap) (hx4 : s.readReg64 (.gpr 4#5) = bp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ va ++ vb) 16) ∗
         (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (ap ↦ₛ va) ∗ (bp ↦ₛ vb) ∗ Tables ∗
         Thash16.Tables2 ∗ rc ∗ stackFrameAt sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((out ↦ₛ junk) ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (ap ↦ₛ va) ∗
        (bp ↦ₛ vb) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt sp 1008 ∗ F) post :=
  SepWP.weaken_pre (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length hjunk))
    (Xmss16.call_pair16 h s out src a ap bp seed hseed layer tree typ kp w2 w3 va vb hva hvb sp F ret
      target post hsp hpc hrun hal hlr hx0 hx1 hx2 hx3 hx4 hnext)

/-- The node one climb level up: `thash_pair` over the node and the path block, ordered by the
low bit of the tree index. -/
def up (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (j ti : Nat) (node auth : List (BitVec 8)) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree typ kp (BitVec.ofNat 32 (j + 1))
    (BitVec.ofNat 32 (ti / 2))).bytes ++ (if ti % 2 = 1 then auth ++ node else node ++ auth)) 16

theorem up_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (j ti : Nat) (node auth : List (BitVec 8)) : (up seed layer tree typ kp j ti node auth).length = 16 := by
  simp [up, Spec.shake256_length]

/-- What the climb head leaves alone. -/
abbrev K_hd (s0 s : State) : Prop :=
  KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5] s0 s

set_option maxHeartbeats 16000000 in
/-- `0x228c8c` to the `tbnz`: the bounds check, `ti / 2`, the ADRS for this level. -/
theorem climb_head (s : State) (siglen : Nat) (layer typ kp : BitVec 32) (tree t0 : BitVec 64)
    (l0 ty0 k0 h0 i0 : BitVec 32) (j ti off : Nat)
    (hoff : off + 16 ≤ siglen) (hsl : siglen < 2 ^ 32) (hti : ti < 2 ^ 32) (hj : j + 2 < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228c8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 1))
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ti)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 off)
    (hx25 : s.readReg64 (.gpr 25#5) = tree)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 layer)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 typ)
    (hx29 : s.readReg64 Reg.fp = BitVec.setWidth 64 kp)
    (hnext : ∀ s1 : State, s1.pc = (if ti % 2 = 1 then 0x228bcc#64 else 0x228cc4#64) →
      s1.status = .Running → s1.spAligned = true → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp + 544#64 → s1.readReg64 (.gpr 2#5) = s.sp + 320#64 →
      s1.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (ti / 2) → K_hd s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
          AtF s.sp layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗ AtF s.sp l0 t0 ty0 k0 h0 i0 ∗ F) post := by
  have hcode := fpk16_hasCode
  have hlo : (BitVec.ofNat 64 siglen).ule (BitVec.ofNat 64 off + 15#64) = false := by
    simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [AtF]
  wp_sym_steps 14
  rw [trunc_ofNat (j + 1) (by omega), lsr1_32 ti hti, w64_of32 (ti / 2) (by omega), lsb0]
  refine hnext _ (by by_cases h : ti % 2 = 1 <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 32000000 in
/-- `0x228bcc`: `thash_pair` over the path block then the node, then the gather. -/
theorem climb_odd (hpair : subroutine_ok Harness.Text.textProg 0x225cd4#64 ThashPair16.thashPair16Spec)
    (s : State) (sigp seedp : BitVec 64) (seed node auth junk : List (BitVec 8))
    (hseed : seed.length = 16) (hnode : node.length = 16) (hauth : auth.length = 16)
    (hjunk : junk.length = 16) (layer typ kp w2 w3 : BitVec 32) (tree : BitVec 64)
    (j rem off ti : Nat) (hrem : 0 < rem) (hrem' : rem < 2 ^ 32) (hj : j + 2 < 2 ^ 32)
    (hoff : off + 16 < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228bcc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 544#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 320#64)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 1))
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 rem)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 off)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x228cd4#64 else 0x228c8c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (off + 16) →
      K_c s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 88#64) ↦₆₄ seedp) ∗ AtF s.sp layer tree typ kp w2 w3 ∗
         ((s.sp + 528#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ auth ++ node) 16) ∗
         ((s.sp + 544#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ auth ++ node) 16) ∗
         ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 88#64) ↦₆₄ seedp) ∗ AtF s.sp layer tree typ kp w2 w3 ∗
       ((s.sp + 528#64) ↦ₛ node) ∗ ((s.sp + 544#64) ↦ₛ junk) ∗ ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F) post := by
  have hcode := fpk16_hasCode
  simp only [AtF]
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (call_pair16b hpair _ (s.sp + 544#64) seedp (s.sp + 320#64) (sigp + BitVec.ofNat 64 off) (s.sp + 528#64)
    seed hseed layer tree typ kp w2 w3 auth node hauth hnode junk hjunk s.sp
    (((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 88#64) ↦₆₄ seedp) ∗ F)
    0x228be0#64 target post (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm]) (by simp [wp_norm, hx2]) (by simp [wp_norm])
    (by simp [wp_norm]) ?_)
  · rw [at_eq_F]; simp only [AtF]; ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine sepWP_of_pre_eq ?_ (climb_tail sf
    (Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ auth ++ node) 16) node
    (by simp [Spec.shake256_length]) hnode j rem off ti hrem hrem' hj hoff hti
    (((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 88#64) ↦₆₄ seedp) ∗ AtF s.sp layer tree typ kp w2 w3 ∗
      ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
      stackFrameAt s.sp 1008 ∗ F)
    target post hpcf hrunf half (by rw [c20, hx20]) (by rw [c21, hx21]) (by rw [c24, hx24])
    (by rw [c28, hx28]) ?_)
  · rw [hspf, at_eq_F]; simp only [AtF]; ac_rfl
  intro s' hpc' hrun' hal' hsp' h20 h21 h22 h24 hk'
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hspf) h20 h21 h22 h24 ?_)
  · rw [hspf]; ac_rfl
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp)] <;>
      simp [wp_norm, c19, c23, c25, c26, c27]
  · rw [hk'.2.1]; simp [wp_norm, cfp]
  · rw [hk'.2.2]; simp [wp_norm, cv]

set_option maxHeartbeats 32000000 in
/-- `0x228cc4`: `thash_pair` over the node then the path block, then the gather. -/
theorem climb_even (hpair : subroutine_ok Harness.Text.textProg 0x225cd4#64 ThashPair16.thashPair16Spec)
    (s : State) (sigp seedp : BitVec 64) (seed node auth junk : List (BitVec 8))
    (hseed : seed.length = 16) (hnode : node.length = 16) (hauth : auth.length = 16)
    (hjunk : junk.length = 16) (layer typ kp w2 w3 : BitVec 32) (tree : BitVec 64)
    (j rem off ti : Nat) (hrem : 0 < rem) (hrem' : rem < 2 ^ 32) (hj : j + 2 < 2 ^ 32)
    (hoff : off + 16 < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228cc4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 544#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 320#64)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 1))
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 rem)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 off)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x228cd4#64 else 0x228c8c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (off + 16) →
      K_c s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 88#64) ↦₆₄ seedp) ∗ AtF s.sp layer tree typ kp w2 w3 ∗
         ((s.sp + 528#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ node ++ auth) 16) ∗
         ((s.sp + 544#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ node ++ auth) 16) ∗
         ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 88#64) ↦₆₄ seedp) ∗ AtF s.sp layer tree typ kp w2 w3 ∗
       ((s.sp + 528#64) ↦ₛ node) ∗ ((s.sp + 544#64) ↦ₛ junk) ∗ ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F) post := by
  have hcode := fpk16_hasCode
  simp only [AtF]
  wp_sym_steps 6
  refine sepWP_of_pre_eq ?_ (call_pair16b hpair _ (s.sp + 544#64) seedp (s.sp + 320#64) (s.sp + 528#64) (sigp + BitVec.ofNat 64 off)
    seed hseed layer tree typ kp w2 w3 node auth hnode hauth junk hjunk s.sp
    (((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 88#64) ↦₆₄ seedp) ∗ F)
    0x228be0#64 target post (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm]) (by simp [wp_norm, hx2]) (by simp [wp_norm])
    (by simp [wp_norm]) ?_)
  · rw [at_eq_F]; simp only [AtF]; ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine sepWP_of_pre_eq ?_ (climb_tail sf
    (Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ node ++ auth) 16) node
    (by simp [Spec.shake256_length]) hnode j rem off ti hrem hrem' hj hoff hti
    (((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 88#64) ↦₆₄ seedp) ∗ AtF s.sp layer tree typ kp w2 w3 ∗
      ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
      stackFrameAt s.sp 1008 ∗ F)
    target post hpcf hrunf half (by rw [c20, hx20]) (by rw [c21, hx21]) (by rw [c24, hx24])
    (by rw [c28, hx28]) ?_)
  · rw [hspf, at_eq_F]; simp only [AtF]; ac_rfl
  intro s' hpc' hrun' hal' hsp' h20 h21 h22 h24 hk'
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hspf) h20 h21 h22 h24 ?_)
  · rw [hspf]; ac_rfl
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp)] <;>
      simp [wp_norm, c19, c23, c25, c26, c27]
  · rw [hk'.2.1]; simp [wp_norm, cfp]
  · rw [hk'.2.2]; simp [wp_norm, cv]

set_option maxHeartbeats 32000000 in
/-- One pass of the climb loop from `0x228c8c`. -/
theorem climb_step (hpair : subroutine_ok Harness.Text.textProg 0x225cd4#64 ThashPair16.thashPair16Spec)
    (s : State) (sigp seedp : BitVec 64) (sig seed node junk : List (BitVec 8))
    (hseed : seed.length = 16) (hnode : node.length = 16) (hjunk : junk.length = 16)
    (layer typ kp : BitVec 32) (tree t0 : BitVec 64)
    (l0 ty0 k0 h0 i0 : BitVec 32) (j rem ti off : Nat)
    (hoff : off + 16 ≤ sig.length) (hsl : sig.length < 2 ^ 32) (hti : ti < 2 ^ 32)
    (hj : j + 2 < 2 ^ 32) (hrem : 0 < rem) (hrem' : rem < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228c8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 1))
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 rem)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ti)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 off)
    (hx25 : s.readReg64 (.gpr 25#5) = tree)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 layer)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 typ)
    (hx29 : s.readReg64 Reg.fp = BitVec.setWidth 64 kp)
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x228cd4#64 else 0x228c8c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (off + 16) →
      K_c s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
         ((s.sp + 88#64) ↦₆₄ seedp) ∗
         AtF s.sp layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗
         ((s.sp + 528#64) ↦ₛ up seed layer tree typ kp j ti node (ProofLib.ByteSlice.slice sig off 16)) ∗
         ((s.sp + 544#64) ↦ₛ up seed layer tree typ kp j ti node (ProofLib.ByteSlice.slice sig off 16)) ∗
         (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗
         Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       ((s.sp + 88#64) ↦₆₄ seedp) ∗ AtF s.sp l0 t0 ty0 k0 h0 i0 ∗
       ((s.sp + 528#64) ↦ₛ node) ∗ ((s.sp + 544#64) ↦ₛ junk) ∗ (sigp ↦ₛ sig) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F) post := by
  have hauth : (ProofLib.ByteSlice.slice sig off 16).length = 16 :=
    ProofLib.ByteSlice.slice_length sig off 16 hoff
  rw [pointsToBytes_focus sigp sig off 16 hoff]
  refine sepWP_of_pre_eq ?_ (climb_head s sig.length layer typ kp tree t0 l0 ty0 k0 h0 i0 j ti off
    hoff hsl hti hj
    (((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 88#64) ↦₆₄ seedp) ∗ ((s.sp + 528#64) ↦ₛ node) ∗
      ((s.sp + 544#64) ↦ₛ junk) ∗ ((sigp + BitVec.ofNat 64 off) ↦ₛ ProofLib.ByteSlice.slice sig off 16) ∗
      (sigp ↦ₛ List.take off sig) ∗ ((sigp + BitVec.ofNat 64 (off + 16)) ↦ₛ List.drop (off + 16) sig) ∗
      (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F)
    target post hpc hrun hal hx20 hx22 hx24 hx25 hx26 hx27 hx29 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h0 h2 h28 hk1
  have hk1c : K_c s s1 := KeepRegs.mono (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h | h | h <;> simp [h]) hk1
  by_cases hodd : ti % 2 = 1
  · rw [if_pos hodd] at hpc1
    refine sepWP_of_pre_eq ?_ (climb_odd hpair s1 sigp seedp seed node _ junk hseed hnode hauth hjunk
      layer typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) tree j rem off ti hrem hrem' hj
      (by omega) hti
      (((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ (sigp ↦ₛ List.take off sig) ∗
        ((sigp + BitVec.ofNat 64 (off + 16)) ↦ₛ List.drop (off + 16) sig) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [h0, hsp1]) (by rw [h2, hsp1])
      (by rw [hk1.1 20#5 (by simp), hx20]) (by rw [hk1.1 21#5 (by simp), hx21])
      (by rw [hk1.1 24#5 (by simp), hx24]) h28 ?_)
    · rw [hsp1]; ac_rfl
    intro s' hpc' hrun' hal' hsp' h20 h21 h22 h24 hk'
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hsp1) h20 h21 h22 h24 (hk1c.trans hk'))
    rw [hsp1, pointsToBytes_focus sigp sig off 16 hoff]
    simp only [up, hodd, if_true, List.append_assoc]
    ac_rfl
  · rw [if_neg hodd] at hpc1
    refine sepWP_of_pre_eq ?_ (climb_even hpair s1 sigp seedp seed node _ junk hseed hnode hauth hjunk
      layer typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) tree j rem off ti hrem hrem' hj
      (by omega) hti
      (((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ (sigp ↦ₛ List.take off sig) ∗
        ((sigp + BitVec.ofNat 64 (off + 16)) ↦ₛ List.drop (off + 16) sig) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [h0, hsp1]) (by rw [h2, hsp1])
      (by rw [hk1.1 20#5 (by simp), hx20]) (by rw [hk1.1 21#5 (by simp), hx21])
      (by rw [hk1.1 24#5 (by simp), hx24]) h28 ?_)
    · rw [hsp1]; ac_rfl
    intro s' hpc' hrun' hal' hsp' h20 h21 h22 h24 hk'
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hsp1) h20 h21 h22 h24 (hk1c.trans hk'))
    rw [hsp1, pointsToBytes_focus sigp sig off 16 hoff]
    simp only [up, hodd, if_false, List.append_assoc]
    ac_rfl

/-- One climb level at height `jj`, the path block read from `sig` at `base + 16·jj`. -/
def climbF (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base : Nat) (st : List (BitVec 8) × Nat) (jj : Nat) :
    List (BitVec 8) × Nat :=
  (up seed layer tree typ kp jj st.2 st.1 (ProofLib.ByteSlice.slice sig (base + 16 * jj) 16), st.2 / 2)

theorem climbF_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp : BitVec 32) (sig : List (BitVec 8)) (base : Nat) (st : List (BitVec 8) × Nat)
    (l : List Nat) (h : st.1.length = 16) :
    (l.foldl (climbF seed layer tree typ kp sig base) st).1.length = 16 := by
  induction l generalizing st with
  | nil => exact h
  | cons x l ih => exact ih _ (by simp [climbF, up, Spec.shake256_length])

theorem climbF_ti (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp : BitVec 32) (sig : List (BitVec 8)) (base : Nat) (st : List (BitVec 8) × Nat)
    (l : List Nat) : (l.foldl (climbF seed layer tree typ kp sig base) st).2 ≤ st.2 := by
  induction l generalizing st with
  | nil => exact Nat.le_refl _
  | cons x l ih => exact Nat.le_trans (ih _) (Nat.div_le_self _ _)

/-- The climb result after the levels `j .. j + rem - 1`. -/
abbrev climbR (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base j rem : Nat) (node : List (BitVec 8)) (ti : Nat) :
    List (BitVec 8) × Nat :=
  (List.range' j rem).foldl (climbF seed layer tree typ kp sig base) (node, ti)

theorem climbR_succ (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base j r : Nat) (node : List (BitVec 8)) (ti : Nat) :
    climbR seed layer tree typ kp sig base j (r + 1) node ti =
      climbR seed layer tree typ kp sig base (j + 1) r
        (up seed layer tree typ kp j ti node (ProofLib.ByteSlice.slice sig (base + 16 * j) 16)) (ti / 2) := by
  simp only [climbR]; rw [List.range'_succ]; rfl

set_option maxHeartbeats 16000000 in
/-- The climb loop from `0x228c8c` for `rem ≥ 1` levels starting at height `j`. -/
theorem climb_loop (hpair : subroutine_ok Harness.Text.textProg 0x225cd4#64 ThashPair16.thashPair16Spec)
    (s : State) (sigp seedp : BitVec 64) (sig seed node junk : List (BitVec 8))
    (hseed : seed.length = 16) (hnode : node.length = 16) (hjunk : junk.length = 16)
    (layer typ kp : BitVec 32) (tree t0 : BitVec 64)
    (l0 ty0 k0 h0 i0 : BitVec 32) (base j rem ti : Nat)
    (hrem : 0 < rem) (hend : base + 16 * (j + rem) ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (hti : ti < 2 ^ 32) (hj : j + rem + 1 < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228c8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 1))
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 rem)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ti)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (base + 16 * j))
    (hx25 : s.readReg64 (.gpr 25#5) = tree)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 layer)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 typ)
    (hx29 : s.readReg64 Reg.fp = BitVec.setWidth 64 kp)
    (hnext : ∀ s' : State, s'.pc = 0x228cd4#64 →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + rem + 1) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (climbR seed layer tree typ kp sig base j rem node ti).2 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (base + 16 * (j + rem)) →
      K_c s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
         ((s.sp + 88#64) ↦₆₄ seedp) ∗
         AtF s.sp layer tree typ kp (BitVec.ofNat 32 (j + rem))
           (BitVec.ofNat 32 (climbR seed layer tree typ kp sig base j rem node ti).2) ∗
         ((s.sp + 528#64) ↦ₛ (climbR seed layer tree typ kp sig base j rem node ti).1) ∗
         ((s.sp + 544#64) ↦ₛ (climbR seed layer tree typ kp sig base j rem node ti).1) ∗
         (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗
         Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 72#64) ↦₆₄ sigp) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       ((s.sp + 88#64) ↦₆₄ seedp) ∗ AtF s.sp l0 t0 ty0 k0 h0 i0 ∗
       ((s.sp + 528#64) ↦ₛ node) ∗ ((s.sp + 544#64) ↦ₛ junk) ∗ (sigp ↦ₛ sig) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F) post := by
  obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
  refine climb_step hpair s sigp seedp sig seed node junk hseed hnode hjunk layer typ kp tree t0
    l0 ty0 k0 h0 i0 j (r + 1) ti (base + 16 * j) (by omega) hsl hti (by omega) (by omega) (by omega)
    F target post hpc hrun hal hx20 hx21 hx22 hx24 hx25 hx26 hx27 hx29 ?_
  intro s' hpc' hrun' hal' hsp' h20 h21 h22 h24 hk'
  have hup := up_length seed layer tree typ kp j ti node (ProofLib.ByteSlice.slice sig (base + 16 * j) 16)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [if_pos rfl] at hpc'
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp'
      (by rw [h20, show j + (0 + 1) + 1 = j + 2 by omega])
      (by rw [h21])
      (by rw [h22, climbR_succ]; rfl)
      (by rw [h24, show base + 16 * j + 16 = base + 16 * (j + (0 + 1)) by omega]) hk')
    rw [climbR_succ, show j + (0 + 1) = j + 1 by omega]
    rfl
  · rw [if_neg (by omega)] at hpc'
    refine climb_loop hpair s' sigp seedp sig seed _ _ hseed hup hup layer typ kp tree tree
      layer typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) base (j + 1) r (ti / 2) hr
      (by omega) hsl (by omega) (by omega) F target post hpc' hrun' hal'
      (by rw [h20])
      (by rw [h21, Nat.add_sub_cancel])
      h22
      (by rw [h24, show base + 16 * j + 16 = base + 16 * (j + 1) by omega])
      (by rw [hk'.1 25#5 (by simp), hx25]) (by rw [hk'.1 26#5 (by simp), hx26])
      (by rw [hk'.1 27#5 (by simp), hx27]) (by rw [hk'.2.1, hx29]) ?_ |> sepWP_of_pre_eq (by rw [hsp'])
    intro s'' hpc'' hrun'' hal'' hsp'' h20'' h21'' h22'' h24'' hk''
    refine sepWP_of_pre_eq ?_ (hnext s'' hpc'' hrun'' hal'' (hsp''.trans hsp')
      (by rw [h20'', show j + 1 + r + 1 = j + (r + 1) + 1 by omega])
      h21''
      (by rw [h22'', climbR_succ])
      (by rw [h24'', show base + 16 * (j + 1 + r) = base + 16 * (j + (r + 1)) by omega])
      (hk'.trans hk''))
    rw [hsp', climbR_succ, show j + 1 + r = j + (r + 1) by omega]
termination_by rem
decreasing_by omega

end Harness.Shake.Fpk16

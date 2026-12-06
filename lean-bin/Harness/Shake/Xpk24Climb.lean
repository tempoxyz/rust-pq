/-
`xmss_pk_from_sig::<24>`'s climb loop (`0x22b41c`): one level of the XMSS authentication path per
pass, `thash_pair` over the node and the path block in the order the index bit gives.
-/
import Harness.Shake.Xpk24Tail
import Harness.Shake.Fpk24Climb
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs

namespace Harness.Shake.Xpk24

arm64_proof_prelude

/-- The climb's ADRS at `sp + 600`, word by word. -/
abbrev AtX (sp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) :
    SepProp :=
  ((sp + 600#64) ↦₆₄ tree) ∗ ((sp + 608#64) ↦₃₂ layer) ∗ ((sp + 612#64) ↦₃₂ typ) ∗
    ((sp + 616#64) ↦₃₂ kp) ∗ ((sp + 620#64) ↦₃₂ w2) ∗ ((sp + 624#64) ↦₃₂ w3)

theorem at_eq_X (sp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) :
    At (sp + 600#64) layer tree typ kp w2 w3 = AtX sp layer tree typ kp w2 w3 := by
  simp only [At, AtX]
  rw [pointsTo64_split32 (sp + 600#64 + 8#64), lo_append, hi_append]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem gather_mid (c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8) :
    unpack64 (BitVec.zeroExtend 64 c10 <<< 16 ||| BitVec.zeroExtend 64 c11 <<< 24 |||
        (BitVec.zeroExtend 64 c8 ||| BitVec.zeroExtend 64 c9 <<< 8) |||
      BitVec.setWidth 64
          (BitVec.setWidth 32 (BitVec.zeroExtend 64 c14 <<< 16) ||| BitVec.zeroExtend 32 c15 <<< 24 |||
            (BitVec.zeroExtend 32 c12 ||| BitVec.zeroExtend 32 c13 <<< 8)) <<< 32) =
      [c8, c9, c10, c11, c12, c13, c14, c15] := by
  simp only [unpack64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> gather_byte

/-- What the climb tail leaves alone. -/
abbrev KX : List (BitVec 5) := [19#5, 20#5, 21#5, 23#5, 26#5, 28#5]

set_option maxHeartbeats 64000000 in
/-- `0x22b32c`, after `thash_pair`: the new node gathered into `sp + 336`, the counters advanced,
and the loop branch. -/
theorem xtail (s : State) (out node : List (BitVec 8)) (hout : out.length = 24)
    (hnode : node.length = 24) (j rem off ti : Nat) (hrem : 0 < rem) (hrem' : rem < 2 ^ 32)
    (hj : j + 2 < 2 ^ 32) (hoff : off + 24 < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b32c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 392#64)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 1))
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 rem)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 off)
    (hfp : s.readReg64 Reg.fp = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22b464#64 else 0x22b41c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (off + 24) →
      KeepRegsV KX s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 336#64) ↦ₛ out) ∗ ((s.sp + 392#64) ↦ₛ out) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 336#64) ↦ₛ node) ∗ ((s.sp + 392#64) ↦ₛ out) ∗ F) post := by
  have hcode := xpk24_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, rfl⟩ := Fpk24.len24 out hout
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, rfl⟩ := Fpk24.len24 node hnode
  rw [Fpk24.split24 (s.sp + 336#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    pointsToBytes8_eq_pointsTo64]
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 60
  have hbeq : (BitVec.ofNat 64 rem == 1#64) = decide (rem = 1) := by
    by_cases h : rem = 1
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      omega
  rw [hbeq, pointsTo64_eq_pointsToBytes (s.sp + 336#64), Fpk16.gather_lo,
    pointsTo64_eq_pointsToBytes (s.sp + 344#64), gather_mid,
    pointsTo64_eq_pointsToBytes (s.sp + 352#64), Fpk16.gather_hi]
  refine SepWP.weaken_pre (Entails.of_eq ?_) (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) ?_ ?_ ?_ ?_ ?_)
  · rw [Fpk24.split24 (s.sp + 336#64)]
    simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd,
      sepConj_assoc]
  · by_cases h : rem = 1 <;> simp [wp_norm, h]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow]; omega
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]; omega
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

/-- What the climb head leaves alone. -/
abbrev KH : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- `0x22b41c` to the `tbnz`: the bounds check, `ti / 2`, the ADRS for this level. -/
theorem xhead (s : State) (siglen : Nat) (layer : BitVec 32) (tree t0 : BitVec 64)
    (l0 ty0 k0 h0 i0 : BitVec 32) (j ti off : Nat)
    (hoff : off + 24 ≤ siglen) (hsl : siglen < 2 ^ 32) (hti : ti < 2 ^ 32) (hj : j + 2 < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b41c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 1))
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ti)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 off)
    (hx19 : s.readReg64 (.gpr 19#5) = 2#64)
    (hx23 : s.readReg64 (.gpr 23#5) = 0#64)
    (hx20 : (s.readReg64 (.gpr 20#5)).truncate 32 = layer)
    (hnext : ∀ s1 : State, s1.pc = (if ti % 2 = 1 then 0x22b31c#64 else 0x22b458#64) →
      s1.status = .Running → s1.spAligned = true → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp + 392#64 → s1.readReg64 (.gpr 2#5) = s.sp + 600#64 →
      s1.readReg64 Reg.fp = BitVec.ofNat 64 (ti / 2) → KeepRegsV KH s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
          AtX s.sp layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
        AtX s.sp l0 t0 ty0 k0 h0 i0 ∗ F) post := by
  have hcode := xpk24_hasCode
  have hlo : (BitVec.ofNat 64 siglen).ult (BitVec.ofNat 64 off + 24#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [AtX]
  wp_sym_steps 15
  rw [Fpk16.trunc_ofNat (j + 1) (by omega), Fpk16.lsr1_32 ti hti, Fpk24.w64_of32 (ti / 2) (by omega),
    Fpk16.lsb0]
  refine hnext _ (by by_cases h : ti % 2 = 1 <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KH, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 32000000 in
/-- `0x22b31c`: `thash_pair` over the path block then the node, then the gather. -/
theorem xodd (hpair : subroutine_ok Harness.Text.textProg 0x226880#64 ThashPair24.thashPair24Spec)
    (s : State) (sigp seedp : BitVec 64) (seed node auth junk : List (BitVec 8))
    (hseed : seed.length = 24) (hnode : node.length = 24) (hauth : auth.length = 24)
    (hjunk : junk.length = 24) (layer typ kp w2 w3 : BitVec 32) (tree : BitVec 64)
    (j rem off ti : Nat) (hrem : 0 < rem) (hrem' : rem < 2 ^ 32) (hj : j + 2 < 2 ^ 32)
    (hoff : off + 24 < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b31c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 392#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 600#64)
    (hx26 : s.readReg64 (.gpr 26#5) = sigp) (hx21 : s.readReg64 (.gpr 21#5) = seedp)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 392#64)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 1))
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 rem)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 off)
    (hfp : s.readReg64 Reg.fp = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22b464#64 else 0x22b41c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (off + 24) →
      KeepRegsV KX s s' →
      SepWP Harness.Text.textProg target s'
        (AtX s.sp layer tree typ kp w2 w3 ∗
         ((s.sp + 336#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ auth ++ node) 24) ∗
         ((s.sp + 392#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ auth ++ node) 24) ∗
         ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (AtX s.sp layer tree typ kp w2 w3 ∗
       ((s.sp + 336#64) ↦ₛ node) ∗ ((s.sp + 392#64) ↦ₛ junk) ∗ ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F) post := by
  have hcode := xpk24_hasCode
  simp only [AtX]
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (Fpk24.call_pair24b hpair _ (s.sp + 392#64) seedp (s.sp + 600#64) (sigp + BitVec.ofNat 64 off) (s.sp + 336#64)
    seed hseed layer tree typ kp w2 w3 auth node hauth hnode junk hjunk s.sp F
    0x22b32c#64 target post (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm, hx21]) (by simp [wp_norm, hx2]) (by simp [wp_norm, hx26])
    (by simp [wp_norm, hx26]) ?_)
  · rw [at_eq_X]; simp only [AtX]; ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine sepWP_of_pre_eq ?_ (xtail sf
    (Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ auth ++ node) 24) node
    (by simp [Spec.shake256_length]) hnode j rem off ti hrem hrem' hj hoff hti
    (AtX s.sp layer tree typ kp w2 w3 ∗
      ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
      stackFrameAt s.sp 1024 ∗ F)
    target post hpcf hrunf half (by rw [c28, hx28, hspf]) (by rw [c27, hx27]) (by rw [c22, hx22])
    (by rw [c25, hx25]) (by rw [cfp, hfp]) ?_)
  · rw [hspf, at_eq_X]; simp only [AtX]; ac_rfl
  intro s' hpc' hrun' hal' hsp' h27 h22 h24 h25 hk'
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hspf) h27 h22 h24 h25 ?_)
  · rw [hspf]; ac_rfl
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp [KX])] <;>
      simp [wp_norm, c19, c20, c21, c23, c26, c28]
  · rw [hk'.2.2]; simp [wp_norm, cv]

set_option maxHeartbeats 32000000 in
/-- `0x22b458`: `thash_pair` over the node then the path block, then the gather. -/
theorem xeven (hpair : subroutine_ok Harness.Text.textProg 0x226880#64 ThashPair24.thashPair24Spec)
    (s : State) (sigp seedp : BitVec 64) (seed node auth junk : List (BitVec 8))
    (hseed : seed.length = 24) (hnode : node.length = 24) (hauth : auth.length = 24)
    (hjunk : junk.length = 24) (layer typ kp w2 w3 : BitVec 32) (tree : BitVec 64)
    (j rem off ti : Nat) (hrem : 0 < rem) (hrem' : rem < 2 ^ 32) (hj : j + 2 < 2 ^ 32)
    (hoff : off + 24 < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b458#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 392#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 600#64)
    (hx26 : s.readReg64 (.gpr 26#5) = sigp) (hx21 : s.readReg64 (.gpr 21#5) = seedp)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 392#64)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 1))
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 rem)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 off)
    (hfp : s.readReg64 Reg.fp = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22b464#64 else 0x22b41c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (off + 24) →
      KeepRegsV KX s s' →
      SepWP Harness.Text.textProg target s'
        (AtX s.sp layer tree typ kp w2 w3 ∗
         ((s.sp + 336#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ node ++ auth) 24) ∗
         ((s.sp + 392#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ node ++ auth) 24) ∗
         ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (AtX s.sp layer tree typ kp w2 w3 ∗
       ((s.sp + 336#64) ↦ₛ node) ∗ ((s.sp + 392#64) ↦ₛ junk) ∗ ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F) post := by
  have hcode := xpk24_hasCode
  simp only [AtX]
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (Fpk24.call_pair24b hpair _ (s.sp + 392#64) seedp (s.sp + 600#64) (s.sp + 336#64) (sigp + BitVec.ofNat 64 off)
    seed hseed layer tree typ kp w2 w3 node auth hnode hauth junk hjunk s.sp F
    0x22b32c#64 target post (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm, hx21]) (by simp [wp_norm, hx2]) (by simp [wp_norm, hx26])
    (by simp [wp_norm, hx26]) ?_)
  · rw [at_eq_X]; simp only [AtX]; ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine sepWP_of_pre_eq ?_ (xtail sf
    (Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ node ++ auth) 24) node
    (by simp [Spec.shake256_length]) hnode j rem off ti hrem hrem' hj hoff hti
    (AtX s.sp layer tree typ kp w2 w3 ∗
      ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
      stackFrameAt s.sp 1024 ∗ F)
    target post hpcf hrunf half (by rw [c28, hx28, hspf]) (by rw [c27, hx27]) (by rw [c22, hx22])
    (by rw [c25, hx25]) (by rw [cfp, hfp]) ?_)
  · rw [hspf, at_eq_X]; simp only [AtX]; ac_rfl
  intro s' hpc' hrun' hal' hsp' h27 h22 h24 h25 hk'
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hspf) h27 h22 h24 h25 ?_)
  · rw [hspf]; ac_rfl
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp [KX])] <;>
      simp [wp_norm, c19, c20, c21, c23, c26, c28]
  · rw [hk'.2.2]; simp [wp_norm, cv]

/-- The climb's stack slots: `TREE` and the signature length. -/
abbrev SlotsX (sp tree : BitVec 64) (siglen : Nat) : SepProp :=
  ((sp + 72#64) ↦₆₄ tree) ∗ ((sp + 64#64) ↦₆₄ BitVec.ofNat 64 siglen)

theorem sub_KX : ∀ r ∈ KX, r ∈ KH := by decide

set_option maxHeartbeats 32000000 in
/-- One pass of the climb loop from `0x22b41c`. -/
theorem xstep (hpair : subroutine_ok Harness.Text.textProg 0x226880#64 ThashPair24.thashPair24Spec)
    (s : State) (sigp seedp : BitVec 64) (sig seed node junk : List (BitVec 8))
    (hseed : seed.length = 24) (hnode : node.length = 24) (hjunk : junk.length = 24)
    (layer : BitVec 32) (tree t0 : BitVec 64)
    (l0 ty0 k0 h0 i0 : BitVec 32) (j rem ti off : Nat)
    (hoff : off + 24 ≤ sig.length) (hsl : sig.length < 2 ^ 32) (hti : ti < 2 ^ 32)
    (hj : j + 2 < 2 ^ 32) (hrem : 0 < rem) (hrem' : rem < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b41c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 392#64)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 1))
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 rem)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ti)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 off)
    (hx19 : s.readReg64 (.gpr 19#5) = 2#64)
    (hx23 : s.readReg64 (.gpr 23#5) = 0#64)
    (hx20 : (s.readReg64 (.gpr 20#5)).truncate 32 = layer)
    (hx26 : s.readReg64 (.gpr 26#5) = sigp) (hx21 : s.readReg64 (.gpr 21#5) = seedp)
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22b464#64 else 0x22b41c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (off + 24) →
      KeepRegsV KX s s' →
      SepWP Harness.Text.textProg target s'
        (SlotsX s.sp tree sig.length ∗
         AtX s.sp layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗
         ((s.sp + 336#64) ↦ₛ Fpk24.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig off 24)) ∗
         ((s.sp + 392#64) ↦ₛ Fpk24.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig off 24)) ∗
         (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (SlotsX s.sp tree sig.length ∗ AtX s.sp l0 t0 ty0 k0 h0 i0 ∗
       ((s.sp + 336#64) ↦ₛ node) ∗ ((s.sp + 392#64) ↦ₛ junk) ∗ (sigp ↦ₛ sig) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F) post := by
  have hauth : (ProofLib.ByteSlice.slice sig off 24).length = 24 :=
    ProofLib.ByteSlice.slice_length sig off 24 hoff
  rw [pointsToBytes_focus sigp sig off 24 hoff]
  simp only [SlotsX] at hnext ⊢
  refine sepWP_of_pre_eq ?_ (xhead s sig.length layer tree t0 l0 ty0 k0 h0 i0 j ti off
    hoff hsl hti hj
    (((s.sp + 336#64) ↦ₛ node) ∗
      ((s.sp + 392#64) ↦ₛ junk) ∗ ((sigp + BitVec.ofNat 64 off) ↦ₛ ProofLib.ByteSlice.slice sig off 24) ∗
      (sigp ↦ₛ List.take off sig) ∗ ((sigp + BitVec.ofNat 64 (off + 24)) ↦ₛ List.drop (off + 24) sig) ∗
      (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F)
    target post hpc hrun hal hx27 hx24 hx25 hx19 hx23 hx20 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h0 h2 hfp1 hk1
  have hk1c : KeepRegsV KX s s1 := KeepRegsV.mono sub_KX hk1
  by_cases hodd : ti % 2 = 1
  · rw [if_pos hodd] at hpc1
    refine sepWP_of_pre_eq ?_ (xodd hpair s1 sigp seedp seed node _ junk hseed hnode hauth hjunk
      layer 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) tree j rem off ti hrem hrem' hj
      (by omega) hti
      (((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
        (sigp ↦ₛ List.take off sig) ∗
        ((sigp + BitVec.ofNat 64 (off + 24)) ↦ₛ List.drop (off + 24) sig) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [h0, hsp1]) (by rw [h2, hsp1])
      (by rw [hk1.1 26#5 (by decide), hx26]) (by rw [hk1.1 21#5 (by decide), hx21])
      (by rw [hk1.1 28#5 (by decide), hx28, hsp1])
      (by rw [hk1.1 27#5 (by decide), hx27]) (by rw [hk1.1 22#5 (by decide), hx22])
      (by rw [hk1.1 25#5 (by decide), hx25]) hfp1 ?_)
    · rw [hsp1]; ac_rfl
    intro s' hpc' hrun' hal' hsp' h27 h22 h24 h25 hk'
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hsp1) h27 h22 h24 h25 (hk1c.trans hk'))
    rw [hsp1, pointsToBytes_focus sigp sig off 24 hoff]
    simp only [Fpk24.up, hodd, if_true, List.append_assoc]
    ac_rfl
  · rw [if_neg hodd] at hpc1
    refine sepWP_of_pre_eq ?_ (xeven hpair s1 sigp seedp seed node _ junk hseed hnode hauth hjunk
      layer 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) tree j rem off ti hrem hrem' hj
      (by omega) hti
      (((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
        (sigp ↦ₛ List.take off sig) ∗
        ((sigp + BitVec.ofNat 64 (off + 24)) ↦ₛ List.drop (off + 24) sig) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [h0, hsp1]) (by rw [h2, hsp1])
      (by rw [hk1.1 26#5 (by decide), hx26]) (by rw [hk1.1 21#5 (by decide), hx21])
      (by rw [hk1.1 28#5 (by decide), hx28, hsp1])
      (by rw [hk1.1 27#5 (by decide), hx27]) (by rw [hk1.1 22#5 (by decide), hx22])
      (by rw [hk1.1 25#5 (by decide), hx25]) hfp1 ?_)
    · rw [hsp1]; ac_rfl
    intro s' hpc' hrun' hal' hsp' h27 h22 h24 h25 hk'
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hsp1) h27 h22 h24 h25 (hk1c.trans hk'))
    rw [hsp1, pointsToBytes_focus sigp sig off 24 hoff]
    simp only [Fpk24.up, hodd, if_false, List.append_assoc]
    ac_rfl

set_option maxHeartbeats 16000000 in
/-- The climb loop from `0x22b41c` for `rem ≥ 1` levels starting at height `j`. -/
theorem xloop (hpair : subroutine_ok Harness.Text.textProg 0x226880#64 ThashPair24.thashPair24Spec)
    (s : State) (sigp seedp : BitVec 64) (sig seed node junk : List (BitVec 8))
    (hseed : seed.length = 24) (hnode : node.length = 24) (hjunk : junk.length = 24)
    (layer : BitVec 32) (tree t0 : BitVec 64)
    (l0 ty0 k0 h0 i0 : BitVec 32) (base j rem ti : Nat)
    (hrem : 0 < rem) (hend : base + 24 * (j + rem) ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (hti : ti < 2 ^ 32) (hj : j + rem + 1 < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b41c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 392#64)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 1))
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 rem)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ti)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (base + 24 * j))
    (hx19 : s.readReg64 (.gpr 19#5) = 2#64)
    (hx23 : s.readReg64 (.gpr 23#5) = 0#64)
    (hx20 : (s.readReg64 (.gpr 20#5)).truncate 32 = layer)
    (hx26 : s.readReg64 (.gpr 26#5) = sigp) (hx21 : s.readReg64 (.gpr 21#5) = seedp)
    (hnext : ∀ s' : State, s'.pc = 0x22b464#64 →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      KeepRegsV KX s s' →
      SepWP Harness.Text.textProg target s'
        (SlotsX s.sp tree sig.length ∗
         AtX s.sp layer tree 2#32 0#32 (BitVec.ofNat 32 (j + rem))
           (BitVec.ofNat 32 (Fpk24.climbR seed layer tree 2#32 0#32 sig base j rem node ti).2) ∗
         ((s.sp + 336#64) ↦ₛ (Fpk24.climbR seed layer tree 2#32 0#32 sig base j rem node ti).1) ∗
         ((s.sp + 392#64) ↦ₛ (Fpk24.climbR seed layer tree 2#32 0#32 sig base j rem node ti).1) ∗
         (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (SlotsX s.sp tree sig.length ∗ AtX s.sp l0 t0 ty0 k0 h0 i0 ∗
       ((s.sp + 336#64) ↦ₛ node) ∗ ((s.sp + 392#64) ↦ₛ junk) ∗ (sigp ↦ₛ sig) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F) post := by
  obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
  refine xstep hpair s sigp seedp sig seed node junk hseed hnode hjunk layer tree t0
    l0 ty0 k0 h0 i0 j (r + 1) ti (base + 24 * j) (by omega) hsl hti (by omega) (by omega) (by omega)
    F target post hpc hrun hal hx28 hx27 hx22 hx24 hx25 hx19 hx23 hx20 hx26 hx21 ?_
  intro s' hpc' hrun' hal' hsp' h27 h22 h24 h25 hk'
  have hup := Fpk24.up_length seed layer tree 2#32 0#32 j ti node
    (ProofLib.ByteSlice.slice sig (base + 24 * j) 24)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [if_pos rfl] at hpc'
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' hk')
    rw [Fpk24.climbR_succ, show j + (0 + 1) = j + 1 by omega]
    rfl
  · rw [if_neg (by omega)] at hpc'
    refine xloop hpair s' sigp seedp sig seed _ _ hseed hup hup layer tree tree
      layer 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) base (j + 1) r (ti / 2) hr
      (by omega) hsl (by omega) (by omega) F target post hpc' hrun' hal'
      (by rw [hk'.1 28#5 (by decide), hx28, hsp'])
      (by rw [h27])
      (by rw [h22, Nat.add_sub_cancel])
      h24
      (by rw [h25, show base + 24 * j + 24 = base + 24 * (j + 1) by omega])
      (by rw [hk'.1 19#5 (by decide), hx19])
      (by rw [hk'.1 23#5 (by decide), hx23])
      (by rw [hk'.1 20#5 (by decide), hx20])
      (by rw [hk'.1 26#5 (by decide), hx26])
      (by rw [hk'.1 21#5 (by decide), hx21]) ?_ |> sepWP_of_pre_eq (by rw [hsp'])
    intro s'' hpc'' hrun'' hal'' hsp'' hk''
    refine sepWP_of_pre_eq ?_ (hnext s'' hpc'' hrun'' hal'' (hsp''.trans hsp') (hk'.trans hk''))
    rw [hsp', Fpk24.climbR_succ, show j + 1 + r = j + (r + 1) by omega]
termination_by rem
decreasing_by omega

end Harness.Shake.Xpk24

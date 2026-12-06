/-
`fors_pk_from_sig::<32>`'s climb loop (`0x22cdcc`): one level of the FORS authentication path
per pass, `thash_pair` over the node and the path block in the order the index bit gives; the
pair's output lands at `sp + 320` and is gathered into the node at `sp + 528`.
-/
import Harness.Shake.Fpk32Base
import Harness.Shake.Fpk24Climb
import Harness.Shake.Xmss32Node
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs Harness.Alloc

namespace Harness.Shake.Fpk32

arm64_proof_prelude

theorem len32 (l : List (BitVec 8)) (h : l.length = 32) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 : BitVec 8,
      l = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31] := by
  match l, h with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31], _ =>
    exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, rfl⟩

theorem split32 (p : BitVec 64) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 : BitVec 8) :
    (p ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31]) =
      (p ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7]) ∗ ((p + 8#64) ↦ₛ [c8, c9, c10, c11, c12, c13, c14, c15]) ∗
        ((p + 16#64) ↦ₛ [c16, c17, c18, c19, c20, c21, c22, c23]) ∗ ((p + 24#64) ↦ₛ [c24, c25, c26, c27, c28, c29, c30, c31]) := by
  rw [show [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31] = [c0, c1, c2, c3, c4, c5, c6, c7] ++ ([c8, c9, c10, c11, c12, c13, c14, c15] ++
      ([c16, c17, c18, c19, c20, c21, c22, c23] ++ [c24, c25, c26, c27, c28, c29, c30, c31])) from rfl,
    pointsToBytes_append, pointsToBytes_append, pointsToBytes_append]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem gatherW (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    unpack64 (BitVec.zeroExtend 64 b2 <<< 16 ||| BitVec.zeroExtend 64 b3 <<< 24 |||
        (BitVec.zeroExtend 64 b0 ||| BitVec.zeroExtend 64 b1 <<< 8) |||
      BitVec.setWidth 64
          (BitVec.setWidth 32 (BitVec.zeroExtend 64 b6 <<< 16) ||| BitVec.zeroExtend 32 b7 <<< 24 |||
            (BitVec.zeroExtend 32 b4 ||| BitVec.zeroExtend 32 b5 <<< 8)) <<< 32) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  simp only [unpack64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> gather_byte

theorem gatherW4 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    unpack64 (BitVec.zeroExtend 64 b2 <<< 16 ||| BitVec.zeroExtend 64 b3 <<< 24 |||
        (BitVec.zeroExtend 64 b0 ||| BitVec.zeroExtend 64 b1 <<< 8) |||
      BitVec.setWidth 64
          (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.zeroExtend 64 b6)) <<< 16) |||
              BitVec.setWidth 32 (BitVec.zeroExtend 64 b7) <<< 24 |||
            (BitVec.setWidth 32 (BitVec.zeroExtend 64 b4) |||
              BitVec.setWidth 32 (BitVec.zeroExtend 64 b5) <<< 8)) <<< 32) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  simp only [unpack64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> gather_byte

/-- What the climb loop leaves alone. -/
abbrev K_c (s0 s : State) : Prop :=
  KeepRegs [19#5, 23#5, 26#5, 27#5, 28#5] s0 s

set_option maxHeartbeats 64000000 in
theorem climb_tail (s : State) (out node : List (BitVec 8)) (hout : out.length = 32)
    (hnode : node.length = 32) (j rem off ti : Nat) (hrem : 0 < rem) (hrem' : rem < 2 ^ 32)
    (hj : j + 2 < 2 ^ 32) (hoff : off + 32 < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cc8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 320#64)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 1))
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 rem)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 off)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22ce18#64 else 0x22cdcc#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (off + 32) →
      K_c s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 320#64) ↦ₛ out) ∗ ((s.sp + 528#64) ↦ₛ out) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 320#64) ↦ₛ out) ∗ ((s.sp + 528#64) ↦ₛ node) ∗ F) post := by
  have hcode := fpk32_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, rfl⟩ := len32 out hout
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, rfl⟩ := len32 node hnode
  rw [split32 (s.sp + 528#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64]
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 80
  have hbeq : (BitVec.ofNat 64 rem == 1#64) = decide (rem = 1) := by
    by_cases h : rem = 1
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      omega
  rw [hbeq, pointsTo64_eq_pointsToBytes (s.sp + 528#64), gatherW c0 c1 c2 c3 c4 c5 c6 c7,
    pointsTo64_eq_pointsToBytes (s.sp + 536#64), gatherW c8 c9 c10 c11 c12 c13 c14 c15,
    pointsTo64_eq_pointsToBytes (s.sp + 544#64), gatherW c16 c17 c18 c19 c20 c21 c22 c23,
    pointsTo64_eq_pointsToBytes (s.sp + 552#64), gatherW4 c24 c25 c26 c27 c28 c29 c30 c31]
  refine SepWP.weaken_pre (Entails.of_eq ?_) (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) ?_ ?_ ?_ ?_ ?_)
  · rw [split32 (s.sp + 528#64)]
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
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

/-- The node one climb level up, 32 bytes. -/
def up (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (j ti : Nat) (node auth : List (BitVec 8)) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree typ kp (BitVec.ofNat 32 (j + 1))
    (BitVec.ofNat 32 (ti / 2))).bytes ++ (if ti % 2 = 1 then auth ++ node else node ++ auth)) 32

theorem up_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (j ti : Nat) (node auth : List (BitVec 8)) : (up seed layer tree typ kp j ti node auth).length = 32 := by
  simp [up, Spec.shake256_length]

/-- What the climb head leaves alone. -/
abbrev K_hd (s0 s : State) : Prop :=
  KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 26#5, 27#5, 28#5] s0 s

set_option maxHeartbeats 16000000 in
/-- `0x22cdcc` to the `tbnz`: the bounds check, `ti / 2`, the pair's ADRS at `sp + 560`. -/
theorem climb_head (s : State) (siglen : Nat) (layer typ kp : BitVec 32) (tree t0 : BitVec 64)
    (l0 ty0 k0 h0 i0 : BitVec 32) (j ti off : Nat)
    (hoff : off + 32 ≤ siglen) (hsl : siglen < 2 ^ 32) (hti : ti < 2 ^ 32) (hj : j + 2 < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cdcc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 1))
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ti)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 off)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 kp)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 typ)
    (hx29 : s.readReg64 Reg.fp = BitVec.setWidth 64 layer)
    (hnext : ∀ s1 : State, s1.pc = (if ti % 2 = 1 then 0x22cc78#64 else 0x22ce08#64) →
      s1.status = .Running → s1.spAligned = true → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp + 320#64 → s1.readReg64 (.gpr 2#5) = s.sp + 560#64 →
      s1.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (ti / 2) → K_hd s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp + 88#64) ↦₆₄ tree) ∗ ((s.sp + 96#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
          At (s.sp + 560#64) layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 88#64) ↦₆₄ tree) ∗ ((s.sp + 96#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
        At (s.sp + 560#64) l0 t0 ty0 k0 h0 i0 ∗ F) post := by
  have hcode := fpk32_hasCode
  have hlo : (BitVec.ofNat 64 siglen).ule (BitVec.ofNat 64 off + 31#64) = false := by
    simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [At, BitVec.add_assoc, BitVec.reduceAdd]
  rw [pointsTo64_split32 (s.sp + 568#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 4
  try simp only [hlo]
  wp_sym_steps 11
  rw [Fpk16.trunc_ofNat (j + 1) (by omega), Fpk16.lsr1_32 ti hti, w64_of32 (ti / 2) (by omega), Fpk16.lsb0]
  refine sepWP_of_pre_eq ?_ (hnext _ (by by_cases h : ti % 2 = 1 <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [At, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pointsTo64_split32 (s.sp + 568#64), lo_append, hi_append]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 32000000 in
/-- `0x22cc78`: `thash_pair` over the path block then the node, then the gather. -/
theorem climb_odd (hpair : subroutine_ok Harness.Text.textProg 0x227098#64 ThashPair32.thashPair32Spec)
    (s : State) (sigp seedp : BitVec 64) (seed node auth : List (BitVec 8))
    (hseed : seed.length = 32) (hnode : node.length = 32) (hauth : auth.length = 32)
    (layer typ kp w2 w3 : BitVec 32) (tree : BitVec 64)
    (j rem off ti : Nat) (hrem : 0 < rem) (hrem' : rem < 2 ^ 32) (hj : j + 2 < 2 ^ 32)
    (hoff : off + 32 < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cc78#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 320#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 560#64)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 320#64)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 1))
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 rem)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 off)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22ce18#64 else 0x22cdcc#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (off + 32) →
      K_c s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 104#64) ↦₆₄ seedp) ∗ At (s.sp + 560#64) layer tree typ kp w2 w3 ∗
         ((s.sp + 320#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ auth ++ node) 32) ∗
         ((s.sp + 528#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ auth ++ node) 32) ∗
         ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 104#64) ↦₆₄ seedp) ∗ At (s.sp + 560#64) layer tree typ kp w2 w3 ∗
       memRegion (s.sp + 320#64) 32 ∗ ((s.sp + 528#64) ↦ₛ node) ∗ ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F) post := by
  have hcode := fpk32_hasCode
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (Xmss32.call_pair32 hpair _ (s.sp + 320#64) seedp (s.sp + 560#64) (sigp + BitVec.ofNat 64 off) (s.sp + 528#64)
    seed hseed layer tree typ kp w2 w3 auth node hauth hnode s.sp
    (((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 104#64) ↦₆₄ seedp) ∗ F)
    0x22cc8c#64 target post (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm]) (by simp [wp_norm, hx2]) (by simp [wp_norm])
    (by simp [wp_norm]) ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine sepWP_of_pre_eq ?_ (climb_tail sf (Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ auth ++ node) 32) node
    (by simp [Spec.shake256_length]) hnode j rem off ti hrem hrem' hj hoff hti
    (((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 104#64) ↦₆₄ seedp) ∗ At (s.sp + 560#64) layer tree typ kp w2 w3 ∗
      ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
      stackFrameAt s.sp 1024 ∗ F)
    target post hpcf hrunf half (by rw [c28, hx28, hspf]) (by rw [c20, hx20]) (by rw [c21, hx21])
    (by rw [c24, hx24]) (by rw [c25, hx25]) ?_)
  · rw [hspf]; ac_rfl
  intro s' hpc' hrun' hal' hsp' h20 h21 h22 h24 hk'
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hspf) h20 h21 h22 h24 ?_)
  · rw [hspf]; ac_rfl
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp)] <;>
      simp [wp_norm, c19, c23, c26, c27, c28]
  · rw [hk'.2.1]; simp [wp_norm, cfp]
  · rw [hk'.2.2]; simp [wp_norm, cv]

set_option maxHeartbeats 32000000 in
/-- `0x22ce08`: `thash_pair` over the node then the path block, then the gather. -/
theorem climb_even (hpair : subroutine_ok Harness.Text.textProg 0x227098#64 ThashPair32.thashPair32Spec)
    (s : State) (sigp seedp : BitVec 64) (seed node auth : List (BitVec 8))
    (hseed : seed.length = 32) (hnode : node.length = 32) (hauth : auth.length = 32)
    (layer typ kp w2 w3 : BitVec 32) (tree : BitVec 64)
    (j rem off ti : Nat) (hrem : 0 < rem) (hrem' : rem < 2 ^ 32) (hj : j + 2 < 2 ^ 32)
    (hoff : off + 32 < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ce08#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 320#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 560#64)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 320#64)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 1))
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 rem)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 off)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22ce18#64 else 0x22cdcc#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (off + 32) →
      K_c s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 104#64) ↦₆₄ seedp) ∗ At (s.sp + 560#64) layer tree typ kp w2 w3 ∗
         ((s.sp + 320#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ node ++ auth) 32) ∗
         ((s.sp + 528#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ node ++ auth) 32) ∗
         ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 104#64) ↦₆₄ seedp) ∗ At (s.sp + 560#64) layer tree typ kp w2 w3 ∗
       memRegion (s.sp + 320#64) 32 ∗ ((s.sp + 528#64) ↦ₛ node) ∗ ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F) post := by
  have hcode := fpk32_hasCode
  wp_sym_steps 6
  refine sepWP_of_pre_eq ?_ (Xmss32.call_pair32 hpair _ (s.sp + 320#64) seedp (s.sp + 560#64) (s.sp + 528#64) (sigp + BitVec.ofNat 64 off)
    seed hseed layer tree typ kp w2 w3 node auth hnode hauth s.sp
    (((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 104#64) ↦₆₄ seedp) ∗ F)
    0x22cc8c#64 target post (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm]) (by simp [wp_norm, hx2]) (by simp [wp_norm])
    (by simp [wp_norm]) ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine sepWP_of_pre_eq ?_ (climb_tail sf (Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ node ++ auth) 32) node
    (by simp [Spec.shake256_length]) hnode j rem off ti hrem hrem' hj hoff hti
    (((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 104#64) ↦₆₄ seedp) ∗ At (s.sp + 560#64) layer tree typ kp w2 w3 ∗
      ((sigp + BitVec.ofNat 64 off) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
      stackFrameAt s.sp 1024 ∗ F)
    target post hpcf hrunf half (by rw [c28, hx28, hspf]) (by rw [c20, hx20]) (by rw [c21, hx21])
    (by rw [c24, hx24]) (by rw [c25, hx25]) ?_)
  · rw [hspf]; ac_rfl
  intro s' hpc' hrun' hal' hsp' h20 h21 h22 h24 hk'
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hspf) h20 h21 h22 h24 ?_)
  · rw [hspf]; ac_rfl
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp)] <;>
      simp [wp_norm, c19, c23, c26, c27, c28]
  · rw [hk'.2.1]; simp [wp_norm, cfp]
  · rw [hk'.2.2]; simp [wp_norm, cv]

abbrev SlotsC (sp sigp : BitVec 64) (tree : BitVec 64) (siglen : Nat) (seedp : BitVec 64) : SepProp :=
  ((sp + 80#64) ↦₆₄ sigp) ∗ ((sp + 88#64) ↦₆₄ tree) ∗ ((sp + 96#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
    ((sp + 104#64) ↦₆₄ seedp)

set_option maxHeartbeats 32000000 in
/-- One pass of the climb loop from `0x22cdcc`. -/
theorem climb_step (hpair : subroutine_ok Harness.Text.textProg 0x227098#64 ThashPair32.thashPair32Spec)
    (s : State) (sigp seedp : BitVec 64) (sig seed node : List (BitVec 8))
    (hseed : seed.length = 32) (hnode : node.length = 32)
    (layer typ kp : BitVec 32) (tree t0 : BitVec 64)
    (l0 ty0 k0 h0 i0 : BitVec 32) (j rem ti off : Nat)
    (hoff : off + 32 ≤ sig.length) (hsl : sig.length < 2 ^ 32) (hti : ti < 2 ^ 32)
    (hj : j + 2 < 2 ^ 32) (hrem : 0 < rem) (hrem' : rem < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cdcc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 320#64)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 1))
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 rem)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ti)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 off)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 kp)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 typ)
    (hx29 : s.readReg64 Reg.fp = BitVec.setWidth 64 layer)
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22ce18#64 else 0x22cdcc#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (off + 32) →
      K_c s s' →
      SepWP Harness.Text.textProg target s'
        (SlotsC s.sp sigp tree sig.length seedp ∗
         At (s.sp + 560#64) layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗
         ((s.sp + 320#64) ↦ₛ up seed layer tree typ kp j ti node (ProofLib.ByteSlice.slice sig off 32)) ∗
         ((s.sp + 528#64) ↦ₛ up seed layer tree typ kp j ti node (ProofLib.ByteSlice.slice sig off 32)) ∗
         (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (SlotsC s.sp sigp tree sig.length seedp ∗ At (s.sp + 560#64) l0 t0 ty0 k0 h0 i0 ∗
       memRegion (s.sp + 320#64) 32 ∗ ((s.sp + 528#64) ↦ₛ node) ∗ (sigp ↦ₛ sig) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F) post := by
  have hauth : (ProofLib.ByteSlice.slice sig off 32).length = 32 :=
    ProofLib.ByteSlice.slice_length sig off 32 hoff
  rw [pointsToBytes_focus sigp sig off 32 hoff]
  simp only [SlotsC] at hnext ⊢
  refine sepWP_of_pre_eq ?_ (climb_head s sig.length layer typ kp tree t0 l0 ty0 k0 h0 i0 j ti off
    hoff hsl hti hj
    (((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 104#64) ↦₆₄ seedp) ∗ memRegion (s.sp + 320#64) 32 ∗
      ((s.sp + 528#64) ↦ₛ node) ∗ ((sigp + BitVec.ofNat 64 off) ↦ₛ ProofLib.ByteSlice.slice sig off 32) ∗
      (sigp ↦ₛ List.take off sig) ∗ ((sigp + BitVec.ofNat 64 (off + 32)) ↦ₛ List.drop (off + 32) sig) ∗
      (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F)
    target post hpc hrun hal hx20 hx22 hx24 hx26 hx27 hx29 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h0 h2 h25 hk1
  have hk1c : K_c s s1 := KeepRegs.mono (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h | h | h <;> simp [h]) hk1
  by_cases hodd : ti % 2 = 1
  · rw [if_pos hodd] at hpc1
    refine sepWP_of_pre_eq ?_ (climb_odd hpair s1 sigp seedp seed node _ hseed hnode hauth
      layer typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) tree j rem off ti hrem hrem' hj
      (by omega) hti
      (((s.sp + 88#64) ↦₆₄ tree) ∗ ((s.sp + 96#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
        (sigp ↦ₛ List.take off sig) ∗
        ((sigp + BitVec.ofNat 64 (off + 32)) ↦ₛ List.drop (off + 32) sig) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [h0, hsp1]) (by rw [h2, hsp1])
      (by rw [hk1.1 28#5 (by simp), hx28, hsp1])
      (by rw [hk1.1 20#5 (by simp), hx20]) (by rw [hk1.1 21#5 (by simp), hx21])
      (by rw [hk1.1 24#5 (by simp), hx24]) h25 ?_)
    · rw [hsp1]; ac_rfl
    intro s' hpc' hrun' hal' hsp' h20 h21 h22 h24 hk'
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hsp1) h20 h21 h22 h24 (hk1c.trans hk'))
    rw [hsp1, pointsToBytes_focus sigp sig off 32 hoff]
    simp only [up, hodd, if_true, List.append_assoc]
    ac_rfl
  · rw [if_neg hodd] at hpc1
    refine sepWP_of_pre_eq ?_ (climb_even hpair s1 sigp seedp seed node _ hseed hnode hauth
      layer typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) tree j rem off ti hrem hrem' hj
      (by omega) hti
      (((s.sp + 88#64) ↦₆₄ tree) ∗ ((s.sp + 96#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
        (sigp ↦ₛ List.take off sig) ∗
        ((sigp + BitVec.ofNat 64 (off + 32)) ↦ₛ List.drop (off + 32) sig) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [h0, hsp1]) (by rw [h2, hsp1])
      (by rw [hk1.1 28#5 (by simp), hx28, hsp1])
      (by rw [hk1.1 20#5 (by simp), hx20]) (by rw [hk1.1 21#5 (by simp), hx21])
      (by rw [hk1.1 24#5 (by simp), hx24]) h25 ?_)
    · rw [hsp1]; ac_rfl
    intro s' hpc' hrun' hal' hsp' h20 h21 h22 h24 hk'
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hsp1) h20 h21 h22 h24 (hk1c.trans hk'))
    rw [hsp1, pointsToBytes_focus sigp sig off 32 hoff]
    simp only [up, hodd, if_false, List.append_assoc]
    ac_rfl

/-- One climb level at height `jj`, the path block read from `sig` at `base + 32·jj`. -/
def climbF (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base : Nat) (st : List (BitVec 8) × Nat) (jj : Nat) :
    List (BitVec 8) × Nat :=
  (up seed layer tree typ kp jj st.2 st.1 (ProofLib.ByteSlice.slice sig (base + 32 * jj) 32), st.2 / 2)

theorem climbF_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp : BitVec 32) (sig : List (BitVec 8)) (base : Nat) (st : List (BitVec 8) × Nat)
    (l : List Nat) (h : st.1.length = 32) :
    (l.foldl (climbF seed layer tree typ kp sig base) st).1.length = 32 := by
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
        (up seed layer tree typ kp j ti node (ProofLib.ByteSlice.slice sig (base + 32 * j) 32)) (ti / 2) := by
  simp only [climbR]; rw [List.range'_succ]; rfl

set_option maxHeartbeats 16000000 in
/-- The climb loop from `0x22cdcc` for `rem ≥ 1` levels starting at height `j`. -/
theorem climb_loop (hpair : subroutine_ok Harness.Text.textProg 0x227098#64 ThashPair32.thashPair32Spec)
    (s : State) (sigp seedp : BitVec 64) (sig seed node : List (BitVec 8))
    (hseed : seed.length = 32) (hnode : node.length = 32)
    (layer typ kp : BitVec 32) (tree t0 : BitVec 64)
    (l0 ty0 k0 h0 i0 : BitVec 32) (base j rem ti : Nat)
    (hrem : 0 < rem) (hend : base + 32 * (j + rem) ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (hti : ti < 2 ^ 32) (hj : j + rem + 1 < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cdcc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 320#64)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + 1))
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 rem)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ti)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (base + 32 * j))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 kp)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 typ)
    (hx29 : s.readReg64 Reg.fp = BitVec.setWidth 64 layer)
    (hnext : ∀ s' : State, s'.pc = 0x22ce18#64 →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (j + rem + 1) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (climbR seed layer tree typ kp sig base j rem node ti).2 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (base + 32 * (j + rem)) →
      K_c s s' →
      SepWP Harness.Text.textProg target s'
        (SlotsC s.sp sigp tree sig.length seedp ∗
         At (s.sp + 560#64) layer tree typ kp (BitVec.ofNat 32 (j + rem))
           (BitVec.ofNat 32 (climbR seed layer tree typ kp sig base j rem node ti).2) ∗
         ((s.sp + 320#64) ↦ₛ (climbR seed layer tree typ kp sig base j rem node ti).1) ∗
         ((s.sp + 528#64) ↦ₛ (climbR seed layer tree typ kp sig base j rem node ti).1) ∗
         (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (SlotsC s.sp sigp tree sig.length seedp ∗ At (s.sp + 560#64) l0 t0 ty0 k0 h0 i0 ∗
       memRegion (s.sp + 320#64) 32 ∗ ((s.sp + 528#64) ↦ₛ node) ∗ (sigp ↦ₛ sig) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F) post := by
  obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
  refine climb_step hpair s sigp seedp sig seed node hseed hnode layer typ kp tree t0
    l0 ty0 k0 h0 i0 j (r + 1) ti (base + 32 * j) (by omega) hsl hti (by omega) (by omega) (by omega)
    F target post hpc hrun hal hx28 hx20 hx21 hx22 hx24 hx26 hx27 hx29 ?_
  intro s' hpc' hrun' hal' hsp' h20 h21 h22 h24 hk'
  have hup := up_length seed layer tree typ kp j ti node (ProofLib.ByteSlice.slice sig (base + 32 * j) 32)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [if_pos rfl] at hpc'
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp'
      (by rw [h20, show j + (0 + 1) + 1 = j + 2 by omega])
      (by rw [h21])
      (by rw [h22, climbR_succ]; rfl)
      (by rw [h24, show base + 32 * j + 32 = base + 32 * (j + (0 + 1)) by omega]) hk')
    rw [climbR_succ, show j + (0 + 1) = j + 1 by omega]
    rfl
  · rw [if_neg (by omega)] at hpc'
    refine SepWP.weaken_pre ?_ (climb_loop hpair s' sigp seedp sig seed _ hseed hup layer typ kp tree tree
      layer typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) base (j + 1) r (ti / 2) hr
      (by omega) hsl (by omega) (by omega) F target post hpc' hrun' hal'
      (by rw [hk'.1 28#5 (by simp), hx28, hsp'])
      (by rw [h20])
      (by rw [h21, Nat.add_sub_cancel])
      h22
      (by rw [h24, show base + 32 * j + 32 = base + 32 * (j + 1) by omega])
      (by rw [hk'.1 26#5 (by simp), hx26])
      (by rw [hk'.1 27#5 (by simp), hx27]) (by rw [hk'.2.1, hx29]) ?_)
    · rw [hsp']
      exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (pointsToBytes_entails_memRegion_of_length hup)))
    intro s'' hpc'' hrun'' hal'' hsp'' h20'' h21'' h22'' h24'' hk''
    refine sepWP_of_pre_eq ?_ (hnext s'' hpc'' hrun'' hal'' (hsp''.trans hsp')
      (by rw [h20'', show j + 1 + r + 1 = j + (r + 1) + 1 by omega])
      h21''
      (by rw [h22'', climbR_succ])
      (by rw [h24'', show base + 32 * (j + 1 + r) = base + 32 * (j + (r + 1)) by omega])
      (hk'.trans hk''))
    rw [hsp', climbR_succ, show j + 1 + r = j + (r + 1) by omega]
termination_by rem
decreasing_by omega

end Harness.Shake.Fpk32

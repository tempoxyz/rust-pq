/-
`xmss_pk_from_sig::<32>`'s climb loop (`0x22d5b4`): one level of the XMSS authentication path per
pass, `thash_pair` over the node at `sp + 352` and the path block in the order the index bit gives,
the pair's output at `sp + 624` gathered back into the node.
-/
import Harness.Shake.Xpk32Tail
import Harness.Shake.Fpk32Climb
import Harness.Shake.Fpk16Climb
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32
open Harness.Shake.Xmss16 (atom_weaken sepWP_mem28 Cells cells_at at_mem TreeTyp)

namespace Harness.Shake.Xpk32

arm64_proof_prelude

set_option maxHeartbeats 32000000 in
/-- `0x22d5b4` to the `tbnz`: the path bounds check, `ti / 2`, the ADRS for this level at
`sp + 416`, its layer and tree from the slots at `sp + 76` and `sp + 80`. -/
theorem xhead (s : State) (layer : BitVec 32) (tree o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (j ti B : Nat) (hjB : 32 * j < B) (hB : B < 2 ^ 64) (hj : 32 * j + 32 < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d5b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (32 * j))
    (h22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 B)
    (h23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ti)
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (j + 1))
    (h20 : s.readReg64 (.gpr 20#5) = 2#64) (h27 : s.readReg64 (.gpr 27#5) = 0#64)
    (hnext : ∀ s1 : State, s1.pc = (if ti % 2 = 1 then 0x22d46c#64 else 0x22d5ec#64) →
      s1.status = .Running → s1.spAligned = true → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp + 624#64 → s1.readReg64 (.gpr 2#5) = s.sp + 416#64 →
      s1.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 26#5, 27#5, 28#5] s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp + 80#64) ↦₆₄ tree) ∗ ((s.sp + 76#64) ↦₃₂ layer) ∗
         At (s.sp + 416#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗
         F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 80#64) ↦₆₄ tree) ∗ ((s.sp + 76#64) ↦₃₂ layer) ∗ Cells (s.sp + 416#64) o0 o1 o2 o3 o4 o5 ∗
       F) post := by
  have hcode := xpk32_hasCode
  have hne : (BitVec.ofNat 64 B == BitVec.ofNat 64 (32 * j)) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  simp only [Cells, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 14
  rw [Fpk16.trunc_ofNat (j + 1) (by omega), Fpk16.lsr1_32 ti hti, Fpk16.w64_of32 (ti / 2) (by omega),
    Fpk16.lsb0]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [← cells_at]; simp only [Cells, BitVec.add_assoc, BitVec.reduceAdd]
  · by_cases h : ti % 2 = 1 <;> simp [wp_norm, h]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

theorem beq32 (j hp : Nat) (hj : 32 * j + 32 < 2 ^ 32) (hhp : 32 * hp < 2 ^ 32) :
    (BitVec.ofNat 64 (32 * hp) == BitVec.ofNat 64 (32 * j) + 32#64) = decide (j + 1 = hp) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · intro h; apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- `0x22d47c`, after `thash_pair`: the new node gathered from `sp + 624` into `sp + 352`, the
counters advanced, and the loop branch. -/
theorem xtail (s : State) (out node : List (BitVec 8)) (hout : out.length = 32)
    (hnode : node.length = 32) (j ti hp : Nat) (hj : 32 * j + 32 < 2 ^ 32) (hhp : 32 * hp < 2 ^ 32)
    (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d47c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (32 * j))
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (j + 1))
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (ti / 2))
    (h21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (32 * hp))
    (h24 : s.readReg64 (.gpr 24#5) = s.sp + 624#64)
    (hnext : ∀ s' : State, s'.pc = (if j + 1 = hp then 0x22d5f8#64 else 0x22d5b4#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (32 * (j + 1)) →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (j + 1 + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegsV [20#5, 21#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 624#64) ↦ₛ out) ∗ ((s.sp + 352#64) ↦ₛ out) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 624#64) ↦ₛ out) ∗ ((s.sp + 352#64) ↦ₛ node) ∗ F) post := by
  have hcode := xpk32_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, rfl⟩ := Fpk32.len32 out hout
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, rfl⟩ := Fpk32.len32 node hnode
  rw [Fpk32.split32 (s.sp + 352#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64]
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 78
  rw [beq32 j hp hj hhp, pointsTo64_eq_pointsToBytes (s.sp + 352#64), Fpk32.gatherW c0 c1 c2 c3 c4 c5 c6 c7,
    pointsTo64_eq_pointsToBytes (s.sp + 360#64), Fpk32.gatherW c8 c9 c10 c11 c12 c13 c14 c15,
    pointsTo64_eq_pointsToBytes (s.sp + 368#64), Fpk32.gatherW c16 c17 c18 c19 c20 c21 c22 c23,
    pointsTo64_eq_pointsToBytes (s.sp + 376#64), Fpk32.gatherW c24 c25 c26 c27 c28 c29 c30 c31]
  refine SepWP.weaken_pre (Entails.of_eq ?_) (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) ?_ ?_ ?_ ?_)
  · rw [Fpk32.split32 (s.sp + 352#64)]
    simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd,
      sepConj_assoc]
  · by_cases h : j + 1 = hp <;> simp [wp_norm, h]
  · simp only [wp_norm, h19]; apply BitVec.eq_of_toNat_eq; simp; omega
  · simp only [wp_norm, h29]; apply BitVec.eq_of_toNat_eq; simp; omega
  · simp only [wp_norm, h25]; apply BitVec.eq_of_toNat_eq; simp; omega
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 32000000 in
/-- `0x22d46c` (odd index): `thash_pair` over the path block then the node, then the gather. -/
theorem xodd (hpair : subroutine_ok Harness.Text.textProg 0x227098#64 ThashPair32.thashPair32Spec)
    (s : State) (seedp q : BitVec 64) (seed node auth : List (BitVec 8))
    (hseed : seed.length = 32) (hnode : node.length = 32) (hauth : auth.length = 32)
    (layer w2 w3 : BitVec 32) (tree : BitVec 64) (j ti hp : Nat)
    (hj : 32 * j + 32 < 2 ^ 32) (hhp : 32 * hp < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d46c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 624#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 416#64)
    (hq : s.readReg64 (.gpr 28#5) + s.readReg64 (.gpr 19#5) = q)
    (h26 : s.readReg64 (.gpr 26#5) = seedp)
    (h19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (32 * j))
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (j + 1))
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (ti / 2))
    (h21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (32 * hp))
    (h24 : s.readReg64 (.gpr 24#5) = s.sp + 624#64)
    (hnext : ∀ s' : State, s'.pc = (if j + 1 = hp then 0x22d5f8#64 else 0x22d5b4#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (32 * (j + 1)) →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (j + 1 + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegsV [20#5, 21#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 624#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ auth ++ node) 32) ∗
         ((s.sp + 352#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ auth ++ node) 32) ∗
         (seedp ↦ₛ seed) ∗ At (s.sp + 416#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
         rc ∗ stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 624#64) 32 ∗ (seedp ↦ₛ seed) ∗ At (s.sp + 416#64) layer tree 2#32 0#32 w2 w3 ∗
       ((s.sp + 352#64) ↦ₛ node) ∗ (q ↦ₛ auth) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F) post := by
  have hcode := xpk32_hasCode
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (Xmss32.call_pair32 hpair _ (s.sp + 624#64) seedp (s.sp + 416#64) q (s.sp + 352#64)
    seed hseed layer tree 2#32 0#32 w2 w3 auth node hauth hnode s.sp F 0x22d47c#64 target post
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm, h26]) (by simp [wp_norm, hx2])
    (by simp [wp_norm, ← hq, h19]) (by simp [wp_norm, ← hq, h19]) ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  have hout : (Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ auth ++ node) 32).length = 32 := by
    simp [Spec.shake256_length]
  rw [← hspf]
  refine sepWP_of_pre_eq ?_ (xtail sf _ node hout hnode j ti hp hj hhp hti
    ((seedp ↦ₛ seed) ∗ At (sf.sp + 416#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
      rc ∗ stackFrameAt sf.sp 1024 ∗ F)
    target post hpcf hrunf half (by rw [c19, h19]) (by rw [cfp, h29]) (by rw [c25, h25])
    (by rw [c21, h21]) (by rw [c24, h24, hspf]) ?_)
  · ac_rfl
  intro s' hpc' hrun' hal' hsp' e19 e29 e23 hk'
  rw [hspf] at *
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hspf) e19 e29 e23 ?_)
  · ac_rfl
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp)] <;>
      simp [wp_norm, c20, c21, c22, c24, c25, c26, c27, c28]
  · rw [hk'.2.2]; simp [wp_norm, cv]

set_option maxHeartbeats 32000000 in
/-- `0x22d5ec` (even index): `thash_pair` over the node then the path block, then the gather. -/
theorem xeven (hpair : subroutine_ok Harness.Text.textProg 0x227098#64 ThashPair32.thashPair32Spec)
    (s : State) (seedp q : BitVec 64) (seed node auth : List (BitVec 8))
    (hseed : seed.length = 32) (hnode : node.length = 32) (hauth : auth.length = 32)
    (layer w2 w3 : BitVec 32) (tree : BitVec 64) (j ti hp : Nat)
    (hj : 32 * j + 32 < 2 ^ 32) (hhp : 32 * hp < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d5ec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 624#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 416#64)
    (hq : s.readReg64 (.gpr 28#5) + s.readReg64 (.gpr 19#5) = q)
    (h26 : s.readReg64 (.gpr 26#5) = seedp)
    (h19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (32 * j))
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (j + 1))
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (ti / 2))
    (h21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (32 * hp))
    (h24 : s.readReg64 (.gpr 24#5) = s.sp + 624#64)
    (hnext : ∀ s' : State, s'.pc = (if j + 1 = hp then 0x22d5f8#64 else 0x22d5b4#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (32 * (j + 1)) →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (j + 1 + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegsV [20#5, 21#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 624#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ node ++ auth) 32) ∗
         ((s.sp + 352#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ node ++ auth) 32) ∗
         (seedp ↦ₛ seed) ∗ At (s.sp + 416#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
         rc ∗ stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 624#64) 32 ∗ (seedp ↦ₛ seed) ∗ At (s.sp + 416#64) layer tree 2#32 0#32 w2 w3 ∗
       ((s.sp + 352#64) ↦ₛ node) ∗ (q ↦ₛ auth) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F) post := by
  have hcode := xpk32_hasCode
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (Xmss32.call_pair32 hpair _ (s.sp + 624#64) seedp (s.sp + 416#64) (s.sp + 352#64) q
    seed hseed layer tree 2#32 0#32 w2 w3 node auth hnode hauth s.sp F 0x22d47c#64 target post
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm, h26]) (by simp [wp_norm, hx2])
    (by simp [wp_norm, ← hq, h19]) (by simp [wp_norm, ← hq, h19]) ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  have hout : (Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ node ++ auth) 32).length = 32 := by
    simp [Spec.shake256_length]
  rw [← hspf]
  refine sepWP_of_pre_eq ?_ (xtail sf _ node hout hnode j ti hp hj hhp hti
    ((seedp ↦ₛ seed) ∗ At (sf.sp + 416#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
      rc ∗ stackFrameAt sf.sp 1024 ∗ F)
    target post hpcf hrunf half (by rw [c19, h19]) (by rw [cfp, h29]) (by rw [c25, h25])
    (by rw [c21, h21]) (by rw [c24, h24, hspf]) ?_)
  · ac_rfl
  intro s' hpc' hrun' hal' hsp' e19 e29 e23 hk'
  rw [hspf] at *
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hspf) e19 e29 e23 ?_)
  · ac_rfl
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp)] <;>
      simp [wp_norm, c20, c21, c22, c24, c25, c26, c27, c28]
  · rw [hk'.2.2]; simp [wp_norm, cv]

/-- The climb loop's memory with node `node`. -/
abbrev InvX (sp seedp sigp : BitVec 64) (seed sig : List (BitVec 8)) (layer : BitVec 32)
    (tree : BitVec 64) (node : List (BitVec 8)) (F : SepProp) : SepProp :=
  ((sp + 80#64) ↦₆₄ tree) ∗ ((sp + 76#64) ↦₃₂ layer) ∗ memRegion (sp + 416#64) 28 ∗
  memRegion (sp + 624#64) 32 ∗ ((sp + 352#64) ↦ₛ node) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗
  Tables ∗ rc ∗ stackFrameAt sp 1024 ∗ F

/-- The climb loop's fixed registers. -/
structure RegsX (s : State) (sp seedp sigp : BitVec 64) (B hp : Nat) : Prop where
  r20 : s.readReg64 (.gpr 20#5) = 2#64
  r21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (32 * hp)
  r22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 B
  r24 : s.readReg64 (.gpr 24#5) = sp + 624#64
  r26 : s.readReg64 (.gpr 26#5) = seedp
  r27 : s.readReg64 (.gpr 27#5) = 0#64
  r28 : s.readReg64 (.gpr 28#5) = sigp + 2144#64

theorem RegsX.of_keep {s s' : State} {sp seedp sigp : BitVec 64} {B hp : Nat}
    (h : RegsX s sp seedp sigp B hp)
    (hk : ∀ r ∈ [20#5, 21#5, 22#5, 24#5, 26#5, 27#5, 28#5],
      s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) : RegsX s' sp seedp sigp B hp where
  r20 := by rw [hk _ (by decide), h.r20]
  r21 := by rw [hk _ (by decide), h.r21]
  r22 := by rw [hk _ (by decide), h.r22]
  r24 := by rw [hk _ (by decide), h.r24]
  r26 := by rw [hk _ (by decide), h.r26]
  r27 := by rw [hk _ (by decide), h.r27]
  r28 := by rw [hk _ (by decide), h.r28]

theorem qaddr (sigp : BitVec 64) (j : Nat) (h : 2144 + 32 * j < 2 ^ 64) :
    sigp + 2144#64 + BitVec.ofNat 64 (32 * j) = sigp + BitVec.ofNat 64 (2144 + 32 * j) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp <;> omega

theorem sub_X (rs : List (BitVec 5)) (hrs : rs = [20#5, 21#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5]) :
    ∀ r ∈ [20#5, 21#5, 22#5, 24#5, 26#5, 27#5, 28#5], r ∈ rs := by
  subst hrs; intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with h | h | h | h | h | h | h <;> simp [h]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- One climb level at height `j`, `0x22d5b4` back to itself (or out to `0x22d5f8`). -/
theorem xstep (hpair : subroutine_ok Harness.Text.textProg 0x227098#64 ThashPair32.thashPair32Spec)
    (s : State) (seedp sigp : BitVec 64) (seed sig node : List (BitVec 8))
    (hseed : seed.length = 32) (hnode : node.length = 32) (layer : BitVec 32) (tree : BitVec 64)
    (j ti B hp : Nat) (hjhp : j < hp) (hsig : 2144 + 32 * hp ≤ sig.length)
    (hsl : sig.length < 2 ^ 32) (hB : 32 * hp ≤ B) (hB2 : B < 2 ^ 64) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d5b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hR : RegsX s s.sp seedp sigp B hp)
    (h19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (32 * j))
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (j + 1))
    (h23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ti)
    (hnext : ∀ s' : State, s'.pc = (if j + 1 = hp then 0x22d5f8#64 else 0x22d5b4#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp → RegsX s' s.sp seedp sigp B hp →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (32 * (j + 1)) →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (j + 1 + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (ti / 2) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvX s.sp seedp sigp seed sig layer tree
          (Fpk32.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32))
          F) post) :
    SepWP Harness.Text.textProg target s (InvX s.sp seedp sigp seed sig layer tree node F) post := by
  have hoff : 2144 + 32 * j + 32 ≤ sig.length := by omega
  have hauth : (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32).length = 32 :=
    ProofLib.ByteSlice.slice_length sig _ 32 hoff
  have hq : s.readReg64 (.gpr 28#5) + s.readReg64 (.gpr 19#5) =
      sigp + BitVec.ofNat 64 (2144 + 32 * j) := by
    rw [hR.r28, h19, qaddr sigp j (by omega)]
  unfold InvX
  rw [pointsToBytes_focus sigp sig (2144 + 32 * j) 32 hoff]
  wp_reframe [memRegion (s.sp + 416#64) 28]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  refine sepWP_of_pre_eq ?_ (xhead s layer tree o0 o1 o2 o3 o4 o5 j ti B (by omega) hB2 (by omega) hti
    (memRegion (s.sp + 624#64) 32 ∗ ((s.sp + 352#64) ↦ₛ node) ∗
     ((sigp + BitVec.ofNat 64 (2144 + 32 * j)) ↦ₛ ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32) ∗
     (sigp ↦ₛ sig.take (2144 + 32 * j)) ∗
     ((sigp + BitVec.ofNat 64 (2144 + 32 * j + 32)) ↦ₛ sig.drop (2144 + 32 * j + 32)) ∗
     (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F)
    target post hpc hrun hal h19 hR.r22 h23 h29 hR.r20 hR.r27 ?_)
  · simp only [Tables]; ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hx0 hx2 hx25 hk1
  have k19 := hk1.1 19#5 (by decide)
  have k21 := hk1.1 21#5 (by decide)
  have k24 := hk1.1 24#5 (by decide)
  have k26 := hk1.1 26#5 (by decide)
  have k28 := hk1.1 28#5 (by decide)
  have hR1 : RegsX s1 s.sp seedp sigp B hp := hR.of_keep fun r hr => hk1.1 r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h | h | h | h | h <;> simp [h])
  have hq1 : s1.readReg64 (.gpr 28#5) + s1.readReg64 (.gpr 19#5) =
      sigp + BitVec.ofNat 64 (2144 + 32 * j) := by rw [k28, k19, hq]
  rw [← hsp1]
  have fin : ∀ (va vb : List (BitVec 8)), (va ++ vb) =
      (if ti % 2 = 1 then ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32 ++ node
       else node ++ ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32) →
      ∀ s' : State, s'.pc = (if j + 1 = hp then 0x22d5f8#64 else 0x22d5b4#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s1.sp →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (32 * (j + 1)) →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (j + 1 + 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegsV [20#5, 21#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5] s1 s' →
      SepWP Harness.Text.textProg target s'
        (((s1.sp + 624#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32
            (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))).bytes ++ va ++ vb) 32) ∗
         ((s1.sp + 352#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32
            (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))).bytes ++ va ++ vb) 32) ∗
         (seedp ↦ₛ seed) ∗
         At (s1.sp + 416#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗
         ((sigp + BitVec.ofNat 64 (2144 + 32 * j)) ↦ₛ ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32) ∗
         Tables ∗ rc ∗ stackFrameAt s1.sp 1024 ∗
         (((s1.sp + 80#64) ↦₆₄ tree) ∗ ((s1.sp + 76#64) ↦₃₂ layer) ∗ (sigp ↦ₛ sig.take (2144 + 32 * j)) ∗
          ((sigp + BitVec.ofNat 64 (2144 + 32 * j + 32)) ↦ₛ sig.drop (2144 + 32 * j + 32)) ∗ F)) post := by
    intro va vb hvv s' hpc' hrun' hal' hsp' e19 e29 e23 hk'
    have hup : Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1))
        (BitVec.ofNat 32 (ti / 2))).bytes ++ va ++ vb) 32 =
        Fpk32.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32) := by
      rw [Fpk32.up, List.append_assoc _ va vb, hvv]
    have hul := Fpk32.up_length seed layer tree 2#32 0#32 j ti node
      (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32)
    rw [hup]
    wp_reframe [(s1.sp + 624#64) ↦ₛ Fpk32.up seed layer tree 2#32 0#32 j ti node
      (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32)]
    refine atom_weaken (pointsToBytes_entails_memRegion_of_length hul) ?_
    wp_reframe [At (s1.sp + 416#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))]
    refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hsp1)
      (hR1.of_keep fun r hr => hk'.1 r (sub_X _ rfl r hr)) e19 e29 e23 (hk'.2.2.trans hk1.2.2))
    unfold InvX
    rw [hsp1, pointsToBytes_focus sigp sig (2144 + 32 * j) 32 hoff]
    simp only [Tables]; ac_rfl
  by_cases hodd : ti % 2 = 1
  · simp only [hodd, ite_true] at hpc1
    refine sepWP_of_pre_eq ?_ (xodd hpair s1 seedp (sigp + BitVec.ofNat 64 (2144 + 32 * j)) seed node
      (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32) hseed hnode hauth layer
      (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) tree j ti hp (by omega) (by omega) hti
      (((s1.sp + 80#64) ↦₆₄ tree) ∗ ((s1.sp + 76#64) ↦₃₂ layer) ∗ (sigp ↦ₛ sig.take (2144 + 32 * j)) ∗
       ((sigp + BitVec.ofNat 64 (2144 + 32 * j + 32)) ↦ₛ sig.drop (2144 + 32 * j + 32)) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [hx0, hsp1]) (by rw [hx2, hsp1]) hq1 (by rw [k26, hR.r26])
      (by rw [k19, h19]) (by rw [hk1.2.1, h29]) hx25 (by rw [k21, hR.r21]) (by rw [k24, hR.r24, hsp1])
      (fin _ _ (by simp [hodd])))
    rw [hsp1]; ac_rfl
  · simp only [hodd, ite_false] at hpc1
    refine sepWP_of_pre_eq ?_ (xeven hpair s1 seedp (sigp + BitVec.ofNat 64 (2144 + 32 * j)) seed node
      (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32) hseed hnode hauth layer
      (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) tree j ti hp (by omega) (by omega) hti
      (((s1.sp + 80#64) ↦₆₄ tree) ∗ ((s1.sp + 76#64) ↦₃₂ layer) ∗ (sigp ↦ₛ sig.take (2144 + 32 * j)) ∗
       ((sigp + BitVec.ofNat 64 (2144 + 32 * j + 32)) ↦ₛ sig.drop (2144 + 32 * j + 32)) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [hx0, hsp1]) (by rw [hx2, hsp1]) hq1 (by rw [k26, hR.r26])
      (by rw [k19, h19]) (by rw [hk1.2.1, h29]) hx25 (by rw [k21, hR.r21]) (by rw [k24, hR.r24, hsp1])
      (fin _ _ (by simp [hodd])))
    rw [hsp1]; ac_rfl

/-- The climb loop over the levels `j … hp - 1`. -/
theorem xloop (hpair : subroutine_ok Harness.Text.textProg 0x227098#64 ThashPair32.thashPair32Spec)
    (seedp sigp : BitVec 64) (seed sig : List (BitVec 8)) (hseed : seed.length = 32)
    (layer : BitVec 32) (tree : BitVec 64) (B hp : Nat) (hsig : 2144 + 32 * hp ≤ sig.length)
    (hsl : sig.length < 2 ^ 32) (hB : 32 * hp ≤ B) (hB2 : B < 2 ^ 64) (n : Nat) :
    ∀ (s : State) (j : Nat) (node : List (BitVec 8)) (ti : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    j + n + 1 = hp → node.length = 32 → ti < 2 ^ 32 →
    s.pc = 0x22d5b4#64 → s.status = .Running → s.spAligned = true →
    RegsX s s.sp seedp sigp B hp →
    s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (32 * j) →
    s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (j + 1) →
    s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ti →
    (∀ s' : State, s'.pc = 0x22d5f8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → RegsX s' s.sp seedp sigp B hp → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvX s.sp seedp sigp seed sig layer tree
          (Fpk32.climbR seed layer tree 2#32 0#32 sig 2144 j (n + 1) node ti).1 F) post) →
    SepWP Harness.Text.textProg target s (InvX s.sp seedp sigp seed sig layer tree node F) post := by
  induction n with
  | zero =>
    intro s j node ti F target post hjn hnode hti hpc hrun hal hR h19 h29 h23 hnext
    refine xstep hpair s seedp sigp seed sig node hseed hnode layer tree j ti B hp (by omega) hsig hsl
      hB hB2 hti F target post hpc hrun hal hR h19 h29 h23 ?_
    intro s' hpc' hrun' hal' hsp' hR' _ _ _ hv'
    rw [if_pos (by omega)] at hpc'
    have := hnext s' hpc' hrun' hal' hsp' hR' hv'
    rwa [Fpk32.climbR_succ] at this
  | succ n ih =>
    intro s j node ti F target post hjn hnode hti hpc hrun hal hR h19 h29 h23 hnext
    refine xstep hpair s seedp sigp seed sig node hseed hnode layer tree j ti B hp (by omega) hsig hsl
      hB hB2 hti F target post hpc hrun hal hR h19 h29 h23 ?_
    intro s' hpc' hrun' hal' hsp' hR' e19 e29 e23 hv'
    rw [if_neg (by omega)] at hpc'
    have hup := Fpk32.up_length seed layer tree 2#32 0#32 j ti node
      (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32)
    rw [← hsp'] at hR'
    have := ih s' (j + 1) _ (ti / 2) F target post (by omega) hup (by omega) hpc' hrun' hal' hR'
      e19 e29 e23 (fun s2 h1 h2 h3 h4 h5 h6 => by
        have := hnext s2 h1 h2 h3 (h4.trans hsp') (by rw [← hsp']; exact h5) (h6.trans hv')
        rw [Fpk32.climbR_succ] at this
        rw [hsp']; exact this)
    rwa [hsp'] at this

theorem mask32 (x : BitVec 64) : x &&& 18446744073709551584#64 = (x >>> 5) <<< 5 := by
  have hc : (18446744073709551584#64) = (BitVec.allOnes 64) <<< 5 := by decide
  rw [hc]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes]
  by_cases h5 : i < 5
  · simp [h5]
  · rw [show 5 + (i - 5) = i by omega] at *
    simp [h5, hi, show i - 5 < 64 by omega]

theorem mask32_ofNat (x : Nat) (h : x < 2 ^ 64) :
    (BitVec.ofNat 64 x &&& 18446744073709551584#64) = BitVec.ofNat 64 (x / 32 * 32) := by
  rw [mask32]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem and32 (hp : Nat) (h : hp < 2 ^ 27) :
    (BitVec.ofNat 64 hp &&& 4294967295#64) <<< 5 = BitVec.ofNat 64 (32 * hp) := by
  have : BitVec.ofNat 64 hp &&& 4294967295#64 = BitVec.ofNat 64 hp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (4294967295#64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [this]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

/-- The path bound the code checks: the bytes after the WOTS+ signature, whole blocks. -/
abbrev bnd (siglen : Nat) : Nat := ((if 2175 < siglen then siglen else 2175) - 2144) / 32 * 32

theorem bnd_eq (siglen : Nat) (hsl : siglen < 2 ^ 32) :
    ((if (2175#64).ult (BitVec.ofNat 64 siglen) = true then BitVec.ofNat 64 siglen else 2175#64) -
      2144#64 &&& 18446744073709551584#64) = BitVec.ofNat 64 (bnd siglen) := by
  have hult : (2175#64).ult (BitVec.ofNat 64 siglen) = decide (2175 < siglen) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]; congr 1; simp; omega
  rw [hult]
  by_cases h : 2175 < siglen
  · simp only [h, decide_true, ite_true]
    rw [show BitVec.ofNat 64 siglen - 2144#64 = BitVec.ofNat 64 (siglen - 2144) from by
      apply BitVec.eq_of_toNat_eq; simp; omega, mask32_ofNat _ (by omega)]
    simp only [bnd, h, ite_true]
  · simp only [h, decide_false, ite_false, Bool.false_eq_true]
    rw [show (2175#64 : BitVec 64) - 2144#64 = BitVec.ofNat 64 (2175 - 2144) from by decide,
      mask32_ofNat _ (by omega)]
    simp only [bnd, h, ite_false]

theorem bnd_ge (siglen hp : Nat) (h : 2144 + 32 * hp ≤ siglen) : 32 * hp ≤ bnd siglen := by
  simp only [bnd]; split <;> omega

set_option maxHeartbeats 32000000 in
/-- `0x22d424`: the height check, then the climb's registers — the level count `32 h'`, the path
bound, `TREE` and key pair 0 (from the `.rodata` word), height 1, the pair's output `sp + 624`, and
the path pointer `sig + 2144`. -/
theorem xinit (s : State) (sigp : BitVec 64) (siglen hp : Nat) (hsl : siglen < 2 ^ 32)
    (hhp0 : 0 < hp) (hhp : hp < 2 ^ 27)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d424#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22d5b4#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 20#5) = 2#64 →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (32 * hp) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (bnd siglen) →
      s'.readReg64 (.gpr 24#5) = s.sp + 624#64 →
      s'.readReg64 (.gpr 27#5) = 0#64 → s'.readReg64 (.gpr 28#5) = sigp + 2144#64 →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (32 * 0) →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (0 + 1) →
      KeepRegsV [23#5, 26#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
         ((s.sp + 64#64) ↦₆₄ sigp) ∗ TreeTyp ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
       ((s.sp + 64#64) ↦₆₄ sigp) ∗ TreeTyp ∗ F) post := by
  have hcode := xpk32_hasCode
  have hz : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 hp)) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  simp only [TreeTyp] at hnext ⊢
  wp_sym_steps 18
  rw [and32 hp hhp, bnd_eq siglen hsl]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

end Harness.Shake.Xpk32

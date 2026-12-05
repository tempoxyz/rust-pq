/-
`xmss_node::<24>`'s leaf: the WOTS+ chains. `fchain` runs the chain loop (`j = 0 … 14`) on the
value at `sp + 240`; `cprf` starts a chain, `cpk` absorbs its end into the public-key sponge at
`sp + 32`, `cbody` is one chain and `cloop` all 51.
-/
import Harness.Shake.Xmss24Chain
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start24
open Harness.Shake.Xmss16 (merge32 merge32R Cells cells_at mem28 at_mem sepWP_mem28 atom_weaken
  beq_succ succ_ofNat)

namespace Harness.Shake.Xmss24

arm64_proof_prelude

/-- `F` on the chain value, with the address the chain step writes. -/
abbrev Fh (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i c j : BitVec 32)
    (m : List (BitVec 8)) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree 0#32 i c j).bytes ++ m) 24

/-- `n` chain hashes from hash index `j`. -/
def chainH (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i c : BitVec 32) :
    Nat → Nat → List (BitVec 8) → List (BitVec 8)
  | _, 0, m => m
  | j, n + 1, m => chainH seed layer tree i c (j + 1) n (Fh seed layer tree i c (BitVec.ofNat 32 j) m)

theorem chainH_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (i c : BitVec 32) (n : Nat) : ∀ (j : Nat) (m : List (BitVec 8)), m.length = 24 →
    (chainH seed layer tree i c j n m).length = 24 := by
  induction n with
  | zero => intro j m hm; exact hm
  | succ n ih => intro j m _; exact ih _ _ (by simp [Fh])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem fchain (hmc : MemcpyOk) (hs24 : subroutine_ok Harness.Text.textProg 0x22650c#64 start24Spec)
    (seed : List (BitVec 8)) (hseed : seed.length = 24)
    (layer : BitVec 32) (tree : BitVec 64) (i c : BitVec 32) (n : Nat) :
    ∀ (s : State) (m : List (BitVec 8)) (j : Nat)
    (al : BitVec 32) (at' : BitVec 64) (ty ak aw2 aw3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    m.length = 24 → j + n + 1 = 15 →
    s.pc = 0x226264#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 19#5) = s.sp + 296#64 → s.readReg64 (.gpr 24#5) = s.sp + 712#64 →
    s.readReg64 (.gpr 26#5) = s.sp + 504#64 → s.readReg64 (.gpr 29#5) = s.sp + 240#64 →
    (s.readReg64 (.gpr 22#5)).truncate 32 = layer → s.readReg64 (.gpr 23#5) = tree →
    (s.readReg64 (.gpr 21#5)).truncate 32 = i → (s.readReg64 (.gpr 27#5)).truncate 32 = c →
    s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 j →
    (∀ s' : State, s'.pc = 0x2263ac#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      (s'.readReg64 (.gpr 21#5)).truncate 32 = i → (s'.readReg64 (.gpr 22#5)).truncate 32 = layer →
      s'.readReg64 (.gpr 23#5) = tree → KeepRegs [19#5, 20#5, 24#5, 26#5, 27#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 240#64) ↦ₛ chainH seed layer tree i c j (n + 1) m) ∗
         At (s.sp + 264#64) layer tree 0#32 i c 14#32 ∗ memRegion (s.sp + 296#64) 208 ∗
         memRegion (s.sp + 504#64) 208 ∗ memRegion (s.sp + 712#64) 24 ∗
         (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 240#64) ↦ₛ m) ∗ At (s.sp + 264#64) al at' ty ak aw2 aw3 ∗
       memRegion (s.sp + 296#64) 208 ∗ memRegion (s.sp + 504#64) 208 ∗ memRegion (s.sp + 712#64) 24 ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F)
      post := by
  induction n with
  | zero =>
    intro s m j al at' ty ak aw2 aw3 F target post hm hjn hpc hrun hal h19 h24 h26 h29 hl ht hi hc hj
      hnext
    have hj14 : j = 14 := by omega
    subst hj14
    refine fstep hmc hs24 s seed m hseed hm layer tree i c 14#32 al at' ty ak aw2 aw3 F target post
      hpc hrun hal h19 h24 h26 h29 hl ht hi hc (by rw [hj]; decide) ?_
    intro s' hpc' hrun' hal' hsp' _ h21' h22' h23' hk'
    exact hnext s' (by rw [hpc']; decide) hrun' hal' hsp' h21' h22' h23' hk'
  | succ n ih =>
    intro s m j al at' ty ak aw2 aw3 F target post hm hjn hpc hrun hal h19 h24 h26 h29 hl ht hi hc hj
      hnext
    have hj' : (s.readReg64 (.gpr 28#5)).truncate 32 = BitVec.ofNat 32 j := by
      rw [hj]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    refine fstep hmc hs24 s seed m hseed hm layer tree i c (BitVec.ofNat 32 j) al at' ty ak aw2 aw3
      F target post hpc hrun hal h19 h24 h26 h29 hl ht hi hc hj' ?_
    intro s' hpc' hrun' hal' hsp' hx28' h21' h22' h23' hk'
    have hne : ¬ (BitVec.ofNat 32 j + 1#32 = 15#32) := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hne, ite_false] at hpc'
    have r : ∀ r ∈ [19#5, 20#5, 24#5, 26#5, 27#5], s'.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
      hk'.1
    have e19 := r 19#5 (by decide)
    have e20 := r 20#5 (by decide)
    have e24 := r 24#5 (by decide)
    have e26 := r 26#5 (by decide)
    have e27 := r 27#5 (by decide)
    have efp := hk'.2.1
    rw [← hsp', ← e20]
    refine ih s' (Fh seed layer tree i c (BitVec.ofNat 32 j) m) (j + 1) layer tree 0#32 i c
      (BitVec.ofNat 32 j) F target post (by simp) (by omega) hpc' hrun' hal'
      (by rw [e19, h19, hsp']) (by rw [e24, h24, hsp']) (by rw [e26, h26, hsp'])
      (by rw [efp, h29, hsp']) h22' h23' h21' (by rw [e27, hc])
      (by rw [hx28']; apply BitVec.eq_of_toNat_eq; simp; omega) ?_
    intro s2 hpc2 hrun2 hal2 hsp2 h212 h222 h232 hk2
    have := hnext s2 hpc2 hrun2 hal2 (hsp2.trans hsp') h212 h222 h232 (hk'.trans hk2)
    rw [hsp2, hsp', e20] at *
    exact this

/-! ## The PRF call -/

theorem call_thash24 (h : subroutine_ok Harness.Text.textProg 0x226720#64 Thash24.thash24Spec)
    (s : State) (out src a vp : BitVec 64) (seed : List (BitVec 8)) (hseed : seed.length = 24)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (v : List (BitVec 8))
    (hv : v.length = 24)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x226720#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = src) (hx2 : s.readReg64 (.gpr 2#5) = a)
    (hx3 : s.readReg64 (.gpr 3#5) = vp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ v) 24) ∗
         (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 24 ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗
        rc ∗ stackFrameAt s.sp 1008 ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, src, a, vp, seed, layer, tree, typ, kp, w2, w3, v)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Thash24.thash24Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hseed, hv⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [Thash24.thash24Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Thash24.thash24Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [Thash24.thash24Spec, sepConj_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `sk = PRF(PK.seed, SK.seed, ADRS)` for chain `c` into `sp + 240` (the address at `sp + 504`),
then `j = 0`. -/
theorem cprf (h : subroutine_ok Harness.Text.textProg 0x226720#64 Thash24.thash24Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32) (c : Nat) (hc : c < 51)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x226200#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hl : (s.readReg64 (.gpr 22#5)).truncate 32 = layer) (ht : s.readReg64 (.gpr 23#5) = tree)
    (hi : (s.readReg64 (.gpr 21#5)).truncate 32 = i) (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 c)
    (hnext : ∀ s' : State, s'.pc = 0x226264#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 28#5) = 0#64 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 240#64) ↦ₛ
            Spec.shake256 (seed ++ (toSpec layer tree 5#32 i (BitVec.ofNat 32 c) 0#32).bytes ++ sk) 24) ∗
         At (s.sp + 504#64) layer tree 5#32 i (BitVec.ofNat 32 c) 0#32 ∗
         (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ (s.readReg64 (.gpr 3#5) ↦ₛ sk) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 240#64) 24 ∗ Cells (s.sp + 504#64) o0 o1 o2 o3 o4 o5 ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ (s.readReg64 (.gpr 3#5) ↦ₛ sk) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 1008 ∗ F) post := by
  have hcode := xmss24_hasCode
  simp only [Cells]
  wp_sym_steps 11
  have hC : (BitVec.ofNat 64 c).truncate 32 = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [hC, show s.sp + 504#64 + 12#64 = s.sp + 504#64 + 8#64 + 4#64 from by bv_omega, merge32R]
  refine sepWP_of_pre_eq ?_ (call_thash24 h _ (s.sp + 240#64) (s.readReg64 (.gpr 20#5))
    (s.sp + 504#64) (s.readReg64 (.gpr 3#5)) seed hseed layer tree 5#32 i (BitVec.ofNat 32 c) 0#32
    sk hsk F 0x22622c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [wp_norm]
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ⟨fun r hr => ?_, ?_, ?_⟩)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm, hpcf]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  · simp [wp_norm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm, *]
  · simp [wp_norm, cfp]
  · simp [wp_norm, cv]

/-! ## Into the public-key sponge -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The chain's end, copied to `sp + 504`, absorbed into the public-key sponge at `sp + 32`. -/
theorem cpk (s : State) (v : List (BitVec 8)) (hv : v.length = 24) (A : Sponge.Lanes)
    (hA : A.length = 25) (k : Nat) (hk : k < 136) (d0 d1 d2 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2263ac#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h26 : s.readReg64 (.gpr 26#5) = s.sp + 504#64)
    (hnext : ∀ s' : State, s'.pc = 0x2261f0#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 26#5) = s.sp + 504#64 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 32#64) ↦₆₄* (Sponge.absorbL (A, k) v).1) ∗
         ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 (Sponge.absorbL (A, k) v).2) ∗
         ((s.sp + 240#64) ↦ₛ v) ∗ ((s.sp + 504#64) ↦ₛ v) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄* A) ∗ ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((s.sp + 240#64) ↦ₛ v) ∗ ((s.sp + 504#64) ↦₆₄ d0) ∗ ((s.sp + 512#64) ↦₆₄ d1) ∗
       ((s.sp + 520#64) ↦₆₄ d2) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  obtain ⟨z0, z1, z2, hz, hzm⟩ := exists_unpack64_of_length_24 hv
  rw [hzm]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hcode := xmss24_hasCode
  wp_sym_steps 8
  refine sepWP_of_pre_eq ?_ (pkl_loop v hv 23 _ (s.sp + 32#64) (s.sp + 504#64) A k 0
    (((s.sp + 240#64) ↦ₛ v) ∗ F) target post hA hk rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_pkl, wp_norm]
    rw [hzm, hzm]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, h26]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hx8f hx26f hx25f hkf
  simp only [wp_norm, List.drop_zero] at hspf hx26f hx25f
  obtain ⟨hr, hfp, hv'⟩ := hkf
  refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half hspf (by rw [hx26f]) ⟨fun r hr' => ?_, ?_, ?_⟩)
  · simp only [Inv_pkl, List.drop_zero, hspf]; ac_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with h | h | h | h | h | h | h <;> subst h <;>
      (rw [hr _ (by decide)]; simp [wp_norm])
  · rw [hfp]; simp [wp_norm]
  · rw [hv']; simp [wp_norm]

end Harness.Shake.Xmss24

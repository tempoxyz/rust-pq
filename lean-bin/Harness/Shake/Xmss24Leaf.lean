/-
`xmss_node::<24>`'s leaf (`z = 0`): `wots_pk_gen` inlined, from `0x22619c` to the epilogue.
-/
import Harness.Shake.Xmss24Wots
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start24
open Harness.Shake.Xmss16 (merge32 merge32R Cells cells_at mem28 at_mem sepWP_mem28 atom_weaken
  beq_succ succ_ofNat)

namespace Harness.Shake.Xmss24

arm64_proof_prelude

/-- The WOTS+ public key the leaf computes: `T_len` of the 51 chain ends. -/
abbrev wotsH (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32) :
    List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree 1#32 i 0#32 0#32).bytes ++ tmpL seed sk layer tree i 51) 24

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The leaf's setup: `start::<24>` of the public-key sponge at `sp + 32` with
`ADRS = (layer, tree, WOTS_PK, i, 0, 0)` at `sp + 504`, `out` and `SK.seed` saved, and the chain
registers set. -/
theorem lset (hs24 : subroutine_ok Harness.Text.textProg 0x22650c#64 start24Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 24)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32) (u0 u1 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22619c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x226200#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      RegsC s' (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 25#5))
        ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5))
        ((s.readReg64 (.gpr 21#5)).truncate 32) →
      s'.readReg64 (.gpr 27#5) = 0#64 → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 32#64) ↦₆₄* (result seed ((s.readReg64 (.gpr 22#5)).truncate 32)
            (s.readReg64 (.gpr 23#5)) 1#32 ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32).1) ∗
         ((s.sp + 32#64 + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed
            ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) 1#32
            ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32).2) ∗
         At (s.sp + 504#64) ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) 1#32
           ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32 ∗
         ((s.sp + 16#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗ ((s.sp + 24#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
         (s.readReg64 (.gpr 28#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 32#64) 208 ∗ Cells (s.sp + 504#64) o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 16#64) ↦₆₄ u0) ∗ ((s.sp + 24#64) ↦₆₄ u1) ∗
       (s.readReg64 (.gpr 28#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := xmss24_hasCode
  simp only [Cells]
  wp_sym_steps 13
  rw [show s.sp + 504#64 + 12#64 = s.sp + 504#64 + 8#64 + 4#64 from by bv_omega, merge32R]
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash24.call_start hs24 _ (s.sp + 32#64)
    (s.readReg64 (.gpr 28#5)) (s.sp + 504#64) seed hseed
    ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) 1#32
    ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32
    (((s.sp + 16#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗ ((s.sp + 24#64) ↦₆₄ u1) ∗ F)
    0x2261d0#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [wp_norm]
  rw [← hspf]
  wp_sym_steps 8
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hspf]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  · constructor <;> simp [wp_norm, hspf, *]
  · simp [wp_norm]
  · simp [wp_norm, cv]

set_option maxHeartbeats 16000000 in
/-- The inlined `finish` of the public-key sponge: copy it to `sp + 504`, zero the buffer at
`sp + 296`, pad, permute. -/
theorem lfin (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (z0 z1 z2 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x226424#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22647c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = s.sp + 504#64 →
      KeepRegs [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 504#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 704#64) ↦₆₄ pos) ∗ ((s.sp + 32#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 296#64) ↦₆₄ 0#64) ∗ ((s.sp + 304#64) ↦₆₄ 0#64) ∗ ((s.sp + 312#64) ↦₆₄ 0#64) ∗
         rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 504#64) 208 ∗ ((s.sp + 32#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 296#64) ↦₆₄ z0) ∗ ((s.sp + 304#64) ↦₆₄ z1) ∗ ((s.sp + 312#64) ↦₆₄ z2) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := xmss24_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [show memRegion (s.sp + 504#64) 208 = memRegion (s.sp + 504#64) (unpackL (A ++ [pos])).length
    by rw [hbs]]
  wp_sym_steps 5
  refine call_memcpy hmc _ (s.sp + 504#64) (s.sp + 32#64) _ (by omega) _ 0x226438#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hbs]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← sponge_bytes _ A hA pos, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  rw [← hspf] at c19 ⊢
  rw [sepConj_assoc]
  wp_sym_steps 6
  have hc : (199#64).ult pos = false := by
    unfold BitVec.ult; simp only [decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat]; omega
  simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 3
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 504#64) A (pos >>> 3) hi hsh]
  wp_sym_steps 3
  rw [words_update_idx (sf.sp + 504#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  wp_sym_steps 1
  rw [pointsToWords64_focus (sf.sp + 504#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  wp_sym_steps 3
  rw [show sf.sp + 504#64 + 128#64 = sf.sp + 504#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 504#64 + 136#64 = sf.sp + 504#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 504#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 504#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 704#64) ↦₆₄ pos) ∗ ((sf.sp + 32#64) ↦ₛ unpackL (A ++ [pos])) ∗
      ((sf.sp + 296#64) ↦₆₄ 0#64) ∗ ((sf.sp + 304#64) ↦₆₄ 0#64) ∗ ((sf.sp + 312#64) ↦₆₄ 0#64) ∗ F)
    0x22647c#64 target post ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hspf) ?_
    ⟨fun r hr => ?_, dfp.trans cfp, dv.trans cv⟩)
  · simp only [wp_norm, hspf]; ac_rfl
  · rw [d19, c19, hspf]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h
    · exact d20.trans c20
    · exact d21.trans c21
    · exact d22.trans c22
    · exact d23.trans c23
    · exact d24.trans c24
    · exact d25.trans c25
    · exact d26.trans c26
    · exact d27.trans c27
    · exact d28.trans c28

set_option maxHeartbeats 16000000 in
/-- The root's 24 bytes from the buffer at `sp + 296` to `out`. -/
theorem lepi (hmc : MemcpyOk) (s : State) (out : BitVec 64) (bs : List (BitVec 8))
    (hbs : bs.length = 24) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2264dc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx22 : s.readReg64 (.gpr 22#5) = out)
    (hnext : ∀ s' : State, s'.pc = 0x2264ec#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        ((out ↦ₛ bs) ∗ ((s.sp + 296#64) ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 24 ∗ ((s.sp + 296#64) ↦ₛ bs) ∗ F) post := by
  have hcode := xmss24_hasCode
  rw [← hbs]
  wp_sym_steps 4
  refine call_memcpy hmc _ out (s.sp + 296#64) bs (by omega) _ 0x2264ec#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm, hx22]
  · simp [wp_norm]
  · simp [wp_norm, hbs]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half hspf ⟨fun r hr => ?_, cfp, cv⟩)
  · simp only [wp_norm, hspf]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> assumption

theorem words3R (a w0 w1 w2 : BitVec 64) (R : SepProp) :
    ((a ↦ₛ (unpack64 w0 ++ unpack64 w1 ++ unpack64 w2)) ∗ R) =
      ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2) ∗ R) := by
  rw [words3]; simp only [sepConj_assoc]

theorem mem16w (x a b : BitVec 64) :
    ((x + 16#64) ↦₆₄ a) ∗ ((x + 24#64) ↦₆₄ b) ⊢ memRegion (x + 16#64) 16 := by
  rw [show x + 24#64 = x + 16#64 + 8#64 by bv_omega, ← Harness.Shake.Xmss16.words2]
  exact pointsToBytes_entails_memRegion_of_length (by simp)

theorem m296 (x : BitVec 64) :
    memRegion (x + 296#64) 208 = memRegion (x + 296#64) 24 ∗ memRegion (x + 320#64) 184 := by
  rw [show memRegion (x + 296#64) 208 = memRegion (x + 296#64) (24 + 184) from rfl,
    memRegion_split _ 24 184 (by decide), BitVec.add_assoc]; rfl

/-- The frame's pieces between `sp + 16` and `sp + 736`, coalesced. -/
theorem mem720 (sp : BitVec 64) :
    (memRegion (sp + 16#64) 16 ∗ memRegion (sp + 32#64) 208 ∗ memRegion (sp + 240#64) 24 ∗
      memRegion (sp + 264#64) 28 ∗ memRegion (sp + 292#64) 4 ∗ memRegion (sp + 296#64) 24 ∗
      memRegion (sp + 320#64) 184 ∗ memRegion (sp + 504#64) 208 ∗ memRegion (sp + 712#64) 24) =
      memRegion (sp + 16#64) 720 := by
  rw [show (720 : Nat) = 16 + (208 + (24 + (28 + (4 + (24 + (184 + (208 + 24))))))) from rfl,
    memRegion_split _ 16 _ (by decide), memRegion_split _ 208 _ (by decide),
    memRegion_split _ 24 _ (by decide), memRegion_split _ 28 _ (by decide),
    memRegion_split _ 4 _ (by decide), memRegion_split _ 24 _ (by decide),
    memRegion_split _ 184 _ (by decide), memRegion_split _ 208 24 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem leaf (hmc : MemcpyOk) (hs24 : subroutine_ok Harness.Text.textProg 0x22650c#64 start24Spec)
    (ht24 : subroutine_ok Harness.Text.textProg 0x226720#64 Thash24.thash24Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22619c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x2264ec#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((s.readReg64 (.gpr 20#5)) ↦ₛ wotsH seed sk ((s.readReg64 (.gpr 22#5)).truncate 32)
            (s.readReg64 (.gpr 23#5)) ((s.readReg64 (.gpr 21#5)).truncate 32)) ∗
         memRegion (s.sp + 16#64) 720 ∗ ((s.readReg64 (.gpr 28#5)) ↦ₛ seed) ∗ ((s.readReg64 (.gpr 25#5)) ↦ₛ sk) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.readReg64 (.gpr 20#5)) 24 ∗ memRegion (s.sp + 16#64) 720 ∗ ((s.readReg64 (.gpr 28#5)) ↦ₛ seed) ∗ ((s.readReg64 (.gpr 25#5)) ↦ₛ sk) ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F) post := by
  rw [← mem720, m504a]
  wp_reframe [memRegion (s.sp + 504#64) 28, memRegion (s.sp + 16#64) 16]
  simp only [sepConj_assoc]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  wp_reframe [memRegion (s.sp + 16#64) 16]
  refine Harness.Shake.Xmss16.sepWP_mem16 fun u0 u1 => ?_
  rw [f1008]
  refine SepWP.weaken_pre ?_ (lset hs24 s seed hseed o0 o1 o2 o3 o4 o5 u0 u1
    (memRegion (s.readReg64 (.gpr 20#5)) 24 ∗ ((s.readReg64 (.gpr 25#5)) ↦ₛ sk) ∗ stackFrameAt (s.sp - 512#64) 496 ∗
     memRegion (s.sp + 532#64) 180 ∗ memRegion (s.sp + 240#64) 24 ∗ memRegion (s.sp + 264#64) 28 ∗
     memRegion (s.sp + 292#64) 4 ∗ memRegion (s.sp + 296#64) 24 ∗ memRegion (s.sp + 320#64) 184 ∗
     memRegion (s.sp + 712#64) 24 ∗ F)
    target post hpc hrun hal ?_)
  · sep_entail
  intro s1 hpc1 hrun1 hal1 hsp1 hR1 h271 hv1
  wp_reframe [At (s.sp + 504#64) ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5))
    1#32 ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32]
  refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
  refine SepWP.weaken_pre ?_ (cloop hmc hs24 ht24 seed sk hseed hsk (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 25#5))
    ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) ((s.readReg64 (.gpr 21#5)).truncate 32) 50 s1 0
    (((s.sp + 16#64) ↦₆₄ (s.readReg64 (.gpr 20#5))) ∗ memRegion (s.readReg64 (.gpr 20#5)) 24 ∗ memRegion (s.sp + 292#64) 4 ∗ F)
    target post (by decide) hpc1 hrun1 hal1 hR1 (by rw [h271]) ?_)
  · rw [hsp1]; simp only [InvC]
    rw [f1008, show pkSt seed sk ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5))
      ((s.readReg64 (.gpr 21#5)).truncate 32) 0 = result seed ((s.readReg64 (.gpr 22#5)).truncate 32)
      (s.readReg64 (.gpr 23#5)) 1#32 ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32 from rfl, m504a, m296,
      show s.sp + 32#64 + 200#64 = s.sp + 232#64 from by rw [BitVec.add_assoc]; rfl]
    sep_entail
  intro s2 hpc2 hrun2 hal2 hsp2 hR2 hv2
  simp only [InvC]
  generalize hL : (s.readReg64 (.gpr 22#5)).truncate 32 = L at *
  generalize hI : (s.readReg64 (.gpr 21#5)).truncate 32 = I at *
  have hA51 : (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).1.length = 25 :=
    Sponge.absorbL_length _ _ (result_length _ _ _ _ _ _ _)
  have hk51 : (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).2 < 136 :=
    Sponge.absorbL_pos _ _ (Sponge.absorbL_pos _ _ (by decide))
  have hkk : (BitVec.ofNat 64 (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).2).toNat = (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hs2 : s2.sp = s.sp := by rw [hsp2, hsp1]
  rw [hsp1, m296]
  wp_reframe [memRegion (s.sp + 296#64) 24]
  refine sepWP_mem24 fun z0 z1 z2 => ?_
  refine SepWP.weaken_pre ?_ (lfin hmc s2 (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).1 hA51
    (BitVec.ofNat 64 (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).2) (by rw [hkk]; exact hk51) z0 z1 z2
    (memRegion (s.sp + 240#64) 24 ∗ memRegion (s.sp + 264#64) 28 ∗ memRegion (s.sp + 320#64) 184 ∗
     memRegion (s.sp + 712#64) 24 ∗ ((s.sp + 24#64) ↦₆₄ (s.readReg64 (.gpr 25#5))) ∗ ((s.readReg64 (.gpr 28#5)) ↦ₛ seed) ∗
     ((s.readReg64 (.gpr 25#5)) ↦ₛ sk) ∗ Tables ∗ stackFrameAt (s.sp - 176#64) 336 ∗ stackFrameAt (s.sp - 512#64) 496 ∗
     ((s.sp + 16#64) ↦₆₄ (s.readReg64 (.gpr 20#5))) ∗ memRegion (s.readReg64 (.gpr 20#5)) 24 ∗ memRegion (s.sp + 292#64) 4 ∗ F)
    target post hpc2 hrun2 hal2 ?_)
  · rw [hs2, ← sponge_bytes _ _ hA51, f1008, f512,
      show s.sp + 32#64 + 200#64 = s.sp + 232#64 from by rw [BitVec.add_assoc]; rfl]
    sep_entail
  intro s3 hpc3 hrun3 hal3 hsp3 hx193 hk3
  rw [hkk, hs2]
  have hs3 : s3.sp = s.sp := by rw [hsp3, hs2]
  have hA2 : (Ref.keccakF (Sponge.pad (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).1 (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA51])
  obtain ⟨l0, l1, l2, t, hlt⟩ : ∃ l0 l1 l2 t, Ref.keccakF (Sponge.pad (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).1 (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).2) =
      l0 :: l1 :: l2 :: t := by
    match Ref.keccakF (Sponge.pad (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).1 (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).2), hA2 with
    | l0 :: l1 :: l2 :: t, _ => exact ⟨l0, l1, l2, t, rfl⟩
  have ht22 : t.length = 22 := by rw [hlt] at hA2; simpa using hA2
  have hbytes : wotsH seed sk L (s.readReg64 (.gpr 23#5)) I = unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 := by
    rw [wotsH, Sponge.shake256_eq, Sponge.absorbL_append]
    show Sponge.finishRef (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).1 (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).2 24 = _
    unfold Sponge.finishRef
    rw [hlt]
    simp [Sponge.sqz, Sponge.byteAt, unpack64, Thash24.tbyte0, Thash24.tshift_ext]
  generalize hPS : (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51) = PS at *
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  refine sepWP_of_pre_eq ?_ (sqb s3 (s.sp + 504#64) l0 l1 l2 (s.readReg64 (.gpr 20#5)) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8)
    (((s.sp + 528#64) ↦₆₄* t) ∗ ((s.sp + 704#64) ↦₆₄ BitVec.ofNat 64 PS.2) ∗
     ((s.sp + 32#64) ↦ₛ unpackL (PS.1 ++ [BitVec.ofNat 64 PS.2])) ∗ rc ∗ stackFrameAt s.sp 176 ∗
     memRegion (s.sp + 240#64) 24 ∗ memRegion (s.sp + 264#64) 28 ∗ memRegion (s.sp + 320#64) 184 ∗
     memRegion (s.sp + 712#64) 24 ∗ ((s.sp + 24#64) ↦₆₄ (s.readReg64 (.gpr 25#5))) ∗ ((s.readReg64 (.gpr 28#5)) ↦ₛ seed) ∗
     ((s.readReg64 (.gpr 25#5)) ↦ₛ sk) ∗ Tables ∗ stackFrameAt (s.sp - 176#64) 336 ∗ stackFrameAt (s.sp - 512#64) 496 ∗
     memRegion (s.readReg64 (.gpr 20#5)) 24 ∗ memRegion (s.sp + 292#64) 4 ∗ F)
    target post hpc3 hrun3 hal3 (by rw [hx193, hs2]) ?_)
  · rw [hs3, ← cells24R]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s4 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 hpc4 hrun4 hal4 hsp4 hx224 hk4
  subst he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23
  rw [← cells24R, ← words3R (s3.sp + 296#64), hs3]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hs4 : s4.sp = s.sp := by rw [hsp4, hs3]
  have hbs24 : (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2).length = 24 := by simp
  refine sepWP_of_pre_eq ?_ (lepi hmc s4 (s.readReg64 (.gpr 20#5)) _ hbs24
    (((s.sp + 504#64) ↦₆₄ l0) ∗ ((s.sp + 512#64) ↦₆₄ l1) ∗ ((s.sp + 520#64) ↦₆₄ l2) ∗
     ((s.sp + 528#64) ↦₆₄* t) ∗ ((s.sp + 704#64) ↦₆₄ BitVec.ofNat 64 PS.2) ∗
     ((s.sp + 32#64) ↦ₛ unpackL (PS.1 ++ [BitVec.ofNat 64 PS.2])) ∗ rc ∗ stackFrameAt s.sp 176 ∗
     ((s.sp + 16#64) ↦₆₄ (s.readReg64 (.gpr 20#5))) ∗
     memRegion (s.sp + 240#64) 24 ∗ memRegion (s.sp + 264#64) 28 ∗ memRegion (s.sp + 320#64) 184 ∗
     memRegion (s.sp + 712#64) 24 ∗ ((s.sp + 24#64) ↦₆₄ (s.readReg64 (.gpr 25#5))) ∗ ((s.readReg64 (.gpr 28#5)) ↦ₛ seed) ∗
     ((s.readReg64 (.gpr 25#5)) ↦ₛ sk) ∗ Tables ∗ stackFrameAt (s.sp - 176#64) 336 ∗ stackFrameAt (s.sp - 512#64) 496 ∗
     memRegion (s.sp + 292#64) 4 ∗ F)
    target post hpc4 hrun4 hal4 hx224 ?_)
  · rw [hs4]; ac_rfl
  intro s5 hpc5 hrun5 hal5 hsp5 hk5
  rw [hs4]
  wp_reframe [(s.sp + 504#64) ↦₆₄ l0, (s.sp + 512#64) ↦₆₄ l1, (s.sp + 520#64) ↦₆₄ l2,
    (s.sp + 528#64) ↦₆₄* t, (s.sp + 704#64) ↦₆₄ BitVec.ofNat 64 PS.2]
  rw [sponge504 _ _ _ _ _ _ ht22]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, ht22])) ?_
  wp_reframe [(s.sp + 32#64) ↦ₛ unpackL (PS.1 ++ [BitVec.ofNat 64 PS.2])]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, hA51])) ?_
  wp_reframe [(s.sp + 296#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2)]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 24) hbs24) ?_
  wp_reframe [(s.sp + 16#64) ↦₆₄ (s.readReg64 (.gpr 20#5)), (s.sp + 24#64) ↦₆₄ (s.readReg64 (.gpr 25#5))]
  refine atom_weaken (mem16w _ _ _) ?_
  wp_reframe [memRegion (s.sp + 16#64) 16, memRegion (s.sp + 32#64) 208,
    memRegion (s.sp + 240#64) 24, memRegion (s.sp + 264#64) 28, memRegion (s.sp + 292#64) 4,
    memRegion (s.sp + 296#64) 24, memRegion (s.sp + 320#64) 184, memRegion (s.sp + 504#64) 208,
    memRegion (s.sp + 712#64) 24]
  rw [mem720]
  refine sepWP_of_pre_eq ?_ (hnext s5 hpc5 hrun5 hal5 (by rw [hsp5, hs4])
    (by rw [hk5.2.2, hk4.2.2, hk3.2.2, hv2, hv1]))
  rw [hbytes, f1008, f512]
  simp only [Tables]
  ac_rfl

end Harness.Shake.Xmss24

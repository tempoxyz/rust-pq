/-
`xmss_pk_from_sig::<24>`'s chain step (`0x22b104` round to `0x22b104` or out at `0x22b068`): the
address of hash `j` of chain `c` (the tree from `sp + 72`), `start::<24>`, the inlined absorb of the
chain value at `sp + 312`, the inlined `finish` (copy to `sp + 600`, zero the buffer at `sp + 808`,
pad, permute, squeeze 24 bytes) and the copy back into the chain value. The same code as
`xmss_node::<24>`'s chain step (`Xmss24Chain`) without the register rotation.
-/
import Harness.Shake.Xpk24Loops
import Harness.Shake.Xpk24Sq
import Harness.Shake.Xmss24Chain
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start24 Harness.Shake.Xmss16

namespace Harness.Shake.Xpk24

arm64_proof_prelude

/-- The sponge at `sp + 600` after the squeeze, as its 208 bytes. -/
theorem sponge600 (x c0 c1 c2 v : BitVec 64) (t : List (BitVec 64)) (ht : t.length = 22) :
    ((x + 600#64) ↦₆₄ c0) ∗ ((x + 608#64) ↦₆₄ c1) ∗ ((x + 616#64) ↦₆₄ c2) ∗
      ((x + 624#64) ↦₆₄* t) ∗ ((x + 800#64) ↦₆₄ v) =
    ((x + 600#64) ↦ₛ unpackL ((c0 :: c1 :: c2 :: t) ++ [v])) := by
  rw [← sponge_bytes _ _ (by simp [ht]) v, pointsToWords64_cons, pointsToWords64_cons,
    pointsToWords64_cons]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-- What `start` keeps. -/
abbrev KC : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- Address of hash `j` of chain `c` (the tree from `sp + 72`), then `start::<24>` into the
sponge at `sp + 392`. -/
theorem fpro (hs24 : subroutine_ok Harness.Text.textProg 0x22650c#64 start24Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 24) (tree : BitVec 64)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b104#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ sf : State, sf.pc = 0x22b130#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs KC s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 392#64) ↦₆₄* (result seed ((s.readReg64 (.gpr 20#5)).truncate 32)
            tree 0#32 ((s.readReg64 (.gpr 24#5)).truncate 32)
            ((s.readReg64 (.gpr 22#5)).truncate 32) ((s.readReg64 (.gpr 19#5)).truncate 32)).1) ∗
         ((s.sp + 392#64 + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed
            ((s.readReg64 (.gpr 20#5)).truncate 32)
            tree 0#32 ((s.readReg64 (.gpr 24#5)).truncate 32)
            ((s.readReg64 (.gpr 22#5)).truncate 32) ((s.readReg64 (.gpr 19#5)).truncate 32)).2) ∗
         (s.readReg64 (.gpr 21#5) ↦ₛ seed) ∗
         At (s.sp + 360#64) ((s.readReg64 (.gpr 20#5)).truncate 32) tree 0#32
           ((s.readReg64 (.gpr 24#5)).truncate 32) ((s.readReg64 (.gpr 22#5)).truncate 32)
           ((s.readReg64 (.gpr 19#5)).truncate 32) ∗
         ((s.sp + 72#64) ↦₆₄ tree) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 392#64) 208 ∗
       ((s.sp + 360#64) ↦₆₄ o0) ∗ ((s.sp + 368#64) ↦₃₂ o1) ∗ ((s.sp + 372#64) ↦₃₂ o2) ∗
       ((s.sp + 376#64) ↦₃₂ o3) ∗ ((s.sp + 380#64) ↦₃₂ o4) ∗ ((s.sp + 384#64) ↦₃₂ o5) ∗
       ((s.sp + 72#64) ↦₆₄ tree) ∗
       (s.readReg64 (.gpr 21#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := xpk24_hasCode
  have a8 : s.sp + 360#64 + 8#64 = s.sp + 368#64 := by bv_omega
  have a16 : s.sp + 360#64 + 16#64 = s.sp + 376#64 := by bv_omega
  have a20 : s.sp + 360#64 + 20#64 = s.sp + 380#64 := by bv_omega
  have a24 : s.sp + 360#64 + 24#64 = s.sp + 384#64 := by bv_omega
  wp_sym_steps 11
  have e12 : s.sp + 372#64 = s.sp + 368#64 + 4#64 := by bv_omega
  rw [e12, merge32R]
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash24.call_start hs24 _ (s.sp + 392#64)
    (s.readReg64 (.gpr 21#5)) (s.sp + 360#64) seed hseed
    ((s.readReg64 (.gpr 20#5)).truncate 32) tree 0#32
    ((s.readReg64 (.gpr 24#5)).truncate 32) ((s.readReg64 (.gpr 22#5)).truncate 32)
    ((s.readReg64 (.gpr 19#5)).truncate 32) (((s.sp + 72#64) ↦₆₄ tree) ∗ F) 0x22b130#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At, a8, a16, a20, a24]; ac_rfl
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
  refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half hspf ⟨fun r hr => ?_, cfp, cv⟩)
  · simp only [wp_norm]; ac_rfl
  · simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> assumption

set_option maxHeartbeats 16000000 in
/-- The inlined `finish`: copy the sponge at `sp + 392` to `sp + 600`, zero the buffer at
`sp + 808`, pad, permute. -/
theorem ffin (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (z0 z1 z2 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b194#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 600#64)
    (hnext : ∀ s' : State, s'.pc = 0x22b1ec#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 600#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 800#64) ↦₆₄ pos) ∗ ((s.sp + 392#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 808#64) ↦₆₄ 0#64) ∗ ((s.sp + 816#64) ↦₆₄ 0#64) ∗ ((s.sp + 824#64) ↦₆₄ 0#64) ∗
         rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 600#64) 208 ∗ ((s.sp + 392#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 808#64) ↦₆₄ z0) ∗ ((s.sp + 816#64) ↦₆₄ z1) ∗ ((s.sp + 824#64) ↦₆₄ z2) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := xpk24_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [show memRegion (s.sp + 600#64) 208 = memRegion (s.sp + 600#64) (unpackL (A ++ [pos])).length
    by rw [hbs]]
  wp_sym_steps 4
  refine call_memcpy hmc _ (s.sp + 600#64) (s.sp + 392#64) _ (by omega) _ 0x22b1a4#64 target post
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
  rw [← hspf] at hx28 ⊢
  have h28 : sf.readReg64 (.gpr 28#5) = sf.sp + 600#64 := by rw [c28, hx28]
  rw [sepConj_assoc]
  wp_sym_steps 7
  have hc : (199#64).ult pos = false := by
    unfold BitVec.ult; simp only [decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat]; omega
  simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 3
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 600#64) A (pos >>> 3) hi hsh]
  wp_sym_steps 3
  rw [words_update_idx (sf.sp + 600#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  wp_sym_steps 1
  rw [pointsToWords64_focus (sf.sp + 600#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  wp_sym_steps 3
  rw [show sf.sp + 600#64 + 128#64 = sf.sp + 600#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 600#64 + 136#64 = sf.sp + 600#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 600#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 600#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 800#64) ↦₆₄ pos) ∗ ((sf.sp + 392#64) ↦ₛ unpackL (A ++ [pos])) ∗
      ((sf.sp + 808#64) ↦₆₄ 0#64) ∗ ((sf.sp + 816#64) ↦₆₄ 0#64) ∗ ((sf.sp + 824#64) ↦₆₄ 0#64) ∗ F)
    0x22b1ec#64 target post ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hspf)
    ⟨fun r hr => ?_, dfp.trans cfp, dv.trans cv⟩)
  · simp only [wp_norm, hspf]; ac_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h
    · exact d19.trans c19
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
/-- The squeezed words back into the chain value, `j + 1`. -/
theorem fout (s : State) (l0 l1 l2 z0 z1 z2 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b0e4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State,
      s'.pc = (if (s.readReg64 (.gpr 19#5)).setWidth 32 + 1#32 = 15#32 then 0x22b068#64
        else 0x22b104#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = ((s.readReg64 (.gpr 19#5)).setWidth 32 + 1#32).setWidth 64 →
      KeepRegs [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 808#64) ↦₆₄ l0) ∗ ((s.sp + 816#64) ↦₆₄ l1) ∗ ((s.sp + 824#64) ↦₆₄ l2) ∗
         ((s.sp + 312#64) ↦₆₄ l0) ∗ ((s.sp + 320#64) ↦₆₄ l1) ∗ ((s.sp + 328#64) ↦₆₄ l2) ∗ F)
        post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 808#64) ↦₆₄ l0) ∗ ((s.sp + 816#64) ↦₆₄ l1) ∗ ((s.sp + 824#64) ↦₆₄ l2) ∗
       ((s.sp + 312#64) ↦₆₄ z0) ∗ ((s.sp + 320#64) ↦₆₄ z1) ∗ ((s.sp + 328#64) ↦₆₄ z2) ∗ F) post := by
  have hcode := xpk24_hasCode
  wp_sym_steps 8
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
  all_goals try simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

theorem mem808 (x w0 w1 w2 : BitVec 64) :
    ((x + 808#64) ↦₆₄ w0) ∗ ((x + 816#64) ↦₆₄ w1) ∗ ((x + 824#64) ↦₆₄ w2) ⊢
      memRegion (x + 808#64) 24 := by
  rw [show x + 816#64 = x + 808#64 + 8#64 by bv_omega, show x + 824#64 = x + 808#64 + 16#64 by bv_omega,
    ← Xmss24.words3]
  exact pointsToBytes_entails_memRegion_of_length (by simp)

theorem val312 (x w0 w1 w2 : BitVec 64) :
    ((x + 312#64) ↦₆₄ w0) ∗ ((x + 320#64) ↦₆₄ w1) ∗ ((x + 328#64) ↦₆₄ w2) =
      ((x + 312#64) ↦ₛ (unpack64 w0 ++ unpack64 w1 ++ unpack64 w2)) := by
  rw [show x + 320#64 = x + 312#64 + 8#64 by bv_omega, show x + 328#64 = x + 312#64 + 16#64 by bv_omega,
    ← Xmss24.words3]

theorem f512 (x : BitVec 64) :
    stackFrameAt x 512 = stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 336 := by
  rw [show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split x 176 336]

/-- The registers the chain step keeps: not the hash index `x19` or the counter `x26`. -/
abbrev KS : List (BitVec 5) := [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 27#5, 28#5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- One hash of a WOTS+ chain: the chain value `m` at `sp + 312` becomes
`F(PK.seed, ADRS, m)` with `ADRS = (layer, tree, WOTS_HASH, i, c, j)`. -/
theorem fstep (hmc : MemcpyOk) (hs24 : subroutine_ok Harness.Text.textProg 0x22650c#64 start24Spec)
    (s : State) (seed m : List (BitVec 8)) (hseed : seed.length = 24) (hm : m.length = 24)
    (layer : BitVec 32) (tree : BitVec 64) (i c j : BitVec 32)
    (al : BitVec 32) (at' : BitVec 64) (ty ak aw2 aw3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b104#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h23 : s.readReg64 (.gpr 23#5) = s.sp + 392#64) (h25 : s.readReg64 (.gpr 25#5) = s.sp + 312#64)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 600#64) (h29 : s.readReg64 Reg.fp = s.sp + 808#64)
    (hl : (s.readReg64 (.gpr 20#5)).truncate 32 = layer)
    (hi : (s.readReg64 (.gpr 24#5)).truncate 32 = i) (hc : (s.readReg64 (.gpr 22#5)).truncate 32 = c)
    (hj : (s.readReg64 (.gpr 19#5)).truncate 32 = j)
    (hnext : ∀ s' : State, s'.pc = (if j + 1#32 = 15#32 then 0x22b068#64 else 0x22b104#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = (j + 1#32).setWidth 64 →
      KeepRegs KS s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 312#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 0#32 i c j).bytes ++ m) 24) ∗
         At (s.sp + 360#64) layer tree 0#32 i c j ∗ ((s.sp + 72#64) ↦₆₄ tree) ∗
         memRegion (s.sp + 392#64) 208 ∗ memRegion (s.sp + 600#64) 208 ∗ memRegion (s.sp + 808#64) 24 ∗
         (s.readReg64 (.gpr 21#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 312#64) ↦ₛ m) ∗ At (s.sp + 360#64) al at' ty ak aw2 aw3 ∗
       ((s.sp + 72#64) ↦₆₄ tree) ∗ memRegion (s.sp + 392#64) 208 ∗ memRegion (s.sp + 600#64) 208 ∗
       memRegion (s.sp + 808#64) 24 ∗
       (s.readReg64 (.gpr 21#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  simp only [At]
  rw [← merge32 (s.sp + 360#64 + 8#64) al ty]
  have a8 : s.sp + 360#64 + 8#64 = s.sp + 368#64 := by bv_omega
  have a12 : s.sp + 368#64 + 4#64 = s.sp + 372#64 := by bv_omega
  have a16 : s.sp + 360#64 + 16#64 = s.sp + 376#64 := by bv_omega
  have a20 : s.sp + 360#64 + 20#64 = s.sp + 380#64 := by bv_omega
  have a24 : s.sp + 360#64 + 24#64 = s.sp + 384#64 := by bv_omega
  refine sepWP_of_pre_eq ?_ (fpro hs24 s seed hseed tree at' al ty ak aw2 aw3
    (((s.sp + 312#64) ↦ₛ m) ∗ memRegion (s.sp + 600#64) 208 ∗ memRegion (s.sp + 808#64) 24 ∗ F)
    target post hpc hrun hal ?_)
  · rw [a8, a12, a16, a20, a24]; ac_rfl
  intro sf hpcf hrunf half hspf hkf
  rw [hl, hi, hc, hj]
  have hk23 := hkf.1 23#5 (by decide)
  have hk25 := hkf.1 25#5 (by decide)
  have hk28 := hkf.1 28#5 (by decide)
  have hk29 := hkf.2.1
  rw [← hspf, f512 sf.sp]
  have hcode := xpk24_hasCode
  have e592 : sf.sp + 392#64 + 200#64 = sf.sp + 592#64 := by bv_omega
  rw [e592]
  wp_sym_steps 3
  have hA0 := result_length seed layer tree 0#32 i c j
  have hk0 : (result seed layer tree 0#32 i c j).2 < 136 := Sponge.absorbL_pos _ _ (by decide)
  refine sepWP_of_pre_eq ?_ (cl_loop m hm 23 _ (sf.sp + 392#64) (sf.sp + 312#64)
    (result seed layer tree 0#32 i c j).1 (result seed layer tree 0#32 i c j).2 0
    ((s.readReg64 (.gpr 21#5) ↦ₛ seed) ∗ At (sf.sp + 360#64) layer tree 0#32 i c j ∗
      ((sf.sp + 72#64) ↦₆₄ tree) ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ memRegion (sf.sp + 600#64) 208 ∗
      memRegion (sf.sp + 808#64) 24 ∗ F)
    _ _ hA0 hk0 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_cl, wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; rw [hk25, h25, hspf]
  · simp only [wp_norm]; rw [hk23, h23, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hx82 hx252 hx232 hk2
  simp only [wp_norm, List.drop_zero] at hsp2 hx82
  simp only [List.drop_zero]
  generalize hres : result seed layer tree 0#32 i c j = res at *
  generalize hfin : Sponge.absorbL (res.1, res.2) m = fs at *
  have hA1 : fs.1.length = 25 := by rw [← hfin]; exact Sponge.absorbL_length _ _ hA0
  have hfp : fs.2 < 136 := by rw [← hfin]; exact Sponge.absorbL_pos _ _ hk0
  have hkk : (BitVec.ofNat 64 fs.2).toNat = fs.2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hx28' : s2.readReg64 (.gpr 28#5) = s2.sp + 600#64 := by
    rw [hk2.1 28#5 (by decide)]; simp only [wp_norm]; rw [hk28, h28, hsp2, hspf]
  simp only [Inv_cl]
  wp_reframe [memRegion (sf.sp + 808#64) 24]
  refine Xmss24.sepWP_mem24 fun z0 z1 z2 => ?_
  refine sepWP_of_pre_eq ?_ (ffin hmc s2 fs.1 hA1 (BitVec.ofNat 64 fs.2) (by rw [hkk]; exact hfp)
    z0 z1 z2
    ((s.readReg64 (.gpr 21#5) ↦ₛ seed) ∗ At (sf.sp + 360#64) layer tree 0#32 i c j ∗
      ((sf.sp + 72#64) ↦₆₄ tree) ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 312#64) ↦ₛ m) ∗ F)
    target post hpc2 hrun2 hal2 hx28' ?_)
  · rw [hsp2, ← sponge_bytes (sf.sp + 392#64) fs.1 hA1, e592]
    simp only [wp_norm, At, Tables, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 hk3
  rw [hkk, hsp2]
  have hs3 : s3.sp = sf.sp := by rw [hsp3, hsp2]
  have hA2 : (Ref.keccakF (Sponge.pad fs.1 fs.2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA1])
  obtain ⟨l0, l1, l2, t, hlt⟩ :
      ∃ l0 l1 l2 t, Ref.keccakF (Sponge.pad fs.1 fs.2) = l0 :: l1 :: l2 :: t := by
    match Ref.keccakF (Sponge.pad fs.1 fs.2), hA2 with
    | l0 :: l1 :: l2 :: t, _ => exact ⟨l0, l1, l2, t, rfl⟩
  have ht22 : t.length = 22 := by rw [hlt] at hA2; simpa using hA2
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  have hx28s3 : s3.readReg64 (.gpr 28#5) = sf.sp + 600#64 := by
    rw [hk3.1 28#5 (by decide), hx28', hsp2]
  have hx29s3 : s3.readReg64 Reg.fp = s3.sp + 808#64 := by
    rw [hk3.2.1, hk2.2.1]; simp only [wp_norm]
    rw [hk29, h29, hs3, hspf]
  refine sepWP_of_pre_eq ?_ (sqc s3 (sf.sp + 600#64) l0 l1 l2 ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8)
    (((sf.sp + 624#64) ↦₆₄* t) ∗ ((sf.sp + 800#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      ((sf.sp + 392#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      (s.readReg64 (.gpr 21#5) ↦ₛ seed) ∗ At (sf.sp + 360#64) layer tree 0#32 i c j ∗
      ((sf.sp + 72#64) ↦₆₄ tree) ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 312#64) ↦ₛ m) ∗ F)
    target post hpc3 hrun3 hal3 hx28s3 hx29s3 ?_)
  · rw [← Xmss24.cells24R, hs3]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s4 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 hpc4 hrun4 hal4 hsp4 hk4
  subst he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23
  rw [← Xmss24.cells24R, hs3]
  obtain ⟨y0, y1, y2, _, hym⟩ := Xmss24.exists_unpack64_of_length_24 hm
  rw [hym (sf.sp + 312#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hs4 : s4.sp = sf.sp := by rw [hsp4, hs3]
  have hx19s4 : s4.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) := by
    rw [hk4.1 19#5 (by decide), hk3.1 19#5 (by decide), hk2.1 19#5 (by decide)]
    simp only [wp_norm]; exact hkf.1 19#5 (by decide)
  have hj' : (s.readReg64 (.gpr 19#5)).setWidth 32 = j := hj
  refine sepWP_of_pre_eq ?_ (fout s4 l0 l1 l2 y0 y1 y2
    (((sf.sp + 600#64) ↦₆₄ l0) ∗ ((sf.sp + 608#64) ↦₆₄ l1) ∗ ((sf.sp + 616#64) ↦₆₄ l2) ∗
      ((sf.sp + 624#64) ↦₆₄* t) ∗ ((sf.sp + 800#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      ((sf.sp + 392#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      (s.readReg64 (.gpr 21#5) ↦ₛ seed) ∗ At (sf.sp + 360#64) layer tree 0#32 i c j ∗
      ((sf.sp + 72#64) ↦₆₄ tree) ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ F)
    target post hpc4 hrun4 hal4 ?_)
  · rw [hs4]; ac_rfl
  intro s5 hpc5 hrun5 hal5 hsp5 hx195 hk5
  rw [hx19s4, hj'] at hpc5 hx195
  rw [hs4]
  have hbytes : Spec.shake256 (seed ++ (toSpec layer tree 0#32 i c j).bytes ++ m) 24 =
      unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 := by
    rw [Sponge.shake256_eq, Sponge.absorbL_append]
    have hr : Sponge.absorbL (Sponge.zeroLanes, 0) (seed ++ (toSpec layer tree 0#32 i c j).bytes) =
      res := hres
    rw [hr, show (res.1, res.2) = res from rfl] at *
    rw [hfin]
    unfold Sponge.finishRef
    rw [hlt]
    simp [Sponge.sqz, Sponge.byteAt, unpack64, Thash24.tbyte0, Thash24.tshift_ext]
  wp_reframe [(sf.sp + 600#64) ↦₆₄ l0, (sf.sp + 608#64) ↦₆₄ l1, (sf.sp + 616#64) ↦₆₄ l2,
    (sf.sp + 624#64) ↦₆₄* t, (sf.sp + 800#64) ↦₆₄ BitVec.ofNat 64 fs.2]
  rw [sponge600 _ _ _ _ _ _ ht22]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, ht22])) ?_
  wp_reframe [(sf.sp + 392#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, hA1])) ?_
  wp_reframe [(sf.sp + 808#64) ↦₆₄ l0, (sf.sp + 816#64) ↦₆₄ l1, (sf.sp + 824#64) ↦₆₄ l2]
  refine atom_weaken (mem808 _ _ _ _) ?_
  wp_reframe [(sf.sp + 312#64) ↦₆₄ l0, (sf.sp + 320#64) ↦₆₄ l1, (sf.sp + 328#64) ↦₆₄ l2]
  rw [val312]
  have k5 := hk5.1
  have k4 := hk4.1
  have k3 := hk3.1
  have k2 := hk2.1
  refine sepWP_of_pre_eq ?_ (hnext s5 hpc5 hrun5 hal5 (by rw [hsp5, hs4, hspf]) hx195
    ⟨fun r hr => ?_, ?_, ?_⟩)
  · rw [hbytes, hspf, f512]
    simp only [List.append_assoc, At, Tables, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  · simp only [KS, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h
    · rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide)]
      simp only [wp_norm]; exact hkf.1 _ (by decide)
    · rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide)]
      simp only [wp_norm]; exact hkf.1 _ (by decide)
    · rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide)]
      simp only [wp_norm]; exact hkf.1 _ (by decide)
    · rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), hx232, h23, hspf]
    · rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide)]
      simp only [wp_norm]; exact hkf.1 _ (by decide)
    · rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), hx252, h25, hspf]
    · rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide)]
      simp only [wp_norm]; exact hkf.1 _ (by decide)
    · rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide)]
      simp only [wp_norm]; exact hkf.1 _ (by decide)
  · rw [hk5.2.1, hk4.2.1, hk3.2.1, hk2.2.1]; simp only [wp_norm]; exact hkf.2.1
  · rw [hk5.2.2, hk4.2.2, hk3.2.2, hk2.2.2]; simp only [wp_norm]; exact hkf.2.2

end Harness.Shake.Xpk24

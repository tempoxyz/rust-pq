/-
`xmss_pk_from_sig::<32>`'s chain step (`0x22d238` round to `0x22d238` or out at `0x22d1b8`): the
address of hash `j` of chain `c` (the tree from `sp + 80`, the layer from `sp + 76`),
`start::<32>`, the inlined absorb of the chain value at `sp + 320`, the inlined `finish` (copy to
`sp + 624`, zero the buffer at `sp + 832`, pad, permute, squeeze 32 bytes) and the copy back into
the chain value. Throughout, `x26` is `PK.seed`, `w23` the key pair, `w19` the chain and `w21`
the hash index.
-/
import Harness.Shake.Xpk32Loops
import Harness.Shake.Xpk32Sq
import Harness.Shake.Wots32Chain
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32
open Harness.Shake.Xmss16 (merge32 merge32R Cells cells_at mem28 at_mem sepWP_mem28 atom_weaken)
open Harness.Shake.Wots32 (cells32R words4 sepWP_mem32 f512)

namespace Harness.Shake.Xpk32

arm64_proof_prelude

theorem mem832 (x w0 w1 w2 w3 : BitVec 64) :
    ((x + 832#64) ↦₆₄ w0) ∗ ((x + 840#64) ↦₆₄ w1) ∗ ((x + 848#64) ↦₆₄ w2) ∗
      ((x + 856#64) ↦₆₄ w3) ⊢ memRegion (x + 832#64) 32 := by
  rw [show x + 840#64 = x + 832#64 + 8#64 by bv_omega, show x + 848#64 = x + 832#64 + 16#64 by bv_omega,
    show x + 856#64 = x + 832#64 + 24#64 by bv_omega, ← words4]
  exact pointsToBytes_entails_memRegion_of_length (by simp)

theorem val320 (x w0 w1 w2 w3 : BitVec 64) :
    ((x + 320#64) ↦₆₄ w0) ∗ ((x + 328#64) ↦₆₄ w1) ∗ ((x + 336#64) ↦₆₄ w2) ∗
      ((x + 344#64) ↦₆₄ w3) =
      ((x + 320#64) ↦ₛ (unpack64 w0 ++ unpack64 w1 ++ unpack64 w2 ++ unpack64 w3)) := by
  rw [show x + 328#64 = x + 320#64 + 8#64 by bv_omega, show x + 336#64 = x + 320#64 + 16#64 by bv_omega,
    show x + 344#64 = x + 320#64 + 24#64 by bv_omega, ← words4]

/-- The sponge at `sp + 624` after the squeeze, as its 208 bytes. -/
theorem sponge624 (x c0 c1 c2 c3 v : BitVec 64) (t : List (BitVec 64)) (ht : t.length = 21) :
    ((x + 624#64) ↦₆₄ c0) ∗ ((x + 632#64) ↦₆₄ c1) ∗ ((x + 640#64) ↦₆₄ c2) ∗
      ((x + 648#64) ↦₆₄ c3) ∗ ((x + 656#64) ↦₆₄* t) ∗ ((x + 824#64) ↦₆₄ v) =
    ((x + 624#64) ↦ₛ unpackL ((c0 :: c1 :: c2 :: c3 :: t) ++ [v])) := by
  rw [← sponge_bytes _ _ (by simp [ht]) v, pointsToWords64_cons, pointsToWords64_cons,
    pointsToWords64_cons, pointsToWords64_cons]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

set_option maxHeartbeats 16000000 in
/-- Address of hash `j` of chain `c`, then `start::<32>` into the sponge at `sp + 416`. -/
theorem fpro (hs32 : subroutine_ok Harness.Text.textProg 0x227268#64 start32Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 32) (seedp tree : BitVec 64)
    (layer kp c j : BitVec 32)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d238#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h26 : s.readReg64 (.gpr 26#5) = seedp)
    (hk : (s.readReg64 (.gpr 23#5)).truncate 32 = kp)
    (hc : (s.readReg64 (.gpr 19#5)).truncate 32 = c)
    (hj : (s.readReg64 (.gpr 21#5)).truncate 32 = j)
    (hnext : ∀ sf : State, sf.pc = 0x22d268#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 416#64) ↦₆₄* (result seed layer tree 0#32 kp c j).1) ∗
         ((s.sp + 416#64 + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed layer tree 0#32 kp c j).2) ∗
         (seedp ↦ₛ seed) ∗ At (s.sp + 384#64) layer tree 0#32 kp c j ∗ ((s.sp + 80#64) ↦₆₄ tree) ∗
         ((s.sp + 76#64) ↦₃₂ layer) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 416#64) 208 ∗ Cells (s.sp + 384#64) o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 80#64) ↦₆₄ tree) ∗ ((s.sp + 76#64) ↦₃₂ layer) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := xpk32_hasCode
  simp only [Cells]
  wp_sym_steps 12
  rw [show s.sp + 384#64 + 12#64 = s.sp + 384#64 + 8#64 + 4#64 from by bv_omega, merge32R]
  refine sepWP_of_pre_eq ?_ (Thash32.call_start hs32 _ (s.sp + 416#64)
    (s.readReg64 (.gpr 26#5)) (s.sp + 384#64) seed (by rw [hseed])
    layer tree 0#32 ((s.readReg64 (.gpr 23#5)).truncate 32)
    ((s.readReg64 (.gpr 19#5)).truncate 32) ((s.readReg64 (.gpr 21#5)).truncate 32)
    (((s.sp + 80#64) ↦₆₄ tree) ∗ ((s.sp + 76#64) ↦₃₂ layer) ∗ F) 0x22d268#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At, h26, hk, hc, hj]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, h26]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half hspf ⟨fun r hr => ?_, cfp, cv⟩)
  · simp only [wp_norm, hk, hc, hj, h26]; ac_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> assumption

set_option maxHeartbeats 16000000 in
/-- The inlined `finish`: copy the sponge at `sp + 416` to `sp + 624`, zero the buffer at
`sp + 832`, pad (`x24 = 31`), permute. -/
theorem ffin (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (z0 z1 z2 z3 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d2cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = s.sp + 320#64)
    (hx29 : s.readReg64 (.gpr 29#5) = s.sp + 624#64) (hx24 : s.readReg64 (.gpr 24#5) = 31#64)
    (hnext : ∀ s' : State, s'.pc = 0x22d31c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 624#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 824#64) ↦₆₄ pos) ∗ ((s.sp + 416#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 832#64) ↦₆₄ 0#64) ∗ ((s.sp + 840#64) ↦₆₄ 0#64) ∗ ((s.sp + 848#64) ↦₆₄ 0#64) ∗
         ((s.sp + 856#64) ↦₆₄ 0#64) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 624#64) 208 ∗ ((s.sp + 416#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 832#64) ↦₆₄ z0) ∗ ((s.sp + 840#64) ↦₆₄ z1) ∗ ((s.sp + 848#64) ↦₆₄ z2) ∗
        ((s.sp + 856#64) ↦₆₄ z3) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := xpk32_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [show memRegion (s.sp + 624#64) 208 = memRegion (s.sp + 624#64) (unpackL (A ++ [pos])).length
    by rw [hbs]]
  wp_sym_steps 4
  refine call_memcpy hmc _ (s.sp + 624#64) (s.sp + 416#64) _ (by omega) _ 0x22d2dc#64 target post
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
  rw [← hspf] at hx27 hx29 ⊢
  have h27 : sf.readReg64 (.gpr 27#5) = sf.sp + 320#64 := by rw [c27, hx27]
  have h29 : sf.readReg64 (.gpr 29#5) = sf.sp + 624#64 := by rw [← hx29]; exact cfp
  have h24 : sf.readReg64 (.gpr 24#5) = 31#64 := by rw [c24, hx24]
  rw [sepConj_assoc]
  wp_sym_steps 5
  wp_sym_step
  wp_sym_step
  have hc : (199#64).ult pos = false := by
    unfold BitVec.ult; simp only [decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat]; omega
  try simp only [hc, Bool.false_eq_true, ite_false]
  try rw [← hspf]
  wp_sym_steps 1
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 624#64) A (pos >>> 3) hi hsh]
  wp_sym_steps 4
  rw [words_update_idx (sf.sp + 624#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  wp_sym_steps 1
  rw [pointsToWords64_focus (sf.sp + 624#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  wp_sym_steps 3
  rw [show sf.sp + 624#64 + 128#64 = sf.sp + 624#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 624#64 + 136#64 = sf.sp + 624#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 624#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 624#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 824#64) ↦₆₄ pos) ∗ ((sf.sp + 416#64) ↦ₛ unpackL (A ++ [pos])) ∗
      ((sf.sp + 832#64) ↦₆₄ 0#64) ∗ ((sf.sp + 840#64) ↦₆₄ 0#64) ∗ ((sf.sp + 848#64) ↦₆₄ 0#64) ∗
      ((sf.sp + 856#64) ↦₆₄ 0#64) ∗ F)
    0x22d31c#64 target post ?_ ?_ ?_ ?_ ?_ ?_)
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
/-- The squeezed buffer back into the chain value, `j + 1`. -/
theorem fout (s : State) (l0 l1 l2 l3 y0 y1 y2 y3 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d224#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = s.sp + 320#64)
    (hnext : ∀ s' : State,
      s'.pc = (if (s.readReg64 (.gpr 21#5)).setWidth 32 + 1#32 = 15#32 then 0x22d1b8#64
        else 0x22d238#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 21#5) = ((s.readReg64 (.gpr 21#5)).setWidth 32 + 1#32).setWidth 64 →
      KeepRegs [19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 832#64) ↦₆₄ l0) ∗ ((s.sp + 840#64) ↦₆₄ l1) ∗ ((s.sp + 848#64) ↦₆₄ l2) ∗
         ((s.sp + 856#64) ↦₆₄ l3) ∗
         ((s.sp + 320#64) ↦₆₄ l0) ∗ ((s.sp + 328#64) ↦₆₄ l1) ∗ ((s.sp + 336#64) ↦₆₄ l2) ∗
         ((s.sp + 344#64) ↦₆₄ l3) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 832#64) ↦₆₄ l0) ∗ ((s.sp + 840#64) ↦₆₄ l1) ∗ ((s.sp + 848#64) ↦₆₄ l2) ∗
       ((s.sp + 856#64) ↦₆₄ l3) ∗
       ((s.sp + 320#64) ↦₆₄ y0) ∗ ((s.sp + 328#64) ↦₆₄ y1) ∗ ((s.sp + 336#64) ↦₆₄ y2) ∗
       ((s.sp + 344#64) ↦₆₄ y3) ∗ F) post := by
  have hcode := xpk32_hasCode
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
  all_goals try simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

/-- The registers the chain step keeps: not the hash index `x21` or the absorb counter `x22`. -/
abbrev KS : List (BitVec 5) := [19#5, 20#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- One hash of a WOTS+ chain: the chain value `m` at `sp + 320` becomes
`F(PK.seed, ADRS, m)` with `ADRS = (layer, tree, WOTS_HASH, kp, c, j)`. -/
theorem fstep (hmc : MemcpyOk) (hs32 : subroutine_ok Harness.Text.textProg 0x227268#64 start32Spec)
    (s : State) (seed m : List (BitVec 8)) (hseed : seed.length = 32) (hm : m.length = 32)
    (seedp tree : BitVec 64) (layer kp c j : BitVec 32)
    (al : BitVec 32) (at' : BitVec 64) (aty ak aw2 aw3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d238#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 832#64) (h24 : s.readReg64 (.gpr 24#5) = 31#64)
    (h25 : s.readReg64 (.gpr 25#5) = s.sp + 416#64) (h27 : s.readReg64 (.gpr 27#5) = s.sp + 320#64)
    (h29 : s.readReg64 (.gpr 29#5) = s.sp + 624#64)
    (h26 : s.readReg64 (.gpr 26#5) = seedp)
    (hk : (s.readReg64 (.gpr 23#5)).truncate 32 = kp)
    (hc : (s.readReg64 (.gpr 19#5)).truncate 32 = c)
    (hj : (s.readReg64 (.gpr 21#5)).truncate 32 = j)
    (hnext : ∀ s' : State, s'.pc = (if j + 1#32 = 15#32 then 0x22d1b8#64 else 0x22d238#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 21#5) = (j + 1#32).setWidth 64 →
      KeepRegs KS s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 320#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 0#32 kp c j).bytes ++ m) 32) ∗
         At (s.sp + 384#64) layer tree 0#32 kp c j ∗ memRegion (s.sp + 416#64) 208 ∗
         memRegion (s.sp + 624#64) 208 ∗ memRegion (s.sp + 832#64) 32 ∗
         ((s.sp + 80#64) ↦₆₄ tree) ∗ ((s.sp + 76#64) ↦₃₂ layer) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 320#64) ↦ₛ m) ∗ At (s.sp + 384#64) al at' aty ak aw2 aw3 ∗
       memRegion (s.sp + 416#64) 208 ∗ memRegion (s.sp + 624#64) 208 ∗
       memRegion (s.sp + 832#64) 32 ∗ ((s.sp + 80#64) ↦₆₄ tree) ∗ ((s.sp + 76#64) ↦₃₂ layer) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  rw [← cells_at (s.sp + 384#64) at' al aty ak aw2 aw3]
  refine sepWP_of_pre_eq ?_ (fpro hs32 s seed hseed seedp tree layer kp c j at' al aty ak aw2 aw3
    (((s.sp + 320#64) ↦ₛ m) ∗ memRegion (s.sp + 624#64) 208 ∗ memRegion (s.sp + 832#64) 32 ∗ F)
    target post hpc hrun hal h26 hk hc hj ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hkf
  have hk20 := hkf.1 20#5 (by decide)
  have hk21 := hkf.1 21#5 (by decide)
  have hk24 := hkf.1 24#5 (by decide)
  have hk25 := hkf.1 25#5 (by decide)
  have hk27 := hkf.1 27#5 (by decide)
  have hk29 : sf.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 29#5) := hkf.2.1
  rw [← hspf, f512 sf.sp]
  have hcode := xpk32_hasCode
  have e616 : sf.sp + 416#64 + 200#64 = sf.sp + 616#64 := by bv_omega
  rw [e616]
  wp_sym_steps 3
  have hA0 := result_length seed layer tree 0#32 kp c j
  have hk0 : (result seed layer tree 0#32 kp c j).2 < 136 := Sponge.absorbL_pos _ _ (by decide)
  refine sepWP_of_pre_eq ?_ (cl_loop m hm 31 _ (sf.sp + 416#64) (sf.sp + 320#64)
    (result seed layer tree 0#32 kp c j).1 (result seed layer tree 0#32 kp c j).2 0
    ((seedp ↦ₛ seed) ∗ At (sf.sp + 384#64) layer tree 0#32 kp c j ∗ ((sf.sp + 80#64) ↦₆₄ tree) ∗
      ((sf.sp + 76#64) ↦₃₂ layer) ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ memRegion (sf.sp + 624#64) 208 ∗
      memRegion (sf.sp + 832#64) 32 ∗ F)
    _ _ hA0 hk0 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_cl, wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; rw [hk27, h27, hspf]
  · simp only [wp_norm]; rw [hk25, h25, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hx82 hx272 hx252 hk2
  simp only [wp_norm, List.drop_zero] at hsp2 hx82
  simp only [List.drop_zero]
  generalize hres : result seed layer tree 0#32 kp c j = res at *
  generalize hfin : Sponge.absorbL (res.1, res.2) m = fs at *
  have hA1 : fs.1.length = 25 := by rw [← hfin]; exact Sponge.absorbL_length _ _ hA0
  have hfp : fs.2 < 136 := by rw [← hfin]; exact Sponge.absorbL_pos _ _ hk0
  have hkk : (BitVec.ofNat 64 fs.2).toNat = fs.2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hx27' : s2.readReg64 (.gpr 27#5) = s2.sp + 320#64 := by
    rw [hx272, hsp2]
  have hx29' : s2.readReg64 (.gpr 29#5) = s2.sp + 624#64 := by
    rw [show s2.readReg64 (.gpr 29#5) = sf.readReg64 (.gpr 29#5) from hk2.2.1, hk29, h29, hsp2, hspf]
  have hx24' : s2.readReg64 (.gpr 24#5) = 31#64 := by
    rw [hk2.1 24#5 (by decide)]; simp only [wp_norm]; rw [hk24, h24]
  simp only [Inv_cl]
  wp_reframe [memRegion (sf.sp + 832#64) 32]
  refine sepWP_mem32 fun z0 z1 z2 z3 => ?_
  refine sepWP_of_pre_eq ?_ (ffin hmc s2 fs.1 hA1 (BitVec.ofNat 64 fs.2) (by rw [hkk]; exact hfp)
    z0 z1 z2 z3
    ((seedp ↦ₛ seed) ∗ At (sf.sp + 384#64) layer tree 0#32 kp c j ∗ ((sf.sp + 80#64) ↦₆₄ tree) ∗
      ((sf.sp + 76#64) ↦₃₂ layer) ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 320#64) ↦ₛ m) ∗ F)
    target post hpc2 hrun2 hal2 hx27' hx29' hx24' ?_)
  · rw [hsp2, ← sponge_bytes (sf.sp + 416#64) fs.1 hA1, e616]
    simp only [wp_norm, At, Tables, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 hk3
  rw [hkk, hsp2]
  have hs3 : s3.sp = sf.sp := by rw [hsp3, hsp2]
  have hA2 : (Ref.keccakF (Sponge.pad fs.1 fs.2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA1])
  obtain ⟨l0, l1, l2, l3, t, hlt⟩ :
      ∃ l0 l1 l2 l3 t, Ref.keccakF (Sponge.pad fs.1 fs.2) = l0 :: l1 :: l2 :: l3 :: t := by
    match Ref.keccakF (Sponge.pad fs.1 fs.2), hA2 with
    | l0 :: l1 :: l2 :: l3 :: t, _ => exact ⟨l0, l1, l2, l3, t, rfl⟩
  have ht21 : t.length = 21 := by rw [hlt] at hA2; simpa using hA2
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  have hx29s3 : s3.readReg64 (.gpr 29#5) = sf.sp + 624#64 := by
    rw [show s3.readReg64 (.gpr 29#5) = s2.readReg64 (.gpr 29#5) from hk3.2.1, hx29', hsp2]
  have hx20s3 : s3.readReg64 (.gpr 20#5) = s3.sp + 832#64 := by
    rw [hk3.1 20#5 (by decide), hk2.1 20#5 (by decide)]; simp only [wp_norm]
    rw [hk20, h20, hs3, hspf]
  refine sepWP_of_pre_eq ?_ (sqc s3 (sf.sp + 624#64) l0 l1 l2 l3 ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8)
    (((sf.sp + 656#64) ↦₆₄* t) ∗ ((sf.sp + 824#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      ((sf.sp + 416#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      (seedp ↦ₛ seed) ∗ At (sf.sp + 384#64) layer tree 0#32 kp c j ∗ ((sf.sp + 80#64) ↦₆₄ tree) ∗
      ((sf.sp + 76#64) ↦₃₂ layer) ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 320#64) ↦ₛ m) ∗ F)
    target post hpc3 hrun3 hal3 hx29s3 hx20s3 ?_)
  · rw [← cells32R, hs3]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s4 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 he24 he25 he26 he27 he28 he29 he30 he31 hpc4 hrun4 hal4 hsp4 hk4
  subst he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 he24 he25 he26 he27 he28 he29 he30 he31
  rw [← cells32R, hs3]
  obtain ⟨y0, y1, y2, y3, _, hym⟩ := exists_unpack64_of_length_32 hm
  rw [hym (sf.sp + 320#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hs4 : s4.sp = sf.sp := by rw [hsp4, hs3]
  have hx21s4 : s4.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 21#5) := by
    rw [hk4.1 21#5 (by decide), hk3.1 21#5 (by decide), hk2.1 21#5 (by decide)]
    simp only [wp_norm]; exact hk21
  have hx27s4 : s4.readReg64 (.gpr 27#5) = s4.sp + 320#64 := by
    rw [hk4.1 27#5 (by decide), hk3.1 27#5 (by decide), hx27', hsp2, hs4]
  have hj' : (s.readReg64 (.gpr 21#5)).setWidth 32 = j := hj
  refine sepWP_of_pre_eq ?_ (fout s4 l0 l1 l2 l3 y0 y1 y2 y3
    (((sf.sp + 624#64) ↦₆₄ l0) ∗ ((sf.sp + 632#64) ↦₆₄ l1) ∗ ((sf.sp + 640#64) ↦₆₄ l2) ∗
      ((sf.sp + 648#64) ↦₆₄ l3) ∗
      ((sf.sp + 656#64) ↦₆₄* t) ∗ ((sf.sp + 824#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      ((sf.sp + 416#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      (seedp ↦ₛ seed) ∗ At (sf.sp + 384#64) layer tree 0#32 kp c j ∗ ((sf.sp + 80#64) ↦₆₄ tree) ∗
      ((sf.sp + 76#64) ↦₃₂ layer) ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ F)
    target post hpc4 hrun4 hal4 hx27s4 ?_)
  · rw [hs4]; ac_rfl
  intro s5 hpc5 hrun5 hal5 hsp5 hx215 hk5
  rw [hx21s4, hj'] at hpc5 hx215
  rw [hs4]
  have hbytes : Spec.shake256 (seed ++ (toSpec layer tree 0#32 kp c j).bytes ++ m) 32 =
      unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3 := by
    rw [Sponge.shake256_eq, Sponge.absorbL_append]
    have hr : Sponge.absorbL (Sponge.zeroLanes, 0) (seed ++ (toSpec layer tree 0#32 kp c j).bytes) =
      res := hres
    rw [hr, show (res.1, res.2) = res from rfl] at *
    rw [hfin]
    unfold Sponge.finishRef
    rw [hlt]
    simp [Sponge.sqz, Sponge.byteAt, unpack64, Thash32.tbyte0, Thash32.tshift_ext]
  generalize hPS : (fs.1 ++ [BitVec.ofNat 64 fs.2]) = PS at *
  have hPSl : PS.length = 26 := by rw [← hPS]; simp [hA1]
  wp_reframe [(sf.sp + 624#64) ↦₆₄ l0, (sf.sp + 632#64) ↦₆₄ l1, (sf.sp + 640#64) ↦₆₄ l2,
    (sf.sp + 648#64) ↦₆₄ l3, (sf.sp + 656#64) ↦₆₄* t,
    (sf.sp + 824#64) ↦₆₄ BitVec.ofNat 64 fs.2]
  rw [sponge624 _ _ _ _ _ _ _ ht21]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, ht21])) ?_
  wp_reframe [(sf.sp + 416#64) ↦ₛ unpackL PS]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, hPSl])) ?_
  wp_reframe [(sf.sp + 832#64) ↦₆₄ l0, (sf.sp + 840#64) ↦₆₄ l1, (sf.sp + 848#64) ↦₆₄ l2,
    (sf.sp + 856#64) ↦₆₄ l3]
  refine atom_weaken (mem832 _ _ _ _ _) ?_
  wp_reframe [(sf.sp + 320#64) ↦₆₄ l0, (sf.sp + 328#64) ↦₆₄ l1, (sf.sp + 336#64) ↦₆₄ l2,
    (sf.sp + 344#64) ↦₆₄ l3]
  rw [val320]
  have k5 := hk5.1
  have k4 := hk4.1
  have k3 := hk3.1
  have k2 := hk2.1
  refine sepWP_of_pre_eq ?_ (hnext s5 hpc5 hrun5 hal5 (by rw [hsp5, hs4, hspf]) hx215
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
    · rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide)]
      simp only [wp_norm]; exact hkf.1 _ (by decide)
    · rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), hx252, h25, hspf]
    · rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide)]
      simp only [wp_norm]; exact hkf.1 _ (by decide)
    · rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), hx272, h27, hspf]
    · rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide)]
      simp only [wp_norm]; exact hkf.1 _ (by decide)
  · rw [hk5.2.1, hk4.2.1, hk3.2.1, hk2.2.1]; simp only [wp_norm]; exact hkf.2.1
  · rw [hk5.2.2, hk4.2.2, hk3.2.2, hk2.2.2]; simp only [wp_norm]; exact hkf.2.2

end Harness.Shake.Xpk32

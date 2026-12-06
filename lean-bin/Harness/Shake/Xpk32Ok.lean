/-
`xpk32_ok`: `xmss_pk_from_sig::<32>(out, h', idx, sig, msg, PK.seed, tree, layer)` writes the
XMSS root the signature `sig` of `msg` implies (FIPS 205 Algorithm 11); with `xpk32_wdig_spec`
the root is `Spec.xmssPkFromSig`.
-/
import Harness.Shake.Xpk32Pro
import Harness.Shake.Xpk32Core
import Harness.Shake.Xpk32Spec
import Harness.Shake.WDig32Ok
import Harness.Shake.WDig32Spec
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32 Harness.Alloc
open Harness.Shake.Xmss16 (Saved TreeTyp)

namespace Harness.Shake.Xpk32

arm64_proof_prelude

/-- The call to `wots_digits::<32>`. -/
theorem call_wdig32 (h : subroutine_ok Harness.Text.textProg 0x222b40#64 WDig32.wdig32Spec)
    (s : State) (out msgp : BitVec 64) (msg : List (BitVec 8)) (off0 : Nat)
    (hm : msg.length = 32) (hoff : off0 + 2600 ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222b40#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = msgp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf → ∀ capF pOff off : Nat,
      off0 ≤ pOff → pOff + 268 ≤ off → off ≤ 0x1000000 → off ≤ off0 + 2600 →
      SepWP Harness.Text.textProg target sf
        ((out ↦₆₄ BitVec.ofNat 64 capF) ∗ ((out + 8#64) ↦₆₄ (0x230000#64 + BitVec.ofNat 64 pOff)) ∗
         ((out + 16#64) ↦₆₄ 67#64) ∗
         memRegion (0x230000#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
         ((0x230000#64 + BitVec.ofNat 64 pOff) ↦ₛ Fpk16.enc (WDig32.wdig msg)) ∗
         memRegion (0x230000#64 + BitVec.ofNat 64 (pOff + 268)) (off - (pOff + 268)) ∗
         HeapAt off ∗ (msgp ↦ₛ msg) ∗ stackFrameAt s.sp 480 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 24 ∗ (msgp ↦ₛ msg) ∗ HeapAt off0 ∗ stackFrameAt s.sp 480 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (out, msgp, msg, off0)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm'
    simp only [WDig32.wdig32Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hm, hoff⟩, by simpa only [sepConj_assoc] using hm'⟩
  · intro R' sf _ h
    simp only [WDig32.wdig32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [WDig32.wdig32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    simp only [WDig32.wdig32Spec, sepExists_sepConj_left]
    refine SepWP.exists_elim fun capF => SepWP.exists_elim fun pOff => SepWP.exists_elim fun off => ?_
    rw [sepConj_assoc]
    refine SepWP.pure_elim fun ⟨h1, h2, h3, h4⟩ => ?_
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs capF pOff off h1 h2 h3 h4)
    simp only [sepConj_assoc]

/-- `xmss_pk_from_sig::<32>`: `x0 = out`, `x1 = h'`, `w2 = idx`, `x3, x4` the signature,
`x5` the 32-byte message, `x6` `PK.seed`, `x7` the tree, the layer the stack argument. The
digit vector `wots_digits` returns stays on the bump arena, which grows by at most 2600 bytes. -/
def xpk32Spec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) ×
    List (BitVec 8) × List (BitVec 8) × BitVec 32 × BitVec 64 × BitVec 32 × Nat × Nat) where
  pre := fun (out, sigp, msgp, seedp, sig, msg, seed, layer, tree, kp, hp, off0) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 hp ∧
      (s0.readReg64 (.gpr 2#5)).truncate 32 = kp ∧ s0.readReg64 (.gpr 3#5) = sigp ∧
      s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 sig.length ∧ s0.readReg64 (.gpr 5#5) = msgp ∧
      s0.readReg64 (.gpr 6#5) = seedp ∧ s0.readReg64 (.gpr 7#5) = tree ∧
      seed.length = 32 ∧ msg.length = 32 ∧ 2144 + 32 * hp ≤ sig.length ∧ sig.length < 2 ^ 32 ∧
      0 < hp ∧ hp < 2 ^ 20 ∧ off0 + 2600 ≤ 0x1000000⌝ ∗
    memRegion out 32 ∗ (msgp ↦ₛ msg) ∗ (seedp ↦ₛ seed) ∗ (sigp ↦ₛ sig) ∗ (s0.sp ↦₃₂ layer) ∗
    Tables ∗ TreeTyp ∗ rc ∗ HeapAt off0 ∗ stackFrameAt s0.sp 1984
  post := fun (out, sigp, msgp, seedp, sig, msg, seed, layer, tree, kp, hp, off0) s0 _ =>
    (out ↦ₛ rootP seed layer tree kp sig (WDig32.wdig msg) hp) ∗ (msgp ↦ₛ msg) ∗
    (seedp ↦ₛ seed) ∗ (sigp ↦ₛ sig) ∗ (s0.sp ↦₃₂ layer) ∗
    Tables ∗ TreeTyp ∗ rc ∗
    (∃∗ off : Nat, ⌜off0 ≤ off ∧ off ≤ 0x1000000 ∧ off ≤ off0 + 2600⌝ ∗
      memRegion (0x230000#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off) ∗
    stackFrameAt s0.sp 1984

/-- The 960-byte frame below the entry `sp`, in the pieces the body uses (the saves at the top). -/
theorem frame960 (sp : BitVec 64) : memRegion (sp - 960#64) 960 =
    (memRegion (sp - 960#64) 8 ∗
      memRegion (sp - 960#64 + 8#64) 8 ∗
      memRegion (sp - 960#64 + 16#64) 8 ∗
      memRegion (sp - 960#64 + 24#64) 8 ∗
      memRegion (sp - 960#64 + 32#64) 8 ∗
      memRegion (sp - 960#64 + 40#64) 8 ∗
      memRegion (sp - 960#64 + 48#64) 8 ∗
      memRegion (sp - 960#64 + 56#64) 8 ∗
      memRegion (sp - 960#64 + 64#64) 8 ∗
      memRegion (sp - 960#64 + 72#64) 4 ∗
      memRegion (sp - 960#64 + 76#64) 4 ∗
      memRegion (sp - 960#64 + 80#64) 8 ∗
      memRegion (sp - 960#64 + 88#64) 24 ∗
      memRegion (sp - 960#64 + 112#64) 208 ∗
      memRegion (sp - 960#64 + 320#64) 32 ∗
      memRegion (sp - 960#64 + 352#64) 32 ∗
      memRegion (sp - 960#64 + 384#64) 28 ∗
      memRegion (sp - 960#64 + 412#64) 4 ∗
      memRegion (sp - 960#64 + 416#64) 208 ∗
      memRegion (sp - 960#64 + 624#64) 208 ∗
      memRegion (sp - 960#64 + 832#64) 32 ∗
      memRegion (sp - 96#64) 8 ∗
      memRegion (sp - 88#64) 8 ∗
      memRegion (sp - 80#64) 8 ∗
      memRegion (sp - 72#64) 8 ∗
      memRegion (sp - 64#64) 8 ∗
      memRegion (sp - 56#64) 8 ∗
      memRegion (sp - 48#64) 8 ∗
      memRegion (sp - 40#64) 8 ∗
      memRegion (sp - 32#64) 8 ∗
      memRegion (sp - 24#64) 8 ∗
      memRegion (sp - 16#64) 8 ∗
      memRegion (sp - 8#64) 8) := by
  rw [memRegion_split (sp - 960#64) 8 952 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 8#64) 8 944 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 16#64) 8 936 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 24#64) 8 928 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 32#64) 8 920 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 40#64) 8 912 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 48#64) 8 904 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 56#64) 8 896 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 64#64) 8 888 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 72#64) 4 884 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 76#64) 4 880 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 80#64) 8 872 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 88#64) 24 848 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 112#64) 208 640 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 320#64) 32 608 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 352#64) 32 576 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 384#64) 28 548 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 412#64) 4 544 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 416#64) 208 336 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 624#64) 208 128 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 832#64) 32 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 864#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 872#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 880#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 888#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 896#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 904#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 912#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 920#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 928#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 936#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 944#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [show sp - 960#64 + 864#64 = sp - 96#64 from by bv_omega, show sp - 960#64 + 872#64 = sp - 88#64 from by bv_omega, show sp - 960#64 + 880#64 = sp - 80#64 from by bv_omega, show sp - 960#64 + 888#64 = sp - 72#64 from by bv_omega, show sp - 960#64 + 896#64 = sp - 64#64 from by bv_omega, show sp - 960#64 + 904#64 = sp - 56#64 from by bv_omega, show sp - 960#64 + 912#64 = sp - 48#64 from by bv_omega, show sp - 960#64 + 920#64 = sp - 40#64 from by bv_omega, show sp - 960#64 + 928#64 = sp - 32#64 from by bv_omega, show sp - 960#64 + 936#64 = sp - 24#64 from by bv_omega, show sp - 960#64 + 944#64 = sp - 16#64 from by bv_omega, show sp - 960#64 + 952#64 = sp - 8#64 from by bv_omega]

theorem f1024a (x : BitVec 64) :
    stackFrameAt x 1024 = stackFrameAt x 480 ∗ stackFrameAt (x - 480#64) 32 ∗
      stackFrameAt (x - 512#64) 512 := by
  rw [show (1024 : Nat) = 480 + (32 + 512) from rfl, stackFrameAt_split x 480 (32 + 512),
    stackFrameAt_split (x - BitVec.ofNat 64 480) 32 512,
    show x - BitVec.ofNat 64 480 - BitVec.ofNat 64 32 = x - 512#64 from by bv_omega]

theorem f512c (x : BitVec 64) :
    stackFrameAt x 512 = stackFrameAt x 480 ∗ stackFrameAt (x - 480#64) 32 := by
  rw [show (512 : Nat) = 480 + 32 from rfl, stackFrameAt_split x 480 32]

/-- The digits and the garbage around them are the heap from `off0` to `off`. -/
theorem heap_merge (ds : List Nat) (hl : ds.length = 67) (off0 pOff off : Nat)
    (h1 : off0 ≤ pOff) (h2 : pOff + 268 ≤ off) (h3 : off ≤ 0x1000000) :
    memRegion (0x230000#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
      ((0x230000#64 + BitVec.ofNat 64 pOff) ↦ₛ Fpk16.enc ds) ∗
      memRegion (0x230000#64 + BitVec.ofNat 64 (pOff + 268)) (off - (pOff + 268)) ⊢
    memRegion (0x230000#64 + BitVec.ofNat 64 off0) (off - off0) := by
  refine Entails.trans (sepConj_mono_right (sepConj_mono_left
    (pointsToBytes_entails_memRegion_of_length (n := 268) (by simp [hl])))) ?_
  rw [← memRegion_split' (b := 0x230000#64 + BitVec.ofNat 64 pOff)
      (b' := 0x230000#64 + BitVec.ofNat 64 (pOff + 268)) (n := 268) (k := off - (pOff + 268))
      (N := off - pOff) (by omega) (by rw [Fpk16.heap_add]) (by omega),
    ← memRegion_split' (b := 0x230000#64 + BitVec.ofNat 64 off0)
      (b' := 0x230000#64 + BitVec.ofNat 64 pOff) (n := pOff - off0) (k := off - pOff)
      (N := off - off0) (by omega) (by rw [← Fpk16.heap_add]; congr 2; omega) (by omega)]
  exact Entails.refl _

/-- The arena after the call, as the contract states it. -/
theorem heap_post (ds : List Nat) (hl : ds.length = 67) (off0 pOff off : Nat)
    (h1 : off0 ≤ pOff) (h2 : pOff + 268 ≤ off) (h3 : off ≤ 0x1000000) (h4 : off ≤ off0 + 2600) :
    memRegion (0x230000#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
      ((0x230000#64 + BitVec.ofNat 64 pOff) ↦ₛ Fpk16.enc ds) ∗
      memRegion (0x230000#64 + BitVec.ofNat 64 (pOff + 268)) (off - (pOff + 268)) ∗ HeapAt off ⊢
    ∃∗ off' : Nat, ⌜off0 ≤ off' ∧ off' ≤ 0x1000000 ∧ off' ≤ off0 + 2600⌝ ∗
      memRegion (0x230000#64 + BitVec.ofNat 64 off0) (off' - off0) ∗ HeapAt off' := by
  refine Entails.trans ?_ (Entails.sepExists_intro (P := fun o : Nat =>
    ⌜off0 ≤ o ∧ o ≤ 0x1000000 ∧ o ≤ off0 + 2600⌝ ∗
    memRegion (0x230000#64 + BitVec.ofNat 64 off0) (o - off0) ∗ HeapAt o) off)
  refine Entails.trans ?_ (Entails.pure_right ⟨by omega, h3, h4⟩ (Entails.refl _))
  rw [← sepConj_assoc _ _ (HeapAt off), ← sepConj_assoc _ _ (HeapAt off)]
  exact sepConj_mono_left (heap_merge ds hl off0 pOff off h1 h2 h3)

theorem heap_fold (off : Nat) (R : SepProp) :
    ((0x1230000#64 ↦₆₄ BitVec.ofNat 64 off) ∗
      memRegion (0x230000#64 + BitVec.ofNat 64 off) (0x1000000 - off) ∗ R) = (HeapAt off ∗ R) := by
  simp only [HeapAt, sepConj_assoc]

theorem tables_fold (R : SepProp) :
    ((0x2001c0#64 ↦₆₄ᵣ 0xfffffffffffffff8#64) ∗ (0x2001c8#64 ↦₆₄ᵣ 0#64) ∗
      (0x200220#64 ↦₆₄ᵣ 0xffffffffffffffc8#64) ∗ (0x200228#64 ↦₆₄ᵣ 0xffffffffffffffd0#64) ∗
      (0x200230#64 ↦₆₄ᵣ 0xffffffffffffffe8#64) ∗ (0x200238#64 ↦₆₄ᵣ 0xfffffffffffffff0#64) ∗
      (0x200260#64 ↦₆₄ᵣ 0xffffffffffffffd8#64) ∗ (0x200268#64 ↦₆₄ᵣ 0xffffffffffffffe0#64) ∗
      (0x2002b0#64 ↦₆₄ᵣ 0xfffffff0ffffffe8#64) ∗ (0x2002b8#64 ↦₆₄ᵣ 0x00000000fffffff8#64) ∗ R) =
    (Tables ∗ R) := by
  simp only [Tables, sepConj_assoc]

theorem saved_fold (sp x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64) (R : SepProp) :
    (((sp + 864#64) ↦₆₄ x29) ∗ ((sp + 872#64) ↦₆₄ x30) ∗ ((sp + 880#64) ↦₆₄ x28) ∗ ((sp + 888#64) ↦₆₄ x27) ∗ ((sp + 896#64) ↦₆₄ x26) ∗ ((sp + 904#64) ↦₆₄ x25) ∗ ((sp + 912#64) ↦₆₄ x24) ∗ ((sp + 920#64) ↦₆₄ x23) ∗ ((sp + 928#64) ↦₆₄ x22) ∗ ((sp + 936#64) ↦₆₄ x21) ∗ ((sp + 944#64) ↦₆₄ x20) ∗ ((sp + 952#64) ↦₆₄ x19) ∗ R) =
    (Saved (sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ R) := by
  simp only [Saved, sepConj_assoc]
  rw [show sp + 960#64 - 96#64 = sp + 864#64 from by bv_omega, show sp + 960#64 - 88#64 = sp + 872#64 from by bv_omega, show sp + 960#64 - 80#64 = sp + 880#64 from by bv_omega, show sp + 960#64 - 72#64 = sp + 888#64 from by bv_omega, show sp + 960#64 - 64#64 = sp + 896#64 from by bv_omega, show sp + 960#64 - 56#64 = sp + 904#64 from by bv_omega, show sp + 960#64 - 48#64 = sp + 912#64 from by bv_omega, show sp + 960#64 - 40#64 = sp + 920#64 from by bv_omega, show sp + 960#64 - 32#64 = sp + 928#64 from by bv_omega, show sp + 960#64 - 24#64 = sp + 936#64 from by bv_omega, show sp + 960#64 - 16#64 = sp + 944#64 from by bv_omega, show sp + 960#64 - 8#64 = sp + 952#64 from by bv_omega]

theorem lsr5 (n : Nat) (h : n < 2 ^ 32) : BitVec.ofNat 64 n >>> 5 = BitVec.ofNat 64 (n / 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega


theorem m624b (x : BitVec 64) :
    memRegion (x + 624#64) 208 = memRegion (x + 624#64) 28 ∗ memRegion (x + 652#64) 180 := by
  rw [show memRegion (x + 624#64) 208 = memRegion (x + 624#64) (28 + 180) from rfl,
    memRegion_split _ 28 180 (by decide), BitVec.add_assoc]; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `xmss_pk_from_sig::<32>` meets `xpk32Spec`, given `grow_one`, `reserve`, `start`,
`thash_pair` and `memcpy`. -/
theorem xpk32_ok (hgo : subroutine_ok Harness.Text.textProg 0x218c24#64 Harness.Alloc.growOneSpec)
    (hdr : subroutine_ok Harness.Text.textProg 0x218c88#64 Harness.Alloc.doReserveSpec)
    (hs32 : subroutine_ok Harness.Text.textProg 0x227268#64 start32Spec)
    (hpair : subroutine_ok Harness.Text.textProg 0x227098#64 ThashPair32.thashPair32Spec)
    (hmc : MemcpyOk) : subroutine_ok Harness.Text.textProg 0x22cfa4#64 xpk32Spec := by
  have hwd := WDig32.wdig32_ok hgo hdr
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, sigp, msgp, seedp, sig, msg, seed, layer, tree, kp, hp, off0⟩ R s0 hpc hrun hpre hal
  simp only [xpk32Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hseed, hmsg, hsig, hsl, hp0, hhp, hoff⟩, hm⟩ := hpre
  rw [show stackFrameAt s0.sp 1984 = (stackFrameAt s0.sp 960 ∗ stackFrameAt (s0.sp - 960#64) 1024)
      from stackFrameAt_split s0.sp 960 1024,
    show stackFrameAt s0.sp 960 = memRegion (s0.sp - 960#64) 960 from stackFrameAt_eq_memRegion s0.sp 960,
    frame960, f1024a, m624b] at hm
  simp only [memRegion_eight, memRegion_four] at hm
  simp (config := { maxSteps := 4000000 }) only [sepExists_sepConj_left, sepExists_sepConj_right,
    satisfies_sepExists] at hm
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, hm⟩ := hm
  refine ⟨_, hm, ?_⟩
  wp_reframe [((s0.sp - 96#64) ↦₆₄ x11), ((s0.sp - 88#64) ↦₆₄ x10), ((s0.sp - 80#64) ↦₆₄ x9),
    ((s0.sp - 72#64) ↦₆₄ x8), ((s0.sp - 64#64) ↦₆₄ x7), ((s0.sp - 56#64) ↦₆₄ x6),
    ((s0.sp - 48#64) ↦₆₄ x5), ((s0.sp - 40#64) ↦₆₄ x4), ((s0.sp - 32#64) ↦₆₄ x3),
    ((s0.sp - 24#64) ↦₆₄ x2), ((s0.sp - 16#64) ↦₆₄ x1), ((s0.sp - 8#64) ↦₆₄ x0),
    ((s0.sp - 960#64 + 16#64) ↦₆₄ x22), ((s0.sp - 960#64 + 24#64) ↦₆₄ x21),
    ((s0.sp - 960#64 + 32#64) ↦₆₄ x20), ((s0.sp - 960#64 + 64#64) ↦₆₄ x16), (s0.sp ↦₃₂ layer)]
  simp only [sepConj_assoc]
  refine ppro s0 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 x22 x21 x20 x16 layer _ _ _ hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 e0 e1 e19 e20 e21 e23 e27 hv1
  rw [← hsp1]
  wp_reframe [memRegion (s1.sp + 88#64) 24, msgp ↦ₛ msg, HeapAt off0, stackFrameAt s1.sp 480]
  simp only [sepConj_assoc]
  try rw [heap_fold]
  refine call_wdig32 hwd s1 (s1.sp + 88#64) msgp msg off0 hmsg hoff _ _ _ _ hpc1 hrun1 hal1 hlr1
    (by rw [e0, hsp1]; bv_omega) (by rw [e1, hx5]) ?_
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2 capF pOff off hq1 hq2 hq3 hq4
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs2
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [← hsp2]
  simp only [hx0, hx1, hx3, hx4]
  wp_reframe [stackFrameAt s2.sp 480, stackFrameAt (s2.sp - 480#64) 32]
  simp only [sepConj_assoc]
  rw [← sepConj_assoc, ← f512c]
  wp_reframe [memRegion (s2.sp + 112#64) 208, memRegion (s2.sp + 624#64) 28,
    (s2.sp + 80#64) ↦₆₄ x13, (s2.sp + 76#64) ↦₃₂ x14, (s2.sp + 88#64) ↦₆₄ BitVec.ofNat 64 capF,
    (s2.sp + 96#64) ↦₆₄ (0x230000#64 + BitVec.ofNat 64 pOff), (s2.sp + 104#64) ↦₆₄ 67#64,
    (s2.sp + 32#64) ↦₆₄ BitVec.ofNat 64 sig.length,
    (s2.sp + 40#64) ↦₆₄ x19, (s2.sp + 48#64) ↦₆₄ x18, (s2.sp + 56#64) ↦₆₄ x17,
    seedp ↦ₛ seed, Tables, rc, stackFrameAt s2.sp 512]
  simp only [sepConj_assoc]
  try rw [tables_fold]
  refine pset hs32 s2 seedp tree _ _ _ seed hseed layer kp x13 x19 x18 x17 x14
    _ _ _ hpc2 hrun2 hal2 ?_ ?_ ?_ ?_ ?_ ?_
  · first | rw [c19, e19, hx7] | rw [← c19, e19, hx7]
  · first | rw [c20, e20, hx6] | rw [← c20, e20, hx6]
  · first | rw [c21, e21] | rw [← c21, e21]
  · first | rw [c23, e23, hx2] | rw [← c23, e23, hx2]
  · (first | rw [c27, e27] | rw [← c27, e27]); rw [hsp2, hsp1]; bv_omega
  intro s3 hpc3 hrun3 hal3 hsp3 hR3 h19' hv3
  rw [← hsp3, lsr5 _ hsl]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_reframe [At (s3.sp + 624#64) layer tree 1#32 kp 0#32 0#32]
  refine Xmss16.atom_weaken (Xmss16.at_mem _ _ _ _ _ _ _) ?_
  wp_reframe [memRegion (s3.sp + 624#64) 28, memRegion (s3.sp + 652#64) 180]
  simp only [sepConj_assoc]
  rw [← sepConj_assoc, ← m624b]
  wp_reframe [(s3.sp + 112#64) ↦₆₄* (result seed layer tree 1#32 kp 0#32 0#32).1,
    (s3.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (result seed layer tree 1#32 kp 0#32 0#32).2,
    memRegion (s3.sp + 320#64) 32, memRegion (s3.sp + 384#64) 28, memRegion (s3.sp + 416#64) 208,
    memRegion (s3.sp + 624#64) 208, memRegion (s3.sp + 832#64) 32, (s3.sp + 80#64) ↦₆₄ tree,
    (s3.sp + 76#64) ↦₃₂ layer, (s3.sp + 40#64) ↦₆₄ (0x230000#64 + BitVec.ofNat 64 pOff),
    (s3.sp + 48#64) ↦₆₄ BitVec.ofNat 64 (sig.length / 32), (s3.sp + 56#64) ↦₆₄ 67#64,
    (s3.sp + 64#64) ↦₆₄ sigp, seedp ↦ₛ seed,
    (0x230000#64 + BitVec.ofNat 64 pOff) ↦ₛ Fpk16.enc (WDig32.wdig msg), sigp ↦ₛ sig, Tables, rc,
    stackFrameAt s3.sp 512, memRegion (s3.sp + 352#64) 32,
    (s3.sp + 24#64) ↦₆₄ BitVec.ofNat 64 hp,
    (s3.sp + 32#64) ↦₆₄ BitVec.ofNat 64 sig.length, TreeTyp,
    stackFrameAt (s3.sp - 512#64) 512]
  simp only [sepConj_assoc]
  try rw [tables_fold]
  refine pcore hmc hs32 hpair s3 seedp sigp _ seed sig (WDig32.wdig msg) layer tree kp
    (sig.length / 32) hp hseed (WDig32.wdig_length msg hmsg) (WDig32.wdig_lt msg) hsig hsl
    (by omega) (by omega) hp0 (by omega) _ _ _ hpc3 hrun3 hal3 hR3 h19' ?_
  intro s4 hpc4 hrun4 hal4 hsp4 hv4
  wp_reframe [memRegion (0x230000#64 + BitVec.ofNat 64 off0) (pOff - off0),
    (0x230000#64 + BitVec.ofNat 64 pOff) ↦ₛ Fpk16.enc (WDig32.wdig msg),
    memRegion (0x230000#64 + BitVec.ofNat 64 (pOff + 268)) (off - (pOff + 268)), HeapAt off]
  refine Xmss16.atom_weaken (heap_post _ (WDig32.wdig_length msg hmsg) off0 pOff off hq1 hq2 hq3 hq4) ?_
  have hs0 : s0.sp = s4.sp + 960#64 := by rw [hsp4, hsp3, hsp2, hsp1]; bv_omega
  rw [← hsp4]
  rw [show s0.sp - 96#64 = s4.sp + 864#64 from by rw [hs0]; bv_omega, show s0.sp - 88#64 = s4.sp + 872#64 from by rw [hs0]; bv_omega, show s0.sp - 80#64 = s4.sp + 880#64 from by rw [hs0]; bv_omega, show s0.sp - 72#64 = s4.sp + 888#64 from by rw [hs0]; bv_omega, show s0.sp - 64#64 = s4.sp + 896#64 from by rw [hs0]; bv_omega, show s0.sp - 56#64 = s4.sp + 904#64 from by rw [hs0]; bv_omega, show s0.sp - 48#64 = s4.sp + 912#64 from by rw [hs0]; bv_omega, show s0.sp - 40#64 = s4.sp + 920#64 from by rw [hs0]; bv_omega, show s0.sp - 32#64 = s4.sp + 928#64 from by rw [hs0]; bv_omega, show s0.sp - 24#64 = s4.sp + 936#64 from by rw [hs0]; bv_omega, show s0.sp - 16#64 = s4.sp + 944#64 from by rw [hs0]; bv_omega, show s0.sp - 8#64 = s4.sp + 952#64 from by rw [hs0]; bv_omega]
  wp_reframe [memRegion out 32, (s4.sp + 352#64) ↦ₛ rootP seed layer tree kp sig (WDig32.wdig msg) hp,
    (s4.sp + 16#64) ↦₆₄ out, (s4.sp + 864#64) ↦₆₄ s0.readReg64 (.gpr 29#5), (s4.sp + 872#64) ↦₆₄ s0.readReg64 (.gpr 30#5), (s4.sp + 880#64) ↦₆₄ s0.readReg64 (.gpr 28#5), (s4.sp + 888#64) ↦₆₄ s0.readReg64 (.gpr 27#5), (s4.sp + 896#64) ↦₆₄ s0.readReg64 (.gpr 26#5), (s4.sp + 904#64) ↦₆₄ s0.readReg64 (.gpr 25#5), (s4.sp + 912#64) ↦₆₄ s0.readReg64 (.gpr 24#5), (s4.sp + 920#64) ↦₆₄ s0.readReg64 (.gpr 23#5), (s4.sp + 928#64) ↦₆₄ s0.readReg64 (.gpr 22#5), (s4.sp + 936#64) ↦₆₄ s0.readReg64 (.gpr 21#5), (s4.sp + 944#64) ↦₆₄ s0.readReg64 (.gpr 20#5), (s4.sp + 952#64) ↦₆₄ s0.readReg64 (.gpr 19#5)]
  simp only [sepConj_assoc]
  rw [saved_fold]
  refine xexit hmc s4 out _ (rootP_length seed layer tree kp sig (WDig32.wdig msg) hp) _ _ _ _ _ _ _ _
    _ _ _ _ _ _ hpc4 hrun4 hal4 ?_
  intro s5 hpc5 hrun5 hsp5 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 hv5
  refine ⟨fun hmf => ?_, by rw [hsp5, hs0], r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29,
    hv5.trans (hv4.trans (hv3.trans (cv.trans hv1)))⟩
  refine Satisfies.mono (sepConj_mono_left ?_) hmf
  clear hmf hm
  refine Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (pointsToBytes_entails_memRegion_of_length (rootP_length seed layer tree kp sig (WDig32.wdig msg) hp))))) ?_
  simp only [xpk32Spec]
  rw [show stackFrameAt s0.sp 1984 = (stackFrameAt s0.sp 960 ∗ stackFrameAt (s0.sp - 960#64) 1024)
      from stackFrameAt_split s0.sp 960 1024,
    show stackFrameAt s0.sp 960 = memRegion (s0.sp - 960#64) 960 from stackFrameAt_eq_memRegion s0.sp 960,
    frame960]
  rw [hs0, show s4.sp + 960#64 - 960#64 = s4.sp from by bv_omega]
  rw [m416, m624]
  sep_entail

/-- With `xpk32_ok`: the root `xmss_pk_from_sig::<32>` writes for a 32-byte message is FIPS 205's
`xmss_pkFromSig` (SHAKE, `n = 32`). -/
theorem xpk32_wdig_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32) (hl : p.lgw = 4)
    (hp : Nat) (hhp : p.hp = hp) (hp32 : hp < 32) (seed sig msg : List (BitVec 8))
    (hm : msg.length = 32) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat) :
    rootP seed layer tree kp sig (WDig32.wdig msg) hp =
      Spec.xmssPkFromSig p kp.toNat sig msg seed adrs := by
  have he := WDig32.wotsDigits_eq p hn hl msg hm
  rw [← he]
  exact xpk32_eq_spec p hf hn hl hp hhp hp32 seed sig msg
    (by rw [he]; exact WDig32.wdig_length msg hm)
    (fun j hj => by simp only [he] at hj ⊢; exact WDig32.wdig_lt msg j hj)
    layer tree kp adrs hla htr

end Harness.Shake.Xpk32

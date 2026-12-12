/- Reusable changes of shape for the signing stack. The address and size of
every slot are retained when forgetting an intermediate value. -/
import Harness.Shake.Xmss24Chain
import Harness.Perm

open Arm64 ProofLib
namespace Harness.Shake.SignWide

theorem open8 {target : BitVec 64} {s : State} {a : BitVec 64} {R : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ d : BitVec 64, SepWP Harness.Text.textProg target s ((a ↦₆₄ d) ∗ R) post) :
    SepWP Harness.Text.textProg target s (memRegion a 8 ∗ R) post := by
  rw [memRegion_eight a, sepExists_sepConj_left]
  exact SepWP.exists_elim h

theorem open4 {target : BitVec 64} {s : State} {a : BitVec 64} {R : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ d : BitVec 32, SepWP Harness.Text.textProg target s ((a ↦₃₂ d) ∗ R) post) :
    SepWP Harness.Text.textProg target s (memRegion a 4 ∗ R) post := by
  rw [memRegion_four a, sepExists_sepConj_left]
  exact SepWP.exists_elim h

theorem m24 (o : BitVec 64) :
    memRegion o 24 = (memRegion o 8 ∗ memRegion (o + 8#64) 8 ∗ memRegion (o + 16#64) 8) := by
  rw [memRegion_split o 8 16 (by decide)]
  rw [memRegion_split (o + 8#64) 8 8 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem forget24 (a x y z : BitVec 64) :
    ((a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y) ∗ ((a + 16#64) ↦₆₄ z)) ⊢ memRegion a 24 := by
  rw [m24]
  exact sepConj_mono (pointsTo64_entails_memRegion _ _)
   (sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _))

theorem stackSplit (sp : BitVec 64) (m n : Nat) (h : n ≤ m) (hm : m < 2 ^ 64) :
    stackFrameAt sp m = stackFrameAt sp n ∗ stackFrameAt (sp - BitVec.ofNat 64 n) (m - n) := by
  have eq := stackFrameAt_split sp n (m - n) (by omega)
  rw [show n + (m - n) = m by omega] at eq
  exact eq

theorem openSeven {target : BitVec 64} {s : State} {a0 a1 a2 a3 a4 a5 a6 : BitVec 64} {R : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ z0 z1 z2 z3 z4 z5 z6 : BitVec 64,
      SepWP Harness.Text.textProg target s ((a0 ↦₆₄ z0) ∗ (a1 ↦₆₄ z1) ∗ (a2 ↦₆₄ z2) ∗ (a3 ↦₆₄ z3) ∗ (a4 ↦₆₄ z4) ∗ (a5 ↦₆₄ z5) ∗ (a6 ↦₆₄ z6) ∗ R) post) :
    SepWP Harness.Text.textProg target s (memRegion a0 8 ∗ memRegion a1 8 ∗ memRegion a2 8 ∗ memRegion a3 8 ∗ memRegion a4 8 ∗ memRegion a5 8 ∗ memRegion a6 8 ∗ R) post := by
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z6 => ?_
  refine SepWP.exists_elim fun z5 => ?_
  refine SepWP.exists_elim fun z4 => ?_
  refine SepWP.exists_elim fun z3 => ?_
  refine SepWP.exists_elim fun z2 => ?_
  refine SepWP.exists_elim fun z1 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  exact h z0 z1 z2 z3 z4 z5 z6

theorem forget7 (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) (z0 z1 z2 z3 z4 z5 z6 : BitVec 64) (R : SepProp) :
    ((a0 ↦₆₄ z0) ∗ (a1 ↦₆₄ z1) ∗ (a2 ↦₆₄ z2) ∗ (a3 ↦₆₄ z3) ∗ (a4 ↦₆₄ z4) ∗ (a5 ↦₆₄ z5) ∗ (a6 ↦₆₄ z6) ∗ R) ⊢ (memRegion a0 8 ∗ memRegion a1 8 ∗ memRegion a2 8 ∗ memRegion a3 8 ∗ memRegion a4 8 ∗ memRegion a5 8 ∗ memRegion a6 8 ∗ R) :=

    (sepConj_mono (pointsTo64_entails_memRegion a0 z0)
    (sepConj_mono (pointsTo64_entails_memRegion a1 z1)
    (sepConj_mono (pointsTo64_entails_memRegion a2 z2)
    (sepConj_mono (pointsTo64_entails_memRegion a3 z3)
    (sepConj_mono (pointsTo64_entails_memRegion a4 z4)
    (sepConj_mono (pointsTo64_entails_memRegion a5 z5)
    (sepConj_mono (pointsTo64_entails_memRegion a6 z6) (Entails.refl R))))))))

end Harness.Shake.SignWide

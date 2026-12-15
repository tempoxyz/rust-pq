import HarnessX86.VParse
import HarnessX86.VVerdict
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

theorem raw_tree (pr : Profile v p) (m : Memory) (ptr : Nat) :
    Spec.digestTree p (outBytes m ptr p.m) = field m (ptr+p.mdBytes) p.treeBytes % 2^(p.h-p.hp) := by
  have := pr.valid.m_eq
  rw [Spec.digestTree,pr.hg,← out_drop _ _ _ _ (by omega),← out_take _ _ _ _ (by omega)]
  rfl

theorem raw_leaf (pr : Profile v p) (m : Memory) (ptr : Nat) :
    Spec.digestLeaf p (outBytes m ptr p.m) =
      field m (ptr+(p.mdBytes+p.treeBytes)) p.leafBytes % 2^p.hp := by
  have := pr.valid.m_eq
  rw [Spec.digestLeaf,pr.hg,← out_drop _ _ _ _ (by omega),← out_take _ _ _ _ (by omega)]
  rfl

theorem small_fields (pr : Profile v p) (dg : Bytes) :
    Spec.digestTree p dg < 2^64 ∧ Spec.digestLeaf p dg < 2^32 := by
  simp only [Spec.digestTree,Spec.digestLeaf,pr.hg]
  exact ⟨Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) pr.valid.tree_le),
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans pr.valid.hp_le (by decide)))⟩

theorem lowWord (e : m.readLE a 8 = n) (small : n < 2^32) : m.readLE a 4 = n := by
  have bound := readLE_lt m a 4
  rw [readLE_add m a 4 4] at e
  omega

def masks (v : V) (sp : Nat) := [(sp+v.shift,sp+v.mask+8)]

def MaskFacts (v : V) : Prop :=
  v.shift+8 = v.mask ∧ v.mask+8 ≤ v.save ∧ ∀ sp,
    Outside (sp+v.hp) 8 (masks v sp) ∧ Outside (sp+v.ka) 8 (masks v sp) ∧
    Outside (sp+v.dl) 8 (masks v sp) ∧ Outside (sp+v.sl) 8 (masks v sp) ∧
    Outside (sp+v.root) v.n (masks v sp) ∧ Outside (sp+v.dp) 8 (masks v sp) ∧
    (v.n=32 → Outside (sp+104) 8 (masks v sp))

theorem masks16 : MaskFacts v16 := by simp [MaskFacts,masks,V.shift,V.dp] <;> omega
theorem masks24 : MaskFacts v24 := by simp [MaskFacts,masks,V.shift,V.dp] <;> omega
theorem masks32 : MaskFacts v32 := by simp [MaskFacts,masks,V.shift,V.dp] <;> omega

theorem masked (g : MaskFacts v) (b : a ≤ 9)
    (f : m1 = (m.writeLE (sp+v.shift) 8 a).writeLE (sp+v.mask) 8 (2^a-1)) :
    m1.readLE (sp+v.mask) 8 = 2^a-1 ∧ m1.readLE (sp+v.shift) 8 = a ∧
    MemFrame m m1 (masks v sp) := by
  have := Nat.pow_le_pow_right (by decide : 0<2) b
  have := g.1
  rw [f,readLE_writeLE_self,readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self]
  refine ⟨by omega,by omega,?_⟩
  repeat apply memFrame_write_in _ _ _ _ (by simp [masks] <;> intros <;> omega)
  exact MemFrame.refl _ _

structure Decode (v : V) (p : Spec.Params) : Prop where
  pr : Profile v p
  branch : Branch v
  cuts : CutFacts v
  leaf : Leaf v
  masks : MaskFacts v
  parse : Parse v p.a p.k p.h p.hp p.m p.mdBytes p.treeBytes p.leafBytes

end Verify
end HarnessX86.Process

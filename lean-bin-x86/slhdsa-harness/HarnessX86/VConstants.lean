import HarnessX86.VEnter
import HarnessX86.VArea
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

variable {par : Nat}

/-- The six parameter records in the read-only segment are shared by
SHAKE and SHA-2; the family is selected by the jump table, not this data. -/
structure Record (m : Memory) (par : Nat) (p : Spec.Params) : Prop where
  fixed : Constants m par p.n p.a p.k p.hp p.d
  digest : m.readLE (par+8) 8 = p.m
  high : m.readLE (par+16) 4 = p.h

structure Params (m : Memory) (par : Nat) (p : Spec.Params) : Prop extends Record m par p where
  low : 0x200260 ≤ par
  top : par+36 ≤ 0x2034ec
  read : m.accessible par 36 false

theorem Params.frame (e : Params m par p) (f : MemFrame m m1 rs)
    (ho : Outside par 36 rs) : Params m1 par p := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,e.low,e.top,(f.accessible _ _ _).trans e.read⟩
  all_goals rw [f.readLE _ _ (ho.of_sub (by omega) (by omega))]
  exact e.fixed.size
  exact e.fixed.depth
  exact e.fixed.height
  exact e.fixed.level
  exact e.fixed.trees
  exact e.digest
  exact e.high

def rom : Memory := ⟨fun a => BitVec.ofNat 8 (roTail[a-0x200260]?.getD 0),[]⟩
def Constant (par : Nat) (p : Spec.Params) : Prop :=
  0x200260 ≤ par ∧ par+36 ≤ 0x2034ec ∧ Record rom par p

theorem constant16s : Constant 0x2006d8 Spec.shake_128s := by
  refine ⟨by decide,by decide,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩⟩ <;> decide +kernel
theorem constant16f : Constant 0x2006b0 Spec.shake_128f := by
  refine ⟨by decide,by decide,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩⟩ <;> decide +kernel
theorem constant24s : Constant 0x200728 Spec.shake_192s := by
  refine ⟨by decide,by decide,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩⟩ <;> decide +kernel
theorem constant24f : Constant 0x200700 Spec.shake_192f := by
  refine ⟨by decide,by decide,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩⟩ <;> decide +kernel
theorem constant32s : Constant 0x200778 Spec.shake_256s := by
  refine ⟨by decide,by decide,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩⟩ <;> decide +kernel
theorem constant32f : Constant 0x200750 Spec.shake_256f := by
  refine ⟨by decide,by decide,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩⟩ <;> decide +kernel

theorem paramsAt {b : Boot} {op set : BitVec 8} {xs : Bytes} (a : AtSet b op set xs s)
    (q : Constant par p) : Params s.mem par p := by
  obtain ⟨lo,hi,k⟩ := q
  have val : ∀ x n, par ≤ x → x+n ≤ par+36 → s.mem.readLE x n = rom.readLE x n := by
    intro x n l u
    apply le_eq
    intro i bi ei
    rw [a.const _ (by omega),mappedByte,ite_eq_right (by omega)]
    change (if i < 0x200000 then _ else if i < 0x200200 then _
      else if i < 0x2034ec then BitVec.ofNat 8 (roTail[i-0x200260]?.getD 0) else _) = _
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    rfl
  have rd : s.mem.accessible par 36 false :=
    readAccess _ ⟨0x200000,0x34ec,false⟩ _ _ (by rw [a.regs];simp [regions]) (by change 0x200000 ≤ par;omega) (by change par+36 ≤ 0x200000+0x34ec;omega) (by decide)
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,lo,hi,rd⟩
  all_goals rw [val _ _ (by omega) (by omega)]
  exact k.fixed.size
  exact k.fixed.depth
  exact k.fixed.height
  exact k.fixed.level
  exact k.fixed.trees
  exact k.digest
  exact k.high

end Verify
end HarnessX86.Process

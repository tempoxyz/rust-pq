import HarnessX86.ZDigits
import HarnessX86.ZPair
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

/-- The base_2b header, spills and copied address are all disjoint
from the material needed when building the hypertree. -/
def digitArea (v : Z) (sp : Nat) := [(sp+v.s.tmp,sp+v.s.tmp+24),(sp+v.s.a4,sp+v.s.a4+4),
  (sp+v.s.kp,sp+v.s.kp+8),(sp+v.s.b.maskAt,sp+v.s.b.maskAt+4),
  (sp+v.s.a,sp+v.s.a+8),(sp+v.s.out,sp+v.s.out+8)]

def later (v : Z) (sp : Nat) := addrArea v sp ++ digitArea v sp

structure Safe (v : Z) : Prop where
  shape : Shape v
  old : ∀ sp, Outside (sp+v.s.out) 8 (addrArea v sp)
  tail : ∀ sp, Outside (sp+v.s.ad) 20 (digitArea v sp) ∧ Outside (sp+v.s.ad2) 20 (digitArea v sp) ∧
    Outside (sp+v.s.pk) v.n (digitArea v sp)
  keep : ∀ sp, Outside (sp+v.s.k) 8 (later v sp) ∧ Outside (sp+v.s.md) 8 (later v sp) ∧
    Outside (sp+v.s.hp) 8 (later v sp) ∧ Outside (sp+v.s.len) 8 (later v sp) ∧
    Outside (sp+v.s.shift) 16 (later v sp) ∧ Outside (sp+v.s.par) 8 (later v sp) ∧
    Outside (sp+v.s.sk) v.n (later v sp) ∧ Outside (sp+v.s.r) v.n (later v sp)
  top : ∀ sp a n, a+n≤sp ∨ sp+v.s.save≤a → Outside a n (later v sp)

macro "z_safe " b:term : tactic => `(tactic| (
  refine ⟨$b,?_,?_,?_,?_⟩
  all_goals intros; simp [addrArea,digitArea,later,SignF.S.tmp,Z.s,SignHT.H.s,SignHT.H.c] at * <;> omega))

theorem safe16 : Safe z16 := by z_safe shape16
theorem safe24 : Safe z24 := by z_safe shape24
theorem safe32 : Safe z32 := by z_safe shape32

def More (v : Z) : Prop :=
  ∀ (s t : State) (sp out a ptr T L : Nat), core v s sp out a ptr T L → saved s t →
    t.regs 4=s.regs 4 → t.regs 9=s.regs 9 → core v t sp out a ptr T L

macro "z_more" : tactic => `(tactic| (
  intro s t sp out a ptr T L c k h4 h9
  simpa [core,retain,SignF.S.leafReg,h4,h9,k.r5,k.r13,k.r14,k.r15] using c))

theorem more16 : More z16 := by z_more
theorem more24 : More z24 := by z_more
theorem more32 : More z32 := by z_more

end PrfMsg
end HarnessX86.Process

import HarnessX86.ZRanges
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

structure Slots (v : Z) (sp out a L : Nat) (m : Memory) : Prop where
  dest : m.readLE (sp+v.s.out) 8=out
  level : m.readLE (sp+v.s.a) 8=a
  four : m.readLE (sp+v.s.a4) 4=a
  leaf : m.readLE (sp+v.s.kp) 8=L
  mask : m.readLE (sp+v.s.b.maskAt) 4=2^a-1
  cap : m.readLE (sp+v.s.tmp) 8=0
  first : m.readLE (sp+v.s.tmp+8) 8=4
  size : m.readLE (sp+v.s.tmp+16) 8=0

def InitFacts (v : Z) : Prop :=
  ∀ (m : Memory) (sp out a L : Nat), out<2^47 → a≤14 → L<2^32 →
    (v.n≠32 → m.readLE (sp+v.s.out) 8=out) → (v.n=16 → m.readLE (sp+v.s.a) 8=a) →
    let m' := digitMem v m sp out a L
    MemFrame m m' (digitArea v sp) ∧ Slots v sp out a L m'

macro "z_facts" : tactic => `(tactic| (
  intro m sp out a L ob ub lb dest level
  have := Nat.pow_le_pow_right (by decide : 0<2) ub
  simp [digitMem,SignF.S.tmp,Nat.add_assoc] at dest level ⊢
  constructor
  · repeat apply memFrame_write_in _ _ _ _ (by simp [digitArea,SignF.S.tmp] <;> intros <;> omega)
    exact MemFrame.refl _ _
  · constructor <;> simp [SignF.S.tmp,Nat.add_assoc]
    all_goals repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals first | assumption | omega))

theorem facts16 : InitFacts z16 := by z_facts
theorem facts24 : InitFacts z24 := by z_facts
theorem facts32 : InitFacts z32 := by z_facts

structure Execute (v : Z) : Prop where
  safe : Safe v
  form : Form v
  clone : Duplicate v
  more : More v
  digits : Digits v
  facts : InitFacts v
  index : v.s.b.widthAt=v.s.a ∧ v.s.b.widthN=8 ∧ v.s.b.sourceAt=v.s.md ∧
    v.s.b.lenAt=v.s.len ∧ v.s.b.countAt=v.s.k

theorem execute16 : Execute z16 :=
  ⟨safe16,form16,duplicate16,more16,digits16,facts16,by decide⟩
theorem execute24 : Execute z24 :=
  ⟨safe24,form24,duplicate24,more24,digits24,facts24,by decide⟩
theorem execute32 : Execute z32 :=
  ⟨safe32,form32,duplicate32,more32,digits32,facts32,by decide⟩
end PrfMsg
end HarnessX86.Process

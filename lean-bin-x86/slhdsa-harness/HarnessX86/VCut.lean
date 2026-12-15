import HarnessX86.VLeaf
import HarnessX86.VNumbers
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

def cutMem (v : V) (m : Memory) (sp ptr md : Nat) :=
  let m := m.writeLE (sp+v.dp) 8 ptr
  if v.n=32 then m.writeLE (sp+104) 8 md else m

def initially (v : V) (s : State) (par w fs a : Nat) : Prop :=
  s.regs v.pr = BitVec.ofNat 64 par ∧ s.regs v.xr = BitVec.ofNat 64 w ∧
  s.regs 15 = BitVec.ofNat 64 fs ∧ s.regs v.ar = BitVec.ofNat 64 a

def Parse (v : V) (a k h hp len md nb lb : Nat) : Prop :=
  ∀ (s : State) (sp ptr par w fs : Nat), s.rip = BitVec.ofNat 64 v.hm →
    s.regs 4 = BitVec.ofNat 64 (sp-16) → initially v s par w fs a →
    16 ≤ sp → sp+v.frame ≤ 2^47 → s.mem.accessible sp v.frame true →
    par+20 ≤ 2^47 → s.mem.accessible (par+16) 4 false → s.mem.readLE (par+16) 4 = h →
    s.mem.readLE (sp+v.hp) 8 = hp → s.mem.readLE (sp+v.hp) 4 = hp →
    s.mem.readLE (sp+v.ka) 8 = k → s.mem.readLE (sp+v.ho+8) 8 = ptr →
    s.mem.readLE (sp+v.ho+16) 8 = len → ptr+len ≤ sp-16 → s.mem.accessible ptr len false →
    ReachesRet image (BitVec.ofNat 64 v.leaf) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 8 = BitVec.ofNat 64 (field s.mem (ptr+(md+nb)) lb) ∧
      latch v t w fs a (field s.mem (ptr+md) nb % 2^(h-hp)) ∧
      (v.n≠16 → t.regs v.keepHp = BitVec.ofNat 64 hp) ∧
      (v.n≠32 → t.regs 12 = BitVec.ofNat 64 md) ∧
      t.mem = cutMem v s.mem sp ptr md


abbrev V.nbReg (v : V) := if v.n=32 then 2 else 0

def middle (v : V) (s : State) (sp w fs a k h hp len md nb T : Nat) :=
  s.regs 4 = BitVec.ofNat 64 sp ∧ latch v s w fs a T ∧
  (v.n≠32 → s.regs 12 = BitVec.ofNat 64 md) ∧
  s.regs v.nbReg = BitVec.ofNat 64 nb ∧ s.regs 1 = BitVec.ofNat 64 (h-hp) ∧
  s.regs 6 = BitVec.ofNat 64 (a*k/8) ∧ s.regs 7 = BitVec.ofNat 64 (md-a*k/8) ∧
  s.regs 9 = BitVec.ofNat 64 len ∧ s.regs 10 = BitVec.ofNat 64 (md+nb)

def TreeField (v : V) (a k h hp len md nb : Nat) : Prop :=
  ∀ (s : State) (sp ptr par w fs : Nat), s.rip = BitVec.ofNat 64 v.hm →
    s.regs 4 = BitVec.ofNat 64 (sp-16) → initially v s par w fs a →
    16 ≤ sp → sp+v.frame ≤ 2^47 → s.mem.accessible sp v.frame true →
    par+20 ≤ 2^47 → s.mem.accessible (par+16) 4 false → s.mem.readLE (par+16) 4 = h →
    s.mem.readLE (sp+v.hp) 8 = hp → s.mem.readLE (sp+v.hp) 4 = hp →
    s.mem.readLE (sp+v.ka) 8 = k → s.mem.readLE (sp+v.ho+8) 8 = ptr →
    s.mem.readLE (sp+v.ho+16) 8 = len → ptr+len ≤ sp-16 → s.mem.accessible ptr len false →
    ReachesRet image (BitVec.ofNat 64 v.decode) s fun t =>
      middle v t sp w fs a k h hp len md nb (field s.mem (ptr+md) nb) ∧
      t.mem = cutMem v s.mem sp ptr md

def LeafField (v : V) (a k h hp len md nb lb : Nat) : Prop :=
  ∀ (s : State) (sp ptr w fs T : Nat), s.rip = BitVec.ofNat 64 v.decode →
    middle v s sp w fs a k h hp len md nb T → T < 2^64 → sp+v.frame ≤ 2^47 →
    s.mem.accessible sp v.frame true → s.mem.readLE (sp+v.hp) 8 = hp →
    s.mem.readLE (sp+v.hp) 4 = hp → s.mem.readLE (sp+v.dp) 8 = ptr →
    ptr+len ≤ sp → s.mem.accessible ptr len false →
    ReachesRet image (BitVec.ofNat 64 v.leaf) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 8 = BitVec.ofNat 64 (field s.mem (ptr+(md+nb)) lb) ∧
      latch v t w fs a (T % 2^(h-hp)) ∧
      (v.n≠16 → t.regs v.keepHp = BitVec.ofNat 64 hp) ∧
      (v.n≠32 → t.regs 12 = BitVec.ofNat 64 md) ∧ t.mem = s.mem

def Cuts (v : V) (sp : Nat) := [(sp+v.dp,sp+v.dp+8)] ++
    (if v.n=32 then [(sp+104,sp+112)] else [])

def CutFacts (v : V) : Prop :=
  ∀ (m : Memory) (sp ptr md : Nat), ptr < 2^47 → md ≤ 64 →
    let t := cutMem v m sp ptr md
    MemFrame m t (Cuts v sp) ∧ t.readLE (sp+v.dp) 8 = ptr ∧
    (v.n=32 → t.readLE (sp+104) 8 = md) ∧
    Outside (sp+v.hp) 8 (Cuts v sp) ∧ Outside (sp+v.ka) 8 (Cuts v sp) ∧
    Outside (sp+v.sl) 8 (Cuts v sp) ∧ Outside (sp+v.dl) 8 (Cuts v sp) ∧
    Outside (sp+v.root) v.n (Cuts v sp) ∧
    (∀ a n, a+n ≤ sp → Outside a n (Cuts v sp)) ∧
    (∀ a n, Outside a n (internal v sp) → Outside a n (Cuts v sp))

macro "v_cuts " b:term : tactic => `(tactic| (
  intro m sp ptr md h k
  simp [cutMem,Cuts,internal,V.dp,$b:term]
  refine ⟨?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  · repeat' first | apply And.intro | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals intros <;> omega))

theorem cuts16 : CutFacts v16 := by v_cuts v16
theorem cuts24 : CutFacts v24 := by v_cuts v24
theorem cuts32 : CutFacts v32 := by v_cuts v32

end Verify
end HarnessX86.Process

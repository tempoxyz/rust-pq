import HarnessX86.PLayout
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}

def Copy (c : Code) :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 c.sc.done → s.regs 4=BitVec.ofNat 64 sp →
    8≤sp → sp+c.acc≤2^47 → s.mem.accessible (sp-8) 8 true → HasCopy s.mem →
    ReachesRet image 0x205990 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 (sp+c.target) ∧
      t.regs 6=BitVec.ofNat 64 (sp+c.o) ∧ t.regs 2=256#64 ∧ saved s t ∧
      t.mem=s.mem.writeLE (sp-8) 8 c.copied

def Init (c : Code) :=
  ∀ (s : State) (sp : Nat) (v : List Word), s.rip=BitVec.ofNat 64 c.copied →
    s.regs 4=BitVec.ofNat 64 sp → sp+48≤2^47 → s.mem.accessible sp 48 false →
    Keys c s.mem sp v → Warm c s v →
    ReachesRet image (BitVec.ofNat 64 c.rounds.head) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs c.rounds.idx=0#64 ∧ stable c.rounds.live s t ∧
      t.mem=s.mem ∧ W32.inRegs c.rounds t (W32.beginState v)

theorem copy16 : Copy b16 := by
  intro s sp pc h4 lo hi hw hc
  obtain ⟨g0,g1⟩ := hc
  simp only [Code.acc,Code.o,Code.target,b16,sch20a750,rd20a7e0,Nat.reduceAdd] at hi pc ⊢
  janus64_run until [0x205990]
  all_goals simp [saved,setRegF,BitVec.ofNat_add] <;> bv_omega

theorem init16 : Init b16 := by
  intro s sp v pc h4 hi hw g w
  have x4 := g 4 (by decide)
  have x5 := g 5 (by decide)
  have x6 := g 6 (by decide)
  have x7 := g 7 (by decide)
  obtain ⟨r14,r15,r12,r13⟩ := w rfl
  simp [Code.keyAt,b16,rd20a7e0] at pc x4 x5 x6 x7 ⊢
  janus64_run until [0x20a7e0]
  all_goals simp [stable,W32.inRegs,W32.beginState,setRegF,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  simpa using r15

theorem copy24 : Copy b24 := by
  intro s sp pc h4 lo hi hw hc
  obtain ⟨g0,g1⟩ := hc
  simp only [Code.acc,Code.o,Code.target,b24,sch210b30,rd210bc0,Nat.reduceAdd] at hi pc ⊢
  janus64_run until [0x205990]
  all_goals simp [saved,setRegF,BitVec.ofNat_add] <;> bv_omega

theorem init24 : Init b24 := by
  intro s sp v pc h4 hi hw g w
  have x0 := g 0 (by decide)
  have x1 := g 1 (by decide)
  have x2 := g 2 (by decide)
  have x3 := g 3 (by decide)
  have x4 := g 4 (by decide)
  have x5 := g 5 (by decide)
  have x6 := g 6 (by decide)
  have x7 := g 7 (by decide)
  simp [Code.keyAt,b24,rd210bc0] at pc x0 x1 x2 x3 x4 x5 x6 x7 ⊢
  janus64_run until [0x210bc0]
  all_goals simp [stable,W32.inRegs,W32.beginState,setRegF]

theorem copy32 : Copy b32 := by
  intro s sp pc h4 lo hi hw hc
  obtain ⟨g0,g1⟩ := hc
  simp only [Code.acc,Code.o,Code.target,b32,sch2172c0,rd217350,Nat.reduceAdd] at hi pc ⊢
  janus64_run until [0x205990]
  all_goals simp [saved,setRegF,BitVec.ofNat_add] <;> bv_omega

theorem init32 : Init b32 := by
  intro s sp v pc h4 hi hw g w
  have x0 := g 0 (by decide)
  have x1 := g 1 (by decide)
  have x2 := g 2 (by decide)
  have x3 := g 3 (by decide)
  have x4 := g 4 (by decide)
  have x5 := g 5 (by decide)
  have x6 := g 6 (by decide)
  have x7 := g 7 (by decide)
  simp [Code.keyAt,b32,rd217350] at pc x0 x1 x2 x3 x4 x5 x6 x7 ⊢
  janus64_run until [0x217350]
  all_goals simp [stable,W32.inRegs,W32.beginState,setRegF]

end Sha.Portable
end HarnessX86.Process

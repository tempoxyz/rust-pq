import HarnessX86.CPrf
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}
variable {ds : List Nat}

def End (r : C) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 r.done →
    s.regs 4 = BitVec.ofNat 64 sp → sp%16=0 → sp+r.v.save ≤ 2^47 → s.mem.accessible sp r.v.save true →
    ReachesRet image (BitVec.ofNat 64 r.v.chain.pc) s fun t =>
      saved s t ∧ t.regs 4=s.regs 4 ∧ t.mem=copyMem s.mem (sp+r.aa) (sp+r.x) r.n

def Turn (r : C) : Prop :=
  ∀ (s : State) (sp i : Nat), s.rip=BitVec.ofNat 64 r.v.chain.done →
    s.regs 4=BitVec.ofNat 64 sp → s.regs r.tag=BitVec.ofNat 64 i →
    i<r.wlen → sp+r.v.save ≤ 2^47 → s.mem.accessible sp r.v.save true →
    s.mem.readLE (sp+r.total) 8=r.wlen →
    ReachesRet image (BitVec.ofNat 64 (if i+1=r.wlen then r.outer else r.row)) s fun t =>
      Stream.Keep r.tag s t ∧ t.regs 6=s.regs 6 ∧ t.regs 2=s.regs 2 ∧
      t.regs r.tag=BitVec.ofNat 64 (i+1) ∧ t.mem=s.mem

macro "sc_end " v:term " until " pc:num " from " src:num " at " dst:num " via " st:ident : tactic => `(tactic| (
  intro s sp hp h4 al hi hw
  simp only [$v:term] at hi hw
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [$pc]
  all_goals simp [saved,setRegF,h4]
  all_goals exact $st s.mem (sp+$src) (sp+$dst)))

macro "sc_turn " v:term " to " row0:num stop:num : tactic => `(tactic| (
  intro s sp i hp h4 reg hi top wr total
  simp only [$v:term,C.wlen,Nat.reduceMul,Nat.reduceAdd] at reg hi top wr total ⊢
  janus64_run until [$row0,$stop]
  all_goals
    split <;> first | apply ReachesRet.done rfl | bv_omega
    refine ⟨?_,rfl,rfl,?_,rfl⟩
    · intro w hw ne; simp [setRegF,ne]
    · simp [setRegF] <;> bv_omega))

theorem end16 : End c16 := by sc_end c16 until 0x219d5d from 720 at 160 via store16
theorem turn16 : Turn c16 := by sc_turn c16 to 0x219996 0x219dda
theorem end24 : End c24 := by sc_end c24 until 0x21d89b from 32 at 224 via store24
theorem turn24 : Turn c24 := by sc_turn c24 to 0x21d460 0x21d92c
theorem end32 : End c32 := by sc_end c32 until 0x2211bb from 48 at 208 via store32
theorem turn32 : Turn c32 := by sc_turn c32 to 0x220d7f 0x221252

structure Body (r : C) : Prop extends Pre r where
  finish : End r
  turn : Turn r
  disjoint : ∀ sp, Outside (sp+r.x) r.n (logArea r sp)
  registers : 3≠r.tag ∧ 15≠r.tag ∧ r.ar≠r.tag ∧ r.layerReg≠r.tag ∧ 13≠r.tag ∧
    (r.layerReg=2 ∨ r.layerReg=13)

theorem body16 : Body c16 :=
  ⟨pre16,end16,turn16,by intro sp;simp [logArea] <;> omega,by decide⟩
theorem body24 : Body c24 :=
  ⟨pre24,end24,turn24,by intro sp;simp [logArea] <;> omega,by decide⟩
theorem body32 : Body c32 :=
  ⟨pre32,end32,turn32,by intro sp;simp [logArea] <;> omega,by decide⟩

end SignChain
end HarnessX86.Process

import HarnessX86.PrfMsg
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

abbrev Z.pub (v : Z) := Verify.seed+2*v.n
abbrev Z.root (v : Z) := Verify.seed+3*v.n

def args (v : Z) (s : State) (sp par a n : Nat) : Prop :=
  s.regs 4=BitVec.ofNat 64 (sp-24) ∧ s.regs 12=BitVec.ofNat 64 par ∧
  s.regs 7=BitVec.ofNat 64 (sp+v.s.ho) ∧ s.regs 6=BitVec.ofNat 64 n ∧
  s.regs 2=BitVec.ofNat 64 (sp+v.s.r) ∧ s.regs 1=BitVec.ofNat 64 v.pub ∧
  s.regs 8=BitVec.ofNat 64 v.root ∧ s.regs 9=BitVec.ofNat 64 a

def Call (v : Z) : Prop :=
  ∀ (s : State) (sp par a len n : Nat), s.rip=BitVec.ofNat 64 v.preHash →
    s.regs 4=BitVec.ofNat 64 sp → s.regs 3=BitVec.ofNat 64 len → s.regs 14=BitVec.ofNat 64 a →
    24≤sp → sp+v.s.save≤2^47 → par+36≤sp-24 → len<2^47 →
    s.mem.accessible (sp-24) (24+v.s.save) true → s.mem.accessible par 36 false →
    s.mem.readLE (sp+v.s.par) 8=par → s.mem.readLE (par+8) 8=n →
    ReachesRet image (BitVec.ofNat 64 v.s.v.h.pc) s fun t =>
      args v t sp par a n ∧ t.regs 5=s.regs 5 ∧
      t.mem=(s.mem.writeLE (sp-16) 8 len).writeLE (sp-24) 8 v.hm

macro "prf_call " dst:num : tactic => `(tactic| (
  intro s sp par a len n pc h4 h3 h14 lo hi bp size wr rd p k
  simp at hi wr p
  janus64_run until [$dst]
  all_goals
    simp [args,Z.pub,Z.root,Verify.seed,inputBase,setRegF,h14] <;> try bv_omega
  all_goals repeat' apply And.intro
  all_goals bv_omega))

theorem call16 : Call z16 := by prf_call 0x21a9e0
theorem call24 : Call z24 := by prf_call 0x21df90
theorem call32 : Call z32 := by prf_call 0x2218c0
end PrfMsg
end HarnessX86.Process

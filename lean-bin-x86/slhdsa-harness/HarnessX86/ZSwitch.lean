import HarnessX86.ZLoop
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

def Switch (v : Z) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 v.secret.done → s.regs 4=BitVec.ofNat 64 sp →
    ReachesRet image (BitVec.ofNat 64 v.neg) s fun t =>
      t.regs 4=s.regs 4 ∧ t.regs 3=s.regs 3 ∧ t.regs 5=s.regs 5 ∧ t.regs 13=s.regs 13 ∧
      t.regs 14=s.regs 14 ∧ t.regs 0=s.regs 0 ∧ AtNonce v t 0 ∧ t.mem=s.mem

def StartMsg (v : Z) : Prop :=
  ∀ (s : State) (sp len : Nat), s.rip=BitVec.ofNat 64 v.negEnd →
    s.regs 4=BitVec.ofNat 64 sp → s.regs 3=BitVec.ofNat 64 len → 0<len → len<2^47 →
    ReachesRet image (BitVec.ofNat 64 v.msg) s fun t =>
      t.regs 4=s.regs 4 ∧ t.regs 3=s.regs 3 ∧ t.regs 5=s.regs 5 ∧ t.regs 13=s.regs 13 ∧
      t.regs 14=s.regs 14 ∧ t.regs 0=s.regs 0 ∧ t.regs 12=0 ∧
      t.regs 15=BitVec.ofNat 64 (sp+v.acc) ∧ t.mem=s.mem

macro "prf_switch " dst:num : tactic => `(tactic| (
  intro s sp pc h4
  janus64_run until [$dst]
  all_goals rfl))

macro "prf_msg_start " hd:num " or " stop:num : tactic => `(tactic| (
  intro s sp len pc h4 h3 p u
  janus64_run until [$hd,$stop]
  all_goals bv_omega))

theorem switch16 : Switch z16 := by prf_switch 0x219175
theorem start16 : StartMsg z16 := by prf_msg_start 0x2193ac or 0x2191dc
theorem switch24 : Switch z24 := by prf_switch 0x21cc15
theorem start24 : StartMsg z24 := by prf_msg_start 0x21ce3c or 0x21cc7c
theorem switch32 : Switch z32 := by prf_switch 0x220515
theorem start32 : StartMsg z32 := by prf_msg_start 0x22073c or 0x22057c
end PrfMsg
end HarnessX86.Process

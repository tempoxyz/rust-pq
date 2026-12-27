import HarnessX86.JConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Serialize
open Arena
variable {v : J} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i a n k x y off origin ptr cap d ret len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def header (m : Memory) (d : Nat) :=
  ((m.writeLE d 8 0).writeLE (d+8) 8 1).writeLE (d+16) 8 0

def request (v : J) (z : Args) (t : State) (len n : Nat) :=
  t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (z.sp+v.vec) ∧
  Method.reserve8.args t len n

def Init (v : J) : Prop :=
  ∀ (s : State) (z : Args), s.rip=BitVec.ofNat 64 v.entry → s.regs 4=BitVec.ofNat 64 z.sp →
    120≤z.sp → z.sp+v.save≤2^47 → s.mem.accessible (z.sp-120) (120+v.save) true →
    ReachesRet image 0x208a00 s fun t =>
      request v z t 0 v.n ∧ saved s t ∧ t.mem=(header s.mem (z.sp+v.vec)).writeLE (z.sp-8) 8 v.first

macro "js_init " v:term : tactic => `(tactic| (
  intro s z pc h4 lo hi wr
  simp [$v:term] at hi wr
  janus64_run until [0x208a00]
  all_goals simp [request,Method.args,header,saved,setRegF,Nat.add_assoc] <;> try bv_omega))

theorem init_k16 : Init k16 := by js_init k16
theorem init_k24 : Init k24 := by js_init k24
theorem init_k32 : Init k32 := by js_init k32
theorem init_s16 : Init s16 := by js_init s16
theorem init_s24 : Init s24 := by js_init s24
theorem init_s32 : Init s32 := by js_init s32
end Serialize
end HarnessX86.Process

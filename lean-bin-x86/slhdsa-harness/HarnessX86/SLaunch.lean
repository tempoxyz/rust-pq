import HarnessX86.SEnv
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignF
open Arena
variable {v : S} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def Launch (v : S) : Prop :=
  ∀ (z : Args) (s : State) (x j : Nat), s.rip = BitVec.ofNat 64 v.start →
    s.regs 4 = BitVec.ofNat 64 z.sp → s.regs 2 = BitVec.ofNat 64 x →
    s.regs v.jr = BitVec.ofNat 64 j → j < 14 →
    8 ≤ z.sp → z.sp+v.save ≤ 2^47 → s.mem.accessible (z.sp-8) 8 true →
    ReachesRet image (BitVec.ofNat 64 v.node.pc) s fun t =>
      saved s t ∧ t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧ Node.In (z.sub v) t x j ∧
      t.mem = s.mem.writeLE (z.sp-8) 8 v.sibling.pc

macro "sf_launch " v:term " until " pc:num : tactic => `(tactic| (
  intro z s x j hp h4 h2 hj jl lo hi wr
  simp only [$v:term] at hj hi
  janus64_run until [$pc]
  all_goals
    refine ⟨by simp [saved,setRegF],?_,⟨?_,?_,?_,?_,?_,?_⟩⟩ <;>
      (try simp [Args.sub,S.tmp,setRegF,h2,hj]) <;> bv_omega))

theorem launch16 : Launch s16 := by sf_launch s16 until 0x21ae90
theorem launch24 : Launch s24 := by sf_launch s24 until 0x21e420
theorem launch32 : Launch s32 := by sf_launch s32 until 0x221d50

end SignF
end HarnessX86.Process

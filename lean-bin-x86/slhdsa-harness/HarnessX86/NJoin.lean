import HarnessX86.NChildren
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Node
open X (fits)
variable {n : N} {z : Args} {p : Spec.Params} {i j h k a b d sp ret : Nat} {m m1 m2 : Memory}
  {s t u : State} {rs : List (Nat × Nat)}

def Join (n : N) : Prop :=
  ∀ (z : Args) (s : State), s.rip = BitVec.ofNat 64 n.right → s.regs 4 = BitVec.ofNat 64 z.sp →
    ready n z s → 8 ≤ z.sp → z.sp+n.frame ≤ 2^47 → s.mem.accessible (z.sp-8) 8 true →
    ReachesRet image (BitVec.ofNat 64 n.pair.entry) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7 = BitVec.ofNat 64 z.dst ∧
      t.regs 6 = BitVec.ofNat 64 z.pk ∧ t.regs 2 = BitVec.ofNat 64 (z.sp+n.header) ∧
      t.regs 1 = BitVec.ofNat 64 (z.sp+n.tmp) ∧ t.regs 8 = BitVec.ofNat 64 (z.sp+n.off) ∧
      t.mem = s.mem.writeLE (z.sp-8) 8 n.joined

def Jump (n : N) : Prop :=
  ∀ s : State, s.rip = BitVec.ofNat 64 n.joined →
    ReachesRet image (BitVec.ofNat 64 n.ep) s fun t => t.regs = s.regs ∧ t.mem = s.mem

macro "nd_join " pc0:num : tactic => `(tactic| (
  rintro z s pc h4 ⟨⟨h3,h14,h15⟩,h12⟩ lo up hw
  simp [N.frame,N.save] at up
  janus64_run until [$pc0]
  all_goals
    simp [N.tmp,N.header,h12]
    repeat' apply And.intro
    all_goals bv_omega))

theorem join16 : Join n16 := by nd_join 0x21c3e0
theorem jump16 : Jump n16 := by
  intro s pc
  janus64_run
theorem join24 : Join n24 := by nd_join 0x21fc00
theorem jump24 : Jump n24 := by
  intro s pc
  janus64_run
theorem join32 : Join n32 := by nd_join 0x2234b0
theorem jump32 : Jump n32 := by
  intro s pc
  janus64_run

end Node
end HarnessX86.Process

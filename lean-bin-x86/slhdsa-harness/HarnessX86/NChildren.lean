import HarnessX86.NEnv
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

def mid (z : Args) (s : State) (i h : Nat) :=
  regs z s ∧ s.regs 12 = BitVec.ofNat 64 i ∧ s.regs 5 = BitVec.ofNat 64 h ∧
    s.regs 13 = BitVec.ofNat 64 z.ad

def ready (n : N) (z : Args) (s : State) :=
  regs z s ∧ s.regs 12 = BitVec.ofNat 64 (z.sp+n.off)

theorem mid.pass (r : mid z s i h) (sv : saved s t) : mid z t i h :=
  ⟨r.1.pass sv,sv.r12.trans r.2.1,sv.r5.trans r.2.2.1,sv.r13.trans r.2.2.2⟩

theorem ready.pass (r : ready n z s) (sv : saved s t) : ready n z t :=
  ⟨r.1.pass sv,sv.r12.trans r.2⟩

def Left (n : N) : Prop :=
  ∀ (z : Args) (s : State) (i h : Nat), s.rip = BitVec.ofNat 64 n.fork →
    Branch z s i (h+1) → 8 ≤ z.sp → z.sp+n.frame ≤ 2^47 → 2*i+1 < 2^32 → h+1 < 2^32 →
    s.mem.accessible (z.sp-8) 8 true →
    ReachesRet image (BitVec.ofNat 64 n.pc) s fun t =>
      In (child n z n.tmp) t (2*i) h ∧ mid z t i h ∧ t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧
      t.mem = s.mem.writeLE (z.sp-8) 8 n.left

def Right (n : N) : Prop :=
  ∀ (z : Args) (s : State) (i h : Nat), s.rip = BitVec.ofNat 64 n.left →
    s.regs 4 = BitVec.ofNat 64 z.sp → mid z s i h → 8 ≤ z.sp → z.sp+n.frame ≤ 2^47 →
    2*i+1 < 2^32 → h+1 < 2^32 → s.mem.accessible (z.sp-8) 8 true →
    ReachesRet image (BitVec.ofNat 64 n.pc) s fun t =>
      In (child n z n.off) t (2*i+1) h ∧ ready n z t ∧ t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧
      t.mem = s.mem.writeLE (z.sp-8) 8 n.right

macro "nd_left " start:num : tactic => `(tactic| (
  rintro z s i h pc ⟨⟨h3,h14,h15⟩,h4,h9,h2,h1,_,_,_⟩ lo up hi hh hw
  simp [N.frame,N.save] at up
  janus64_run until [$start]
  refine ⟨?_,?_,by bv_omega⟩
  · constructor <;> simp [child,N.tmp,setRegF,h9,h14,h15,h3] <;> bv_omega
  · simp [mid,regs,setRegF,h3,h14,h15,h2,h9];bv_omega))

macro "nd_right " start:num : tactic => `(tactic| (
  rintro z s i h pc h4 ⟨⟨h3,h14,h15⟩,h12,h5,h13⟩ lo up hi hh hw
  simp [N.frame,N.save] at up
  janus64_run until [$start]
  refine ⟨?_,?_,by bv_omega⟩
  · constructor <;> simp [child,setRegF,h5,h13,h15,h3] <;> bv_omega
  · simp [ready,regs,setRegF,h3,h14,h15,h4] <;> bv_omega))

theorem left16 : Left n16 := by nd_left 0x21ae90
theorem right16 : Right n16 := by nd_right 0x21ae90
theorem left24 : Left n24 := by nd_left 0x21e420
theorem right24 : Right n24 := by nd_right 0x21e420
theorem left32 : Left n32 := by nd_left 0x221d50
theorem right32 : Right n32 := by nd_right 0x221d50

end Node
end HarnessX86.Process

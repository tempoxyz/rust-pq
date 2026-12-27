import HarnessX86.NEnter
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

def secret (n : N) (z : Args) (i : Nat) (m : Memory) :=
  let a := z.sp+n.off
  let m := (m.writeLE (a+8) 4 0).writeLE a 8 z.tree
  let m := (m.writeLE (a+12) 4 6).writeLE (a+16) 4 z.kp
  let m := (m.writeLE (a+20) 4 0).writeLE (a+24) 4 i
  m.writeLE (z.sp-8) 8 n.derived

def First (n : N) : Prop :=
  ∀ (z : Args) (s : State) (i : Nat), s.rip = BitVec.ofNat 64 n.leaf →
    Branch z s i 0 → 8 ≤ z.sp → z.sp+n.frame ≤ 2^47 → i < 2^32 → z.kp < 2^32 → z.tree < 2^64 →
    s.mem.accessible (z.sp-8) (8+n.frame) true →
    ReachesRet image (BitVec.ofNat 64 n.one.entry) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (z.sp+n.tmp) ∧
      t.regs 6 = BitVec.ofNat 64 z.pk ∧ t.regs 2 = BitVec.ofNat 64 (z.sp+n.off) ∧
      t.regs 1 = BitVec.ofNat 64 z.sk ∧ regs z t ∧ t.regs 12 = BitVec.ofNat 64 (z.sp+n.tmp) ∧
      t.mem = secret n z i s.mem

def Second (n : N) : Prop :=
  ∀ (z : Args) (s : State), s.rip = BitVec.ofNat 64 n.derived → s.regs 4 = BitVec.ofNat 64 z.sp →
    regs z s → s.regs 12 = BitVec.ofNat 64 (z.sp+n.tmp) →
    8 ≤ z.sp → z.sp+n.frame ≤ 2^47 → s.mem.accessible (z.sp-8) 8 true →
    ReachesRet image (BitVec.ofNat 64 n.one.entry) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7 = BitVec.ofNat 64 z.dst ∧
      t.regs 6 = BitVec.ofNat 64 z.pk ∧ t.regs 2 = BitVec.ofNat 64 (z.sp+n.header) ∧
      t.regs 1 = BitVec.ofNat 64 (z.sp+n.tmp) ∧ t.mem = s.mem.writeLE (z.sp-8) 8 n.ep

macro "nd_first " pc0:num : tactic => `(tactic| (
  rintro z s i pc ⟨⟨h3,h14,h15⟩,h4,_,h2,_,h6,h0,h7⟩ lo up bi bk bt hw
  simp [N.frame,N.save] at up hw
  janus64_run until [$pc0]
  all_goals
    simp [secret,N.tmp,regs,setRegF,h3,h14,h15,h4,Nat.add_assoc,
      Nat.mod_eq_of_lt (show i < 4294967296 from bi),
      Nat.mod_eq_of_lt (show z.kp < 4294967296 from bk),Nat.mod_eq_of_lt bt]
    repeat' apply And.intro
    all_goals bv_omega))

macro "nd_second " pc0:num : tactic => `(tactic| (
  rintro z s pc h4 ⟨h3,h14,h15⟩ h12 lo up hw
  simp [N.frame,N.save] at up
  janus64_run until [$pc0]
  all_goals
    simp [N.tmp,N.header,h12]
    repeat' apply And.intro
    all_goals bv_omega))

theorem first16 : First n16 := by nd_first 0x21acf0
theorem second16 : Second n16 := by nd_second 0x21acf0
theorem first24 : First n24 := by nd_first 0x21e2a0
theorem second24 : Second n24 := by nd_second 0x21e2a0
theorem first32 : First n32 := by nd_first 0x221bd0
theorem second32 : Second n32 := by nd_second 0x221bd0

end Node
end HarnessX86.Process

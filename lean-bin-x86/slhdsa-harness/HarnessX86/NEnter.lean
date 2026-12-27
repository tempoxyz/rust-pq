import HarnessX86.NConfig
import HarnessX86.Spill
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

abbrev pushes := [3,12,13,14,15,5]

def addrMem (m : Memory) (a tree kind kp h i : Nat) :=
  let m := (m.writeLE a 8 tree).writeLE (a+8) 8 kind
  let m := (m.writeLE (a+16) 4 kp).writeLE (a+20) 4 h
  m.writeLE (a+24) 4 i

def init (n : N) (z : Args) (s : State) (h i : Nat) :=
  addrMem (spill s (z.sp+n.save) pushes) (z.sp+n.header) z.tree 0x300000000 z.kp h i

def Enter (n : N) : Prop :=
  ∀ (s : State) (z : Args) (i h : Nat), s.rip = BitVec.ofNat 64 n.pc →
    s.regs 4 = BitVec.ofNat 64 (z.sp+n.frame-8) → In z s i h → z.sp+n.frame ≤ 2^47 →
    i < 2^32 → h < 2^32 → s.mem.accessible z.sp n.frame true → z.sp+n.frame ≤ z.ad →
    z.ad+20 ≤ 2^47 → s.mem.accessible z.ad 20 false → s.mem.readLE z.ad 8 = z.tree →
    s.mem.readLE (z.ad+8) 8 = 0x300000000 → s.mem.readLE (z.ad+8) 4 = 0 →
    s.mem.readLE (z.ad+16) 4 = z.kp → z.kp < 2^32 →
    ReachesRet image (BitVec.ofNat 64 (if h=0 then n.leaf else n.fork)) s fun t =>
      Branch z t i h ∧ t.mem = init n z s h i

def Return (n : N) : Prop :=
  ∀ (s t : State) (sp ret : Nat), t.rip = BitVec.ofNat 64 n.ep →
    t.regs 4 = BitVec.ofNat 64 sp → sp+n.frame ≤ 2^47 → ret < 2^47 →
    t.mem.accessible (sp+n.save) 56 true → slots s t.mem (sp+n.save) pushes →
    t.mem.readLE (sp+n.frame-8) 8 = ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 (sp+n.frame) ∧ saved s u ∧ u.mem = t.mem

macro "nd_enter " a:num b:num : tactic => `(tactic| (
  rintro s z i h pc h4 ⟨h7,h6,h2,h1,h8,h9⟩ up ib hb hw lo top rd tr ky layer kp kb
  simp [N.frame,N.save,Nat.add_assoc] at h4 up hw lo ⊢
  janus64_run until [$a,$b]
  all_goals
    split <;> first | apply ReachesRet.done rfl | bv_omega
    simp [Branch,regs,init,addrMem,N.header,spill,pushes,Nat.add_assoc,setRegF,h7,h6,h2,h1,h8,h9,
      Nat.mod_eq_of_lt (show i < 4294967296 from ib),Nat.mod_eq_of_lt (show h < 4294967296 from hb),
      Nat.mod_eq_of_lt (show z.kp < 4294967296 from kb)]
    repeat' apply And.intro
    all_goals bv_omega))

macro "nd_return" : tactic => `(tactic| (
  intro s t sp ret pc h4 hs hr hw h ra
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [N.frame,N.save,Nat.add_assoc] at g3 g12 g13 g14 g15 g5 ra hw hs ⊢
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega))

theorem enter16 : Enter n16 := by nd_enter 0x21af29 0x21aed0
theorem ret16 : Return n16 := by nd_return
theorem enter24 : Enter n24 := by nd_enter 0x21e4b7 0x21e460
theorem ret24 : Return n24 := by nd_return
theorem enter32 : Enter n32 := by nd_enter 0x221de9 0x221d90
theorem ret32 : Return n32 := by nd_return

end Node
end HarnessX86.Process

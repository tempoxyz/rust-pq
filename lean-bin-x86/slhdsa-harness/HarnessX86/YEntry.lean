import HarnessX86.YLayout
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tree
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open X (fits Regs Args)
variable {pk sk : Bytes} {p : Spec.Params} {z : Args} {h j side : Nat}
variable {c : Code}

structure In (c : Code) (z : Args) (s : State) (i h : Nat) : Prop extends Regs z s i h where
  r4 : s.regs 4=BitVec.ofNat 64 z.sp
  layer : s.regs c.layer=BitVec.ofNat 64 z.layer

def Enter (c : Code) : Prop :=
  ∀ (z : Args) (s : State) (i h : Nat), s.rip=BitVec.ofNat 64 c.entry →
    s.regs 4=BitVec.ofNat 64 (z.sp+c.frame-8) → Regs z s i h →
    z.sp+c.frame+4≤2^47 → h<2^32 → z.layer<2^32 →
    s.mem.accessible z.sp (c.frame+4) true → s.mem.readLE (z.sp+c.frame) 4=z.layer →
    ReachesRet image (BitVec.ofNat 64 (if h=0 then c.leaf else c.body)) s fun t =>
      In c z t i h ∧ t.mem=spill s (z.sp+c.localSz) pushes

def Return (c : Code) : Prop :=
  ∀ (s t : State) (sp ret : Nat), t.rip=BitVec.ofNat 64 c.epilogue →
    t.regs 4=BitVec.ofNat 64 sp → sp+c.frame≤2^47 → ret<2^47 →
    t.mem.accessible (sp+c.localSz) 56 true →
    slots s t.mem (sp+c.localSz) pushes → t.mem.readLE (sp+c.frame-8) 8=ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 (sp+c.frame) ∧ saved s u ∧ u.mem=t.mem

macro "s2_enter " n:term " overPC " inner:num leaf:num : tactic => `(tactic| (
  rintro z s i h pc h4 ⟨h7,h6,h2,h1,h8,h9⟩ up hh hl hw arg
  simp [Code.frame,$n:term,Nat.add_assoc] at h4 up hw arg ⊢
  janus64_run until [$inner,$leaf]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,rfl⟩ <;>
      simp [setRegF,h7,h6,h2,h1,h8,h9] <;> bv_omega))

macro "s2_return " n:term : tactic => `(tactic| (
  intro s t sp ret pc h4 hs hr hw h ra
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [Code.frame,$n:term,Nat.add_assoc] at g3 g12 g13 g14 g15 g5 pc ra hw hs ⊢
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega))

theorem enter16 : Enter n16 := by s2_enter n16 overPC 0x20a94d 0x20a9db
theorem ret16 : Return n16 := by s2_return n16

theorem enter24 : Enter n24 := by s2_enter n24 overPC 0x210d61 0x210e5f
theorem ret24 : Return n24 := by s2_return n24

theorem enter32 : Enter n32 := by s2_enter n32 overPC 0x217521 0x217629
theorem ret32 : Return n32 := by s2_return n32

theorem edges (g : known c) : Enter c ∧ Return c := by
  rcases g with rfl|rfl|rfl
  · exact ⟨enter16,ret16⟩
  · exact ⟨enter24,ret24⟩
  · exact ⟨enter32,ret32⟩

end Sha.Tree
end HarnessX86.Process

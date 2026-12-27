import HarnessX86.UConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

def Keep (w : Format) (s t : State) :=
  (w.q.n≠16 → t.regs 5=s.regs 5) ∧ (w.q.n=24 → t.regs 13=s.regs 13)

def Exit (w : Format) :=
  ∀ (s t : State) (sp ret : Nat), t.rip=BitVec.ofNat 64 w.leave →
    t.regs 4=BitVec.ofNat 64 sp → sp+w.frame≤2^47 → ret<2^47 → Keep w s t →
    t.mem.accessible (sp+w.localSz) (8*w.push.length+8) true →
    slots s t.mem (sp+w.localSz) w.push → t.mem.readLE (sp+(w.frame-8)) 8=ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 (sp+w.frame) ∧ saved s u ∧ u.mem=t.mem

theorem exit16 : Exit u16 := by
  intro s t sp ret pc h4 hi hr h hw sl ra
  have g3 := sl 0 3 rfl
  have g12 := sl 1 12 rfl
  have g13 := sl 2 13 rfl
  have g14 := sl 3 14 rfl
  have g15 := sl 4 15 rfl
  have g5 := sl 5 5 rfl
  simp [u16,Nat.add_assoc] at pc hi hw ra g3 g12 g13 g14 g15 g5 ⊢
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega


theorem exit24 : Exit u24 := by
  intro s t sp ret pc h4 hi hr h hw sl ra
  have g3 := sl 0 3 rfl
  have g12 := sl 1 12 rfl
  have g14 := sl 2 14 rfl
  have g15 := sl 3 15 rfl
  simp [u24,Nat.add_assoc] at pc hi hw ra g3 g12 g14 g15 ⊢
  have g5 := h.1 (by decide)
  have g13 := h.2 rfl
  janus64_run
  all_goals simp [saved,setRegF,g5,g13] <;> bv_omega


theorem exit32 : Exit u32 := by
  intro s t sp ret pc h4 hi hr h hw sl ra
  have g3 := sl 0 3 rfl
  have g12 := sl 1 12 rfl
  have g13 := sl 2 13 rfl
  have g14 := sl 3 14 rfl
  have g15 := sl 4 15 rfl
  simp [u32,Nat.add_assoc] at pc hi hw ra g3 g12 g13 g14 g15 ⊢
  have g5 := h.1 (by decide)
  janus64_run
  all_goals simp [saved,setRegF,g5] <;> bv_omega

theorem close (h : Real w) : Exit w := by
  rcases h with rfl|rfl|rfl
  · exact exit16
  · exact exit24
  · exact exit32

end Sha.Thash
end HarnessX86.Process

import HarnessX86.QJump
import HarnessX86.QMove
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Keys
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b base first last : Nat}
variable {q : Variant} {z : Args}

def LoadType (q : Variant) :=
  ∀ (s : State) (a : Nat), s.rip=BitVec.ofNat 64 q.ret →
    s.regs 14=BitVec.ofNat 64 a → a+28≤2^47 → s.mem.accessible a 28 false →
    ReachesRet image (BitVec.ofNat 64 q.tags) s fun t =>
      t.regs 4=s.regs 4 ∧ t.mem=s.mem ∧ saved s t ∧
      (t.regs 0 |>.setWidth 8 |>.toNat)=s.mem.readLE (a+12) 1

def Send (q : Variant) :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 q.sent →
    s.regs 4=BitVec.ofNat 64 sp → 8≤sp → sp+4304≤2^47 →
    s.mem.accessible (sp-8) 8 true → HasCopy s.mem →
    ReachesRet image 0x205990#64 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=s.regs 3 ∧ t.regs 6=s.regs 15 ∧
      t.regs 2=4288#64 ∧ t.mem=s.mem.writeLE (sp-8) 8 q.back ∧ saved s t

def Exit (q : Variant) :=
  ∀ (s t : State) (sp ret : Nat), t.rip=BitVec.ofNat 64 q.back →
    t.regs 4=BitVec.ofNat 64 sp → sp+4336≤2^47 → ret<2^47 → Common s t →
    t.mem.accessible (sp+4304) 32 true → slots s t.mem (sp+4304) pushSet →
    t.mem.readLE (sp+4328) 8=ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 (sp+4336) ∧ saved s u ∧ u.mem=t.mem

macro "load_type " v:term " toPC " k:term : tactic => `(tactic| (
  intro s a pc h14 ha hr
  simp only [$v:term] at pc ⊢
  have bound : s.mem.readLE (a+12) 1<2^8 := readLE_lt _ _ _
  janus64_run until [$k:term]
  simp [saved,setRegF] <;> bv_omega))

macro "sk_send " v:term : tactic => `(tactic| (
  intro s sp pc h4 lo hi hw h
  obtain ⟨ha,hv⟩ := h
  simp only [$v:term] at pc ⊢
  janus64_run until [0x205990]
  simp [saved,setRegF] <;> bv_omega))

macro "sk_exit " v:term : tactic => `(tactic| (
  intro s t sp ret pc h4 hs hr g hw sl ra
  obtain ⟨h5,h12,h13⟩ := g
  have g3 := sl 0 3 rfl
  have g14 := sl 1 14 rfl
  have g15 := sl 2 15 rfl
  simp [Nat.add_assoc,$v:term] at g3 g14 g15 pc
  janus64_run
  all_goals simp [saved,setRegF,h5,h12,h13] <;> bv_omega))

theorem load16 : LoadType q16 := by load_type q16 toPC 0x20a368
theorem send16 : Send q16 := by sk_send q16
theorem exit16 : Exit q16 := by sk_exit q16

theorem load24 : LoadType q24 := by load_type q24 toPC 0x210713
theorem send24 : Send q24 := by sk_send q24
theorem exit24 : Exit q24 := by sk_exit q24

theorem load32 : LoadType q32 := by load_type q32 toPC 0x216df4
theorem send32 : Send q32 := by sk_send q32
theorem exit32 : Exit q32 := by sk_exit q32

end Sha.Keys
end HarnessX86.Process

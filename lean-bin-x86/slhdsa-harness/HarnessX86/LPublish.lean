import HarnessX86.LStore
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}
variable {j0 idx h : Nat}

def Return (r : Shape) : Prop :=
  ∀ (s t : State) (sp ret : Nat), t.rip = BitVec.ofNat 64 r.exit → t.regs 4 = BitVec.ofNat 64 sp →
    sp+r.frame ≤ 2^47 → ret < 2^47 → t.mem.accessible (sp+r.slot) 56 true →
    slots s t.mem (sp+r.slot) Recovery.pushes → t.mem.readLE (sp+r.frame-8) 8 = ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 (sp+r.frame) ∧ saved s u ∧ u.mem = t.mem

local macro "rl_ret " v:term : tactic => `(tactic| (
  intro s t sp ret pc h4 hs hr hw h ra
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [Shape.slot,$v:term,Nat.add_assoc] at g3 g12 g13 g14 g15 g5 ra hw hs ⊢
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega))

theorem ret16 : Return l16 := by rl_ret l16
theorem ret24 : Return l24 := by rl_ret l24
theorem ret32 : Return l32 := by rl_ret l32

def Publish (r : Shape) :=
  ∀ (s : State) (sp d : Nat), s.rip=BitVec.ofNat 64 r.finish → s.regs 4=BitVec.ofNat 64 sp →
    sp%16=0 → sp+r.frame≤d → d+r.n≤2^47 → s.mem.accessible sp r.frame true →
    s.mem.accessible d r.n true → s.mem.readLE (sp+r.dst) 8=d →
    ReachesRet image (BitVec.ofNat 64 r.exit) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ MemFrame s.mem t.mem [(d,d+r.n)] ∧
      outBytes t.mem d r.n=node r sp s

theorem pub16 : Publish l16 := by
  intro s sp d pc h4 al lo hi hw hd ptr
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  simp [l16,Shape.n,Keys.Variant.n,Keys.q16,Portable.b16] at pc lo hi hw hd ptr ⊢
  janus64_run [al,align] until [0x20ac4c]
  refine ⟨memFrame_writeLE' _ _ _ _,?_⟩
  rw [out_store,out_read];rfl

theorem pub24 : Publish l24 := by
  intro s sp d pc h4 al lo hi hw hd ptr
  simp [l24,Shape.n,Keys.Variant.n,Keys.q24,Portable.b24] at pc lo hi hw hd ptr ⊢
  janus64_run until [0x211222]
  exact putNode_out (r:=l24) (by decide) s.mem d sp s

theorem pub32 : Publish l32 := by
  intro s sp d pc h4 al lo hi hw hd ptr
  simp [l32,Shape.n,Keys.Variant.n,Keys.q32,Portable.b32] at pc lo hi hw hd ptr ⊢
  janus64_run until [0x217a4c]
  exact putNode_out (r:=l32) (by decide) s.mem d sp s

theorem finish (h : Real r) : Publish r ∧ Return r := by
  rcases h with rfl|rfl|rfl
  · exact ⟨pub16,ret16⟩
  · exact ⟨pub24,ret24⟩
  · exact ⟨pub32,ret32⟩

end Sha.Recover
end HarnessX86.Process

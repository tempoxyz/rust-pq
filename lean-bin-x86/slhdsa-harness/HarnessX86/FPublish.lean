import HarnessX86.FSeal
import HarnessX86.Moves
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}


def Return (f : F) : Prop :=
  ∀ (s t : State) (sp ret : Nat), t.rip = BitVec.ofNat 64 f.ret → t.regs 4 = BitVec.ofNat 64 sp →
    sp+f.frame ≤ 2^47 → ret < 2^47 → t.mem.accessible (sp+f.acc+208) 56 true →
    slots s t.mem (sp+f.acc+208) pushes → t.mem.readLE (sp+f.frame-8) 8 = ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 (sp+f.frame) ∧ saved s u ∧ u.mem = t.mem

macro "f_ret " v:term : tactic => `(tactic| (
  intro s t sp ret pc h4 hs hr hw h ra
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [F.frame,$v:term,Nat.add_assoc] at g3 g12 g13 g14 g15 g5 ra hw hs ⊢
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega))

theorem pack16 (m : Memory) (a d : Nat) :
    byteWrites (byteWrites m d (m.readLE a 8)) (d+8) (m.readLE (a+8) 8) = copyMem m d a 16 := by
  obtain ⟨f,o⟩ := out16_raw m d d a 0
  exact as_copy (f.mono (by simp;intros;omega)) o rfl

def Publish (f : F) : Prop :=
  ∀ (s : State) (sp d : Nat), s.rip = BitVec.ofNat 64 f.emit → s.regs 4 = BitVec.ofNat 64 sp →
    sp%16=0 → sp+f.frame ≤ d → d+f.n ≤ 2^47 → s.mem.accessible sp f.frame true →
    s.mem.accessible d f.n true → s.mem.readLE (sp+f.d) 8 = d →
    ReachesRet image (BitVec.ofNat 64 f.ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.mem = copyMem s.mem d (sp+f.result) f.n

theorem trim32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by bv_omega

macro "f_publish " v:term " to " dst:num " via " st:ident src:num : tactic => `(tactic| (
  intro s sp d pc h4 al lo hi hw hd ptr
  simp only [$v:term,F.frame,Nat.reduceAdd] at lo hi hw hd ptr
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [$dst]
  all_goals
    simp only [show ($v:term).result = $src from rfl,← $st s.mem (sp+$src) d,byteWrites,s32,s64,Nat.add_assoc,Nat.reduceAdd,trim32]))

theorem ret16 : Return f16 := by f_ret f16
theorem publish16 : Publish f16 := by f_publish f16 to 0x21ba13 via pack16 64
theorem ret24 : Return f24 := by f_ret f24
theorem publish24 : Publish f24 := by f_publish f24 to 0x21f171 via store24 416
theorem ret32 : Return f32 := by f_ret f32
theorem publish32 : Publish f32 := by f_publish f32 to 0x222a3e via store32 416

end Forest
end HarnessX86.Process

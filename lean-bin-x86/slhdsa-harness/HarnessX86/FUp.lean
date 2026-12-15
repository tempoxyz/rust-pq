import HarnessX86.FScope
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

def Transfer (f : F) (next : Nat) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 f.up → s.regs 4 = BitVec.ofNat 64 sp →
    sp%16=0 → sp+f.acc ≤ 2^47 → s.mem.accessible sp f.acc true →
    ReachesRet image (BitVec.ofNat 64 next) s fun t =>
      saved s t ∧ t.regs 4 = s.regs 4 ∧ t.mem = copyMem s.mem (sp+f.x) (sp+f.tmp) f.n

def Continue (f : F) (pc : Nat) : Prop :=
  ∀ (s : State) (sp j h a : Nat), s.rip = BitVec.ofNat 64 pc → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs 14 = BitVec.ofNat 64 j → j < 2^32 → h ≤ a → a ≤ 14 →
    sp+f.acc ≤ 2^47 → s.mem.accessible sp f.acc true →
    s.mem.readLE (sp+8) 8 = h → s.mem.readLE (sp+f.a) 8 = a →
    ReachesRet image (BitVec.ofNat 64 (if h=a then f.preFold else f.climb)) s fun t =>
      Stream.Keep 15 s t ∧ t.regs 15 = BitVec.ofNat 64 j ∧ t.regs f.hreg = BitVec.ofNat 64 h ∧ t.mem = s.mem

macro "f_move " v:term " at " pc:num " using " st:ident src:num dst:num : tactic => `(tactic| (
  intro s sp hp h4 al hi hw
  simp only [$v:term] at hi hw
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [$pc]
  all_goals first | exact $st s.mem (sp+$src) (sp+$dst) |
    (simp [saved,setRegF];exact $st s.mem (sp+$src) (sp+$dst))))

macro "f_continue " v:term " at " pc:num done:num : tactic => `(tactic| (
  intro s sp j h a hp h4 h14 jb le lim hi hw rh ra
  simp only [$v:term] at hi hw ra ⊢
  janus64_run until [$pc,$done]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    refine ⟨?_,?_,rfl,rfl⟩
    · intro w hw ne
      simp [Stream.live] at hw
      simp [setRegF,ne,show w≠2 by omega,show w≠6 by omega]
    · simp [setRegF];bv_omega))

theorem transfer16 : Transfer f16 0x21b884 := by
  f_move f16 at 0x21b884 using store16 64 320
theorem more16 : Continue f16 0x21b884 := by
  f_continue f16 at 0x21b260 0x21b89a
theorem transfer24 : Transfer f24 0x21e84a := by
  f_move f24 at 0x21e84a using store24 64 352
theorem more24 : Continue f24 0x21e84a := by
  f_continue f24 at 0x21e860 0x21efe0
theorem transfer32 : Transfer f32 0x222130 := by
  f_move f32 at 0x222130 using store32 320 352
theorem more32 : Continue f32 0x222130 := by
  f_continue f32 at 0x222146 0x2228c0

end Forest
end HarnessX86.Process

import HarnessX86.RPull
import HarnessX86.RSpace
import HarnessX86.Moves
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

theorem Core.keep (l : Live r) (c : Core r z s i) (k : Stream.Keep r.jr s t) :
    Core r z t i := by
  obtain ⟨⟨x,nx⟩,⟨a,na⟩,⟨b,nb⟩,j⟩ := l
  simp at x a b j
  exact ⟨(k 4 (by decide) (by omega)).trans c.stack,(k _ (by simp [Stream.live];omega) na).trans c.ar,
    (k _ (by simp [Stream.live];omega) nb).trans c.br,(k _ (by simp [Stream.live];omega) nx).trans c.seed,
    (k 14 (by decide) (by omega)).trans c.extra⟩

def Update (r : R) (src : Nat) : Prop :=
  ∀ (s : State) (sp j : Nat), s.rip = BitVec.ofNat 64 r.update →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs r.jr = BitVec.ofNat 64 j →
    j < 15 → sp%16 = 0 → sp+r.acc ≤ 2^47 → s.mem.accessible sp r.acc true →
    ReachesRet image (BitVec.ofNat 64 (if j+1=15 then r.done else r.body)) s fun t =>
      Stream.Keep r.jr s t ∧ t.regs r.jr = BitVec.ofNat 64 (j+1) ∧
      t.mem = copyMem s.mem (sp+r.x) (sp+src) r.n

macro "r_update " fin:num " or " hd:num " reads " src:num " writes " dst:num " via " st:ident : tactic => `(tactic| (
  intro s sp j pc h4 hj lt al hi hw
  dsimp only [v16,v24,v32] at hj hi hw ⊢
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [$fin,$hd]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨?_,?_,?_⟩
    · intro a ha ne;simp [Stream.live] at ha;simp [setRegF,ne,show a ≠ 0 by omega]
    · simp [setRegF];bv_omega
    · exact $st s.mem (sp+$src) (sp+$dst)))

theorem update16 : Update v16 96 := by r_update 0x21bf4b or 0x21bcb0 reads 96 writes 0 via store16

theorem update24 : Update v24 16 := by r_update 0x21f780 or 0x21f461 reads 16 writes 80 via store24

theorem update32 : Update v32 16 := by r_update 0x223020 or 0x222d17 reads 16 writes 336 via store32

end Recovery
end HarnessX86.Process

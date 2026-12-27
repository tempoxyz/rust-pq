import HarnessX86.CConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def Update (r : C) : Prop :=
  ∀ (s : State) (sp j d : Nat), s.rip = BitVec.ofNat 64 r.update →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs r.jr = BitVec.ofNat 64 j →
    j < d → d < 16 → sp%16 = 0 → sp+r.v.save ≤ 2^47 → s.mem.accessible sp r.v.save true →
    s.mem.readLE (sp+r.turns) 4=d →
    ReachesRet image (BitVec.ofNat 64 (if j+1=d then r.done else r.body)) s fun t =>
      Stream.Keep r.jr s t ∧ t.regs r.jr = BitVec.ofNat 64 (j+1) ∧
      t.mem = copyMem s.mem (sp+r.x) (sp+r.tmp) r.n

macro "sc_update " v:term " endAt " fin:num " or " hd:num " reads " src:num " writes " dst:num " via " st:ident : tactic => `(tactic| (
  intro s sp j d pc h4 hj lt bd al hi hw hm
  dsimp only [$v:term] at hj hi hw hm ⊢
  try rw [Nat.add_zero] at hm
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [$fin,$hd]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨?_,?_,?_⟩
    · intro a ha ne;simp [Stream.live] at ha;simp [setRegF,ne,show a ≠ 0 by omega]
    · simp [setRegF];bv_omega
    · exact $st s.mem (sp+$src) (sp+$dst)))

theorem update16 : Update c16 := by sc_update c16 endAt 0x219d4d or 0x219a70 reads 160 writes 720 via store16
theorem update24 : Update c24 := by sc_update c24 endAt 0x21d881 or 0x21d558 reads 176 writes 32 via store24
theorem update32 : Update c32 := by sc_update c32 endAt 0x2211a1 or 0x220e75 reads 144 writes 48 via store32

end SignChain
end HarnessX86.Process

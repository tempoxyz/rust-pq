import HarnessX86.RMove
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}
variable {ptr : Nat} {ds : List Nat} {pk sig msg : Bytes}

def Inc (r : R) (pc : Nat) : Prop :=
  ∀ (s : State) (z : Args) (i j : Nat), s.rip = BitVec.ofNat 64 pc →
    s.regs 4 = BitVec.ofNat 64 z.sp → pending r z s i j → i < z.hp → z.hp ≤ 9 → j < 2^32 →
    z.sig+r.sigLen z.hp ≤ 2^47 →
    ReachesRet image (BitVec.ofNat 64 (if i+1=z.hp then r.finish else r.climb)) s fun t =>
      walk r z t (i+1) (j/2) ∧ t.mem = s.mem

macro "r_inc " v:term " to " ch:num last:num : tactic => `(tactic| (
  rintro s z i j pc h4 ⟨hp,r⟩ hi hh jb sh
  have parentBound : j/2 < 2^32 := by omega
  generalize j/2 = x at hp parentBound ⊢
  simp [regs,$v:term,R.frame,R.sigLen,R.count,sibling] at r sh ⊢
  obtain ⟨h3,h12,h13,h14,h15⟩ := r
  janus64_run until [$ch,$last]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    refine ⟨?_,rfl⟩
    simp [walk,regs,sibling,R.count,h4,setRegF,h3,h12,h13,h14,h15,hp]
    repeat' apply And.intro
    all_goals bv_omega))

theorem inc16 : Inc v16 0x21c127 := by r_inc v16 to 0x21c132 0x21c195
theorem inc32 : Inc v32 0x223207 := by r_inc v32 to 0x223212 0x223286

theorem L24 (s : State) (i j x hi : Nat) (pc : s.rip = 0x21f955#64)
    (r3 : s.regs 3 = BitVec.ofNat 64 i) (r5 : s.regs 5 = BitVec.ofNat 64 j)
    (r14 : s.regs 14 = BitVec.ofNat 64 x) (r15 : s.regs 15 = BitVec.ofNat 64 hi)
    (e : i ≤ 9) (l : j < 2^32) (b : x+24 ≤ hi) (d : hi ≤ 216) :
    ReachesRet image (BitVec.ofNat 64 (if x+24=hi then 0x21f9dd else 0x21f962)) s fun t =>
      t.regs 1 = BitVec.ofNat 64 j ∧ t.regs 3 = BitVec.ofNat 64 (i+1) ∧ t.regs 4 = s.regs 4 ∧
      t.regs 12 = s.regs 12 ∧ t.regs 13 = s.regs 13 ∧ t.regs 14 = BitVec.ofNat 64 (x+24) ∧
      t.regs 15 = s.regs 15 ∧ t.mem = s.mem := by
  janus64_run until [0x21f9dd,0x21f962]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    simp [setRegF]
    repeat' apply And.intro
    all_goals bv_omega


theorem inc24 : Inc v24 0x21f955 := by
  rintro s z i j pc h4 ⟨hp,r⟩ hi hh jb _
  simp [regs] at r
  obtain ⟨h3,h12,h13,h14,h15⟩ := r
  have res := L24 s (i+1) (j/2) (i*24) (z.hp*24) pc h3 hp h14 h15 (by omega) (by omega) (by omega) (by omega)
  simp only [show (i*24+24=z.hp*24) = (i+1=z.hp) by apply propext;omega] at res
  refine res.mono ?_
  rintro t ⟨t1,t3,t4,t12,t13,t14,t15,mt⟩
  refine ⟨⟨t4.trans h4,?_,t1⟩,mt⟩
  simp only [regs,v24,ite_true]
  rw [Nat.succ_mul]
  exact ⟨t3,t12.trans h12,t13.trans h13,t14,t15.trans h15⟩

end Recovery
end HarnessX86.Process

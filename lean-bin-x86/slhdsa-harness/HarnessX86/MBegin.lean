import HarnessX86.MConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignTree
open Arena
open SignChain (Args)
variable {w : M} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len hp : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def header (w : M) (sp ptr cap len : Nat) (m : Memory) :=
  let d := sp+w.q.d
  ((m.writeLE (d+16) 8 len).writeLE d 8 cap).writeLE (d+8) 8 ptr

def Begin (w : M) : Prop :=
  ∀ (s : State) (z : Args) (ptr cap len hp : Nat), s.rip=BitVec.ofNat 64 w.c.outer →
    SignChain.fixedStart w.c z s → 0<hp → hp≤9 → z.sp+w.v.save≤2^47 →
    s.mem.accessible z.sp w.v.save true → s.mem.readLE (z.sp+w.move) 8=cap →
    s.mem.readLE (z.sp+w.move+8) 8=ptr → s.mem.readLE (z.sp+w.move+16) 8=len →
    s.mem.readLE (z.sp+w.v.hp) 4=hp →
    ReachesRet image (BitVec.ofNat 64 w.head) s fun t =>
      Regs w z t 0 len ∧ t.regs 3=s.regs 3 ∧ t.mem=header w z.sp ptr cap len s.mem

def Turn (w : M) : Prop :=
  ∀ (s : State) (z : Args) (j hp ptr len : Nat), s.rip=BitVec.ofNat 64 w.q.done →
    Regs w z s j len → s.regs w.q.pr=BitVec.ofNat 64 ptr →
    j<hp → hp≤9 → z.sp+w.v.save≤2^47 → s.mem.accessible z.sp w.v.save true →
    s.mem.readLE (z.sp+w.v.hp) 4=hp →
    ReachesRet image (BitVec.ofNat 64 (if j+1=hp then w.stop else w.head)) s fun t =>
      Regs w z t (j+1) len ∧ t.regs 3=s.regs 3 ∧ t.regs w.q.pr=BitVec.ofNat 64 ptr ∧ t.mem=s.mem

macro "st_begin " v:term " until " hd:num empty:num : tactic => `(tactic| (
  rintro s z ptr cap len hp pc ⟨h4,ar,tr⟩ hl hi top wr dc dp dl hhp
  simp [M.v,M.move,$v:term,Nat.add_assoc] at ar top wr dc dp dl hhp
  janus64_run until [$hd,$empty]
  all_goals try refine ReachesRet.done rfl ?_
  all_goals first | omega |
    (simp [Regs,SignChain.fixedStart,M.q,M.v,header,setRegF,h4,ar,tr,Nat.add_assoc] <;> bv_omega)))

macro "st_turn " v:term " until " hd:num done:num : tactic => `(tactic| (
  rintro s z j hp ptr len pc ⟨⟨h4,ha,ht⟩,hj,hl⟩ pr jl hi top wr hhp
  simp [M.v,M.q,$v:term] at ha hj hl pr top wr hhp ⊢
  janus64_run until [$hd,$done]
  all_goals
    split <;> first | apply ReachesRet.done rfl | bv_omega
    simp [Regs,SignChain.fixedStart,M.q,M.v,setRegF,h4,ha,ht,hj,hl,pr] <;> bv_omega))

theorem begin16 : Begin m16 := by st_begin m16 until 0x219e20 0x219ec1
theorem turn16 : Turn m16 := by st_turn m16 until 0x219e20 0x219ed1
theorem begin24 : Begin m24 := by st_begin m24 until 0x21d980 0x21da33
theorem turn24 : Turn m24 := by st_turn m24 until 0x21d980 0x21da43
theorem begin32 : Begin m32 := by st_begin m32 until 0x2212a0 0x22134c
theorem turn32 : Turn m32 := by st_turn m32 until 0x2212a0 0x22135c

end SignTree
end HarnessX86.Process

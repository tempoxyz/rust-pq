import HarnessX86.TConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignHT
open Arena
open SignChain (Args)
variable {v : H} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L x y len hp credit first last size basePtr : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def Move (v : H) : Prop :=
  ∀ (s : State) (sp T j size ptr len basePtr : Nat), s.rip=BitVec.ofNat 64 v.move →
    reg v s sp T j size → s.regs v.pr=BitVec.ofNat 64 ptr → s.regs v.old=BitVec.ofNat 64 len →
    8≤sp → sp+v.s.save≤2^47 → HasCopy s.mem →
    s.mem.accessible (sp-8) (8+v.s.save) true → s.mem.readLE (sp+v.cache) 8=basePtr →
    ReachesRet image 0x205990 s fun t =>
      reg v t (sp-8) T j size ∧ t.regs 3=s.regs 3 ∧ t.regs v.c.ar=s.regs v.c.ar ∧
      t.regs v.pr=BitVec.ofNat 64 len ∧
      t.regs 7=BitVec.ofNat 64 (basePtr+len) ∧ t.regs 6=BitVec.ofNat 64 ptr ∧
      t.regs 2=BitVec.ofNat 64 size ∧ t.mem=s.mem.writeLE (sp-8) 8 v.copied

def Commit (v : H) : Prop :=
  ∀ (s : State) (sp T j size len : Nat), s.rip=BitVec.ofNat 64 v.copied →
    reg v s sp T j size → s.regs v.pr=BitVec.ofNat 64 len →
    len+size≤limit → sp+v.s.save≤2^47 → s.mem.accessible sp v.s.save true →
    ReachesRet image (BitVec.ofNat 64 v.advance) s fun t =>
      reg v t sp T j size ∧ t.regs 3=s.regs 3 ∧ t.regs v.c.ar=s.regs v.c.ar ∧
      t.regs v.old=BitVec.ofNat 64 (len+size) ∧
      t.mem=s.mem.writeLE (sp+v.vec+16) 8 (len+size)

macro "ht_move_call " v:term : tactic => `(tactic| (
  rintro s sp T j n ptr len a pc ⟨h4,ht,hj,hn⟩ hp hlen lo hi ⟨got,copy⟩ wr data
  simp [$v:term,H.c,H.s,H.r,H.lr,H.pr,H.jr,H.mask,H.raw,H.msg,SignTree.M.q,SignTree.M.n,SignTree.M.v,SignChain.C.msg] at hj hn hp hlen hi wr data
  janus64_run until [0x205990]
  all_goals
    simp [reg,H.c,H.s,H.r,H.lr,H.pr,H.jr,H.mask,H.raw,H.msg,SignTree.M.q,SignTree.M.n,SignTree.M.v,SignChain.C.msg,setRegF,ht,h4,hj,hn,hp,hlen]
    repeat' apply And.intro
    all_goals bv_omega))

macro "ht_commit " v:term " to " dst:num : tactic => `(tactic| (
  rintro s sp T j n len pc ⟨h4,ht,hj,hn⟩ hp le hi wr
  simp [$v:term,H.c,H.s,H.r,H.lr,H.pr,H.jr,H.mask,H.raw,H.msg,SignTree.M.q,SignTree.M.n,SignTree.M.v,SignChain.C.msg,limit] at hj hn hp hi wr le
  janus64_run until [$dst]
  all_goals simp [reg,H.c,H.s,H.r,H.lr,H.pr,H.jr,H.mask,H.raw,H.msg,SignTree.M.q,SignTree.M.n,SignTree.M.v,SignChain.C.msg,setRegF,ht,h4,hj,hn,hp,Nat.add_assoc]
  all_goals first | bv_omega | (congr 1 <;> bv_omega)))

theorem move16 : Move h16 := by ht_move_call h16
theorem commit16 : Commit h16 := by ht_commit h16 to 0x219f7c
theorem move24 : Move h24 := by ht_move_call h24
theorem commit24 : Commit h24 := by ht_commit h24 to 0x21db0e
theorem move32 : Move h32 := by ht_move_call h32
theorem commit32 : Commit h32 := by ht_commit h32 to 0x221426

end SignHT
end HarnessX86.Process

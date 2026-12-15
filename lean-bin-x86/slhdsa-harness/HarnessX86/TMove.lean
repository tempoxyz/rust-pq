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

def Skip (v : H) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 v.finalPc → s.regs 4=BitVec.ofNat 64 sp →
    sp%16=0 → sp+v.s.save ≤ 2^47 → s.mem.accessible sp v.s.save true →
    ReachesRet image (BitVec.ofNat 64 v.both) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ saved s t ∧ t.mem=copyMem s.mem (sp+v.raw) (sp+v.msg) v.n

def Restore (v : H) : Prop :=
  ∀ (s : State) (sp len : Nat), s.rip=BitVec.ofNat 64 v.both → s.regs 4=BitVec.ofNat 64 sp →
    sp%16=0 → sp+v.s.save ≤ 2^47 → s.mem.accessible sp v.s.save true →
    (v.n=32 → s.mem.readLE (sp+v.c.amount) 8=len) →
    ReachesRet image (BitVec.ofNat 64 v.test) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ saved s t ∧ carried v t len ∧
      t.mem=copyMem s.mem (sp+v.msg) (sp+v.raw) v.n

macro "ht_move " v:term " to " pc0:num " at " a:num b:num " by " st:ident : tactic => `(tactic| (
  intro s sp
  first
  | intro len pc h4 al hi wr amount
    simp [$v:term,H.c,H.s,SignChain.C.amount] at hi wr amount
    have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
    janus64_run [align,al] until [$pc0]
    all_goals try apply ReachesRet.done rfl
    all_goals simp [saved,carried,setRegF,h4,H.msg,H.c,H.raw,SignChain.C.msg]
    all_goals exact $st s.mem (sp+$a) (sp+$b)
  | intro pc h4 al hi wr
    simp [$v:term,H.s,H.c] at hi wr
    have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
    janus64_run [align,al] until [$pc0]
    all_goals try apply ReachesRet.done rfl
    all_goals simp [saved,carried,setRegF,h4,H.msg,H.c,H.raw,SignChain.C.msg]
    all_goals exact $st s.mem (sp+$a) (sp+$b)))

theorem skip16 : Skip h16 := by ht_move h16 to 0x219f27 at 416 160 by store16
theorem restore16 : Restore h16 := by ht_move h16 to 0x219f37 at 160 416 by store16
theorem skip24 : Skip h24 := by ht_move h24 to 0x21daa9 at 480 224 by store24
theorem restore24 : Restore h24 := by ht_move h24 to 0x21dac9 at 224 480 by store24
theorem skip32 : Skip h32 := by ht_move h32 to 0x2213c0 at 752 208 by store32
theorem restore32 : Restore h32 := by ht_move h32 to 0x2213e8 at 208 752 by store32

end SignHT
end HarnessX86.Process

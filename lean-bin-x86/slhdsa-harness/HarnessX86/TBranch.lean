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

def Decide (v : H) : Prop :=
  ∀ (s : State) (z : Args) (d ptr len : Nat), s.rip=BitVec.ofNat 64 v.w.stop →
    SignChain.fixedStart v.c z s → s.regs v.lr=BitVec.ofNat 64 len → s.regs v.pr=BitVec.ofNat 64 ptr →
    z.layer<d → d≤22 → z.sp+v.s.save≤2^47 → s.mem.accessible z.sp v.s.save true →
    s.mem.readLE (z.sp+v.c.layer) 8=z.layer → s.mem.readLE (z.sp+v.depth) 4=d →
    ReachesRet image (BitVec.ofNat 64 (if z.layer+1=d then v.finalPc else v.sub)) s fun t =>
      pair v z t ptr len ∧ t.regs 0=BitVec.ofNat 64 z.layer ∧ t.regs 3=s.regs 3 ∧ t.mem=s.mem

def argsMem (v : H) (z : Args) (m : Memory) :=
  let m := (m.writeLE (z.sp-16) 8 z.layer).writeLE (z.sp-24) 8 z.tree
  (m.writeLE (z.sp-32) 8 (z.sp+v.s.pk)).writeLE (z.sp-40) 8 v.ret

def Launch (v : H) : Prop :=
  ∀ (s : State) (z : Args) (ptr len hp : Nat), s.rip=BitVec.ofNat 64 v.sub →
    pair v z s ptr len → s.regs 0=BitVec.ofNat 64 z.layer →
    40≤z.sp → z.sp+v.s.save≤2^47 → z.layer<22 → z.tree<2^64 →
    s.mem.accessible (z.sp-40) (40+v.s.save) true →
    s.mem.readLE (z.sp+v.s.hp) 8=hp → s.mem.readLE (z.sp+v.c.leaf) 8=z.kp →
    ReachesRet image (BitVec.ofNat 64 v.r.pc) s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-40) ∧ t.regs 7=BitVec.ofNat 64 (z.sp+v.raw) ∧
      t.regs 6=BitVec.ofNat 64 hp ∧ t.regs 2=BitVec.ofNat 64 z.kp ∧ t.regs 1=BitVec.ofNat 64 ptr ∧
      t.regs 8=BitVec.ofNat 64 len ∧ t.regs 9=BitVec.ofNat 64 (z.sp+v.msg) ∧
      saved s t ∧ t.mem=argsMem v z s.mem

def Resume (v : H) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 v.ret → s.regs 4=BitVec.ofNat 64 (sp-32) →
    32≤sp → sp≤2^47 →
    ReachesRet image (BitVec.ofNat 64 v.both) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ saved s t ∧ t.mem=s.mem

macro "ht_decide " v:term " to " goPc:num stop:num : tactic => `(tactic| (
  rintro s z d p len pc ⟨h4,ha,ht⟩ hl hp jd dl top wr hi hd
  simp [$v:term,H.c,H.s,H.r,H.lr,H.pr,H.jr,H.mask,H.raw,H.msg,SignTree.M.q,SignTree.M.n,SignTree.M.v,SignChain.C.msg] at ha hl hp top wr hi hd ⊢
  janus64_run until [$goPc,$stop]
  all_goals
    split <;> first | apply ReachesRet.done rfl | bv_omega
    simp [pair,reg,H.c,H.s,H.r,H.lr,H.pr,H.jr,H.mask,H.raw,H.msg,SignTree.M.q,SignTree.M.n,SignTree.M.v,SignChain.C.msg,setRegF,h4,ha,ht,hl,hp] <;> bv_omega))

macro "ht_launch " v:term " to " goPc:num : tactic => `(tactic| (
  rintro s z p len hp pc ⟨⟨h4,ht,hi,hl⟩,pr,ar⟩ h0 lo top dl tl wr height kp
  simp [$v:term,H.c,H.s,H.r,H.lr,H.pr,H.jr,H.mask,H.raw,H.msg,SignTree.M.q,SignTree.M.n,SignTree.M.v,SignChain.C.msg] at hi hl pr ar top wr height kp
  janus64_run until [$goPc]
  all_goals try apply ReachesRet.done rfl
  all_goals
    simp [saved,argsMem,H.c,H.s,H.r,H.lr,H.pr,H.jr,H.mask,H.raw,H.msg,SignTree.M.q,SignTree.M.n,SignTree.M.v,SignChain.C.msg,setRegF,ht,pr,ar,hl,h0,
      Nat.mod_eq_of_lt tl,Nat.mod_eq_of_lt (by omega : z.layer < 18446744073709551616)]
    repeat' apply And.intro
    all_goals first | bv_omega | (congr 1 <;> omega)))

macro "ht_return " stop:num : tactic => `(tactic| (
  intro s sp pc h4 lo top
  janus64_run until [$stop]
  all_goals try apply ReachesRet.done rfl
  all_goals simp [saved,setRegF] <;> bv_omega))

theorem decide16 : Decide h16 := by ht_decide h16 to 0x219ee1 0x219f17
theorem launch16 : Launch h16 := by ht_launch h16 to 0x21bb40
theorem resume16 : Resume h16 := by ht_return 0x219f27
theorem decide24 : Decide h24 := by ht_decide h24 to 0x21da53 0x21da89
theorem launch24 : Launch h24 := by ht_launch h24 to 0x21f2a0
theorem resume24 : Resume h24 := by ht_return 0x21daa9
theorem decide32 : Decide h32 := by ht_decide h32 to 0x22136a 0x2213a0
theorem launch32 : Launch h32 := by ht_launch h32 to 0x222b60
theorem resume32 : Resume h32 := by ht_return 0x2213c0

end SignHT
end HarnessX86.Process

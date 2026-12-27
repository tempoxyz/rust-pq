import HarnessX86.CMeta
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
variable {ds : List Nat}

abbrev C.beginLayer (r : C) := if r.n=16 then 0x219913 else if r.n=24 then 0x21d3d8 else 0x220cf3
abbrev C.amount (r : C) := if r.n=32 then 432 else r.delta

def In (r : C) (z : Args) (s : State) (len : Nat) :=
  fixedStart r z s ∧ s.regs 7=BitVec.ofNat 64 (z.sp+r.delta) ∧
  s.regs 6=BitVec.ofNat 64 (z.sp+r.msg) ∧
  s.regs (if r.n=16 then 1 else 13)=BitVec.ofNat 64 z.layer ∧
  (r.n≠32 → s.regs r.leafIn=BitVec.ofNat 64 z.kp) ∧
  (r.n=32 → s.mem.readLE (z.sp+r.leaf) 8=z.kp) ∧ (r.n=32 → s.regs 2=BitVec.ofNat 64 len)

def spillLen (r : C) (sp len : Nat) (m : Memory) :=
  if r.n=32 then m.writeLE (sp+r.amount) 8 len else m

def Call (r : C) : Prop :=
  ∀ (s : State) (z : Args) (len : Nat), s.rip=BitVec.ofNat 64 r.beginLayer →
    In r z s len → len<2^47 → 8≤z.sp → z.sp+r.v.save ≤ 2^47 →
    s.mem.accessible (z.sp-8) (8+r.v.save) true →
    ReachesRet image (BitVec.ofNat 64 r.digits.pc) s fun t =>
      kept s t ∧ t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧
      t.regs 7=BitVec.ofNat 64 (z.sp+r.delta) ∧ t.regs 6=BitVec.ofNat 64 (z.sp+r.msg) ∧
      t.regs r.ar=s.regs r.ar ∧ t.regs r.layerIn=BitVec.ofNat 64 z.layer ∧
      (r.n≠32 → t.regs r.leafIn=BitVec.ofNat 64 z.kp) ∧
      t.mem = (spillLen r z.sp len s.mem).writeLE (z.sp-8) 8 r.header

macro "sc_call " v:term " until " head:num : tactic => `(tactic| (
  rintro s z len hp ⟨⟨h4,ha,ht⟩,h7,h6,hl,hk,_,ln⟩ lb lo hi hw
  simp [$v:term,C.leafIn,C.msg] at h7 h6 ha hl hk ln hi hw
  janus64_run until [$head]
  all_goals try apply ReachesRet.done rfl
  all_goals
    simp [C.layerIn,C.leafIn,C.msg,C.amount,spillLen,kept,ha,ht,h7,h6,hl,hk,ln,
      setRegF,Nat.mod_eq_of_lt (by omega : len<18446744073709551616)]
    repeat' apply And.intro
    all_goals bv_omega))

structure Digit (r : C) : Prop where
  build : Digits.Code r.digits
  call : Call r
  width : r.digits.n=r.n
  extent : r.msg+r.n≤r.v.save ∧ r.amount+8≤r.v.save ∧ r.header<2^47
  gap : r.msg+r.n≤r.amount ∨ r.amount+8≤r.msg
  core : ∀ sp, Outside (sp+r.v.pk) r.n [(sp+r.amount,sp+r.amount+8),(sp+r.delta,sp+r.delta+24)] ∧
    Outside (sp+r.v.sk) r.n [(sp+r.amount,sp+r.amount+8),(sp+r.delta,sp+r.delta+24)] ∧
    Outside (sp+r.leaf) 8 [(sp+r.amount,sp+r.amount+8),(sp+r.delta,sp+r.delta+24)]
  live : ∀ s t, saved s t → t.regs r.layerIn=s.regs r.layerIn ∧ t.regs r.leafIn=s.regs r.leafIn

theorem call16 : Call c16 := by sc_call c16 until 0x2097d0
theorem digit16 : Digit c16 :=
  ⟨Digits.code16,call16,by decide,by decide,by decide,
    by intro sp;simp [C.amount] <;> omega,fun _ _ k => ⟨k.r14,k.r13⟩⟩
theorem call24 : Call c24 := by sc_call c24 until 0x20fb70
theorem digit24 : Digit c24 :=
  ⟨Digits.code24,call24,by decide,by decide,by decide,
    by intro sp;simp [C.amount] <;> omega,fun _ _ k => ⟨k.r13,k.r14⟩⟩
theorem call32 : Call c32 := by sc_call c32 until 0x216250
theorem digit32 : Digit c32 :=
  ⟨Digits.code32,call32,by decide,by decide,by decide,
    by intro sp;simp [C.amount] <;> omega,fun _ _ k => ⟨k.r13,k.r14⟩⟩

end SignChain
end HarnessX86.Process

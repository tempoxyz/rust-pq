import HarnessX86.MHPair
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Message
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (width sha)
variable {seed want pos len0 last0 cap0 : Nat} {r root : Bytes}
variable {q : Config} {z : Args} {inner : Bool}

def Small (q : Config) :=
  ∀ (s : State) (z : Args), s.rip=BitVec.ofNat 64 q.short →
    s.regs 4=BitVec.ofNat 64 z.sp → armed q z true s →
    8≤z.sp → z.sp+q.frame≤2^47 → s.mem.accessible (z.sp-8) (8+q.frame) true →
    ReachesRet image 0x208a00 s fun t =>
      armed q z true t ∧ Scratch.request t z.sp (z.sp+q.buf) 0 q.n ∧
      t.mem=(Scratch.vacant s.mem (z.sp+q.buf)).writeLE (z.sp-8) 8 q.initS

local macro "mh_short " q:term : tactic => `(tactic| (
  intro s z pc h4 g lo hi hw
  simp [$q:term] at pc hi hw
  janus64_run until [0x208a00]
  all_goals
    refine ⟨armed.pass g ?_,?_,?_⟩ <;>
      simp [saved,Scratch.request,Method.args,Scratch.vacant,$q:term,setRegF,Nat.add_assoc] <;> bv_omega))

theorem small16 : Small c16 := by mh_short c16
theorem small24 : Small c24 := by mh_short c24
theorem small32 : Small c32 := by mh_short c32

theorem small (h : Real q) : Small q := by
  rcases h with rfl|rfl|rfl
  · exact small16
  · exact small24
  · exact small32

def keep (q : Config) (z : Args) (s : State) :=
  s.regs 5=BitVec.ofNat 64 z.pm ∧ s.regs 13=BitVec.ofNat 64 z.len ∧ outerRegs q z s

theorem keep.pass (r : keep q z s) (g : saved s t) : keep q z t :=
  ⟨g.r5.trans r.1,g.r13.trans r.2.1,r.2.2.pass g⟩

theorem shortPair (h : Real q) (e : Env q z s.mem) (p : Pool s.mem (z.start q))
    (pc : s.rip=BitVec.ofNat 64 q.short) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : armed q z true s) :
    ReachesRet image (BitVec.ofNat 64 q.third) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ keep q z t ∧ MemFrame s.mem t.mem (inside q z) ∧
      Pool t.mem (z.start q+7*q.n) ∧
      Vec t.mem (z.sp+q.buf) (Arena.base+(z.start q+3*q.n)) (4*q.n) (z.start q+7*q.n) z.part := by
  have l := h.layout
  have lo := e.space.low
  have hi := e.top
  have rb := e.room
  have mn := l.min
  have mx := l.high
  have fr := l.frame
  have dims := l.dig
  have ub : z.start q+7*q.n≤limit := by unfold Args.start;omega
  refine chain (small h s z pc h4 r (by omega) (by omega) (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨tg,tr,mt⟩
  refine chain (pair (inner:=true) h e p (by unfold Args.start;omega) (by omega) tp tg tr mt) ?_
  rintro u up ⟨⟨u5,u13,ur,req⟩,m,mu,f,pm,vm⟩
  have ef : MemFrame s.mem m (inside q z) :=
    f.mono (by simp [pairArea,Config.hdr,inside];intros;omega)
  have em := e.next l ef
  have nc : Method.reserve8.alloc (2*q.n) (2*q.n+q.n)=4*q.n := by simp [Method.alloc,Method.minCap];omega
  have ret : q.third<2^47 := by rcases h with rfl|rfl|rfl <;> decide
  let a := {s with mem:=m}
  rw [show z.start q+7*q.n=z.start q+3*q.n+4*q.n by omega]
  refine (Scratch.reserve (s:=a) (d:=z.sp+q.buf) em.space pm vm req up mu ret (by omega) (by omega) nc (by omega)).mono ?_
  rintro w ⟨w4,gw,fw,pw,vw⟩
  exact ⟨w4,keep.pass ⟨u5,u13,ur⟩ gw,ef.trans fw (by simp [inside,Scratch.touched];intros;omega),pw,vw⟩


end Sha.Message
end HarnessX86.Process

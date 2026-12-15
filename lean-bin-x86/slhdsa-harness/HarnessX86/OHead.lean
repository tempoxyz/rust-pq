import HarnessX86.OCount
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tail
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Buffer
variable {q : Kind} {z : Job} {t0 : State} {extra pos : Nat}

def enter (q : Kind) (z : Job) (s : State) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧ s.mem.readLE (z.sp+q.pre) 8=z.prev ∧
  if q.b=64 then s.regs 2=BitVec.ofNat 64 z.len ∧ s.regs 1=BitVec.ofNat 64 z.used ∧
    s.mem.readLE (z.sp+64) 8=z.a ∧ s.mem.readLE (z.sp+40) 8=z.len ∧
    (s.regs 8).toNat<2^32 ∧ (s.regs 9).toNat<2^32
  else s.regs 14=BitVec.ofNat 64 z.len ∧ s.regs 3=BitVec.ofNat 64 z.used ∧ s.regs 13=BitVec.ofNat 64 z.a

def init (q : Kind) (z : Job) (s : State) :=
  let m := ((s.mem.writeLE (q.d z) 8 0).writeLE (q.d z+8) 8 1).writeLE (q.d z+16) 8 0
  if q.b=64 then
    let m := (m.writeLE (z.sp+12) 4 (s.regs 8).toNat).writeLE (z.sp+8) 4 (s.regs 9).toNat
    m.writeLE (z.sp+32) 8 z.used
  else m

def front (q : Kind) (z : Job) (t0 s : State) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧ live q z t0 s z.used ∧
  if q.b=64 then s.regs 1=BitVec.ofNat 64 z.used ∧ s.regs 11=BitVec.ofNat 64 z.rem
  else s.regs 5=BitVec.ofNat 64 z.rem ∧ s.regs 13=BitVec.ofNat 64 z.a

def Start (q : Kind) :=
  ∀ (s : State) (z : Job), s.rip=BitVec.ofNat 64 q.body → enter q z s →
    z.used≤z.len → z.len<2^32 → z.sp+q.u≤2^47 → s.mem.accessible z.sp q.u true →
    ReachesRet image (BitVec.ofNat 64 (q.head z)) s fun t =>
      front q z s t ∧ t.mem=init q z s

def NoneLeft (q : Kind) :=
  ∀ (s t0 : State) (z : Job), s.rip=BitVec.ofNat 64 q.none → front q z t0 s → z.rem=0 →
    z.sp+q.u≤2^47 → s.mem.accessible z.sp q.u true →
    ReachesRet image (BitVec.ofNat 64 q.cmp0) s fun t =>
      Have q z t0 t 1 0 0 false ∧ t.regs 0=0#64 ∧ t.mem=s.mem.writeLE (q.d z+16) 8 0

theorem start32 : Start short := by
  intro s z pc r le hl hi hw
  simp [enter,short,Kind.pre] at pc r hi hw
  obtain ⟨h4,_,h2,h1,_,_,h8,h9⟩ := r
  change ReachesRet image (BitVec.ofNat 64 (if z.rem=0 then 0x20b9ea else 0x20bc6a)) s _
  janus64_run until [0x20b9ea,0x20bc6a]
  all_goals
    unfold Job.rem
    split <;> first | apply ReachesRet.done rfl | omega
    simp [front,live,savedT,Job.rem,saved,init,Kind.d,short,setRegF,h4,h2,h1,Nat.add_assoc,Nat.mod_eq_of_lt (show (s.regs 8).toNat<4294967296 from h8),
      Nat.mod_eq_of_lt (show (s.regs 9).toNat<4294967296 from h9)]
    all_goals repeat' apply And.intro
    all_goals first | rfl | (bv_omega;done) | skip

theorem empty32 : NoneLeft short := by
  intro s t0 z pc r e hi hw
  simp [front,live,savedT,short,e] at pc r hi hw ⊢
  obtain ⟨h4,⟨sv,h2,h8,h9⟩,h1,h11⟩ := r
  janus64_run until [0x20b9fc]
  simp [Have,live,savedT,Kind.d,setRegF,h4,saved,h2,h8,h9,sv.r3,sv.r5,sv.r12,sv.r13,sv.r14,sv.r15,Nat.add_assoc]

theorem start64 : Start long := by
  intro s z pc r le hl hi hw
  simp [enter,long,Kind.pre] at pc r hi hw
  obtain ⟨h4,_,h14,h3,h13⟩ := r
  change ReachesRet image (BitVec.ofNat 64 (if z.rem=0 then 0x211cc7 else 0x211e64)) s _
  janus64_run until [0x211cc7,0x211e64]
  all_goals
    unfold Job.rem
    split <;> first | apply ReachesRet.done rfl | omega
    simp [front,live,savedT,Job.rem,init,Kind.d,long,setRegF,h4,h3,h14,h13]
    all_goals repeat' apply And.intro
    all_goals first | rfl | (bv_omega;done) | skip

theorem empty64 : NoneLeft long := by
  intro s t0 z pc r e hi hw
  simp [front,live,savedT,long,e] at pc r hi hw ⊢
  obtain ⟨h4,⟨h14,h3⟩,h5,h13⟩ := r
  janus64_run until [0x211cda]
  simp [Have,live,savedT,Kind.d,setRegF,h4,h14,h3]


end Sha.Tail
end HarnessX86.Process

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

def blockRegs (q : Kind) (z : Job) (t0 s : State) (ptr n : Nat) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧
  if q.b=64 then saved t0 s ∧ s.regs 8=t0.regs 8 ∧ s.regs 9=t0.regs 9 ∧
    s.regs 1=0#64 ∧ s.regs 10=BitVec.ofNat 64 n
  else s.regs 14=BitVec.ofNat 64 ptr ∧ s.regs 12=BitVec.ofNat 64 n ∧ s.regs 15=0#64 ∧
    s.regs 13=BitVec.ofNat 64 z.sp ∧ s.regs 5=BitVec.ofNat 64 (z.sp+64)

def blockSlots (q : Kind) (z : Job) (m : Memory) (ptr n : Nat) :=
  q.b=64 → m.readLE (z.sp+72) 8=ptr ∧ m.readLE (z.sp+16) 8=n

def putCount (q : Kind) (z : Job) (m : Memory) (ptr n : Nat) :=
  if q.b=64 then
    let x := m.writeLE (z.sp+72) 8 ptr
    let x := x.writeLE (ptr+n) 8 (revBytesNat 8 z.bits)
    x.writeLE (z.sp+16) 8 (n+8)
  else
    let x := m.writeLE (ptr+n+8) 8 (revBytesNat 8 z.bits)
    x.writeLE (ptr+n) 8 0

def Emit (q : Kind) :=
  ∀ (s t0 : State) (z : Job) (n ptr : Nat), s.rip=BitVec.ofNat 64 q.emit →
    countRegs q z t0 s n → s.mem.readLE (q.d z+8) 8=ptr →
    z.len+z.prev<2^32 → z.sp+q.u≤2^47 → s.mem.accessible z.sp q.u true →
    ptr+n+q.s≤z.sp → s.mem.accessible (ptr+n) q.s true →
    ReachesRet image (BitVec.ofNat 64 q.next) s fun t =>
      blockRegs q z t0 t ptr (n+q.s) ∧ t.mem=putCount q z s.mem ptr n

theorem maskHigh (v : Nat) (hv : v<2^32) : 504403158265495552 &&& v=0 := by
  have e : v &&& (2^32-1)=v := (Nat.and_two_pow_sub_one_eq_mod v 32).trans (Nat.mod_eq_of_lt hv)
  rw [← e,Nat.and_comm v,← Nat.and_assoc,show 504403158265495552 &&& (2^32-1)=0 by decide,Nat.zero_and]

theorem emit32 : Emit short := by
  intro s t0 z n ptr pc st hp ht hi hw low wr
  simp [countRegs,live32,Kind.d,short,Nat.add_assoc] at pc st hp hi hw low wr ⊢
  obtain ⟨h4,h10,h2,sv,h8,h9⟩ := st
  janus64_run until [0x20ba80]
  simp [blockRegs,putCount,Job.bits,Nat.mul_comm _ 8,setRegF,h4,saved,h8,h9,sv.r3,sv.r5,sv.r12,sv.r13,sv.r14,sv.r15]
  all_goals repeat' apply And.intro
  all_goals first | (bv_omega;done) | skip

theorem emit64 : Emit long := by
  intro s t0 z n ptr pc st hp ht hi hw low wr
  simp [countRegs,live32,Kind.d,long,Nat.add_assoc] at pc st hp hi hw low wr ⊢
  obtain ⟨h4,h12,h14⟩ := st
  janus64_run until [0x211d60]
  simp [blockRegs,putCount,Job.bits,Nat.mul_comm _ 8,setRegF,h4,Nat.add_assoc]
  all_goals repeat' apply And.intro
  all_goals first | (bv_omega;done) | skip
  rw [maskHigh _ (by rw [Nat.shiftRight_eq_div_pow];omega)]

end Sha.Tail
end HarnessX86.Process

import HarnessX86.OZeros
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

def live32 (q : Kind) (t0 s : State) :=
  q.b=64 → saved t0 s ∧ s.regs 8=t0.regs 8 ∧ s.regs 9=t0.regs 9

def countRegs (q : Kind) (z : Job) (t0 s : State) (n : Nat) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧ s.regs q.ti=BitVec.ofNat 64 n ∧
  s.regs q.rg=BitVec.ofNat 64 (z.len+z.prev) ∧ live32 q t0 s

def branch (q : Kind) (n cap : Nat) := if cap<n+q.s then q.room else q.emit

def Enough (q : Kind) :=
  ∀ (s t0 : State) (z : Job) (n cap : Nat), s.rip=BitVec.ofNat 64 q.tail →
    ended q z t0 s n → backup q z t0 s.mem → s.mem.readLE (q.d z) 8=cap →
    n≤cap → cap≤1024 → z.len+z.prev<2^32 → z.used≤z.len →
    z.sp+q.u≤2^47 → s.mem.accessible z.sp q.u true →
    ReachesRet image (BitVec.ofNat 64 (branch q n cap)) s fun t =>
      countRegs q z t0 t n ∧ t.mem=s.mem

def spillTotal (q : Kind) (z : Job) (m : Memory) :=
  if q.b=64 then m.writeLE (z.sp+40) 8 (z.len+z.prev) else m

def retained (q : Kind) (z : Job) (t0 s : State) :=
  if q.b=64 then saved t0 s else s.regs 14=BitVec.ofNat 64 (z.len+z.prev)

def Reserve (q : Kind) :=
  ∀ (s t0 : State) (z : Job) (n : Nat), s.rip=BitVec.ofNat 64 q.room →
    countRegs q z t0 s n → z.len+z.prev<2^32 → 120≤z.sp → z.sp+q.u≤2^47 →
    s.mem.accessible (z.sp-8) (8+q.u) true →
    ReachesRet image 0x208a00#64 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (q.d z) ∧
      Method.reserve8.args t n q.s ∧ retained q z t0 t ∧
      t.mem=(spillTotal q z s.mem).writeLE (z.sp-8) 8 q.rt

def Restore (q : Kind) :=
  ∀ (s t0 : State) (z : Job) (n : Nat), s.rip=BitVec.ofNat 64 q.rt →
    s.regs 4=BitVec.ofNat 64 z.sp → retained q z t0 s →
    (q.b=64 → s.mem.readLE (z.sp+40) 8=z.len+z.prev ∧
     s.mem.readLE (z.sp+12) 4=(t0.regs 8).toNat ∧ s.mem.readLE (z.sp+8) 4=(t0.regs 9).toNat) →
    s.mem.readLE (q.d z+16) 8=n → z.sp+q.u≤2^47 → s.mem.accessible z.sp q.u true →
    ReachesRet image (BitVec.ofNat 64 q.emit) s fun t =>
      countRegs q z t0 t n ∧ t.mem=s.mem

end Sha.Tail
end HarnessX86.Process

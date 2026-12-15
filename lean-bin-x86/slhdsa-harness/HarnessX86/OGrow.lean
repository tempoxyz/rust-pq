import HarnessX86.OCarry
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

def subtotal (z : Job) (pad : Bool) := if pad then z.sum else z.used
def growPC (q : Kind) (pad : Bool) := if pad then q.zmore else q.extra
def resumePC (q : Kind) (pad : Bool) := if pad then q.rz else q.r1
def afterPC (q : Kind) (pad : Bool) := if pad then q.zw else q.mark

def extraRegs (q : Kind) (z : Job) (s : State) (pad : Bool) :=
  q.b≠64 → pad=true → s.regs 13=BitVec.ofNat 64 z.sp ∧ s.regs 5=BitVec.ofNat 64 z.prev

def Aux (q : Kind) (z : Job) (t0 s : State) (n : Nat) (pad : Bool) :=
  savedT q z t0 s (subtotal z pad) ∧ extraRegs q z s pad ∧
  (q.b≠64 → s.regs q.ti=BitVec.ofNat 64 n)

theorem Aux.pass {pad : Bool} (h : Real q) (a : Aux q z t0 s n pad) (g : saved s t) :
    Aux q z t0 t n pad := by
  refine ⟨a.1.pass g,fun b p => ⟨g.r13.trans (a.2.1 b p).1,g.r5.trans (a.2.1 b p).2⟩,fun b => ?_⟩
  rw [← a.2.2 b]
  rcases h with rfl|rfl
  · exact False.elim (b rfl)
  · exact g.r12

def beforeGrow (q : Kind) (z : Job) (m : Memory) (n : Nat) :=
  if q.b=64 then m.writeLE (z.sp+16) 8 n else m

def Have (q : Kind) (z : Job) (t0 s : State) (ptr cap n : Nat) (pad : Bool) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧ s.regs q.ti=BitVec.ofNat 64 n ∧
  if pad then marked q z t0 s ∧ extraRegs q z s true ∧ s.regs 0=BitVec.ofNat 64 cap
  else live q z t0 s z.used ∧ s.regs q.tptr=BitVec.ofNat 64 ptr

def GrowCall (q : Kind) (pad : Bool) :=
  ∀ (s t0 : State) (z : Job) (n : Nat), s.rip=BitVec.ofNat 64 (growPC q pad) →
    s.regs 4=BitVec.ofNat 64 z.sp → s.regs q.ti=BitVec.ofNat 64 n →
    savedT q z t0 s (subtotal z pad) → extraRegs q z s pad → n≤256 →
    120≤z.sp → z.sp+q.u≤2^47 → s.mem.accessible (z.sp-8) (8+q.u) true →
    ReachesRet image 0x205b90#64 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (q.d z) ∧
      Aux q z t0 t n pad ∧ t.mem=(beforeGrow q z s.mem n).writeLE (z.sp-8) 8 (resumePC q pad)

def GrowBack (q : Kind) (pad : Bool) :=
  ∀ (s t0 : State) (z : Job) (n ptr cap : Nat), s.rip=BitVec.ofNat 64 (resumePC q pad) →
    s.regs 4=BitVec.ofNat 64 z.sp → Aux q z t0 s n pad → backup q z t0 s.mem →
    tally q z s.mem (subtotal z pad) → (q.b=64 → s.mem.readLE (z.sp+16) 8=n) →
    s.mem.readLE (q.d z) 8=cap → s.mem.readLE (q.d z+8) 8=ptr →
    z.sp+q.u≤2^47 → s.mem.accessible z.sp q.u true →
    ReachesRet image (BitVec.ofNat 64 (afterPC q pad)) s fun t =>
      Have q z t0 t ptr cap n pad ∧ t.mem=s.mem

end Sha.Tail
end HarnessX86.Process

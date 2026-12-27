import HarnessX86.OHead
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

def srcSlot (q : Kind) (z : Job) (m : Memory) :=
  q.b=64 → m.readLE (z.sp+64) 8=z.a
def partM (q : Kind) (z : Job) (m : Memory) :=
  if q.b=64 then (m.writeLE (z.sp+64) 8 z.endPtr).writeLE (z.sp+24) 8 z.rem else m
def secondM (q : Kind) (z : Job) (m : Memory) (ptr : Nat) :=
  if q.b=64 then (m.writeLE (z.sp+48) 8 ptr).writeLE (z.sp+16) 8 0 else m

def mid (q : Kind) (z : Job) (t0 s : State) :=
  savedT q z t0 s z.used ∧ (q.b≠64 →
    s.regs 13=BitVec.ofNat 64 z.endPtr ∧ s.regs 5=BitVec.ofNat 64 z.rem)

theorem mid.pass (r : mid q z t0 s) (g : saved s t) : mid q z t0 t :=
  ⟨r.1.pass g,fun h => ⟨g.r13.trans (r.2 h).1,g.r5.trans (r.2 h).2⟩⟩

def midMem (q : Kind) (z : Job) (m : Memory) :=
  q.b=64 → m.readLE (z.sp+64) 8=z.endPtr ∧ m.readLE (z.sp+24) 8=z.rem

def secondMem (q : Kind) (z : Job) (m : Memory) (ptr : Nat) :=
  if q.b=64 then m.readLE (z.sp+48) 8=ptr ∧ m.readLE (z.sp+16) 8=0 else True

def secondRegs (q : Kind) (z : Job) (t0 s : State) (ptr : Nat) :=
  mid q z t0 s ∧ (q.b≠64 → s.regs 15=BitVec.ofNat 64 ptr ∧ s.regs 12=0#64)

theorem secondRegs.pass (r : secondRegs q z t0 s ptr) (g : saved s t) : secondRegs q z t0 t ptr :=
  ⟨r.1.pass g,fun h => ⟨g.r15.trans (r.2 h).1,g.r12.trans (r.2 h).2⟩⟩

def Request (q : Kind) :=
  ∀ (s t0 : State) (z : Job), s.rip=BitVec.ofNat 64 q.copy → front q z t0 s → srcSlot q z s.mem →
    z.a+z.used≤2^47 → z.rem<128 → 120≤z.sp → z.sp+q.u≤2^47 →
    s.mem.accessible (z.sp-8) (8+q.u) true →
    ReachesRet image 0x208a00#64 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (q.d z) ∧
      Method.reserve8.args t 0 z.rem ∧ mid q z t0 t ∧ t.mem=(partM q z s.mem).writeLE (z.sp-8) 8 q.rs

def Copy (q : Kind) :=
  ∀ (s t0 : State) (z : Job) (ptr : Nat), s.rip=BitVec.ofNat 64 q.rs →
    s.regs 4=BitVec.ofNat 64 z.sp → mid q z t0 s → midMem q z s.mem →
    s.mem.readLE (q.d z+8) 8=ptr → s.mem.readLE (q.d z+16) 8=0 →
    ptr<2^47 → 0x227db0≤z.sp-8 → z.sp+q.u≤2^47 →
    s.mem.accessible (z.sp-8) (8+q.u) true → HasCopy s.mem →
    ReachesRet image 0x205990#64 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 ptr ∧
      t.regs 6=BitVec.ofNat 64 z.endPtr ∧ t.regs 2=BitVec.ofNat 64 z.rem ∧
      secondRegs q z t0 t ptr ∧ t.mem=(secondM q z s.mem ptr).writeLE (z.sp-8) 8 q.rc

def Close (q : Kind) :=
  ∀ (s t0 : State) (z : Job) (ptr cap : Nat), s.rip=BitVec.ofNat 64 q.rc →
    s.regs 4=BitVec.ofNat 64 z.sp → secondRegs q z t0 s ptr → midMem q z s.mem →
    secondMem q z s.mem ptr → backup q z t0 s.mem → s.mem.readLE (q.d z) 8=cap →
    z.rem<128 → z.sp+q.u≤2^47 → s.mem.accessible z.sp q.u true →
    ReachesRet image (BitVec.ofNat 64 q.cmp1) s fun t =>
      Have q z t0 t ptr cap z.rem false ∧ t.regs 0=BitVec.ofNat 64 cap ∧
      t.mem=s.mem.writeLE (q.d z+16) 8 z.rem

end Sha.Tail
end HarnessX86.Process

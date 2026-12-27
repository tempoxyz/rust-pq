import HarnessX86.OByte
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

def tallyMem (q : Kind) (z : Job) (m : Memory) :=
  if q.b=64 then m.writeLE (z.sp+32) 8 z.sum else m

def SetUp (q : Kind) :=
  ∀ (s t0 : State) (z : Job) (n cap : Nat), s.rip=BitVec.ofNat 64 q.loop →
    written q z t0 s cap n false → s.mem.readLE (q.d z) 8=cap →
    z.sum<2^32 → z.sp+q.u≤2^47 → s.mem.accessible z.sp q.u true →
    ReachesRet image (BitVec.ofNat 64 q.ztest) s fun t =>
      written q z t0 t cap n true ∧ t.mem=tallyMem q z s.mem

theorem setup32 : SetUp short := by
  intro s t0 z n cap pc reg hc le hi hw
  simp [written,marked,live,savedT,Kind.d,short] at pc reg hc hi hw
  obtain ⟨h4,h10,⟨sv,h2,h8,h9⟩,h6⟩ := reg
  janus64_run until [0x20bc31]
  apply ReachesRet.done rfl
  simp [written,tallyMem,marked,live,savedT,extraRegs,setRegF,short,h4,h10,saved,h2,h8,h9,h6,sv.r3,sv.r5,sv.r12,sv.r13,sv.r14,sv.r15]

theorem setup64 : SetUp long := by
  intro s t0 z n cap pc reg hc le hi hw
  simp [written,marked,live,savedT,Kind.d,long] at pc reg hc hi hw
  obtain ⟨h4,h12,⟨h14,h3⟩,h5⟩ := reg
  janus64_run until [0x211e51]
  apply ReachesRet.done rfl
  simp [written,tallyMem,marked,live,savedT,extraRegs,setRegF,long,h4,h12,h14,h3,h5]

theorem setup (h : Real q) : SetUp q := by
  rcases h with rfl|rfl
  · exact setup32
  · exact setup64

end Sha.Tail
end HarnessX86.Process

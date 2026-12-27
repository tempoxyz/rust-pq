import HarnessX86.OSem
import HarnessX86.OTail
import HarnessX86.Spill
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Stream
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}


structure Args where
  sp : Nat
  origin : Nat
  d : Nat
  p : Nat
  a : Nat
  len : Nat
  prev : Nat

def Args.job (z : Args) (used : Nat) : Tail.Job := ⟨z.sp,z.origin,z.a,z.len,used,z.prev⟩
def Args.bytes (z : Args) (m : Memory) := outBytes m z.a z.len
def Args.stk (z : Args) (frame : Nat) := [(z.sp-1400,z.sp+frame-8)]
def Args.frameWrites (z : Args) (frame : Nat) :=
  [(z.sp-1400,z.sp+frame-8),(Arena.base+z.origin,cursor+8)]
def Args.changes (z : Args) (frame sz : Nat) := (z.d,z.d+sz)::z.frameWrites frame
def Args.regs (z : Args) (s : State) :=
  s.regs 7=BitVec.ofNat 64 z.d ∧ s.regs 6=BitVec.ofNat 64 z.p ∧
  s.regs 2=BitVec.ofNat 64 z.prev ∧ s.regs 1=BitVec.ofNat 64 z.a ∧ s.regs 8=BitVec.ofNat 64 z.len

structure Space (z : Args) (frame sz : Nat) (m : Memory) : Prop where
  low : bssEnd+1400≤z.sp
  top : z.sp+frame≤2^47
  align : z.sp%16=0
  stack : m.accessible (z.sp-1400) (1400+frame) true
  out : m.accessible z.d sz true
  outHi : z.d+sz≤2^47
  above : z.sp+frame≤z.d
  iv : m.accessible z.p sz false
  ivHi : z.p+sz≤2^47
  separate : z.p+sz≤z.sp-1400 ∨ z.sp+frame≤z.p
  src : m.accessible z.a z.len false
  hi : z.a+z.len≤2^47
  apart : z.a+z.len≤z.sp-1400 ∨ z.sp+frame≤z.a
  safe : z.a+z.len≤Arena.base+z.origin ∨ cursor+8≤z.a
  small : z.len+z.prev<2^32
  room : z.origin+1040≤limit
  rom : Constants m

variable {z : Args} {frame sz : Nat}

theorem Space.wr (e : Space z frame sz m) (b : z.sp-1400≤a) (h : a+n≤z.sp+frame) :
    m.accessible a n true := accessible_mono _ e.stack b (by have := e.low;omega)

theorem Space.pass (e : Space z frame sz m) (f : MemFrame m m1 rs)
    (o : Outside 0x200000 0x27db0 rs) : Space z frame sz m1 :=
  ⟨e.low,e.top,e.align,(f.accessible _ _ _).trans e.stack,(f.accessible _ _ _).trans e.out,
    e.outHi,e.above,(f.accessible _ _ _).trans e.iv,e.ivHi,e.separate,
    (f.accessible _ _ _).trans e.src,e.hi,e.apart,e.safe,e.small,e.room,e.rom.pass f o⟩

theorem Space.keep (e : Space z frame sz m) (f : MemFrame m m1 (z.frameWrites frame)) :
    Space z frame sz m1 := by
  have := e.low
  obtain ⟨bot,ce,_,_⟩ := Buffer.floor
  have : 0x227db0≤bssEnd := by decide
  exact e.pass f (by simp [Args.frameWrites];omega)

theorem Space.keepStack (e : Space z frame sz m) (f : MemFrame m m1 (z.stk frame)) :
    Space z frame sz m1 := by
  have := e.low
  have : 0x227db0≤bssEnd := by decide
  exact e.pass f (by simp [Args.stk];omega)

theorem Space.pool (e : Space z frame sz m) (f : MemFrame m m1 (z.stk frame))
    (p : Pool m off) : Pool m1 off := by
  have := e.low
  have : 0x227db0≤bssEnd := by decide
  have := Buffer.floor.2.1
  exact p.pass f (by simp [Args.stk];omega) (by simp [Args.stk];omega)

theorem Space.read (e : Space z frame sz m) (f : MemFrame m m1 (z.stk frame)) :
    z.bytes m1=z.bytes m := by
  have := e.apart
  exact bytes_frame f _ _ (by simp [Args.stk];omega)

theorem Space.tail {q : Tail.Kind} (e : Space z frame sz m) (h : q.u≤frame)
    (hu : used≤z.len) (rem : z.len-used<q.b) : Tail.Space q (z.job used) m := by
  have := e.low
  have := e.top
  have := e.apart
  refine ⟨?_,?_,e.wr ?_ ?_,e.room,hu,rem,e.small,e.hi,?_,e.safe,e.src⟩ <;> simp only [Args.job] <;> omega

theorem tail_frame {q : Tail.Kind} (f : MemFrame m m1 (Tail.footprint q (z.job used)))
    (hi : q.v+24≤frame-56) (lo : 136≤frame) :
    MemFrame m m1 [(z.sp-1400,z.sp+(frame-56)),(Arena.base+z.origin,cursor+8)] := by
  apply f.mono
  simp [Tail.footprint,Tail.Kind.d,Args.job];intros;split <;> omega

def savedSlots (z : Args) (s : State) (m : Memory) (localSz : Nat) :=
  slots s m (z.sp+localSz) [3,12,13,14,15,5]

end Sha.Stream
end HarnessX86.Process

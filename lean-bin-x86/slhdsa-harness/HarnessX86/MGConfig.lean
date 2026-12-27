import HarnessX86.MGFresh
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Mgf
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (sha width)
variable {wide : Bool} {i0 idx out seed pos want dest h baseOff left budget : Nat}

/-- The 128-bit variant inlines MGF1; the other two tail-call the shared
    SHA-512 instance. Both use one buffer for the seed and counter, another
    to accumulate complete digests, and a third to truncate the result. -/
def scratch (wide : Bool) := if wide then 0 else 32
def acc (wide : Bool) := if wide then 32 else 80
def digest (wide : Bool) := if wide then 72 else 112
def destSlot (wide : Bool) := if wide then 56 else 104
def top (wide : Bool) := if wide then 136 else 144
def header (wide : Bool) := if wide then 0x212860 else 0x208740
def newBuf (wide : Bool) := if wide then 0x212892 else 0x208775
def extend (wide : Bool) := if wide then 0x2128ae else 0x208791
def ready (wide : Bool) := if wide then 0x21295b else 0x20882e
def hashed (wide : Bool) := if wide then 0x2128e6 else 0x2087cc
def spaceAt (wide : Bool) := if wide then 0x212987 else 0x20885a
def tailPC (wide : Bool) := if wide then 0x212996 else 0x208869
def takeBuf (wide : Bool) := if wide then 0x2129ce else 0x2088a6
def deliver (wide : Bool) := if wide then 0x2129e7 else 0x2088c2
def restore (wide : Bool) := if wide then 0x212832 else 0x2085e7
def counter (wide : Bool) := if wide then 3 else 12
def offsetReg (wide : Bool) := if wide then 5 else 13
def ptrReg (wide : Bool) := if wide then 12 else 5
def lenReg (wide : Bool) := if wide then 13 else 14
def outReg (wide : Bool) := if wide then 14 else 3

def track (wide : Bool) (s : State) (len i : Nat) :=
  s.regs 15=BitVec.ofNat 64 len ∧ s.regs (counter wide)=BitVec.ofNat 64 i ∧
  s.regs (offsetReg wide)=BitVec.ofNat 64 (width wide*i)

def kept (wide : Bool) (s : State) (i : Nat) :=
  s.regs (counter wide)=BitVec.ofNat 64 i ∧
  s.regs (offsetReg wide)=BitVec.ofNat 64 (width wide*i)

theorem kept.pass (r : kept wide s i) (g : saved s t) : kept wide t i := by
  cases wide
  · exact ⟨g.r12.trans r.1,g.r13.trans r.2⟩
  · exact ⟨g.r3.trans r.1,g.r5.trans r.2⟩

theorem track.pass (r : track wide s len i) (g : saved s t) : track wide t len i :=
  ⟨g.r15.trans r.1,kept.pass r.2 g⟩

def current (wide : Bool) (s : State) (ptr n : Nat) :=
  s.regs (ptrReg wide)=BitVec.ofNat 64 ptr ∧ s.regs (lenReg wide)=BitVec.ofNat 64 n

theorem current.pass (r : current wide s ptr n) (g : saved s t) : current wide t ptr n := by
  cases wide
  · exact ⟨g.r5.trans r.1,g.r14.trans r.2⟩
  · exact ⟨g.r12.trans r.1,g.r13.trans r.2⟩

def roundBytes (wide : Bool) (xs : Bytes) (i : Nat) := sha wide (xs++Spec.toByte i 4)
def chunks (wide : Bool) (xs : Bytes) (i : Nat) :=
  (List.range i).flatMap (roundBytes wide xs)
def rounds (wide : Bool) (want : Nat) := (want+width wide-1)/width wide

theorem more (wide : Bool) (xs : Bytes) (i : Nat) :
    chunks wide xs (i+1)=chunks wide xs i ++ roundBytes wide xs i := by
  simp [chunks,List.range_succ]

theorem width_ok (wide : Bool) : width wide=32 ∨ width wide=64 := by cases wide <;> decide

theorem chunkLen (wide : Bool) (xs : Bytes) (i : Nat) : (chunks wide xs i).length=width wide*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [more,List.length_append,ih,roundBytes,Stream.length_sha,Nat.mul_succ]

def partialArea (wide : Bool) (sp off : Nat) :=
  [(sp-1816,sp),(sp+scratch wide,sp+scratch wide+24),(sp+digest wide,sp+top wide),
    (Arena.base+off,cursor+8)]

def bodyArea (wide : Bool) (sp origin : Nat) :=
  (sp+acc wide,sp+acc wide+24)::partialArea wide sp origin

structure Bounds (sp seed len origin : Nat) : Prop where
  seedLo : Arena.base≤seed
  seedHi : seed+len≤Arena.base+origin
  min : 64≤len
  max : len≤128
  budget : origin+4096≤limit

structure Inputs (wide : Bool) (sp seed len origin : Nat) (m : Memory) (xs : Bytes) : Prop where
  space : Scratch.Space sp (top wide) m
  facts : Bounds sp seed len origin
  address : m.readLE (sp+64) 8=seed
  value : outBytes m seed len=xs

theorem Inputs.pass (e : Inputs wide sp seed len origin m xs) (f : MemFrame m m1 (bodyArea wide sp origin)) :
    Inputs wide sp seed len origin m1 xs := by
  have lo := e.space.low
  have sl := e.facts.seedLo
  have sh := e.facts.seedHi
  have room := e.facts.budget
  obtain ⟨bot,ce,_,le⟩ := Buffer.floor
  refine ⟨e.space.pass f ?_,e.facts,(f.readLE _ _ ?_).trans e.address,(bytes_frame f _ _ ?_).trans e.value⟩ <;>
    cases wide <;> simp [bodyArea,partialArea,scratch,digest,acc,top] <;> omega


end Sha.Mgf
end HarnessX86.Process

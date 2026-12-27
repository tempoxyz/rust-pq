import HarnessX86.PWrite
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}
variable {b x y : Span}

structure Batch where
  sp : Nat
  blocks : Nat
  total : Nat
  first : Nat
  last : Nat

def Batch.atBlock (z : Batch) (j : Nat) := z.blocks+64*j

variable {z : Batch}

structure Valid (z : Batch) (c : Code) (m : Memory) : Prop extends Safe c m z.sp where
  countLt : z.total≤128
  top : z.blocks+64*z.total≤2^47
  blockLo : 0x227db0≤z.blocks
  firstHi : z.first+4*z.total≤2^47
  lastHi : z.last+4*z.total≤2^47
  stack : z.sp+c.frame≤z.blocks ∨ z.blocks+64*z.total≤z.sp-8
  firstSp : z.sp+c.frame≤z.first ∨ z.first+4*z.total≤z.sp-8
  lastSp : z.sp+c.frame≤z.last ∨ z.last+4*z.total≤z.sp-8
  firstB : z.blocks+64*z.total≤z.first ∨ z.first+4*z.total≤z.blocks
  lastB : z.blocks+64*z.total≤z.last ∨ z.last+4*z.total≤z.blocks
  blocks : m.accessible z.blocks (64*z.total) true
  first : m.accessible z.first (4*z.total) false
  last : m.accessible z.last (4*z.total) false

def Outer (c : Code) (z : Batch) (s : State) (j : Nat) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧ s.regs 6=BitVec.ofNat 64 z.blocks ∧
  s.regs 1=BitVec.ofNat 64 z.first ∧ s.regs (if c.n=24 then 14 else 8)=BitVec.ofNat 64 j ∧
  (c.n≠16 → s.regs 2=BitVec.ofNat 64 z.total ∧ s.regs 9=BitVec.ofNat 64 z.last)

def args16 (z : Batch) (m : Memory) :=
  m.readLE (z.sp+80) 8=z.blocks ∧ m.readLE (z.sp+72) 8=z.total ∧
  m.readLE (z.sp+88) 8=z.first ∧ m.readLE (z.sp+96) 8=z.last

def tail16 (z : Batch) (s : State) (j : Nat) (b x : Span) (tag : Nat) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧
  s.regs 0=BitVec.ofNat 64 (x.get 0 2) ∧
  s.regs 2=BitVec.ofNat 64 (tag/65536 &&& 65280) ∧
  s.regs 1=BitVec.ofNat 64 (tag/65536%256) ∧
  s.mem.readLE (z.sp+104) 8=(z.atBlock j) ∧
  s.regs 8=BitVec.ofNat 64 j ∧
  s.regs 6=BitVec.ofNat 64 z.blocks ∧
  s.regs 9=BitVec.ofNat 64 z.total ∧
  s.mem.readLE (z.sp+88) 8=z.first ∧
  s.mem.readLE z.sp 4=(front b tag) ∧
  s.regs 3=BitVec.ofNat 64 (x.get 2 4) ∧
  s.regs 11=BitVec.ofNat 64 (x.get 6 4) ∧
  s.regs 10=BitVec.ofNat 64 (x.get 10 4) ∧
  s.regs 5=BitVec.ofNat 64 (rear b x 16)

def args24 (z : Batch) (m : Memory) :=
  m.readLE (z.sp+48) 8=z.blocks ∧ m.readLE (z.sp+56) 8=z.total ∧
  m.readLE (z.sp+64) 8=z.first ∧ m.readLE (z.sp+72) 8=z.last

def tail24 (z : Batch) (s : State) (j : Nat) (b x : Span) (tag : Nat) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧
  s.regs 0=BitVec.ofNat 64 (x.get 0 2) ∧
  s.regs 3=BitVec.ofNat 64 (tag/65536 &&& 65280) ∧
  s.regs 10=BitVec.ofNat 64 (tag/65536%256) ∧
  s.regs 13=BitVec.ofNat 64 (z.atBlock j) ∧
  s.regs 14=BitVec.ofNat 64 j ∧
  s.regs 6=BitVec.ofNat 64 z.blocks ∧
  s.regs 2=BitVec.ofNat 64 z.total ∧
  s.regs 1=BitVec.ofNat 64 z.first ∧
  s.regs 9=BitVec.ofNat 64 z.last ∧
  s.regs 12=BitVec.ofNat 64 (front b tag) ∧
  s.mem.readLE z.sp 4=(x.get 2 4) ∧
  s.regs 5=BitVec.ofNat 64 (x.get 6 4) ∧
  s.regs 7=BitVec.ofNat 64 (x.get 10 4) ∧
  s.regs 8=BitVec.ofNat 64 (x.get 14 4) ∧
  s.regs 11=BitVec.ofNat 64 (x.get 18 4) ∧
  s.regs 15=BitVec.ofNat 64 (rear b x 24)

def args32 (z : Batch) (m : Memory) :=
  m.readLE (z.sp+64) 8=z.blocks ∧ m.readLE (z.sp+72) 8=z.total ∧
  m.readLE (z.sp+80) 8=z.first ∧ m.readLE (z.sp+88) 8=z.last

def tail32 (z : Batch) (s : State) (j : Nat) (b x : Span) (tag : Nat) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧
  s.regs 0=BitVec.ofNat 64 (x.get 0 2) ∧
  s.regs 9=BitVec.ofNat 64 (tag/65536 &&& 65280) ∧
  s.regs 11=BitVec.ofNat 64 (tag/65536%256) ∧
  s.regs 7=BitVec.ofNat 64 (z.atBlock j) ∧
  s.mem.readLE (z.sp+104) 8=j ∧
  s.regs 6=BitVec.ofNat 64 z.blocks ∧
  s.regs 2=BitVec.ofNat 64 z.total ∧
  s.regs 1=BitVec.ofNat 64 z.first ∧
  s.regs 14=BitVec.ofNat 64 z.last ∧
  s.regs 5=BitVec.ofNat 64 (front b tag) ∧
  s.mem.readLE (z.sp+12) 4=(x.get 2 4) ∧
  s.mem.readLE (z.sp+8) 4=(x.get 6 4) ∧
  s.regs 8=BitVec.ofNat 64 (x.get 10 4) ∧
  s.regs 10=BitVec.ofNat 64 (x.get 14 4) ∧
  s.regs 15=BitVec.ofNat 64 (x.get 18 4) ∧
  s.regs 3=BitVec.ofNat 64 (x.get 22 4) ∧
  s.regs 12=BitVec.ofNat 64 (x.get 26 4) ∧
  s.regs 13=BitVec.ofNat 64 (rear b x 32)

def Args (c : Code) (z : Batch) (m : Memory) :=
  if c.n=16 then args16 z m else if c.n=24 then args24 z m else args32 z m

def Tail (c : Code) (z : Batch) (s : State) (j : Nat) (b x : Span) (tag : Nat) :=
  if c.n=16 then tail16 z s j b x tag else if c.n=24 then tail24 z s j b x tag else tail32 z s j b x tag

def writeBack (c : Code) (m : Memory) (d : Nat) (b x : Span) (tag : Nat) :=
  if c.n=16 then store16 m d b x tag else if c.n=24 then store24 m d b x tag else store32 m d b x tag

def Code.one (c : Code) (z : Batch) (j : Nat) :=
  [(z.sp-8,z.sp+c.acc),(z.atBlock j,z.atBlock j+64)]

def nextPC (c : Code) (z : Batch) (j : Nat) := if j+1=z.total then c.done else c.outer

theorem Valid.pass (e : Valid z c m) (f : MemFrame m m1 rs) (o : Outside 0x200000 0x27db0 rs) :
    Valid z c m1 :=
  ⟨e.toSafe.pass f o,e.countLt,e.top,e.blockLo,e.firstHi,e.lastHi,e.stack,e.firstSp,e.lastSp,
    e.firstB,e.lastB,(f.accessible _ _ _).trans e.blocks,
    (f.accessible _ _ _).trans e.first,(f.accessible _ _ _).trans e.last⟩

theorem Valid.block (e : Valid z c m) (hj : j<z.total) :
    m.accessible (z.atBlock j) 64 true := by
  unfold Batch.atBlock
  exact accessible_mono _ e.blocks (by omega) (by omega)

theorem Valid.ne (e : Valid z c m) (hj : j<z.total) :
    z.sp+c.acc≤z.atBlock j ∨ z.atBlock j+64≤z.sp-8 := by
  have := e.stack
  unfold Code.frame at this
  unfold Batch.atBlock
  omega

end Sha.Portable
end HarnessX86.Process

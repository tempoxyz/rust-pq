import HarnessX86.PMath
import HarnessX86.PCore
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

/-- The unmodified words on either side of the chain value. -/
def fixed16 (m : Memory) (sp : Nat) (b : Span) (stop : Nat) :=
  m.readLE (sp+68) 4=stop ∧
  m.readLE (sp+128) 16=pack4 (b.get 0 16) ∧
  m.readLE (sp+56) 4=b.get 16 2 ∧
  m.readLE (sp+112) 16=pack4 (b.get 40 16) ∧
  m.readLE (sp+60) 4=revBytesNat 4 (b.get 56 4) ∧
  m.readLE (sp+64) 4=revBytesNat 4 (b.get 60 4)

def carried16 (s : State) (b x : Span) :=
  s.regs 3=BitVec.ofNat 64 (x.get 2 4) ∧
  s.regs 11=BitVec.ofNat 64 (x.get 6 4) ∧
  s.regs 10=BitVec.ofNat 64 (x.get 10 4) ∧
  s.regs 5=BitVec.ofNat 64 (rear b x 16)

def fixed24 (m : Memory) (sp : Nat) (b : Span) (stop : Nat) :=
  m.readLE sp 4=stop ∧
  m.readLE (sp+112) 16=pack4 (b.get 0 16) ∧
  m.readLE (sp+44) 4=b.get 16 2 ∧
  m.readLE (sp+96) 16=pack4 (b.get 48 16)

def carried24 (s : State) (b x : Span) :=
  s.xmm 0=BitVec.ofNat 128 (x.get 2 16) ∧
  s.regs 11=BitVec.ofNat 64 (x.get 18 4) ∧
  s.regs 15=BitVec.ofNat 64 (rear b x 24)

def fixed32 (m : Memory) (sp : Nat) (b : Span) (stop : Nat) :=
  m.readLE (sp+12) 4=stop ∧
  m.readLE (sp+112) 16=pack4 (b.get 0 16) ∧
  m.readLE (sp+48) 4=b.get 16 2 ∧
  m.readLE (sp+60) 4=revBytesNat 4 (b.get 56 4) ∧
  m.readLE (sp+8) 4=revBytesNat 4 (b.get 60 4)

def carried32 (s : State) (b x : Span) :=
  s.xmm 0=BitVec.ofNat 128 (x.get 2 16) ∧
  s.regs 15=BitVec.ofNat 64 (x.get 18 4) ∧
  s.regs 3=BitVec.ofNat 64 (x.get 22 4) ∧
  s.regs 12=BitVec.ofNat 64 (x.get 26 4) ∧
  s.regs 13=BitVec.ofNat 64 (rear b x 32)

def Fixed (c : Code) (m : Memory) (sp : Nat) (b : Span) (stop : Nat) :=
  if c.n=16 then fixed16 m sp b stop else if c.n=24 then fixed24 m sp b stop else fixed32 m sp b stop

def Carried (c : Code) (s : State) (b x : Span) :=
  if c.n=16 then carried16 s b x else if c.n=24 then carried24 s b x else carried32 s b x

def Value (c : Code) (s : State) (b x : Span) :=
  ∃ z : Nat, s.regs 0=BitVec.ofNat 64 z ∧ z<2^32 ∧ z%65536=x.get 0 2 ∧ Carried c s b x

def Code.metaAt (c : Code) := if c.n=16 then 48 else if c.n=24 then 36 else 52

/-- During a step, all spills, IV words and untouched portions of the input
remain outside the writable windows. -/
def Code.hot (c : Code) (sp : Nat) :=
  [(sp-8,if c.n=16 then sp+8 else sp),(sp+c.metaAt,sp+c.metaAt+8),(sp+c.o,sp+c.acc)]

def Code.sites (c : Code) (sp : Nat) (b : Span) (tag : Nat) (m : Memory) :=
  m.readLE (sp+c.metaAt) 4=(tag/65536 &&& 65280) ∧
  m.readLE (sp+c.metaAt+4) 4=tag/65536%256 ∧
  (c.n=16 → m.readLE sp 4=front b tag)

def Link (c : Code) (sp : Nat) (b : Span) (s : State) (i : Nat) :=
  c.sites sp b (revBytesNat 4 i) s.mem ∧
  (c.n=16 → s.mem.readLE (sp+4) 4=i) ∧
  (c.n≠16 → s.regs c.counter=BitVec.ofNat 64 i ∧
    s.regs (if c.n=24 then 12 else 5)=BitVec.ofNat 64 (front b (revBytesNat 4 i)))

def Active (c : Code) (s : State) (sp i : Nat) (b x : Span) (v : List Word) :=
  s.regs 4=BitVec.ofNat 64 sp ∧ s.regs c.counter=BitVec.ofNat 64 i ∧
  Warm c s v ∧ Value c s b x

structure Safe (c : Code) (m : Memory) (sp : Nat) : Prop where
  lo : 0x227db0≤sp-8
  hi : sp+c.acc≤2^47
  al : sp%16=0
  wr : m.accessible (sp-8) (c.acc+8) true
  rom : Constants m

theorem Safe.pass (e : Safe c m sp) (f : MemFrame m m1 rs) (h : Outside 0x200000 0x27db0 rs) :
    Safe c m1 sp := ⟨e.lo,e.hi,e.al,(f.accessible _ _ _).trans e.wr,e.rom.pass f h⟩

end Sha.Portable
end HarnessX86.Process

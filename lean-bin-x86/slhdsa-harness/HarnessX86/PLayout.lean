import HarnessX86.ESeedCore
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

/-- Three allocations for the batched SHA-256 compression loop. -/
structure Code where
  n : Nat
  entry : Nat
  inner : Nat
  finish : Nat
  outer : Nat
  hit : Nat
  skip : Nat
  tail : Nat
  done : Nat
  sc : Loop
  rounds : Round
  copied : Nat
  key : List Nat
  counter : Nat
  stop : Nat
  after : Nat

def b16 : Code :=
  ⟨16,0x20a480,0x20a640,0x20a8ec,0x20a556,0x20a5b6,0x20a510,0x20a522,0x20a90b,
    sch20a750,rd20a7e0,0x20a7b6,[44,40,36,32,28,24,20,16],8,68,104⟩

def b24 : Code :=
  ⟨24,0x210890,0x210a30,0x210ccc,0x21097a,0x2109b3,0x210920,0x210943,0x210d1c,
    sch210b30,rd210bc0,0x210b93,[24,20,16,12,8,4,32,28],13,0,80⟩

def b32 : Code :=
  ⟨32,0x216ff0,0x2171a0,0x21748e,0x2170f4,0x21713b,0x217080,0x2170ac,0x2174de,
    sch2172c0,rd217350,0x217323,[44,40,36,32,28,24,20,16],14,12,96⟩

namespace Code
def o (c : Code) := c.sc.up
def target (c : Code) := c.rounds.up
def acc (c : Code) := c.target+256
def frame (c : Code) := c.acc+56
def keyAt (c : Code) (i : Nat) := c.key[i]!
def tmp (c : Code) (sp : Nat) := [(sp-8,sp),(sp+c.o+64,sp+c.acc)]

structure Layout (c : Code) : Prop where
  sizes : c.n=16 ∨ c.n=24 ∨ c.n=32
  offset : 128≤c.o ∧ c.o≤144
  sch : c.sc.down=0 ∧ c.sc.idx=0
  place : c.target=c.o+264 ∧ c.rounds.down=0
  live : ∀ j, j∈c.rounds.live → j∈c.sc.live ∧ (j=3 ∨ j=5 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15)
  key : ∀ i, i<8 → c.keyAt i+4≤48
  retLo : c.copied < 2^47
  cold : c.n=16 → 12∈c.sc.live ∧ 13∈c.sc.live ∧ 14∈c.sc.live ∧ 15∈c.sc.live

macro "portable_layout" : tactic => `(tactic| (
  constructor <;> first | decide +kernel | (simp [b16,b24,b32];intros;omega)))

theorem layout16 : Layout b16 := by portable_layout
theorem layout24 : Layout b24 := by portable_layout
theorem layout32 : Layout b32 := by portable_layout

end Code

variable {c : Code}

def Keys (c : Code) (m : Memory) (sp : Nat) (v : List Word) :=
  ∀ i, i<8 → m.readLE (sp+c.keyAt i) 4=v[i]!.toNat

theorem Keys.pass (a : Keys c m sp v) (l : c.Layout) (f : MemFrame m m1 rs)
    (out : Outside sp 48 rs) : Keys c m1 sp v := by
  intro i hi
  have := l.key _ hi
  rw [f.readLE _ _ (out.of_sub (by omega) (by omega)),a i hi]

/-- Only the 128-bit copy keeps the first four input words across iterations. -/
def Warm (c : Code) (s : State) (v : List Word) :=
  c.n=16 → s.regs 14=BitVec.setWidth 64 v[0]! ∧ s.regs 15=BitVec.setWidth 64 v[1]! ∧
    s.regs 12=BitVec.setWidth 64 v[2]! ∧ s.regs 13=BitVec.setWidth 64 v[3]!

theorem Warm.pass (r : Warm c s v) (f : saved s t) : Warm c t v := by
  intro h
  obtain ⟨r14,r15,r12,r13⟩ := r h
  exact ⟨f.r14.trans r14,f.r15.trans r15,f.r12.trans r12,f.r13.trans r13⟩

end Sha.Portable
end HarnessX86.Process

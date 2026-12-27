import HarnessX86.DMath
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}

/-- Addresses and live registers of each compiler-emitted schedule loop.
The pair-hash leaf alone also uses the SysV red zone below RSP. -/
structure Loop where
  head : Nat
  done : Nat
  idx : Nat
  up : Nat
  down : Nat
  live : List Nat

def stable (regs : List Nat) (s t : State) : Prop := ∀ j ∈ regs, t.regs j = s.regs j

theorem stable.trans {regs : List Nat} (h : stable regs s t) (g : stable regs t u) :
    stable regs s u := fun j hj => (g j hj).trans (h j hj)

variable {l : Loop}

def sch206030 : Loop := ⟨0x206030,0x206084,0,544,0,[3,5,9,10,11,12,13,14,15]⟩
def sch207570 : Loop := ⟨0x207570,0x2075c4,0,544,0,[3,5,9,10,11,12,13,14,15]⟩
def sch207ac0 : Loop := ⟨0x207ac0,0x207b14,0,432,0,[3,5,9,10,11,12,13,14,15]⟩
def sch207de0 : Loop := ⟨0x207de0,0x207e34,0,688,0,[3,5,9,10,11,12,13,14,15]⟩
def sch208010 : Loop := ⟨0x208010,0x208064,1,176,0,[0,3,6,9,10,12,13,14,15]⟩
def sch2083c0 : Loop := ⟨0x2083c0,0x208405,0,112,0,[3,5,9,10,11,12,13,14,15]⟩
def sch20a750 : Loop := ⟨0x20a750,0x20a79b,0,144,0,[3,5,9,10,11,12,13,14,15]⟩
def sch20b260 : Loop := ⟨0x20b260,0x20b2af,0,0,80,[3,5,6,10,11,12,13,14,15]⟩
def sch20b590 : Loop := ⟨0x20b590,0x20b5d8,0,8,0,[3,5,7,10,11,12,13,14,15]⟩
def sch20dc70 : Loop := ⟨0x20dc70,0x20dccc,1,544,0,[0,3,5,6,11,12,13,14,15]⟩
def sch20f130 : Loop := ⟨0x20f130,0x20f193,0,1336,0,[3,5,9,10,11,12,13,14,15]⟩
def sch210b30 : Loop := ⟨0x210b30,0x210b78,0,128,0,[3,5,9,10,11,12,13,14,15]⟩
def sch211800 : Loop := ⟨0x211800,0x211853,0,56,0,[3,5,9,10,11,12,13,14,15]⟩
def sch2125d0 : Loop := ⟨0x2125d0,0x21262d,0,184,0,[3,5,9,10,11,12,13,14,15]⟩
def sch2142f0 : Loop := ⟨0x2142f0,0x21434c,1,624,0,[0,3,5,6,11,12,13,14,15]⟩
def sch214dd0 : Loop := ⟨0x214dd0,0x214e15,0,96,0,[3,5,9,10,11,12,13,14,15]⟩
def sch215810 : Loop := ⟨0x215810,0x215873,0,512,0,[3,5,9,10,11,12,13,14,15]⟩
def sch2172c0 : Loop := ⟨0x2172c0,0x217308,0,128,0,[3,5,9,10,11,12,13,14,15]⟩
def sch218930 : Loop := ⟨0x218930,0x21898d,0,184,0,[3,5,9,10,11,12,13,14,15]⟩
def sch218c20 : Loop := ⟨0x218c20,0x218c73,0,144,0,[1,3,5,7,11,12,13,14,15]⟩
def sch225922 : Loop := ⟨0x225922,0x22597a,0,336,0,[2,3,5,10,11,12,13,14,15]⟩
def sch20e720 : Loop := ⟨0x20e720,0x20e765,0,96,0,[3,5,9,10,11,12,13,14,15]⟩

namespace W32
open Spec.SHA256 (Word ssig0 ssig1 schedule scheduleStep blockWords)

def mix (x y z u : Word) : Word := ssig1 y + u + ssig0 x + z

def Step (l : Loop) : Prop :=
  ∀ (s : State) (sp a i : Nat) (x y z u : Word),
    s.rip = BitVec.ofNat 64 l.head → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs l.idx = BitVec.ofNat 64 i → 16 ≤ i → i < 64 →
    sp+l.up = a+l.down → a+256 ≤ 2^47 → s.mem.accessible a 256 true →
    s.mem.readLE (a+4*(i-15)) 4 = x.toNat →
    s.mem.readLE (a+4*(i-2)) 4 = y.toNat →
    s.mem.readLE (a+4*(i-16)) 4 = z.toNat →
    s.mem.readLE (a+4*(i-7)) 4 = u.toNat →
    ReachesRet image (BitVec.ofNat 64 (if i+1=64 then l.done else l.head)) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs l.idx = BitVec.ofNat 64 (i+1) ∧
      stable l.live s t ∧ t.mem = s.mem.writeLE (a+4*i) 4 (mix x y z u).toNat

end W32


namespace W64
open Spec.SHA512 (Word ssig0 ssig1 schedule scheduleStep blockWords)

def mix (x y z u : Word) : Word := ssig1 y + u + ssig0 x + z

def Step (l : Loop) : Prop :=
  ∀ (s : State) (sp a i : Nat) (x y z u : Word),
    s.rip = BitVec.ofNat 64 l.head → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs l.idx = BitVec.ofNat 64 i → 16 ≤ i → i < 80 →
    sp+l.up = a+l.down → a+640 ≤ 2^47 → s.mem.accessible a 640 true →
    s.mem.readLE (a+8*(i-15)) 8 = x.toNat →
    s.mem.readLE (a+8*(i-2)) 8 = y.toNat →
    s.mem.readLE (a+8*(i-16)) 8 = z.toNat →
    s.mem.readLE (a+8*(i-7)) 8 = u.toNat →
    ReachesRet image (BitVec.ofNat 64 (if i+1=80 then l.done else l.head)) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs l.idx = BitVec.ofNat 64 (i+1) ∧
      stable l.live s t ∧ t.mem = s.mem.writeLE (a+8*i) 8 (mix x y z u).toNat

end W64

end Sha
end HarnessX86.Process

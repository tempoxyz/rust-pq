import HarnessX86.OEnv
import HarnessX86.UFeed
import HarnessX86.DRSites4
import HarnessX86.DRSites7
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Stream.S32
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Spec.SHA256 (Word compress blockAt)
open Digest.D32 (run run_len serialize)
variable {v : List Word}
variable {z : Args} {frame sz : Nat}

variable {pad : Bool}

/- The compiler uses two register allocations for the input and padding
   loops. Only the input loop maintains the additional four shadow words. -/
def header (pad : Bool) := if pad then 0x20ba80 else 0x20b890
def back (pad : Bool) := if pad then 0x20baae else 0x20b8b9
def lastPC (pad : Bool) := if pad then 0x20bbb8 else 0x20b9b4
def body (pad : Bool) := if pad then rd20bae0 else rd20b8d0
def testPC (pad : Bool) (off len : Nat) :=
  if off+(if pad then 65 else 128)≤len then header pad else lastPC pad

def Live (s : State) (v : List Word) :=
  s.regs 13=BitVec.setWidth 64 v[0]! ∧
  s.regs 5=BitVec.setWidth 64 v[1]! ∧
  s.regs 15=BitVec.setWidth 64 v[2]! ∧
  s.regs 8=BitVec.setWidth 64 v[3]! ∧
  s.regs 14=BitVec.setWidth 64 v[4]! ∧
  s.regs 9=BitVec.setWidth 64 v[5]! ∧
  s.regs 12=BitVec.setWidth 64 v[6]! ∧
  s.regs 3=BitVec.setWidth 64 v[7]!

def Saved (s : State) (v : List Word) :=
  s.regs 13=BitVec.setWidth 64 v[0]! ∧
  s.regs 5=BitVec.setWidth 64 v[1]! ∧
  s.regs 15=BitVec.setWidth 64 v[2]! ∧
  s.regs 14=BitVec.setWidth 64 v[4]! ∧
  s.regs 12=BitVec.setWidth 64 v[6]! ∧
  s.regs 3=BitVec.setWidth 64 v[7]!

theorem Saved.pass (h : Saved s v) (c : saved s t) : Saved t v :=
  ⟨c.r13.trans h.1,c.r5.trans h.2.1,c.r15.trans h.2.2.1,c.r14.trans h.2.2.2.1,
   c.r12.trans h.2.2.2.2.1,c.r3.trans h.2.2.2.2.2⟩

theorem Live.pass (h : Live s v) (c : saved s t) (a : t.regs 8=s.regs 8)
    (b : t.regs 9=s.regs 9) : Live t v :=
  ⟨c.r13.trans h.1,c.r5.trans h.2.1,c.r15.trans h.2.2.1,a.trans h.2.2.2.1,
   c.r14.trans h.2.2.2.2.1,b.trans h.2.2.2.2.2.1,c.r12.trans h.2.2.2.2.2.2.1,c.r3.trans h.2.2.2.2.2.2.2⟩

def shadow (m : Memory) (sp : Nat) (v : List Word) :=
  let m := m.writeLE (sp+8) 4 v[4]!.toNat
  let m := m.writeLE (sp+56) 4 v[5]!.toNat
  let m := m.writeLE (sp+24) 4 v[6]!.toNat
  m.writeLE (sp+48) 4 v[7]!.toNat

def Echo (m : Memory) (sp : Nat) (v : List Word) :=
  m.readLE (sp+8) 4=v[4]!.toNat ∧ m.readLE (sp+56) 4=v[5]!.toNat ∧
  m.readLE (sp+24) 4=v[6]!.toNat ∧ m.readLE (sp+48) 4=v[7]!.toNat

def aux (s : State) (v : List Word) :=
  s.regs 6=BitVec.setWidth 64 v[0]! ∧ s.regs 10=BitVec.setWidth 64 v[1]! ∧
  s.regs 7=BitVec.setWidth 64 v[2]! ∧ s.regs 11=BitVec.setWidth 64 v[3]!

def fixed (pad : Bool) (m : Memory) (sp a len : Nat) :=
  m.readLE (sp+(if pad then 72 else 64)) 8=a ∧ m.readLE (sp+(if pad then 16 else 40)) 8=len

def regs (pad : Bool) (s : State) (sp a len off : Nat) (v : List Word) :=
  s.regs 4=BitVec.ofNat 64 sp ∧ s.regs 1=BitVec.ofNat 64 off ∧
  Live s v ∧ fixed pad s.mem sp a len ∧
  if pad then s.regs 10=BitVec.ofNat 64 len else
    s.regs 2=BitVec.ofNat 64 len ∧ s.regs 0=BitVec.ofNat 64 (off+64) ∧ aux s v ∧ Echo s.mem sp v

def area (sp : Nat) := [(sp-280,sp+88),(sp+104,sp+360)]
def small (sp : Nat) := [(sp+8,sp+40),(sp+48,sp+60)]
def before (pad : Bool) (sp : Nat) :=
  if pad then [(sp+8,sp+16),(sp+56,sp+64)]
  else [(sp+12,sp+20),(sp+32,sp+40),(sp+72,sp+88)]
def after (pad : Bool) (sp : Nat) := if pad then [(sp+24,sp+52)] else []

theorem shadow_ok (m : Memory) (sp : Nat) (v : List Word) :
    MemFrame m (shadow m sp v) (small sp) ∧ Echo (shadow m sp v) sp v := by
  unfold shadow Echo
  constructor
  · iterate 4 apply memFrame_write_in _ _ _ _ (by simp [small] <;> intros <;> omega)
    exact MemFrame.refl _ _
  simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,Thash.trim,true_and]

structure Room (sp a len : Nat) (m : Memory) : Prop where
  lo : 0x227db0≤sp-280
  hi : sp+360≤2^47
  wr : m.accessible (sp-280) 640 true
  rd : m.accessible a len false
  end0 : a+len≤2^47
  apart : a+len≤sp-280 ∨ sp+360≤a
  const : Constants m

theorem Room.pass (e : Room sp a len m) (f : MemFrame m m1 (area sp)) : Room sp a len m1 :=
  ⟨e.lo,e.hi,(f.accessible _ _ _).trans e.wr,(f.accessible _ _ _).trans e.rd,e.end0,e.apart,
    e.const.pass f (by have := e.lo; simp [area];omega)⟩

theorem Room.get (e : Room sp a len m) (l : sp-280≤x) (h : x+n≤sp+360) :
    m.accessible x n true := accessible_mono _ e.wr l (by have := e.lo;omega)


end Sha.Stream.S32
end HarnessX86.Process

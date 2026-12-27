import HarnessX86.OEnv
import HarnessX86.UBigOut
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Stream.S64
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Spec.SHA512 (Word compress blockAt)
open Digest.D64 (run run_len serialize)
variable {v : List Word}
variable {z : Args} {frame sz : Nat}

/-- A 512-bit chaining value copied by four unaligned loads, then four
    aligned stores in reverse address order. -/
def swapBank (m src : Memory) (sp a : Nat) :=
  let m := m.writeLE (sp+112) 16 (src.readLE (a+48) 16)
  let m := m.writeLE (sp+96) 16 (src.readLE (a+32) 16)
  let m := m.writeLE (sp+80) 16 (src.readLE (a+16) 16)
  m.writeLE (sp+64) 16 (src.readLE a 16)

theorem swap (src m : Memory) (sp a : Nat) (b : Bank src a v) (hv : v.length=8) :
    MemFrame m (swapBank m src sp a) [(sp+64,sp+128)] ∧ Bank (swapBank m src sp a) (sp+64) v := by
  unfold swapBank
  constructor
  · iterate 4 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  apply b.move (n:=64) _ (by rw [hv];decide)
  rw [out_join _ _ 48 16,out_join _ _ 32 16,out_join _ _ 16 16,
    out_join src a 48 16,out_join src a 32 16,out_join src a 16 16]
  simp (disch:=omega) only [out_stable,out_store,out_read,Nat.add_assoc,Nat.reduceAdd]

structure Room (sp a len : Nat) (m : Memory) : Prop where
  lo : 0x227db0≤sp-1400
  hi : sp+128≤2^47
  al : sp%16=0
  stack : m.accessible (sp-1400) (1400+128) true
  rd : m.accessible a len false
  end0 : a+len≤2^47
  apart : a+len≤sp-1400 ∨ sp+128≤a
  const : Constants m
def area (sp : Nat) := [(sp-1400,sp+128)]

theorem Room.wr (e : Room sp a len m) (l : sp-1400≤x) (t : x+n≤sp+128) :
    m.accessible x n true := accessible_mono _ e.stack l (by have := e.lo;omega)

theorem Room.pass (e : Room sp a len m) (f : MemFrame m m1 (area sp)) :
    Room sp a len m1 :=
  ⟨e.lo,e.hi,e.al,(f.accessible _ _ _).trans e.stack,(f.accessible _ _ _).trans e.rd,
    e.end0,e.apart,e.const.pass f (by have := e.lo;simp [area];omega)⟩

def header (pad : Bool) := if pad then 0x211d60 else 0x211c50
def back (pad : Bool) := if pad then 0x211d74 else 0x211c64
def lastPC (pad : Bool) := if pad then 0x211da4 else 0x211ca1
def regs (pad : Bool) (s : State) (sp a len off : Nat) :=
  s.regs 4=BitVec.ofNat 64 sp ∧
  if pad then
    s.regs 13=BitVec.ofNat 64 sp ∧ s.regs 5=BitVec.ofNat 64 (sp+64) ∧
    s.regs 14=BitVec.ofNat 64 a ∧ s.regs 12=BitVec.ofNat 64 len ∧ s.regs 15=BitVec.ofNat 64 off
  else
    s.regs 12=BitVec.ofNat 64 sp ∧ s.regs 15=BitVec.ofNat 64 (sp+64) ∧
    s.regs 13=BitVec.ofNat 64 a ∧ s.regs 14=BitVec.ofNat 64 len ∧ s.regs 5=BitVec.ofNat 64 off

def rel (pad : Bool) (s : State) (sp a len off : Nat) :=
  s.regs (if pad then 13 else 12)=BitVec.ofNat 64 sp ∧
  s.regs (if pad then 5 else 15)=BitVec.ofNat 64 (sp+64) ∧
  s.regs (if pad then 14 else 13)=BitVec.ofNat 64 a ∧
  s.regs (if pad then 12 else 14)=BitVec.ofNat 64 len ∧
  s.regs (if pad then 15 else 5)=BitVec.ofNat 64 off

variable {pad : Bool}

theorem rel.pass (g : rel pad s sp a len off) (p : saved s t) : rel pad t sp a len off := by
  cases pad <;> simp [rel,p.r5,p.r12,p.r13,p.r14,p.r15] at g ⊢ <;> exact g

def jumps (pad : Bool) :=
  ∀ (s : State) (sp a len off : Nat), s.rip=BitVec.ofNat 64 (header pad) →
    regs pad s sp a len off → 1400≤sp → sp+128≤2^47 → s.mem.accessible (sp-8) 8 true →
    ReachesRet image 0x211600#64 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 sp ∧
      t.regs 6=BitVec.ofNat 64 (sp+64) ∧ t.regs 2=BitVec.ofNat 64 a ∧
      t.regs 1=BitVec.ofNat 64 len ∧ t.regs 8=BitVec.ofNat 64 off ∧
      t.mem=s.mem.writeLE (sp-8) 8 (back pad) ∧ rel pad t sp a len off

theorem jumps_ok (pad : Bool) : jumps pad := by
  intro s sp a len off pc g lo hi hw
  cases pad <;> simp [regs,header,back,rel] at g pc ⊢
  · obtain ⟨h4,h12,h15,h13,h14,h5⟩ := g
    janus64_run until [0x211600]
    all_goals first | assumption | bv_omega
  · obtain ⟨h4,h13,h5,h14,h12,h15⟩ := g
    janus64_run until [0x211600]
    all_goals first | assumption | bv_omega

end Sha.Stream.S64
end HarnessX86.Process

/- Linked SHA-2 XMSS public-key recovery. The three specializations share
   the same stack arguments, but use different offsets and register assignments. -/
import HarnessX86.QLoad
import HarnessX86.RBegin
import HarnessX86.Digits
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}

structure Shape where
  q : Keys.Variant
  dig : Digits.D
  pc : Nat
  frame : Nat
  ht : Nat
  dst : Nat
  vec : Nat
  adr : Nat
  node : Nat
  digit : Nat
  cleared : Nat
  start : Nat
  done : Nat
  after : Nat
  climb : Nat
  body : Nat
  latch : Nat
  finish : Nat
  exit : Nat
  sr : Nat
  kr : Nat
  br : Nat
  blocks : Nat
  ctx : Nat

def l16 : Shape :=
  ⟨Keys.q16,Digits.d16,0x20aa20,4448,12,72,80,40,16,
    0x20aa6e,0x20aa83,0x20aaa0,0x20ab13,0x20ab4c,0x20ab88,0x20abe3,0x20abcd,0x20ac3f,0x20ac4c,
    3,15,12,14,12⟩

def l24 : Shape :=
  ⟨Keys.q24,Digits.d24,0x210ea0,4496,8,24,128,40,104,
    0x210ee9,0x210f04,0x210f40,0x210fac,0x210ff2,0x21102d,0x21115e,0x211132,0x211212,0x211222,
    15,3,14,13,14⟩

def l32 : Shape :=
  ⟨Keys.q32,Digits.d32,0x217670,4512,24,40,144,48,112,
    0x2176c1,0x2176d9,0x2176f0,0x21778e,0x2177d4,0x217810,0x21797f,0x21794b,0x217a38,0x217a4c,
    14,15,13,12,13⟩

def Shape.n (r : Shape) := r.q.n
def Shape.l (r : Shape) := r.q.l
def Shape.sigLen (r : Shape) (z : Args) := (r.l+z.hp)*r.n
def Shape.buf (r : Shape) := r.vec+24
def Shape.slot (r : Shape) := r.frame-56
def Real (r : Shape) := r=l16 ∨ r=l24 ∨ r=l32

variable {r : Shape}

structure Layout (r : Shape) : Prop where
  known : Keys.Known r.q
  digits : Digits.Code r.dig
  width : r.dig.n=r.n
  align : r.frame%16=0
  probe : 8≤r.slot-4096
  fits : r.buf+4288=r.slot
  dist : r.slot+56=r.frame
  apart : 8≤r.ht ∧ r.ht+4≤r.dst ∧ r.dst+8≤r.vec
  digit : r.digit<2^47
  cleared : r.cleared<2^47
  after : r.after<2^47
  climb : r.climb<2^47
  inside : r.adr+28≤r.buf ∧ r.node+r.n≤r.buf
  safe : 8≤r.adr ∧ 8≤r.node
  ptr : r.n=16 ∨ (r.n=24 ∨ r.n=32)
  latch : r.latch<2^47

theorem layout (h : Real r) : Layout r := by
  rcases h with rfl|rfl|rfl <;> constructor <;>
    first | exact Digits.code16 | exact Digits.code24 | exact Digits.code32
          | (unfold Keys.Known;first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
          | decide +kernel

structure Params (p : Spec.Params) (r : Shape) : Prop extends Keys.Params p r.q where
  lg : p.lgw=4
  one : p.len1=2*p.n
  two : p.len2=3

def slotAt (r : Shape) (z : Args) := z.sp+r.slot
def here (r : Shape) (z : Args) (i : Nat) := z.sp+r.buf+64*i
def source (r : Shape) (z : Args) (i : Nat) := z.sig+i*r.n

theorem length_bounds (l : Layout r) (h : z.hp≤9) :
    0<r.sigLen z ∧ r.sigLen z<2^32 ∧ r.l*r.n≤r.sigLen z := by
  have t : r.l≤67 := l.known.shape.cap
  have a : 16≤r.n := l.known.shape.min
  have c : r.n≤32 := l.known.shape.small
  unfold Shape.sigLen
  have := Nat.mul_le_mul (show r.l+z.hp≤76 by omega) c
  have := Nat.mul_pos (show 0<r.l+z.hp from Nat.add_pos_left l.known.shape.pos _) (show 0<r.n by omega)
  exact ⟨this,by omega,Nat.mul_le_mul_right r.n (by omega)⟩


end Sha.Recover
end HarnessX86.Process

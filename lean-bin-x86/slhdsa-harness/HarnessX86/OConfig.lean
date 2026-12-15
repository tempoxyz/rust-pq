/- The linked SHA-2 suffix builders. Both reserve a vector for the
   remaining bytes, append 0x80, grow in a loop, and serialize the bit count.
   The short and long versions keep their running states in different places. -/
import HarnessX86.OPut
import HarnessX86.QStream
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
  {sp a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

structure Kind where
  b : Nat
  s : Nat
  v : Nat
  u : Nat
  body : Nat
  copy : Nat
  none : Nat
  cmp0 : Nat
  cmp1 : Nat
  extra : Nat
  mark : Nat
  loop : Nat
  ztest : Nat
  zmore : Nat
  zw : Nat
  tail : Nat
  room : Nat
  emit : Nat
  next : Nat
  rs : Nat
  rc : Nat
  r1 : Nat
  rz : Nat
  rt : Nat
  ti : Nat
  tptr : Nat
  rg : Nat
  ru : Nat

def short : Kind :=
  ⟨64,8,104,128,0x20b9b4,0x20bc6a,0x20b9ea,
    0x20b9fc,0x20bce1,0x20bcea,0x20ba05,0x20bc02,0x20bc31,0x20bc36,
    0x20bc10,0x20ba2b,0x20bd2b,0x20ba58,0x20ba80,0x20bc8e,0x20bcb6,
    0x20bcf9,0x20bc45,0x20bd4d,10,1,2,6⟩

def long : Kind :=
  ⟨128,16,0,152,0x211ca1,0x211e64,0x211cc7,
    0x211cda,0x211ea5,0x211eae,0x211ce3,0x211e1d,0x211e51,0x211e56,
    0x211e30,0x211d0a,0x211eca,0x211d27,0x211d60,0x211e7f,0x211e99,
    0x211eb6,0x211e5e,0x211ee5,12,15,14,3⟩

def Real (q : Kind) : Prop := q=short ∨ q=long

structure Job where
  sp : Nat
  origin : Nat
  a : Nat
  len : Nat
  used : Nat
  prev : Nat

def Job.endPtr (z : Job) := z.a+z.used
def Job.rem (z : Job) := z.len-z.used
def Job.bits (z : Job) := 8*(z.len+z.prev)
def Job.sum (z : Job) := z.used+z.prev
def Kind.d (q : Kind) (z : Job) := z.sp+q.v
def Kind.pre (q : Kind) := if q.b=64 then 88 else 144
def Kind.cmp (q : Kind) (z : Job) := if z.rem=0 then q.cmp0 else q.cmp1
def Kind.head (q : Kind) (z : Job) := if z.rem=0 then q.none else q.copy
def Kind.gap (q : Kind) := q.b-q.s
def Kind.zeros (q : Kind) (z : Job) := (q.gap-1+q.b-z.rem)%q.b
def Kind.fill (q : Kind) (z : Job) (xs : Bytes) :=
  xs++[128#8]++List.replicate (q.zeros z) 0#8
def Kind.padded (q : Kind) (z : Job) (xs : Bytes) :=
  q.fill z xs++Spec.toByte z.bits q.s

variable {q : Kind} {z : Job} {extra pos : Nat}

structure Shape (q : Kind) : Prop where
  width : q.b=64 ∨ q.b=128
  bits : q.s=8 ∨ q.s=16
  vec : q.v+24≤q.u
  prev : q.pre+8≤q.u
  addr : q.rs<2^47 ∧ q.rc<2^47 ∧ q.r1<2^47 ∧ q.rz<2^47 ∧ q.rt<2^47

theorem shape (h : Real q) : Shape q := by
  rcases h with rfl|rfl <;> constructor <;> decide

structure Space (q : Kind) (z : Job) (m : Memory) : Prop where
  lo : bssEnd+120≤z.sp
  hi : z.sp+q.u≤2^47
  stack : m.accessible (z.sp-120) (120+q.u) true
  budget : z.origin+1040≤limit
  countOk : z.used≤z.len
  diff : z.rem<q.b
  max : z.len+z.prev<2^32
  headroom : z.a+z.len≤2^47
  sep : z.a+z.len≤z.sp-120 ∨ z.sp+q.u≤z.a
  left : z.a+z.len≤Arena.base+z.origin ∨ cursor+8≤z.a
  src : m.accessible z.a z.len false

theorem Space.wr (e : Space q z m) (b : z.sp-120≤a) (h : a+n≤z.sp+q.u) :
    m.accessible a n true := accessible_mono _ e.stack b (by have := e.lo;omega)

theorem Space.pass (e : Space q z m) (f : MemFrame m m1 rs) : Space q z m1 :=
  ⟨e.lo,e.hi,(f.accessible _ _ _).trans e.stack,e.budget,e.countOk,e.diff,e.max,e.headroom,e.sep,e.left,
    (f.accessible _ _ _).trans e.src⟩

def footprint (q : Kind) (z : Job) :=
  [(z.sp-120,z.sp),(z.sp+8,z.sp+(if q.b=64 then 80 else 8)),(q.d z,q.d z+24),(Arena.base+z.origin,cursor+8)]
def side (q : Kind) (z : Job) :=
  [(z.sp-120,z.sp),(z.sp+(if q.b=64 then 16 else 0),z.sp+(if q.b=64 then 24 else 8)),
    (q.d z,q.d z+24),(Arena.base+z.origin,cursor+8)]

def preserve (q : Kind) (s t : State) := q.b=64 → saved s t

theorem preserve.pass {a : State} (g : preserve q s t) (u : saved t a) : preserve q s a :=
  fun sm => (g sm).trans u

theorem preserve.trans {a : State} (g : preserve q s t) (j : preserve q t a) : preserve q s a :=
  fun sm => (g sm).trans (j sm)

theorem preserve.refl (q : Kind) (s : State) : preserve q s s :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

abbrev data (q : Kind) (z : Job) (m : Memory) (ptr cap off : Nat) (xs : Bytes) (n : Nat) :=
  Buffer.BufferAt m (q.d z) z.origin ptr cap off xs n

theorem digits (h : Real q) (small : z.rem<q.b) :
    z.rem+1+q.zeros z+q.s=q.b ∨ z.rem+1+q.zeros z+q.s=2*q.b := by
  rcases h with rfl|rfl <;> simp [Kind.zeros,Kind.gap,short,long] at small ⊢ <;> omega

end Sha.Tail
end HarnessX86.Process

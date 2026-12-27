import HarnessX86.QTables
import HarnessX86.QZero
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Keys
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b base first last : Nat}

structure Variant where
  code : Portable.Code
  entry : Nat
  zero : Nat
  after : Nat
  loop : Nat
  done : Nat
  ret : Nat
  tags : Nat
  sent : Nat
  back : Nat
  wots : Nat
  thash : Nat
  xmss : Nat

def q16 : Variant :=
  ⟨Portable.b16,0x209a50,0x209a82,0x20a2c5,0x20a2e0,0x20a331,0x20a363,
    0x20a368,0x20a457,0x20a468,0x20b600,0x20ac70,0x20a930⟩

def q24 : Variant :=
  ⟨Portable.b24,0x20fdf0,0x20fe22,0x210665,0x210680,0x2106dc,0x21070e,
    0x210713,0x210872,0x210883,0x2119d0,0x211240,0x210d40⟩

def q32 : Variant :=
  ⟨Portable.b32,0x2164d0,0x216502,0x216d45,0x216d60,0x216dbd,0x216def,
    0x216df4,0x216fc3,0x216fd4,0x218030,0x217a70,0x217500⟩

def Variant.n (q : Variant) := q.code.n
def Variant.l (q : Variant) := 2*q.n+3
def Known (q : Variant) := q=q16 ∨ q=q24 ∨ q=q32

variable {q : Variant}

structure Shape (q : Variant) : Prop where
  real : Portable.Real q.code
  small : q.n≤32
  min : 16≤q.n
  frame : q.code.frame+8≤728
  ret : q.ret<2^47
  back : q.back<2^47
  read : Seed.smallAt q.n+32≤96+q.n

theorem Known.shape (h : Known q) : Shape q := by
  rcases h with rfl|rfl|rfl <;> constructor <;>
    first | (unfold Portable.Real;first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
          | decide +kernel

theorem Shape.cap (h : Shape q) : q.l≤67 := by unfold Variant.l;have := h.small;omega
theorem Shape.pos (_h : Shape q) : 0<q.l := by unfold Variant.l;omega

structure Params (p : Spec.Params) (q : Variant) : Prop where
  family : p.family=.sha2
  n : p.n=q.n
  len : p.len=q.l
  w : p.w-1=15

structure Args where
  sp : Nat
  dst : Nat
  sk : Nat
  ctx : Nat
  addr : Nat

def argRegs (z : Args) (s : State) : Prop :=
  s.regs 7=BitVec.ofNat 64 z.dst ∧ s.regs 6=BitVec.ofNat 64 z.sk ∧
  s.regs 2=BitVec.ofNat 64 z.ctx ∧ s.regs 1=BitVec.ofNat 64 z.addr

def written (z : Args) (sz down up : Nat) :=
  [(z.sp-down,z.sp+up),(z.dst,z.dst+sz)]

structure Room (q : Variant) (z : Args) (m : Memory) (sz down up : Nat) : Prop where
  lo : 0x227db0≤z.sp-down
  hi : z.sp+up≤2^47
  align : z.sp%16=0
  dstHi : z.dst+sz≤2^47
  skHi : z.sk+q.n≤2^47
  ctxHi : z.ctx+(96+q.n)≤2^47
  addrHi : z.addr+28≤2^47
  dst : z.sp+up≤z.dst ∨ z.dst+sz≤z.sp-down
  sk : z.sp+up≤z.sk ∨ z.sk+q.n≤z.sp-down
  ctx : z.sp+up≤z.ctx ∨ z.ctx+(96+q.n)≤z.sp-down
  addr : z.sp+up≤z.addr ∨ z.addr+28≤z.sp-down
  wd : m.accessible z.dst sz true
  skR : m.accessible z.sk q.n false
  ctxR : m.accessible z.ctx (96+q.n) false
  addrR : m.accessible z.addr 28 false
  stack : m.accessible (z.sp-down) (down+up) true
  rom : Constants m

variable {z : Args} {sz down up : Nat}

theorem Room.pass (r : Room q z m sz down up) (f : MemFrame m m1 rs)
    (o : Outside 0x200000 0x27db0 rs) : Room q z m1 sz down up :=
  ⟨r.lo,r.hi,r.align,r.dstHi,r.skHi,r.ctxHi,r.addrHi,r.dst,r.sk,r.ctx,r.addr,
    (f.accessible _ _ _).trans r.wd,(f.accessible _ _ _).trans r.skR,
    (f.accessible _ _ _).trans r.ctxR,(f.accessible _ _ _).trans r.addrR,
    (f.accessible _ _ _).trans r.stack,r.rom.pass f o⟩

theorem Room.wr (e : Room q z m sz down up) {a k : Nat} (l : z.sp-down≤a) (h : a+k≤z.sp+up) :
    m.accessible a k true := by
  have := e.lo
  exact accessible_mono _ e.stack l (by omega)

end Sha.Keys
end HarnessX86.Process

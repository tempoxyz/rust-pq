/- Algorithm 4 is inlined in each FORS recovery and signing routine.
The instruction pointers, registers and spill slots below identify each
call site independently; the digit and allocation arguments are shared. -/
import HarnessX86.Digits
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace BaseB

structure Site where
  head : Nat
  read : Nat
  take : Nat
  put : Nat
  bad : Nat
  done : Nat
  grow : Nat
  resume : Nat
  d : Nat
  extent : Nat
  bits : Nat
  total : Nat
  input : Nat
  index : Nat
  tmp : Nat
  width : Nat
  mask : Nat
  src : Nat
  len : Nat
  stop : Nat
  spare : Nat
  widthAt : Nat
  widthN : Nat
  maskAt : Nat
  sourceAt : Nat
  lenAt : Nat
  countAt : Nat
  srcLive : Bool
  hasWidth : Bool
  fixWidth : Bool

structure Args where
  sp : Nat
  a : Nat
  k : Nat
  md : Nat
  len : Nat
  keep : BitVec 64

abbrev shaSign16 : Site :=
  ⟨0x206484,0x2064a0,0x206450,0x206463,0x2064df,0x2072f6,0x2064bf,0x2064cc,544,568,
   3,15,14,12,5,6,7,9,0,0,13,104,8,52,40,248,88,true,true,false⟩
abbrev shaSign24 : Site :=
  ⟨0x20ca66,0x20ca80,0x20ca30,0x20ca44,0x20cab6,0x20d98e,0x20ca9f,0x20caac,544,568,
   3,14,13,12,15,6,5,7,0,0,0,88,8,65535,112,240,80,false,true,false⟩
abbrev shaSign32 : Site :=
  ⟨0x212eb2,0x212ed0,0x212e80,0x212e95,0x212f11,0x213fcc,0x212ef0,0x212efd,624,648,
   3,13,12,15,14,8,5,6,0,0,0,40,8,65535,80,136,96,true,true,true⟩
abbrev shaRec16 : Site :=
  ⟨0x208d53,0x208d70,0x208d20,0x208d36,0x208dbd,0x209115,0x208d92,0x208d9f,1000,3304,
   13,15,3,12,14,6,8,5,7,0,0,16,4,40,65535,3296,32,true,true,true⟩
abbrev shaRec24 : Site :=
  ⟨0x20ecdd,0x20ecf0,0x20ecb0,0x20ecc3,0x20ed3b,0x20f2f7,0x20ed0f,0x20ed1c,1976,4920,
   5,15,12,13,3,6,7,14,9,8,0,32,4,48,65535,4912,24,true,true,true⟩
abbrev shaRec32 : Site :=
  ⟨0x21537d,0x215390,0x215350,0x215363,0x2153db,0x2159e1,0x2153af,0x2153bc,2280,5224,
   5,15,12,13,3,6,7,14,9,8,0,40,4,48,65535,5216,24,true,true,true⟩
abbrev sign16 : Site :=
  ⟨0x219891,0x2198b0,0x219860,0x219874,0x2198e9,0x219ffa,0x2198cd,0x2198da,160,184,
   3,5,13,14,12,6,8,7,0,0,15,72,8,40,32,64,80,false,false,false⟩
abbrev sign24 : Site :=
  ⟨0x21d35a,0x21d370,0x21d320,0x21d335,0x21d3ae,0x21db7f,0x21d38e,0x21d39b,224,248,
   3,5,12,14,13,13,6,9,0,0,15,136,8,24,8,104,56,true,true,false⟩
abbrev sign32 : Site :=
  ⟨0x220c67,0x220c80,0x220c30,0x220c45,0x220cbd,0x2214b0,0x220c9e,0x220cab,208,232,
   3,5,12,14,13,13,6,9,0,0,15,104,8,16,0,136,32,true,true,false⟩
abbrev rec16 : Site :=
  ⟨0x21b05d,0x21b070,0x21b030,0x21b042,0x21ba2f,0x21b0b2,0x21b095,0x21b09f,64,872,
   13,14,15,3,5,5,6,12,7,0,0,60,4,8,65535,864,312,true,true,false⟩
abbrev rec24 : Site :=
  ⟨0x21e5e3,0x21e600,0x21e5b0,0x21e5c5,0x21f183,0x21e64b,0x21e625,0x21e632,144,920,
   13,14,15,3,5,5,6,12,7,0,0,60,4,8,65535,912,136,true,true,false⟩
abbrev rec32 : Site :=
  ⟨0x221f1d,0x221f30,0x221ef0,0x221f02,0x222a50,0x221f72,0x221f55,0x221f5f,112,936,
   13,14,15,3,5,5,6,12,7,0,0,60,4,8,65535,928,104,true,true,false⟩

def Args.mask (z : Args) : Nat := 2^z.a-1

def slot (m : Memory) (sp a n v : Nat) := a ≠ 65535 → m.readLE (sp+a) n = v

structure Spill (q : Site) (z : Args) (m : Memory) : Prop where
  a : m.readLE (z.sp+q.widthAt) q.widthN = z.a
  mask : slot m z.sp q.maskAt 4 z.mask
  src : slot m z.sp q.sourceAt 8 z.md
  len : m.readLE (z.sp+q.lenAt) 8 = z.len
  k : m.readLE (z.sp+q.countAt) 8 = z.k

structure Core (q : Site) (z : Args) (s : State) (i j b x : Nat) : Prop where
  stack : s.regs 4 = BitVec.ofNat 64 z.sp
  index : s.regs q.index = BitVec.ofNat 64 i
  input : s.regs q.input = BitVec.ofNat 64 j
  bits : s.regs q.bits = BitVec.ofNat 64 b
  acc : s.regs q.total = BitVec.ofNat 64 x
  spare : q.spare ≠ 0 → s.regs q.spare = z.keep

structure Regs (q : Site) (z : Args) (s : State) (i j b x p : Nat) : Prop extends Core q z s i j b x where
  data : s.regs 0 = BitVec.ofNat 64 p
  bound : s.regs q.mask = BitVec.ofNat 64 z.mask
  source : q.srcLive = true → s.regs q.src = BitVec.ofNat 64 z.md
  length : q.len ≠ 0 → s.regs q.len = BitVec.ofNat 64 z.len
  stop : q.stop ≠ 0 → s.regs q.stop = BitVec.ofNat 64 z.k

def Head (q : Site) (z : Args) (s : State) (i j b x p : Nat) :=
  Regs q z s i j b x p ∧ (q.hasWidth = true → s.regs q.width = BitVec.ofNat 64 z.a)

def Full (q : Site) (z : Args) (s : State) (i j b x p : Nat) :=
  Regs q z s i j b x p ∧ s.regs q.width = BitVec.ofNat 64 z.a

def Reading (q : Site) (z : Args) (s : State) (i j b x p : Nat) :=
  Full q z s i j b x p ∧ s.regs 1 = BitVec.ofNat 64 z.len ∧ s.regs q.src = BitVec.ofNat 64 z.md

def Pending (q : Site) (z : Args) (s : State) (i j b x p y : Nat) :=
  Regs q z s i j b x p ∧ s.regs q.tmp = BitVec.ofNat 64 y ∧
    (q.fixWidth = true → s.regs q.width = BitVec.ofNat 64 z.a)

structure Valid (z : Args) : Prop where
  a : 0 < z.a ∧ z.a ≤ 14
  k : 0 < z.k ∧ z.k ≤ 35
  enough : z.k*z.a ≤ 8*z.len
  hi : z.md+z.len ≤ 2^47

end BaseB
end HarnessX86.Process

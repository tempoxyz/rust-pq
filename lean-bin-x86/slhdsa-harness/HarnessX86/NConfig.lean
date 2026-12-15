import HarnessX86.HashCall
import HarnessX86.XFrame
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Node

/-- Layout of the three recursive SHAKE implementations of Algorithm 15. -/
structure N where
  one : Hash
  pair : Hash
  n : Nat
  pc : Nat
  off : Nat
  fork : Nat
  leaf : Nat
  left : Nat
  right : Nat
  joined : Nat
  derived : Nat
  ep : Nat

abbrev n16 : N := ⟨hash16,tree16,16,0x21ae90,8,0x21aed0,0x21af29,0x21aeef,0x21af0f,0x21af27,0x21af62,0x21af75⟩
abbrev n24 : N := ⟨hash24,tree24,24,0x21e420,0,0x21e460,0x21e4b7,0x21e47f,0x21e49d,0x21e4b5,0x21e4ed,0x21e500⟩
abbrev n32 : N := ⟨hash32,tree32,32,0x221d50,8,0x221d90,0x221de9,0x221daf,0x221dcf,0x221de7,0x221e22,0x221e35⟩

abbrev N.header (n : N) := n.off+32
abbrev N.tmp (n : N) := n.off+64
abbrev N.save (n : N) := n.off+64+n.n
abbrev N.frame (n : N) := n.save+56
def room (h : Nat) := 808+160*h

structure Layout (n : N) : Prop where
  one : n.one.n = n.n ∧ n.one.two = false
  pair : n.pair.n = n.n ∧ n.pair.two = true
  size : 0 < n.n ∧ n.n ≤ 32
  frame : n.frame ≤ 160 ∧ n.frame%16 = 0
  child : n.left < 2^47 ∧ n.right < 2^47
  hashes : n.derived < 2^47 ∧ n.ep < 2^47 ∧ n.joined < 2^47

theorem layout16 : Layout n16 := by constructor <;> decide
theorem layout24 : Layout n24 := by constructor <;> decide
theorem layout32 : Layout n32 := by constructor <;> decide

structure Args where
  sp : Nat
  dst : Nat
  sk : Nat
  pk : Nat
  ad : Nat
  tree : Nat
  kp : Nat

def Args.address (z : Args) : Spec.Adrs := ⟨0,z.tree,Spec.FORS_TREE,z.kp,0,0⟩

def child (n : N) (z : Args) (k : Nat) : Args :=
  {z with sp := z.sp-n.frame,dst := z.sp+k}

def core (n : N) (z : Args) (h : Nat) := [(z.sp-room h,z.sp+n.save)]
def writes (n : N) (z : Args) (h : Nat) := [(z.sp-room h,z.sp+n.frame-8),(z.dst,z.dst+n.n)]
def changed (n : N) (z : Args) (h : Nat) := (z.dst,z.dst+n.n) :: core n z h

structure Env (n : N) (z : Args) (h : Nat) (m : Memory) : Prop where
  lo : 0x230000+room h ≤ z.sp
  hi : z.sp+n.frame ≤ 2^47
  al : z.sp%16=0
  dst : z.sp+n.frame ≤ z.dst
  top : z.dst+n.n ≤ 2^47
  stack : m.accessible (z.sp-room h) (room h+n.frame) true
  out : m.accessible z.dst n.n true
  skLo : z.sp+n.frame ≤ z.sk
  skTop : z.sk+n.n ≤ 2^47
  sk : m.accessible z.sk n.n false
  pkLo : z.sp+n.frame ≤ z.pk
  pkTop : z.pk+n.n ≤ 2^47
  pk : m.accessible z.pk n.n false
  adLo : z.sp+n.frame ≤ z.ad
  adTop : z.ad+20 ≤ 2^47
  readable : m.accessible z.ad 20 false
  tree : m.readLE z.ad 8 = z.tree
  kind : m.readLE (z.ad+8) 8 = 0x300000000
  kp : m.readLE (z.ad+16) 4 = z.kp
  constants : Tables m

structure In (z : Args) (s : State) (i h : Nat) : Prop where
  out : s.regs 7 = BitVec.ofNat 64 z.dst
  sk : s.regs 6 = BitVec.ofNat 64 z.sk
  index : s.regs 2 = BitVec.ofNat 64 i
  height : s.regs 1 = BitVec.ofNat 64 h
  pk : s.regs 8 = BitVec.ofNat 64 z.pk
  adr : s.regs 9 = BitVec.ofNat 64 z.ad

def regs (z : Args) (s : State) :=
  s.regs 3 = BitVec.ofNat 64 z.pk ∧ s.regs 14 = BitVec.ofNat 64 z.dst ∧ s.regs 15 = BitVec.ofNat 64 z.sk

def Branch (z : Args) (s : State) (i h : Nat) :=
  regs z s ∧ s.regs 4 = BitVec.ofNat 64 z.sp ∧ s.regs 9 = BitVec.ofNat 64 z.ad ∧
  s.regs 2 = BitVec.ofNat 64 i ∧ s.regs 1 = BitVec.ofNat 64 h ∧ s.regs 6 = BitVec.ofNat 64 z.tree ∧
  s.regs 0 = BitVec.ofNat 64 z.kp ∧ s.regs 7 = 0

def value (n : N) (z : Args) (p : Spec.Params) (m : Memory) (i h : Nat) :=
  Spec.forsNode p (outBytes m z.sk n.n) i h (outBytes m z.pk n.n) z.address

open X (fits)

def Correct (n : N) (p : Spec.Params) (h : Nat) : Prop :=
  ∀ (s : State) (z : Args) (i ret : Nat), Env n z h s.mem → s.rip = BitVec.ofNat 64 n.pc →
    s.regs 4 = BitVec.ofNat 64 (z.sp+n.frame-8) → In z s i h → fits i h → h < 2^32 →
    s.mem.readLE (z.sp+n.frame-8) 8 = ret → ret < 2^47 →
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.sp+n.frame) ∧ saved s t ∧ MemFrame s.mem t.mem (writes n z h) ∧
      outBytes t.mem z.dst n.n = value n z p s.mem i h

end Node
end HarnessX86.Process

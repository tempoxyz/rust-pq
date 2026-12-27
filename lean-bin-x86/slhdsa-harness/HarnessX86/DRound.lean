import HarnessX86.DConstant
import HarnessX86.DSchedule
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

/-- Register allocation for one compiled copy of the compression loop. -/
structure Round extends Loop where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat
  aliases : List (Nat × Nat)

def mirrors (q : Round) (t : State) := ∀ j k, (j,k) ∈ q.aliases → t.regs j=t.regs k

def rd2060c0 : Round := ⟨⟨0x2060c0,0x20614f,0,544,0,[9,12]⟩,13,2,3,14,11,6,10,8,[(5,2),(15,6)]⟩
def rd2075f0 : Round := ⟨⟨0x2075f0,0x20767f,1,544,0,[13]⟩,12,8,14,3,9,7,0,6,[(5,6),(15,8)]⟩
def rd207b50 : Round := ⟨⟨0x207b50,0x207be6,11,432,0,[13,14,15]⟩,10,5,6,7,2,12,1,0,[(8,12),(9,5)]⟩
def rd207e70 : Round := ⟨⟨0x207e70,0x207f01,11,688,0,[5,14]⟩,9,2,15,12,3,7,0,6,[(10,7),(13,2)]⟩
def rd2080c0 : Round := ⟨⟨0x2080c0,0x20814c,14,176,0,[9]⟩,12,7,11,5,3,10,0,6,[(13,7),(15,6)]⟩
def rd208440 : Round := ⟨⟨0x208440,0x2084d9,10,112,0,[5,13,15]⟩,11,14,6,7,2,12,1,0,[(8,12),(9,14)]⟩
def rd20a7e0 : Round := ⟨⟨0x20a7e0,0x20a871,2,408,0,[5]⟩,0,15,1,7,13,9,3,8,[(10,15),(14,8)]⟩
def rd20afc0 : Round := ⟨⟨0x20afc0,0x20b050,8,696,0,[3]⟩,7,14,15,13,9,5,1,0,[(10,14),(12,5)]⟩
def rd20b2e0 : Round := ⟨⟨0x20b2e0,0x20b36f,11,0,80,[9]⟩,15,8,0,6,10,14,7,3,[(2,3),(12,8)]⟩
def rd20b8d0 : Round := ⟨⟨0x20b8d0,0x20b95b,0,104,0,[10,11]⟩,13,2,15,8,14,6,12,3,[(5,2),(9,6)]⟩
def rd20bae0 : Round := ⟨⟨0x20bae0,0x20bb71,7,104,0,[5,13,14]⟩,8,6,15,3,9,2,1,0,[(10,6),(12,2)]⟩
def rd20dd00 : Round := ⟨⟨0x20dd00,0x20dd9f,1,544,0,[0,6]⟩,13,8,14,15,5,9,2,11,[(3,9),(7,11),(12,8)]⟩
def rd20e7a0 : Round := ⟨⟨0x20e7a0,0x20e828,0,96,0,[9,11]⟩,13,2,5,14,12,6,10,8,[(3,6),(15,2)]⟩
def rd20f1f0 : Round := ⟨⟨0x20f1f0,0x20f28a,0,4216,0,[13]⟩,8,2,9,6,11,5,1,7,[(10,7),(12,2)]⟩
def rd210bc0 : Round := ⟨⟨0x210bc0,0x210c50,9,392,0,[12,13,15]⟩,0,8,6,1,7,2,10,11,[(3,2),(5,11),(14,8)]⟩
def rd2118c0 : Round := ⟨⟨0x2118c0,0x211961,1,696,0,[3,12]⟩,11,6,10,13,5,14,8,7,[(0,6),(15,14)]⟩
def rd212690 : Round := ⟨⟨0x212690,0x21272a,0,13112,0,[]⟩,8,13,9,6,11,10,5,7,[(2,13),(15,7)]⟩
def rd214380 : Round := ⟨⟨0x214380,0x214418,1,624,0,[0,6]⟩,12,9,3,15,13,7,11,10,[(5,7),(14,9)]⟩
def rd214e50 : Round := ⟨⟨0x214e50,0x214ed8,0,96,0,[9,11]⟩,13,2,5,14,12,6,10,8,[(3,6),(15,2)]⟩
def rd2158d0 : Round := ⟨⟨0x2158d0,0x215968,2,4520,0,[5]⟩,9,10,0,1,11,13,6,7,[(8,7),(12,10)]⟩
def rd217350 : Round := ⟨⟨0x217350,0x2173df,11,392,0,[5,13,14]⟩,0,10,7,8,9,2,15,1,[(3,2),(12,10)]⟩
def rd2189e0 : Round := ⟨⟨0x2189e0,0x218a78,2,14136,0,[]⟩,8,5,0,1,14,6,9,7,[(10,5),(15,7)]⟩
def rd218cb0 : Round := ⟨⟨0x218cb0,0x218d4f,12,144,0,[1,7,14]⟩,5,8,3,9,6,10,2,0,[(11,8),(15,10)]⟩
def rd2259a9 : Round := ⟨⟨0x2259a9,0x225a3c,3,336,0,[2,14,15]⟩,11,12,13,10,8,0,6,7,[(5,12),(9,0)]⟩

namespace W32
open Spec.SHA256 (Word round schedule)

def inRegs (q : Round) (s : State) (v : Spec.SHA256.State) : Prop :=
  s.regs q.a = BitVec.setWidth 64 v.1 ∧
  s.regs q.b = BitVec.setWidth 64 v.2.1 ∧
  s.regs q.c = BitVec.setWidth 64 v.2.2.1 ∧
  s.regs q.d = BitVec.setWidth 64 v.2.2.2.1 ∧
  s.regs q.e = BitVec.setWidth 64 v.2.2.2.2.1 ∧
  s.regs q.f = BitVec.setWidth 64 v.2.2.2.2.2.1 ∧
  s.regs q.g = BitVec.setWidth 64 v.2.2.2.2.2.2.1 ∧
  s.regs q.h = BitVec.setWidth 64 v.2.2.2.2.2.2.2

def turn (v : Spec.SHA256.State) (key msg : Word) : Spec.SHA256.State :=
  let (a,b,c,d,e,f,g,h) := v
  let t1 := h+Spec.SHA256.bsig1 e+Spec.SHA256.ch e f g+key+msg
  let t2 := Spec.SHA256.bsig0 a+Spec.SHA256.maj a b c
  (t1+t2,a,b,c,d+t1,e,f,g)

def Body (q : Round) : Prop :=
  ∀ (s : State) (sp p i : Nat) (v : Spec.SHA256.State) (key msg : Word),
    s.rip=BitVec.ofNat 64 q.head → s.regs 4=BitVec.ofNat 64 sp →
    s.regs q.idx=BitVec.ofNat 64 (4*i) → inRegs q s v → i<64 →
    sp+q.up=p+q.down → p+256≤2^47 → s.mem.accessible p 256 false →
    s.mem.accessible 0x2007a0 256 false →
    s.mem.readLE (0x2007a0+4*i) 4=key.toNat → s.mem.readLE (p+4*i) 4=msg.toNat →
    ReachesRet image (BitVec.ofNat 64 (if i+1=64 then q.done else q.head)) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs q.idx=BitVec.ofNat 64 (4*(i+1)) ∧
      stable q.live s t ∧ t.mem=s.mem ∧ mirrors q t ∧ inRegs q t (turn v key msg)

end W32


namespace W64
open Spec.SHA512 (Word round schedule)

def inRegs (q : Round) (s : State) (v : Spec.SHA512.State) : Prop :=
  s.regs q.a = v.1 ∧
  s.regs q.b = v.2.1 ∧
  s.regs q.c = v.2.2.1 ∧
  s.regs q.d = v.2.2.2.1 ∧
  s.regs q.e = v.2.2.2.2.1 ∧
  s.regs q.f = v.2.2.2.2.2.1 ∧
  s.regs q.g = v.2.2.2.2.2.2.1 ∧
  s.regs q.h = v.2.2.2.2.2.2.2

def turn (v : Spec.SHA512.State) (key msg : Word) : Spec.SHA512.State :=
  let (a,b,c,d,e,f,g,h) := v
  let t1 := h+Spec.SHA512.bsig1 e+Spec.SHA512.ch e f g+key+msg
  let t2 := Spec.SHA512.bsig0 a+Spec.SHA512.maj a b c
  (t1+t2,a,b,c,d+t1,e,f,g)

def Body (q : Round) : Prop :=
  ∀ (s : State) (sp p i : Nat) (v : Spec.SHA512.State) (key msg : Word),
    s.rip=BitVec.ofNat 64 q.head → s.regs 4=BitVec.ofNat 64 sp →
    s.regs q.idx=BitVec.ofNat 64 (8*i) → inRegs q s v → i<80 →
    sp+q.up=p+q.down → p+640≤2^47 → s.mem.accessible p 640 false →
    s.mem.accessible 0x2008a0 640 false →
    s.mem.readLE (0x2008a0+8*i) 8=key.toNat → s.mem.readLE (p+8*i) 8=msg.toNat →
    ReachesRet image (BitVec.ofNat 64 (if i+1=80 then q.done else q.head)) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs q.idx=BitVec.ofNat 64 (8*(i+1)) ∧
      stable q.live s t ∧ t.mem=s.mem ∧ mirrors q t ∧ inRegs q t (turn v key msg)

end W64

end Sha
end HarnessX86.Process

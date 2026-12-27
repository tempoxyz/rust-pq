import HarnessX86.UWots
import HarnessX86.IPair
import HarnessX86.XFrame
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tree
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open X (fits Regs Args)
variable {pk sk : Bytes} {p : Spec.Params} {z : Args} {h j side : Nat}

/-- At nonzero height the two wider variants compress in the caller's
frame. SHA2-128 calls the shared two-input hash instead. -/
structure Code where
  w : Thash.Format
  body : Nat
  leaf : Nat
  left : Nat
  right : Nat
  joined : Nat
  epilogue : Nat
  localSz : Nat
  children : Nat
  adr : Nat
  dest : Nat
  layer : Nat

def n16 : Code := ⟨Thash.u16,0x20a94d,0x20a9db,0x20a97d,0x20a99d,0x20a9d9,0x20aa06,
    88,56,8,48,3⟩
def n24 : Code := ⟨Thash.u24,0x210d61,0x210e5f,0x210d8d,0x210db4,0x210e2c,0x210e8b,
    216,46,24,16,10⟩
def n32 : Code := ⟨Thash.u32,0x217521,0x217629,0x21754d,0x217574,0x2175e7,0x217655,
    216,46,24,16,10⟩
namespace Code
def entry (c : Code) := c.w.q.xmss
def size (c : Code) := c.w.q.n
def frame (c : Code) := c.localSz+56
def child (c : Code) (z : Args) (k : Nat) : Args :=
  {z with sp:=z.sp-c.frame,d:=z.sp+c.children+k*c.size}
def leafArgs (c : Code) (z : Args) : Keys.Args := ⟨z.sp,z.d,z.sk,z.seed,z.sp+c.adr⟩
end Code

def room (h : Nat) := 9440+272*h
def known (c : Code) := c=n16 ∨ c=n24 ∨ c=n32
variable {c : Code}

structure Layout (c : Code) : Prop where
  exec : Thash.Real c.w
  small : c.size≤32
  pos : 16≤c.size
  align : c.frame%16=0
  frame : c.frame≤272
  header : c.adr+28≤c.localSz
  between : c.dest+8≤c.children
  kids : c.children+2*c.size≤c.localSz
  first : 8≤c.adr
  dest : 8≤c.dest
  left : c.left<2^47
  right : c.right<2^47
  joined : c.joined<2^47
  ret : c.epilogue<2^47

theorem layout (g : known c) : Layout c := by
  rcases g with rfl|rfl|rfl <;> constructor <;>
    first | (unfold Thash.Real;first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
          | decide +kernel

structure Env (c : Code) (z : Args) (h : Nat) (m : Memory) : Prop where
  lo : 0x227db0+room h≤z.sp
  al : z.sp%16=0
  dest : z.sp+c.frame≤z.d
  hi : z.d+c.size≤2^47
  pkLo : z.sp+c.frame≤z.seed
  pkHi : z.seed+(96+c.size)≤2^47
  skAway : z.sk+c.size≤z.sp-room h ∨ z.sp+c.frame≤z.sk
  skHi : z.sk+c.size≤2^47
  layer : z.layer<2^32
  tree : z.tree<2^64
  stack : m.accessible (z.sp-room h) (room h+c.frame+4) true
  write : m.accessible z.d c.size true
  pkRead : m.accessible z.seed (96+c.size) false
  skRead : m.accessible z.sk c.size false
  const : Constants m

def work (c : Code) (z : Args) (h : Nat) :=
  [(z.sp-room h,z.sp+c.localSz)]
def result (c : Code) (z : Args) (h : Nat) :=
  [(z.sp-room h,z.sp+c.localSz),(z.d,z.d+c.size)]
def fullFrame (c : Code) (z : Args) (h : Nat) :=
  [(z.sp-room h,z.sp+c.frame-8),(z.d,z.d+c.size)]

theorem floor (h : Nat) : 9440≤room h := by unfold room;omega

theorem Env.top (e : Env c z h m) : z.sp+c.frame+4≤2^47 := by
  have := e.pkLo;have := e.pkHi;omega

theorem Env.wr (e : Env c z h m) {a k : Nat} (l : z.sp-room h≤a) (u : a+k≤z.sp+c.frame+4) :
    m.accessible a k true := by
  have := e.lo
  exact accessible_mono _ e.stack l (by omega)

theorem Env.pass (e : Env c z h m) (f : MemFrame m m1 rs) (o : Outside 0x200000 0x27db0 rs) :
    Env c z h m1 :=
  ⟨e.lo,e.al,e.dest,e.hi,e.pkLo,e.pkHi,e.skAway,e.skHi,e.layer,e.tree,
    (f.accessible _ _ _).trans e.stack,(f.accessible _ _ _).trans e.write,
    (f.accessible _ _ _).trans e.pkRead,(f.accessible _ _ _).trans e.skRead,e.const.pass f o⟩

theorem Env.down (e : Env c z (h+1) m) (l : Layout c) (k : Nat) (hk : k≤1) :
    Env c (c.child z k) h m := by
  have lo := e.lo
  have hs := e.top
  have pk := e.pkLo
  have sk := e.skAway
  have sz := l.frame
  have al := e.al
  have fl := l.align
  have kid := l.kids
  have t : c.frame=c.localSz+56 := rfl
  have a : k*c.size≤c.size := by have := Nat.mul_le_mul_right c.size hk;simpa using this
  have r : room (h+1)=room h+272 := by unfold room;omega
  refine ⟨?_,?_,?_,?_,?_,e.pkHi,?_,e.skHi,e.layer,e.tree,e.wr ?_ ?_,e.wr ?_ ?_,e.pkRead,e.skRead,e.const⟩ <;>
    simp only [Code.child] <;> omega

def outcome (p : Spec.Params) (c : Code) (z : Args) (m : Memory) (pk : Bytes) (i h : Nat) :=
  Spec.xmssNode p (outBytes m z.sk c.size) i h pk z.addr

def Correct (c : Code) (p : Spec.Params) (h : Nat) :=
  ∀ (s : State) (z : Args) (i ret : Nat) (pk : Bytes), Env c z h s.mem →
    Seed.Cached s.mem z.seed c.size pk → s.rip=BitVec.ofNat 64 c.entry →
    s.regs 4=BitVec.ofNat 64 (z.sp+c.frame-8) → Regs z s i h → fits i h → h<2^32 →
    s.mem.readLE (z.sp+c.frame) 4=z.layer → s.mem.readLE (z.sp+c.frame-8) 8=ret → ret<2^47 →
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp+c.frame) ∧ saved s t ∧ MemFrame s.mem t.mem (fullFrame c z h) ∧
      outBytes t.mem z.d c.size=outcome p c z s.mem pk i h

end Sha.Tree
end HarnessX86.Process

import HarnessX86.IBank
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.SmallPair
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Portable (Span)
open Spec.SHA256 (Word schedule compress)
variable {pk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j l r ct q : Nat}
  {x y b : Span} {v : List Word}

structure Args where
  sp : Nat
  d : Nat
  ctx : Nat
  addr : Nat
  l : Nat
  r : Nat

def Args.left (z : Args) (m : Memory) : Span := ⟨m,z.l⟩
def Args.right (z : Args) (m : Memory) : Span := ⟨m,z.r⟩
def headAt (m : Memory) (sp : Nat) : Span := ⟨m,sp+16⟩

structure Room (z : Args) (m : Memory) : Prop where
  lo : 0x227db0≤z.sp
  hi : z.sp+360≤2^47
  hd : z.d+16≤2^47
  hc : z.ctx+112≤2^47
  ha : z.addr+28≤2^47
  hl : z.l+16≤2^47
  hr : z.r+16≤2^47
  nd : z.sp+360≤z.d ∨ z.d+16≤z.sp
  nc : z.sp+360≤z.ctx ∨ z.ctx+112≤z.sp
  na : z.sp+360≤z.addr ∨ z.addr+28≤z.sp
  nl : z.sp+360≤z.l ∨ z.l+16≤z.sp
  nr : z.sp+360≤z.r ∨ z.r+16≤z.sp
  stack : m.accessible z.sp 360 true
  out : m.accessible z.d 16 true
  ctx : m.accessible z.ctx 112 false
  addr : m.accessible z.addr 28 false
  left : m.accessible z.l 16 false
  right : m.accessible z.r 16 false
  rom : Constants m

variable {z : Args}

def Registers (z : Args) (s : State) :=
  s.regs 7=BitVec.ofNat 64 z.d ∧ s.regs 6=BitVec.ofNat 64 z.ctx ∧
  s.regs 2=BitVec.ofNat 64 z.addr ∧ s.regs 1=BitVec.ofNat 64 z.l ∧ s.regs 8=BitVec.ofNat 64 z.r

def Carried (s : State) (sp ct : Nat) (x y : Span) :=
  s.regs 4=BitVec.ofNat 64 (sp+128) ∧ s.regs 6=BitVec.ofNat 64 ct ∧
  s.regs 5=BitVec.ofNat 64 (x.get 2 4) ∧ s.regs 11=BitVec.ofNat 64 (x.get 6 4) ∧
  s.regs 9=BitVec.ofNat 64 (x.get 10 4) ∧ s.regs 2=BitVec.ofNat 64 (blend x y) ∧
  s.regs 10=BitVec.ofNat 64 (y.get 2 4) ∧ s.regs 7=BitVec.ofNat 64 (y.get 6 4) ∧
  s.regs 1=BitVec.ofNat 64 (y.get 10 4) ∧ s.regs 8=BitVec.ofNat 64 (y.get 14 2) ∧
  s.xmm 0=0#128

def startMem (s : State) (z : Args) :=
  let r := (spill s (z.sp+304) pushes).writeLE (z.sp+40) 8 z.d
  let r := r.writeLE (z.sp+38) 2 (s.mem.readLE z.l 2)
  let r := r.writeLE (z.sp+16) 1 (s.mem.readLE (z.addr+8) 1)
  let r := r.writeLE (z.sp+17) 8 (revBytesNat 8 (s.mem.readLE z.addr 8))
  let r := r.writeLE (z.sp+25) 1 (s.mem.readLE (z.addr+12) 1)
  let r := r.writeLE (z.sp+26) 4 (revBytesNat 4 (s.mem.readLE (z.addr+16) 4))
  let r := r.writeLE (z.sp+30) 4 (revBytesNat 4 (s.mem.readLE (z.addr+20) 4))
  r.writeLE (z.sp+34) 4 (revBytesNat 4 (s.mem.readLE (z.addr+24) 4))

theorem turn16 (m : Memory) (a : Nat) :
    BitVec.setWidth 64 (BitVec.ofNat 16 (m.readLE a 2))=
      BitVec.ofNat 64 (m.readLE a 2) := by
  have : m.readLE a 2<2^16 := readLE_lt _ _ _
  bv_omega

theorem start (e : Room z s.mem) (pc : s.rip=0x20b0e0#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+352)) (r : Registers z s) :
    ReachesRet image 0x20b16b s fun t =>
      Carried t z.sp z.ctx (z.left s.mem) (z.right s.mem) ∧
      t.regs 3=BitVec.ofNat 64 (revBytesNat 8 (s.mem.readLE z.addr 8)) ∧
      t.mem=startMem s z := by
  obtain ⟨lo,hi,hd,hc,ha,hl,hr,nd,nc,na,nl,nr,hw,wd,rc,ra,rl,rr,c⟩ := e
  obtain ⟨h7,h6,h2,h1,h8⟩ := r
  janus64_run until [0x20b16b]
  refine ⟨?_,?_⟩
  · simp [Carried,Args.left,Args.right,Span.get,setRegF,setXmmF,h6,Seed.cast4,turn16,blend]
    all_goals repeat' apply And.intro
    all_goals have lx : s.mem.readLE (z.l+14) 2<65536 := readLE_lt _ _ _
    all_goals have ry : s.mem.readLE z.r 2<65536 := readLE_lt _ _ _
    all_goals try bv_omega
    all_goals
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth,BitVec.toNat_or,BitVec.toNat_shiftLeft]
      rw [Nat.shiftLeft_eq]
      simp (disch := omega) only [Nat.mod_eq_of_lt]
      rw [show s.mem.readLE z.r 2*2^16 = s.mem.readLE z.r 2 <<< 16 by rw [Nat.shiftLeft_eq],
        ← Nat.shiftLeft_add_eq_or_of_lt (i:=16) lx,Nat.shiftLeft_eq]
      omega
  · simp only [Thash.trim_4,Thash.rev_4,
      Nat.mod_eq_of_lt (show s.mem.readLE z.l 2<65536 from readLE_lt _ _ _)]
    try rfl

end Sha.SmallPair
end HarnessX86.Process

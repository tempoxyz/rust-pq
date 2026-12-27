import HarnessX86.PSteps
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}
variable {b x y : Span}
variable {z : Batch}

def payload (b : Span) : Span := ⟨b.mem,b.ptr+22⟩
def rawBlock (m : Memory) (z : Batch) (j : Nat) := (⟨m,z.atBlock j⟩ : Span)

theorem payload_val (b : Span) (n : Nat) : (payload b).value n=b.part 22 n := rfl

theorem shape_start (b : Span) (n : Nat) (hn : n≤42) :
    shape n b (payload b) (b.get 18 4) = b.value 64 := by
  rw [shape,Span.bytes,payload_val,← Span.join,← Span.join]
  conv => lhs;rhs;rw [show 22+n=0+(18+4+n) by omega]
  rw [← Span.join]
  rw [show 18+4+n+(42-n) = 64 by omega]
  rfl

theorem get_high (m : Memory) (a : Nat) :
    m.readLE a 4/65536=m.readLE (a+2) 2 := by
  have : m.readLE a 2<65536 := readLE_lt _ _ _
  rw [readLE_add _ _ 2 2];omega

theorem get_low_half (m : Memory) (a : Nat) :
    m.readLE a 4%65536=m.readLE a 2 := by
  have : m.readLE a 2<65536 := readLE_lt _ _ _
  rw [readLE_add _ _ 2 2];omega

theorem front_start (b : Span) : front b (b.get 18 4)=b.get 16 4 := by
  rw [front,b.pair 16,b.pair 18]
  simp only [Nat.reduceAdd]
  have := b.bound2 18
  omega

theorem rear_start (b : Span) (n : Nat) (hn : 2≤n) :
    rear b (payload b) n=b.get (20+n) 4 := by
  rw [rear,b.pair (20+n)]
  unfold Span.get payload
  simp only [Nat.add_assoc]
  rw [show 22+(n-2)=20+n by omega,show 20+(n+2)=22+n by omega]

def picked16 (z : Batch) (s : State) (j start stop : Nat) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧
  s.regs 6=BitVec.ofNat 64 z.blocks ∧
  s.regs 8=BitVec.ofNat 64 j ∧
  s.regs 7=BitVec.ofNat 64 (z.atBlock j) ∧
  s.mem.readLE z.sp 4=(s.mem.readLE (z.atBlock j+16) 4) ∧
  s.regs 9=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+20) 4) ∧
  s.regs 0=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+22) 2) ∧
  s.regs 3=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+24) 4) ∧
  s.regs 11=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+28) 4) ∧
  s.regs 10=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+32) 4) ∧
  s.regs 5=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+36) 4) ∧
  s.mem.readLE (z.sp+4) 4=start ∧
  s.mem.readLE (z.sp+68) 4=stop ∧
  s.mem.readLE (z.sp+8) 8=j ∧
  s.mem.readLE (z.sp+104) 8=(z.atBlock j)

def picked24 (z : Batch) (s : State) (j start stop : Nat) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧
  s.regs 6=BitVec.ofNat 64 z.blocks ∧
  s.regs 14=BitVec.ofNat 64 j ∧
  s.regs 1=BitVec.ofNat 64 z.first ∧
  s.regs 2=BitVec.ofNat 64 z.total ∧
  s.regs 9=BitVec.ofNat 64 z.last ∧
  s.regs 8=BitVec.ofNat 64 (z.atBlock j) ∧
  s.regs 12=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+16) 4) ∧
  s.regs 10=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+20) 4) ∧
  s.regs 0=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+22) 2) ∧
  s.regs 11=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+40) 4) ∧
  s.regs 15=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+44) 4) ∧
  s.regs 13=BitVec.ofNat 64 start ∧
  s.mem.readLE z.sp 4=stop

def picked32 (z : Batch) (s : State) (j start stop : Nat) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧
  s.regs 6=BitVec.ofNat 64 z.blocks ∧
  s.regs 8=BitVec.ofNat 64 j ∧
  s.regs 1=BitVec.ofNat 64 z.first ∧
  s.regs 2=BitVec.ofNat 64 z.total ∧
  s.regs 9=BitVec.ofNat 64 z.last ∧
  s.regs 10=BitVec.ofNat 64 (z.atBlock j) ∧
  s.regs 5=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+16) 4) ∧
  s.regs 11=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+20) 4) ∧
  s.regs 0=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+22) 2) ∧
  s.regs 15=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+40) 4) ∧
  s.regs 3=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+44) 4) ∧
  s.regs 12=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+48) 4) ∧
  s.regs 13=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+52) 4) ∧
  s.regs 14=BitVec.ofNat 64 start ∧
  s.mem.readLE (z.sp+12) 4=stop ∧
  s.mem.readLE (z.sp+104) 8=j

def Picked (c : Code) (z : Batch) (s : State) (j start stop : Nat) :=
  if c.n=16 then picked16 z s j start stop else if c.n=24 then picked24 z s j start stop else picked32 z s j start stop

def pickMem (c : Code) (m : Memory) (z : Batch) (j start stop : Nat) :=
  if c.n=16 then
    let m1 := m.writeLE (z.sp+8) 8 j
    let m1 := m1.writeLE z.sp 4 (m.readLE (z.atBlock j+16) 4)
    let m1 := m1.writeLE (z.sp+4) 4 start
    (m1.writeLE (z.sp+68) 4 stop).writeLE (z.sp+104) 8 (z.atBlock j)
  else if c.n=24 then m.writeLE z.sp 4 stop
  else (m.writeLE (z.sp+12) 4 stop).writeLE (z.sp+104) 8 j

theorem pick_frame (m : Memory) (z : Batch) (j start stop : Nat) (h : Real c) :
    MemFrame m (pickMem c m z j start stop) (c.scratch z.sp) := by
  rcases h with rfl|rfl|rfl
  all_goals
    simp [pickMem,b16,b24,b32]
    repeat apply memFrame_write_in _ _ _ _ (by simp [Code.scratch,Code.low,Code.high,Code.lock,Code.acc,
      Code.target,rd20a7e0,rd210bc0,rd217350] <;> intros <;> omega)
    exact MemFrame.refl _ _

end Sha.Portable
end HarnessX86.Process

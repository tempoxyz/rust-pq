import HarnessX86.MHChoose
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Message
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (width sha)
variable {seed want pos len0 last0 cap0 : Nat} {r root : Bytes}
variable {q : Config} {z : Args} {inner : Bool}

def sinkRegs (q : Config) (z : Args) (s : State) (ptr : Nat) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧ s.regs 12=BitVec.ofNat 64 ptr ∧ s.regs 15=BitVec.ofNat 64 (2*q.n) ∧
  (q.wide=true → s.regs 7=BitVec.ofNat 64 z.d ∧ s.regs 1=BitVec.ofNat 64 z.want)

def Sink (q : Config) :=
  ∀ (s : State) (z : Args) (ptr : Nat), s.rip=BitVec.ofNat 64 q.grown →
    s.regs 4=BitVec.ofNat 64 z.sp → (q.wide=true → s.regs 14=BitVec.ofNat 64 z.d ∧
      s.regs 3=BitVec.ofNat 64 z.want) →
    s.mem.readLE (z.sp+8) 8=ptr → s.mem.readLE (z.sp+16) 8=2*q.n →
    z.sp+q.frame≤2^47 → s.mem.accessible z.sp q.frame true →
    ptr+2*q.n+width q.wide≤z.sp → s.mem.accessible (ptr+2*q.n) (width q.wide) true →
    ReachesRet image (BitVec.ofNat 64 q.done) s fun t =>
      sinkRegs q z t ptr ∧ t.mem=Scratch.scatter q.wide s.mem (ptr+2*q.n) (z.sp+q.dig)

local macro "mh_sink " q:term " to " target:term : tactic => `(tactic| (
  rintro s z ptr pc h4 g p l hi hw hp wd
  simp [$q:term,Config.wide,Stream.width] at pc g l hi hw hp wd ⊢
  try obtain ⟨h14,h3⟩ := g
  janus64_run until [$target]
  all_goals
    simp [sinkRegs,Config.wide,Scratch.scatter,$q:term,setRegF,Nat.add_assoc]
    all_goals first | rfl | bv_omega))

theorem sink16 : Sink c16 := by mh_sink c16 to 0x208584
theorem sink24 : Sink c24 := by mh_sink c24 to 0x20e3fc
theorem sink32 : Sink c32 := by mh_sink c32 to 0x214a9e

theorem sink (h : Real q) : Sink q := by
  rcases h with rfl|rfl|rfl;exact sink16;exact sink24;exact sink32


end Sha.Message
end HarnessX86.Process

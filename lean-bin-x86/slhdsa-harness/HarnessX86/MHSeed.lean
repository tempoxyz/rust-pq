import HarnessX86.MHPlace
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

def control (q : Config) (z : Args) (inner : Bool) (s : State) (ptr : Nat) :=
  if inner then
    s.regs 5=BitVec.ofNat 64 z.pm ∧ s.regs 13=BitVec.ofNat 64 z.len ∧
    outerRegs q z s ∧ Scratch.request s z.sp (z.sp+q.buf) (2*q.n) q.n
  else s.regs 4=BitVec.ofNat 64 z.sp ∧ first q z s ∧
    s.regs 12=BitVec.ofNat 64 ptr ∧ s.regs 15=BitVec.ofNat 64 (2*q.n)

def two (q : Config) (z : Args) (inner : Bool) (m : Memory) (ptr : Nat) :=
  let m := insert q m (q.hdr z.sp inner) ptr q.n z.pub
  if inner then m.writeLE (z.sp-8) 8 q.third else m

def Need (q : Config) (inner : Bool) :=
  ∀ (s : State) (z : Args) (ptr : Nat), s.rip=BitVec.ofNat 64 (q.twoPC inner) →
    s.regs 4=BitVec.ofNat 64 z.sp → across q z inner s →
    s.mem.readLE (q.hdr z.sp inner) 8=2*q.n →
    s.mem.readLE (q.hdr z.sp inner+8) 8=ptr → s.mem.readLE (q.hdr z.sp inner+16) 8=q.n →
    8≤z.sp → z.sp+q.frame≤2^47 → s.mem.accessible (z.sp-8) (8+q.frame) true →
    z.pub+q.n≤2^47 → s.mem.accessible z.pub q.n false →
    ptr+2*q.n≤z.sp-8 → s.mem.accessible (ptr+q.n) q.n true → (z.pub+q.n≤ptr ∨ ptr+2*q.n≤z.pub) →
    ReachesRet image (BitVec.ofNat 64 (if inner then 0x208a00 else q.choose)) s fun t =>
      control q z inner t ptr ∧ t.mem=two q z inner s.mem ptr

local macro "mh_second " q:term " to " target:term : tactic => `(tactic| (
  rintro s z ptr pc h4 ⟨h14,h5,h13,keep⟩ cap p l lo hi hw ha hr hb wd ne
  simp [$q:term,Config.twoPC,Config.hdr,Nat.add_assoc,outerRegs] at pc cap p l hi hw ha hr hb wd ne keep ⊢
  janus64_run until [0x208a00,$target]
  all_goals
    simp [control,first,outerRegs,Scratch.request,Config.hdr,Method.args,two,insert,place,
      Mgf.mark,$q:term,setRegF,h14,h5,h13,keep,Nat.add_assoc]
    all_goals repeat' apply And.intro
    all_goals first | rfl | bv_omega))

theorem second16O : Need c16 false := by mh_second c16 to 0x208265
theorem second16S : Need c16 true := by mh_second c16 to 0x208265
theorem second24O : Need c24 false := by mh_second c24 to 0x20e2f5
theorem second24S : Need c24 true := by mh_second c24 to 0x20e2f5
theorem second32O : Need c32 false := by mh_second c32 to 0x2149a8
theorem second32S : Need c32 true := by mh_second c32 to 0x2149a8

theorem need (h : Real q) (inner : Bool) : Need q inner := by
  rcases h with rfl|rfl|rfl <;> cases inner
  · exact second16O
  · exact second16S
  · exact second24O
  · exact second24S
  · exact second32O
  · exact second32S


end Sha.Message
end HarnessX86.Process

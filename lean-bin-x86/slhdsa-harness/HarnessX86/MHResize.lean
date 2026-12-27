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

def outgoing (q : Config) (z : Args) (s : State) :=
  q.wide=true → s.regs 14=BitVec.ofNat 64 z.d ∧ s.regs 3=BitVec.ofNat 64 z.want

theorem outgoing.pass (r : outgoing q z s) (g : saved s t) : outgoing q z t :=
  fun h => ⟨g.r14.trans (r h).1,g.r3.trans (r h).2⟩

def Growth (q : Config) (small : Bool) :=
  ∀ (s : State) (z : Args), s.rip=BitVec.ofNat 64 (if small then q.raw else q.back) →
    continued q z s small → s.mem.readLE z.sp 8=2*q.n →
    s.mem.readLE (z.sp+q.mAt) 8=z.want → s.mem.readLE (z.sp+q.ds) 8=z.d →
    8≤z.sp → z.sp+q.frame≤2^47 → s.mem.accessible (z.sp-8) (8+q.frame) true →
    ReachesRet image 0x208a00 s fun t =>
      outgoing q z t ∧ Scratch.request t z.sp z.sp (2*q.n) (width q.wide) ∧
      t.mem=s.mem.writeLE (z.sp-8) 8 q.grown

local macro "mh_grow " q:term : tactic => `(tactic| (
  rintro s z pc ⟨h4,h15,reg⟩ cap w d lo hi hw
  simp [$q:term,Config.wide] at pc h15 reg cap w d hi hw
  janus64_run until [0x208a00]
  all_goals
    simp [outgoing,Scratch.request,Method.args,$q:term,Config.wide,Stream.width,setRegF,h15,reg]
    all_goals repeat' apply And.intro
    all_goals first | rfl | bv_omega))

theorem grow16L : Growth c16 false := by mh_grow c16
theorem grow16S : Growth c16 true := by mh_grow c16
theorem grow24L : Growth c24 false := by mh_grow c24
theorem grow24S : Growth c24 true := by mh_grow c24
theorem grow32L : Growth c32 false := by mh_grow c32
theorem grow32S : Growth c32 true := by mh_grow c32

theorem growth (h : Real q) (small : Bool) : Growth q small := by
  rcases h with rfl|rfl|rfl <;> cases small
  · exact grow16L
  · exact grow16S
  · exact grow24L
  · exact grow24S
  · exact grow32L
  · exact grow32S


end Sha.Message
end HarnessX86.Process

import HarnessX86.VEnter
import HarnessX86.VTransfer
import HarnessX86.VParsed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

def passed (v : V) (s : State) (sp par w fs a ptr ml : Nat) : Prop :=
  s.regs 4 = BitVec.ofNat 64 sp ∧ initially v s par w fs a ∧ s.regs 9 = BitVec.ofNat 64 ptr ∧
  (v.n≠16 → s.regs 0 = BitVec.ofNat 64 ml)

def CheckLen (v : V) (a k hp d : Nat) : Prop :=
  ∀ (s : State) (sp par ptr ml : Nat), s.rip = BitVec.ofNat 64 v.ct →
    s.regs 4 = BitVec.ofNat 64 sp → aligned v s par a k hp d → sp+v.frame ≤ 2^47 →
    s.mem.accessible sp v.frame true → s.mem.readLE (sp+v.sl) 8 = payload v.n a k hp d →
    s.mem.readLE (sp+v.co+8) 8 = ptr → s.mem.readLE (sp+v.co+16) 8 = ml →
    ReachesRet image (BitVec.ofNat 64 v.pack) s fun t =>
      passed v t sp par (stride v.n hp) (cells a k*v.n) a ptr ml ∧ t.mem = s.mem

macro "v_len " stop:num : tactic => `(tactic| (
  rintro s sp par ptr ml pc h4 ⟨b,u,o,x,z,k⟩ hi hw len src sz
  simp [payload,stride,cells,V.frame,V.widthReg,V.spanReg,Nat.add_assoc] at b u o x z k hi hw len src sz
  janus64_run until [$stop]
  all_goals try apply ReachesRet.done rfl
  all_goals simp [passed,initially,stride,cells,setRegF,h4,u,o,x]))

theorem check16s : CheckLen v16 12 14 9 7 := by v_len 0x2242f5
theorem check16f : CheckLen v16 6 33 3 22 := by v_len 0x2242f5
theorem check24s : CheckLen v24 14 17 9 7 := by v_len 0x22475d
theorem check24f : CheckLen v24 8 33 3 22 := by v_len 0x22475d
theorem check32s : CheckLen v32 14 22 8 8 := by v_len 0x224e1e
theorem check32f : CheckLen v32 9 35 4 17 := by v_len 0x224e1e

def hashArgs (v : V) (m : Memory) (sp ml : Nat) :=
  (m.writeLE (sp-16) 8 ml).writeLE (sp-24) 8 v.hm

def Feed (v : V) : Prop :=
  ∀ (s : State) (sp par w fs a ptr ml n : Nat), s.rip = BitVec.ofNat 64 v.feed →
    passed v s sp par w fs a ptr ml → 24 ≤ sp → sp+v.frame ≤ 2^47 → ml < 2^47 →
    s.mem.accessible (sp-24) (24+v.frame) true → par+16 ≤ 2^47 → s.mem.accessible (par+8) 8 false →
    s.mem.readLE (par+8) 8 = n → s.mem.readLE (sp+v.co+16) 8 = ml →
    ReachesRet image (BitVec.ofNat 64 v.h.pc) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-24) ∧ t.regs 7 = BitVec.ofNat 64 (sp+v.ho) ∧
      t.regs 6 = BitVec.ofNat 64 n ∧ t.regs 2 = BitVec.ofNat 64 v.signature ∧
      t.regs 1 = BitVec.ofNat 64 seed ∧ t.regs 8 = BitVec.ofNat 64 (seed+v.n) ∧
      t.regs 9 = BitVec.ofNat 64 ptr ∧ initially v t par w fs a ∧ t.mem = hashArgs v s.mem sp ml

macro "v_feed" : tactic => `(tactic| (
  rintro s sp par w fs a ptr ml n pc ⟨h4,⟨u,x,k,o⟩,r9,h0⟩ lo hi lt hw top rd hn len
  simp [V.frame,Nat.add_assoc] at u x o h0 hi hw len
  janus64_run
  all_goals
    simp [initially,hashArgs,V.signature,seed,inputBase,setRegF,u,x,k,o]
    repeat' apply And.intro
    all_goals bv_omega))

theorem feed16 : Feed v16 := by v_feed
theorem feed24 : Feed v24 := by v_feed
theorem feed32 : Feed v32 := by v_feed

end Verify
end HarnessX86.Process

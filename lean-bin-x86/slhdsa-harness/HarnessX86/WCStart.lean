import HarnessX86.Vector
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Context
open Arena
variable {m m1 m2 : Memory} {s t u : State} {sp d ptr cap off n a len ret : Nat} {xs ys : Bytes}

abbrev savedList := [3,12,13,14,15,5]

def startMem (s : State) (sp pm ctx : Nat) :=
  let m := spill s (sp+40) savedList
  let m := (m.writeLE (sp+24) 8 ctx).writeLE (sp+32) 8 pm
  let m := ((m.writeLE sp 8 0).writeLE (sp+8) 8 1).writeLE (sp+16) 8 0
  m.writeLE (sp-8) 8 0x223ea3

theorem start (s : State) (sp pm ctx : Nat) (pc : s.rip = 0x223e60#64)
    (h4 : s.regs 4 = BitVec.ofNat 64 (sp+88)) (h6 : s.regs 6 = BitVec.ofNat 64 pm)
    (h1 : s.regs 1 = BitVec.ofNat 64 ctx) (lo : 8 ≤ sp) (hi : sp+96 ≤ 2^47)
    (hm : pm < 2^47) (hc : ctx < 2^47) (hw : s.mem.accessible (sp-8) 96 true) :
    ReachesRet image 0x205b90 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 sp ∧
      t.regs 3 = s.regs 7 ∧ t.regs 12 = s.regs 8 ∧ t.regs 14 = s.regs 2 ∧
      t.mem = startMem s sp pm ctx := by
  janus64_run until [0x205b90]
  simp [startMem,spill] <;> repeat' first | apply And.intro | rfl | bv_omega

def leading (m : Memory) (sp p n : Nat) :=
  let m := (m.writeLE p 1 0).writeLE (sp+16) 8 1
  (m.writeLE (p+1) 1 n).writeLE (sp+16) 8 2

theorem first (s : State) (sp p n : Nat) (pc : s.rip = 0x223ea3#64)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (h12 : s.regs 12 = BitVec.ofNat 64 n)
    (h0 : s.mem.readLE sp 8 = 8) (h8 : s.mem.readLE (sp+8) 8 = p)
    (hs : sp+24 ≤ 2^47) (hp : p+2 ≤ sp) (hn : n < 256)
    (hw : s.mem.accessible sp 24 true) (ha : s.mem.accessible p 2 true) :
    ReachesRet image 0x223ecd s fun t =>
      t.regs 4 = s.regs 4 ∧ t.regs 3 = s.regs 3 ∧ t.regs 12 = s.regs 12 ∧
      t.regs 14 = s.regs 14 ∧ t.regs 13 = BitVec.ofNat 64 p ∧ t.regs 15 = 8 ∧
      t.mem = leading s.mem sp p n := by
  janus64_run until [0x223ecd,0x223f3f]
  all_goals simp [leading,Nat.mod_eq_of_lt hn]

inductive Part where
  | ctx | msg
  deriving DecidableEq

namespace Part
abbrev head : Part → Nat
  | .ctx => 0x223ecd
  | .msg => 0x223eff
abbrev arg : Part → Nat
  | .ctx => 12
  | .msg => 14
abbrev ready : Part → Nat
  | .ctx => 0x223ee0
  | .msg => 0x223f09
abbrev copied : Part → Nat
  | .ctx => 0x223ef4
  | .msg => 0x223f1d
abbrev resized : Part → Nat
  | .ctx => 0x223f70
  | .msg => 0x223f9c
abbrev finish : Part → Nat
  | .ctx => 0x223eff
  | .msg => 0x223f25
abbrev slot : Part → Nat
  | .ctx => 24
  | .msg => 32
def entry (j : Part) (s : State) (len cap : Nat) : Prop := match j with
  | .ctx => len = 2 ∧ s.regs 15 = BitVec.ofNat 64 cap
  | .msg => s.regs 5 = BitVec.ofNat 64 len ∧ s.regs 15 = BitVec.ofNat 64 (cap-len)

def held (s t : State) : Prop :=
  t.regs 4 = s.regs 4 ∧ t.regs 3 = s.regs 3 ∧ t.regs 12 = s.regs 12 ∧ t.regs 14 = s.regs 14

theorem held.trans (h : held s t) (k : held t u) : held s u :=
  ⟨k.1.trans h.1,k.2.1.trans h.2.1,k.2.2.1.trans h.2.2.1,k.2.2.2.trans h.2.2.2⟩

theorem held.ofSaved (h : saved s t) (w : t.regs 4 = s.regs 4) : held s t :=
  ⟨w,h.r3,h.r12,h.r14⟩

theorem held.argEq (h : held s t) (j : Part) : t.regs j.arg = s.regs j.arg := by
  cases j
  · exact h.2.2.1
  · exact h.2.2.2

end Part

end Context
end HarnessX86.Process

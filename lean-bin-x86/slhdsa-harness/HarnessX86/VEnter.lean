import HarnessX86.VConfig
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

abbrev V.widthReg (v : V) := if v.n=16 then 3 else if v.n=24 then 5 else 14
abbrev V.spanReg (v : V) := if v.n=32 then 5 else 12

def cells (a k : Nat) := k*(1+a)
def stride (n hp : Nat) := (2*n+3+hp)*n
def payload (n a k hp d : Nat) := n+cells a k*n+d*stride n hp

structure Constants (m : Memory) (par n a k hp d : Nat) : Prop where
  size : m.readLE par 8 = n
  depth : m.readLE (par+20) 4 = d
  height : m.readLE (par+24) 4 = hp
  level : m.readLE (par+28) 4 = a
  trees : m.readLE (par+32) 4 = k

structure Start (v : V) (s : State) (sp par pm ml cp cl len : Nat) : Prop where
  stack : s.regs 4 = BitVec.ofNat 64 (sp+v.frame-8)
  arg : s.regs 7 = BitVec.ofNat 64 par
  msg : s.regs 6 = BitVec.ofNat 64 pm
  size : s.regs 2 = BitVec.ofNat 64 ml
  bytes : s.regs 1 = BitVec.ofNat 64 len
  ctx : s.regs 8 = BitVec.ofNat 64 cp
  ctxLen : s.regs 9 = BitVec.ofNat 64 cl

def aligned (v : V) (s : State) (par a k hp d : Nat) : Prop :=
  s.regs v.widthReg = BitVec.ofNat 64 v.n ∧
  s.regs v.pr = BitVec.ofNat 64 par ∧ s.regs v.ar = BitVec.ofNat 64 a ∧
  s.regs v.xr = BitVec.ofNat 64 (stride v.n hp) ∧
  s.regs v.spanReg = BitVec.ofNat 64 (d*stride v.n hp) ∧
  s.regs 15 = BitVec.ofNat 64 (cells a k)

def record (v : V) (m : Memory) (sp hp k d len : Nat) :=
  let m := (m.writeLE (sp+v.ka) 8 k).writeLE (sp+v.hp) 8 hp
  let m := (m.writeLE (sp+v.dl) 8 d).writeLE (sp+v.sl) 8 len
  m.writeLE (sp-8) 8 v.ct

def Enter (v : V) (a k hp d : Nat) : Prop :=
  ∀ (s : State) (sp par pm ml cp cl : Nat), s.rip = BitVec.ofNat 64 v.pc →
    Start v s sp par pm ml cp cl (payload v.n a k hp d) →
    Constants s.mem par v.n a k hp d → 8 ≤ sp → sp+v.frame ≤ 2^47 →
    s.mem.accessible (sp-8) (8+v.frame) true → par+36 ≤ sp-8 → s.mem.accessible par 36 false →
    ReachesRet image 0x223e60#64 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+v.co) ∧
      t.regs 6 = BitVec.ofNat 64 pm ∧ t.regs 2 = BitVec.ofNat 64 ml ∧
      t.regs 1 = BitVec.ofNat 64 cp ∧ t.regs 8 = BitVec.ofNat 64 cl ∧
      aligned v t par a k hp d ∧
      t.mem = record v (spill s (sp+v.save) Forest.pushes) sp hp k d (payload v.n a k hp d)

macro "v_open " b:term : tactic => `(tactic| (
  rintro s sp par pm ml cp cl pc ⟨h4,h7,h6,h2,h1,h8,h9⟩ ⟨hn,hd,hp,ha,hk⟩ lo hi wr top rd
  simp [V.frame,payload,cells,stride,$b:term] at h1 hi wr hn
  have rsp : s.regs 4 = BitVec.ofNat 64 (sp+(($b).save+48)) := by rw [h4];dsimp only [V.frame];bv_omega
  simp only [Nat.reduceAdd] at rsp
  clear h4
  janus64_run
  all_goals
    simp [aligned,record,V.widthReg,V.spanReg,payload,stride,cells,Forest.pushes,spill,Nat.add_assoc,setRegF]
    repeat' apply And.intro
    all_goals bv_omega))

theorem enter16s : Enter v16 12 14 9 7 := by v_open v16
theorem enter16f : Enter v16 6 33 3 22 := by v_open v16
theorem enter24s : Enter v24 14 17 9 7 := by v_open v24
theorem enter24f : Enter v24 8 33 3 22 := by v_open v24
theorem enter32s : Enter v32 14 22 8 8 := by v_open v32
theorem enter32f : Enter v32 9 35 4 17 := by v_open v32

end Verify
end HarnessX86.Process

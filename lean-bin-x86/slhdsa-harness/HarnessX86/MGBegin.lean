import HarnessX86.MGConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Mgf
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (sha width)
variable {wide : Bool} {i0 idx out seed pos want dest h baseOff left budget : Nat}

theorem ask (wide : Bool) (s : State) (sp len i : Nat) (pc : s.rip=BitVec.ofNat 64 (header wide))
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (g : track wide s len i)
    (lo : 8≤sp) (hi : sp+top wide≤2^47) (hw : s.mem.accessible (sp-8) (8+top wide) true) :
    ReachesRet image 0x208a00 s fun t =>
      track wide t len i ∧ Scratch.request t sp (sp+scratch wide) 0 len ∧
      t.mem=(Scratch.vacant s.mem (sp+scratch wide)).writeLE (sp-8) 8 (newBuf wide) := by
  obtain ⟨h15,ri,ru⟩ := g
  cases wide <;> simp only [top,header,offsetReg,counter,ite_true,Bool.false_eq_true,ite_false] at pc hi hw ri ru
  all_goals
    janus64_run until [0x208a00]
    simp [track,counter,offsetReg,Scratch.request,Method.args,scratch,Scratch.vacant,newBuf,
      setRegF,h15,ri,ru] <;> bv_omega

theorem toSeed (wide : Bool) (s : State) (sp len i ptr seed : Nat)
    (pc : s.rip=BitVec.ofNat 64 (newBuf wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (g : track wide s len i) (lo : 8≤sp) (hi : sp+top wide≤2^47)
    (hw : s.mem.accessible (sp-8) (8+top wide) true) (c : HasCopy s.mem)
    (ad : s.mem.readLE (sp+64) 8=seed) (p : s.mem.readLE (sp+scratch wide+8) 8=ptr)
    (l : s.mem.readLE (sp+scratch wide+16) 8=0) :
    ReachesRet image 0x205990 s fun t =>
      track wide t len i ∧ current wide t ptr 0 ∧ Scratch.memCall t sp ptr seed len ∧
      t.mem=s.mem.writeLE (sp-8) 8 (extend wide) := by
  obtain ⟨h15,ri,ru⟩ := g
  obtain ⟨got,copy⟩ := c
  cases wide <;> simp [top,newBuf,scratch,offsetReg,counter,Nat.add_assoc] at pc hi hw ri ru p l
  all_goals
    janus64_run until [0x205990]
    simp [track,counter,offsetReg,Scratch.memCall,current,ptrReg,lenReg,extend,setRegF,h15,ri,ru] <;> bv_omega

def mark (m : Memory) (d len : Nat) := m.writeLE (d+16) 8 len

theorem needFour (wide : Bool) (s : State) (sp len i ptr : Nat)
    (pc : s.rip=BitVec.ofNat 64 (extend wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (g : track wide s len i) (q : current wide s ptr 0)
    (lo : 8≤sp) (hi : sp+top wide≤2^47) (hw : s.mem.accessible (sp-8) (8+top wide) true)
    (cap : s.mem.readLE (sp+scratch wide) 8=len) (sz : len≤128) :
    ReachesRet image 0x208a00 s fun t =>
      track wide t len i ∧ Scratch.request t sp (sp+scratch wide) len 4 ∧
      t.mem=(mark s.mem (sp+scratch wide) len).writeLE (sp-8) 8 (ready wide) := by
  obtain ⟨h15,ri,ru⟩ := g
  obtain ⟨rp,rz⟩ := q
  cases wide <;> simp [top,extend,scratch,offsetReg,counter,ptrReg,lenReg] at pc hi hw ri ru cap rp rz
  all_goals
    janus64_run until [0x208a00]
    simp [track,counter,offsetReg,Scratch.request,Method.args,scratch,mark,ready,
      setRegF,h15,ri,ru] <;> bv_omega


end Sha.Mgf
end HarnessX86.Process

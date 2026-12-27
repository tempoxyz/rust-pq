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

def empt (wide : Bool) := if wide then 3 else 14

theorem takeRequest (wide : Bool) (s : State) (sp ptr want : Nat)
    (pc : s.rip=BitVec.ofNat 64 (tailPC wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (hp : s.regs (outReg wide)=BitVec.ofNat 64 ptr)
    (hc : wide=true → s.regs 1=BitVec.ofNat 64 want) (l : s.mem.readLE (sp+24) 8=want)
    (lo : 8≤sp) (hi : sp+top wide≤2^47) (hw : s.mem.accessible (sp-8) (8+top wide) true) :
    ReachesRet image 0x208a00 s fun t =>
      t.regs 15=BitVec.ofNat 64 want ∧ t.regs (outReg wide)=BitVec.ofNat 64 ptr ∧
      Scratch.request t sp (sp+digest wide) 0 want ∧
      t.mem=(Scratch.vacant s.mem (sp+digest wide)).writeLE (sp-8) 8 (takeBuf wide) := by
  cases wide <;> simp [top,tailPC,outReg] at pc hi hw hp hc
  all_goals
    janus64_run until [0x208a00]
    simp [outReg,Scratch.request,Method.args,digest,Scratch.vacant,takeBuf,setRegF,hp] <;> bv_omega

theorem takeCall (wide : Bool) (s : State) (sp ptr want a : Nat)
    (pc : s.rip=BitVec.ofNat 64 (takeBuf wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (hp : s.regs (outReg wide)=BitVec.ofNat 64 ptr) (h15 : s.regs 15=BitVec.ofNat 64 want)
    (lo : 8≤sp) (hi : sp+top wide≤2^47) (hw : s.mem.accessible (sp-8) (8+top wide) true)
    (c : HasCopy s.mem) (p : s.mem.readLE (sp+digest wide+8) 8=a)
    (l : s.mem.readLE (sp+digest wide+16) 8=0) :
    ReachesRet image 0x205990 s fun t =>
      t.regs 15=BitVec.ofNat 64 want ∧ t.regs (empt wide)=0#64 ∧ Scratch.memCall t sp a ptr want ∧
      t.mem=s.mem.writeLE (sp-8) 8 (deliver wide) := by
  obtain ⟨got,copy⟩ := c
  cases wide <;> simp [top,takeBuf,outReg,digest,Nat.add_assoc] at pc hi hw hp p l
  all_goals
    janus64_run until [0x205990]
    simp [empt,Scratch.memCall,deliver,setRegF] <;> bv_omega

theorem outPass (g : saved s t) (wide : Bool) : t.regs (outReg wide)=s.regs (outReg wide) := by
  cases wide;exact g.r3;exact g.r14

theorem emptPass (g : saved s t) (wide : Bool) : t.regs (empt wide)=s.regs (empt wide) := by
  cases wide;exact g.r14;exact g.r3

def commit (wide : Bool) (m : Memory) (sp d ptr want : Nat) :=
  let m := m.writeLE (sp+digest wide+16) 8 want
  let m := m.writeLE (d+16) 8 want
  let m := m.writeLE d 8 want
  m.writeLE (d+8) 8 ptr

theorem finish (wide : Bool) (s : State) (sp ptr want d : Nat)
    (pc : s.rip=BitVec.ofNat 64 (deliver wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (hz : s.regs (empt wide)=0#64) (h15 : s.regs 15=BitVec.ofNat 64 want)
    (l : s.mem.readLE (sp+24) 8=want) (dd : s.mem.readLE (sp+destSlot wide) 8=d)
    (d0 : s.mem.readLE (sp+digest wide) 8=want) (d1 : s.mem.readLE (sp+digest wide+8) 8=ptr)
    (hi : sp+top wide≤d) (hw : s.mem.accessible sp (top wide) true) (sz : want≤64)
    (end0 : d+24≤2^47) (wd : s.mem.accessible d 24 true) :
    ReachesRet image (BitVec.ofNat 64 (restore wide)) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.mem=commit wide s.mem sp d ptr want := by
  cases wide <;> simp [top,deliver,restore,empt,destSlot,digest,Nat.add_assoc] at pc hi hw hz dd d0 d1 ⊢
  all_goals
    janus64_run until [0x2085e7,0x212832]
    all_goals first | rfl | (simp [commit,digest] <;> bv_omega)


end Sha.Mgf
end HarnessX86.Process

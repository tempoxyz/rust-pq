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

theorem resize (wide : Bool) (s : State) (sp len i : Nat)
    (pc : s.rip=BitVec.ofNat 64 (hashed wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (g : track wide s len i)
    (lo : 8≤sp) (hi : sp+top wide≤2^47) (hw : s.mem.accessible (sp-8) (8+top wide) true)
    (cap : s.mem.readLE (sp+acc wide) 8=width wide*i) :
    ReachesRet image 0x208a00 s fun t =>
      track wide t len i ∧ Scratch.request t sp (sp+acc wide) (width wide*i) (width wide) ∧
      t.mem=s.mem.writeLE (sp-8) 8 (spaceAt wide) := by
  obtain ⟨h15,ri,ru⟩ := g
  cases wide <;> simp [top,hashed,acc,offsetReg,counter] at pc hi hw ri ru cap
  all_goals
    janus64_run until [0x208a00]
    simp [track,counter,offsetReg,Scratch.request,Method.args,acc,spaceAt,
      setRegF,h15,ri,ru,Stream.width] <;> bv_omega

def storePC (wide : Bool) := if wide then 0x21292d else 0x2087fb
def latchRegs (wide : Bool) (s : State) (len i ptr want : Nat) :=
  s.regs 15=BitVec.ofNat 64 len ∧ s.regs (counter wide)=BitVec.ofNat 64 i ∧
  s.regs (offsetReg wide)=BitVec.ofNat 64 (width wide*(i+1)) ∧
  s.regs (outReg wide)=BitVec.ofNat 64 ptr ∧
  (wide=true → s.regs 1=BitVec.ofNat 64 want)

theorem branch (wide : Bool) (s : State) (sp len i ptr want : Nat)
    (pc : s.rip=BitVec.ofNat 64 (storePC wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (g : latchRegs wide s len i ptr want) (l : s.mem.readLE (sp+24) 8=want)
    (hi : sp+top wide≤2^47) (hw : s.mem.accessible sp (top wide) true)
    (wi : want≤64) (ix : i≤1) :
    ReachesRet image (BitVec.ofNat 64 (if width wide*(i+1)<want then header wide else tailPC wide)) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ track wide t len (i+1) ∧ t.regs (outReg wide)=BitVec.ofNat 64 ptr ∧
      (wide=true → t.regs 1=BitVec.ofNat 64 want) ∧ t.mem=s.mem := by
  obtain ⟨h15,ri,ru,rp,h1⟩ := g
  cases wide <;> simp [top,storePC,offsetReg,counter,outReg,header,tailPC,Stream.width] at pc hi hw ri ru rp h1 ⊢
  all_goals
    janus64_run until [0x208740,0x208869,0x212860,0x212996,0x2088c7,0x2129f4]
    all_goals try bv_omega
    all_goals
      simp [track,counter,offsetReg,Stream.width,setRegF,h15,ru] <;> bv_omega


end Sha.Mgf
end HarnessX86.Process

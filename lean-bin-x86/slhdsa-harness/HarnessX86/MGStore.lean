import HarnessX86.MGResize
import HarnessX86.MGScatter
import HarnessX86.MGHash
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

def store (wide : Bool) (m : Memory) (sp ptr used : Nat) :=
  mark (Scratch.scatter wide m (ptr+used) (sp+digest wide)) (sp+acc wide) (used+width wide)

theorem appendChunk (wide : Bool) (s : State) (sp len i ptr want : Nat)
    (pc : s.rip=BitVec.ofNat 64 (spaceAt wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (g : track wide s len i) (l : s.mem.readLE (sp+24) 8=want)
    (hi : sp+top wide≤2^47) (hw : s.mem.accessible sp (top wide) true)
    (vp : s.mem.readLE (sp+acc wide+8) 8=ptr) (vl : s.mem.readLE (sp+acc wide+16) 8=width wide*i)
    (size : i≤1) (hb : ptr+width wide*i+width wide≤sp)
    (wd : s.mem.accessible (ptr+width wide*i) (width wide) true) :
    ReachesRet image (BitVec.ofNat 64 (storePC wide)) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ latchRegs wide t len i ptr want ∧
      t.mem=store wide s.mem sp ptr (width wide*i) := by
  obtain ⟨h15,ri,ru⟩ := g
  cases wide <;> simp [top,spaceAt,storePC,acc,offsetReg,counter,Stream.width,Nat.add_assoc] at pc hi hw ri ru vp vl hb wd ⊢
  all_goals
    janus64_run until [0x2087fb,0x21292d]
    simp [latchRegs,counter,offsetReg,outReg,store,Scratch.scatter,mark,digest,acc,
      setRegF,h15,ri,Stream.width,Nat.mul_succ,Nat.add_assoc,BitVec.ofNat_add]
    all_goals repeat' first | exact rfl | apply And.intro | bv_omega


end Sha.Mgf
end HarnessX86.Process

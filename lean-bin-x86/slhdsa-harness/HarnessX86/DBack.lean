import HarnessX86.DInit
import HarnessX86.DLead
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
namespace W64
open Spec.SHA512 (Word schedule compress)
variable {v : List Word} {z : Vector} {p : Nat}

theorem back (s : State) (sp d : Nat) (pc : s.rip=0x211961#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (h3 : s.regs 3=BitVec.ofNat 64 d)
    (hi : sp+56≤2^47) (hd : d+64≤2^47)
    (hr : s.mem.accessible sp 56 false) (hw : s.mem.accessible d 64 true)
    (a : cache s sp v) (g : mirrors rd2118c0 s) (cur : inRegs rd2118c0 s z) :
    ReachesRet image 0x2119a5 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.mem=writeState s.mem d (feed v z) := by
  rcases z with ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7⟩ := a
  simp only [inRegs,rd2118c0] at cur
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7⟩ := cur
  have m0 := (g 0 6 (by decide)).trans r1
  have m15 := (g 15 14 (by decide)).trans r5
  janus64_run until [0x2119a5]
  all_goals simp [writeState,feed,BitVec.add_comm,BitVec.toNat_add]
  all_goals simp only [Janus.Amd64.Tactic.writeLE_mod_8]

theorem leave (s t : State) (sp ret : Nat) (pc : t.rip=0x2119a5#64)
    (h4 : t.regs 4=BitVec.ofNat 64 sp) (hs : sp+1392≤2^47)
    (hr : ret<2^47) (hw : t.mem.accessible (sp+1336) 56 true)
    (h : slots s t.mem (sp+1336) pushes) (ra : t.mem.readLE (sp+1384) 8=ret) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 (sp+1392) ∧ saved s u ∧ u.mem=t.mem := by
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [Nat.add_assoc] at g3 g12 g13 g14 g15 g5
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega

end W64

end Sha
end HarnessX86.Process

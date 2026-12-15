import HarnessX86.MGGenerate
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

def pushes := [3,12,13,14,15,5]
def lowSize (wide : Bool) := if wide then 136 else 408
def frame (wide : Bool) := lowSize wide+56
def effect (wide : Bool) (sp d origin : Nat) :=
  [(sp-1816,sp+lowSize wide+48),(d,d+24),(Arena.base+origin,cursor+8)]

def first32 (m : Memory) (sp seed : Nat) :=
  (Scratch.vacant m (sp+80)).writeLE (sp+64) 8 seed
def first64 (s : State) (sp seed d want : Nat) :=
  let m := Scratch.vacant (spill s (sp+136) pushes) (sp+32)
  let m := m.writeLE (sp+64) 8 seed
  let m := m.writeLE (sp+56) 8 d
  m.writeLE (sp+24) 8 want

theorem begin32 (s : State) (sp seed want : Nat)
    (pc : s.rip=0x208584#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (h12 : s.regs 12=BitVec.ofNat 64 seed) (h15 : s.regs 15=32#64)
    (l : s.mem.readLE (sp+24) 8=want) (wp : 8≤want) (wh : want≤64)
    (hi : sp+144≤2^47) (hw : s.mem.accessible sp 144 true) :
    ReachesRet image 0x208740 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ track false t 64 0 ∧ t.mem=first32 s.mem sp seed := by
  janus64_run until [0x208740,0x2085ab]
  all_goals first | (simp [track,counter,offsetReg,setRegF,first32,Scratch.vacant] <;> rfl) | bv_omega

theorem begin64 (s : State) (sp seed len d want : Nat)
    (pc : s.rip=0x2127d0#64) (h4 : s.regs 4=BitVec.ofNat 64 (sp+184))
    (h7 : s.regs 7=BitVec.ofNat 64 d) (h6 : s.regs 6=BitVec.ofNat 64 seed)
    (h2 : s.regs 2=BitVec.ofNat 64 len) (h1 : s.regs 1=BitVec.ofNat 64 want)
    (wp : 8≤want) (wh : want≤64) (hi : sp+192≤2^47) (hw : s.mem.accessible sp 192 true) :
    ReachesRet image 0x212860 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ track true t len 0 ∧ t.mem=first64 s sp seed d want := by
  janus64_run until [0x212860,0x212801]
  all_goals first | bv_omega | (simp [track,counter,offsetReg,setRegF];exact ⟨by bv_omega,rfl⟩)

theorem restoreFrame (wide : Bool) (s t : State) (sp ret : Nat)
    (pc : t.rip=BitVec.ofNat 64 (restore wide)) (h4 : t.regs 4=BitVec.ofNat 64 sp)
    (hs : sp+frame wide≤2^47) (hr : ret<2^47) (hw : t.mem.accessible (sp+lowSize wide) 56 true)
    (h : slots s t.mem (sp+lowSize wide) pushes)
    (ra : t.mem.readLE (sp+lowSize wide+48) 8=ret) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 (sp+frame wide) ∧ saved s u ∧ u.mem=t.mem := by
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  cases wide <;> simp [Nat.add_assoc,restore,frame,lowSize] at pc g3 g12 g13 g14 g15 g5 ra hw hs ⊢
  all_goals
    janus64_run
    all_goals simp [saved,setRegF] <;> bv_omega


end Sha.Mgf
end HarnessX86.Process

import HarnessX86.FillBody
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace ZeroFill
open Memops

def bulkInv (s : State) (d n : Nat) (i : Nat) (t : State) : Prop :=
  t.regs 0 = BitVec.ofNat 64 d ∧ t.regs 6 = 0 ∧
  t.regs 2 = BitVec.ofNat 64 n ∧ t.regs 1 = s.regs 1 ∧ t.regs 7 = BitVec.ofNat 64 i ∧
  t.regs 4 = s.regs 4 ∧ saved s t ∧ t.mem = s.mem.writeLE d i 0

theorem bulk (s : State) (d n : Nat) (k : Nat) (len : 8*(k+1) = n)
    (hd : d+n ≤ 2^47)
    (hw : s.mem.accessible d n true)
    (pc : s.rip = 0x205a30#64) (h0 : s.regs 0 = BitVec.ofNat 64 d)
    (h6 : s.regs 6 = 0) (h7 : s.regs 7 = 0) (h2 : s.regs 2 = BitVec.ofNat 64 n) :
    ReachesRet image 0x205a60 s (bulkInv s d n n) := by
  refine counted _ _ _ 8 n (by decide) (bulkInv s d n) more bulkDone ?_ ?_ k s 0 (by omega) pc ?_
  · intro i u t h r m
    simpa only [bulkInv,saved,r,m] using h
  · intro i u hi pu h
    obtain ⟨u0,u6,u2,u1,u7,u4,us,mu⟩ := h
    refine (block u pu d n i u0 u6 u7 u2 hi hd (by rw [mu];exact hw)).mono ?_
    rintro t ⟨t0,t1,t2,t6,t7,t4,ts,z,m⟩
    refine ⟨z,t0.trans u0,t6.trans u6,t2.trans u2,t1.trans u1,t7,t4.trans u4,us.trans ts,?_⟩
    rw [m,mu,joinZero]
  · exact ⟨h0,h6,h2,rfl,h7,rfl,by simp [saved],(writeLE_zero ..).symm⟩

def byteInv (s : State) (d n : Nat) (i : Nat) (t : State) : Prop :=
  t.regs 0 = s.regs 0 ∧ t.regs 6 = 0 ∧
  t.regs 1 = BitVec.ofNat 64 n ∧ t.regs 2 = BitVec.ofNat 64 i ∧ t.regs 7 = BitVec.ofNat 64 d ∧
  t.regs 4 = s.regs 4 ∧ saved s t ∧ t.mem = s.mem.writeLE d i 0

theorem bytes (s : State) (d n : Nat) (hn : 0 < n)
    (hd : d+n ≤ 2^47)
    (hw : s.mem.accessible d n true)
    (pc : s.rip = 0x205a70#64) (h7 : s.regs 7 = BitVec.ofNat 64 d)
    (h6 : s.regs 6 = 0) (h2 : s.regs 2 = 0) (h1 : s.regs 1 = BitVec.ofNat 64 n) :
    ReachesRet image 0x205a7c s (byteInv s d n n) := by
  refine counted _ _ _ 1 n (by decide) (byteInv s d n) byteMore byteDone ?_ ?_ (n-1) s 0 (by omega) pc ?_
  · intro i u t h r m
    simpa only [byteInv,saved,r,m] using h
  · intro i u hi pu h
    obtain ⟨u0,u6,u1,u2,u7,u4,us,mu⟩ := h
    refine (byte u pu d n i u7 u6 u2 u1 hi hd (by rw [mu];exact hw)).mono ?_
    rintro t ⟨t0,t1,t2,t6,t7,t4,ts,z,m⟩
    refine ⟨z,t0.trans u0,t6.trans u6,t1.trans u1,t2,t7.trans u7,t4.trans u4,us.trans ts,?_⟩
    rw [m,mu,joinZero]
  · exact ⟨rfl,h6,h1,h2,h7,rfl,by simp [saved],(writeLE_zero ..).symm⟩

end ZeroFill
end HarnessX86.Process

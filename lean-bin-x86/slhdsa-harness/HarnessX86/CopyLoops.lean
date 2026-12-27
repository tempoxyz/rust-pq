import HarnessX86.Memops
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Memops

theorem copyZero (m : Memory) (d a : Nat) : copyMem m d a 0 = m := by
  exact mem_ext rfl (fun x => ite_eq_right (by omega))

def bulkInv (s : State) (d a n : Nat) (i : Nat) (t : State) : Prop :=
  t.regs 0 = BitVec.ofNat 64 d ∧ t.regs 6 = BitVec.ofNat 64 a ∧
  t.regs 2 = BitVec.ofNat 64 n ∧ t.regs 1 = s.regs 1 ∧ t.regs 7 = BitVec.ofNat 64 i ∧
  t.regs 4 = s.regs 4 ∧ saved s t ∧ t.mem = copyMem s.mem d a i

theorem bulk (s : State) (d a n : Nat) (k : Nat) (len : 4*(k+1) = n)
    (hd : d+n ≤ 2^47) (ha : a+n ≤ 2^47) (hne : d+n ≤ a ∨ a+n ≤ d)
    (hw : s.mem.accessible d n true) (hr : s.mem.accessible a n false)
    (pc : s.rip = 0x2059b0#64) (h0 : s.regs 0 = BitVec.ofNat 64 d)
    (h6 : s.regs 6 = BitVec.ofNat 64 a) (h7 : s.regs 7 = 0) (h2 : s.regs 2 = BitVec.ofNat 64 n) :
    ReachesRet image 0x2059e3 s (bulkInv s d a n n) := by
  refine counted _ _ _ 4 n (by decide) (bulkInv s d a n) cagain bulkDone ?_ ?_ k s 0 (by omega) pc ?_
  · intro i u t h r m
    simpa only [bulkInv,saved,r,m] using h
  · intro i u hi pu h
    obtain ⟨u0,u6,u2,u1,u7,u4,us,mu⟩ := h
    refine (copy4 u pu d a n i u0 u6 u7 u2 hi hd ha hne (by rw [mu];exact hw) (by rw [mu];exact hr)).mono ?_
    rintro t ⟨t0,t1,t2,t6,t7,t4,ts,z,m⟩
    refine ⟨z,t0.trans u0,t6.trans u6,t2.trans u2,t1.trans u1,t7,t4.trans u4,us.trans ts,?_⟩
    rw [m,mu,copyMore _ _ _ _ _ (by omega)]
  · exact ⟨h0,h6,h2,rfl,h7,rfl,by simp [saved],(copyZero ..).symm⟩

def byteInv (s : State) (d a n : Nat) (i : Nat) (t : State) : Prop :=
  t.regs 0 = s.regs 0 ∧ t.regs 6 = BitVec.ofNat 64 a ∧
  t.regs 1 = BitVec.ofNat 64 n ∧ t.regs 2 = BitVec.ofNat 64 i ∧ t.regs 7 = BitVec.ofNat 64 d ∧
  t.regs 4 = s.regs 4 ∧ saved s t ∧ t.mem = copyMem s.mem d a i

theorem bytes (s : State) (d a n : Nat) (hn : 0 < n)
    (hd : d+n ≤ 2^47) (ha : a+n ≤ 2^47) (hne : d+n ≤ a ∨ a+n ≤ d)
    (hw : s.mem.accessible d n true) (hr : s.mem.accessible a n false)
    (pc : s.rip = 0x2059f0#64) (h7 : s.regs 7 = BitVec.ofNat 64 d)
    (h6 : s.regs 6 = BitVec.ofNat 64 a) (h2 : s.regs 2 = 0) (h1 : s.regs 1 = BitVec.ofNat 64 n) :
    ReachesRet image 0x205a01 s (byteInv s d a n n) := by
  refine counted _ _ _ 1 n (by decide) (byteInv s d a n) byteMore byteDone ?_ ?_ (n-1) s 0 (by omega) pc ?_
  · intro i u t h r m
    simpa only [byteInv,saved,r,m] using h
  · intro i u hi pu h
    obtain ⟨u0,u6,u1,u2,u7,u4,us,mu⟩ := h
    refine (byte u pu d a n i u7 u6 u2 u1 hi hd ha (by rw [mu];exact hw) (by rw [mu];exact hr)).mono ?_
    rintro t ⟨t0,t1,t2,t6,t7,t4,ts,z,m⟩
    refine ⟨z,t0.trans u0,t6.trans u6,t1.trans u1,t2,t7.trans u7,t4.trans u4,us.trans ts,?_⟩
    rw [m,mu,copyMore _ _ _ _ _ (by omega)]
  · exact ⟨rfl,h6,h1,h2,h7,rfl,by simp [saved],(copyZero ..).symm⟩

end Memops
end HarnessX86.Process

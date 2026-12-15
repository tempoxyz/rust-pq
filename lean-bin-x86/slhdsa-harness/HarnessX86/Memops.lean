import HarnessX86.Copy
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Memops

theorem alignDown (x m k : Nat) (h : x < 2^64) (d : m >>> k = 2^(64-k)-1)
    (c : m &&& (2^k-1) = 0) (hk : k ≤ 64) :
    x &&& m = 2^k * (x/2^k) := by
  have l : (x &&& m) % 2^k = 0 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod,Nat.and_assoc,c,Nat.and_zero]
  have u : (x &&& m) / 2^k = x/2^k := by
    rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,d,
      Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add,Nat.sub_add_cancel hk]
    exact h
  have z := Nat.div_add_mod (x &&& m) (2^k)
  rw [u,l,Nat.add_zero] at z; exact z.symm

theorem mask4 (x : Nat) (h : x < 2^64) :
    x &&& 18446744073709551612 = 4 * (x/4) :=
  alignDown x _ 2 h (by decide) (by decide) (by decide)

theorem mask8 (x : Nat) (h : x < 2^64) :
    x &&& 18446744073709551608 = 8 * (x/8) :=
  alignDown x _ 3 h (by decide) (by decide) (by decide)

theorem rem4 (x : Nat) : x &&& 3 = x%4 := Nat.and_two_pow_sub_one_eq_mod x 2

theorem large (s : State) (pc : s.rip = 0x205990#64) (n : Nat)
    (hn : s.regs 2 = BitVec.ofNat 64 n) (lo : 4 ≤ n) (hi : n < 2^64) :
    ReachesRet image 0x2059b0 s fun t =>
      t.regs 0 = s.regs 7 ∧ t.regs 1 = BitVec.ofNat 64 (n%4) ∧
      t.regs 2 = BitVec.ofNat 64 (4 * (n/4)) ∧ t.regs 6 = s.regs 6 ∧
      t.regs 7 = 0 ∧ t.regs 4 = s.regs 4 ∧ saved s t ∧ t.mem = s.mem := by
  janus64_run until [0x2059b0,0x205a01,0x2059e8]
  all_goals first | bv_omega | simp [saved,setRegF]
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
      Nat.reducePow,Nat.reduceMod,rem4]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,mask4 _ hi]
    omega

theorem small (s : State) (pc : s.rip = 0x205990#64) (n : Nat)
    (hn : s.regs 2 = BitVec.ofNat 64 n) (lo : 0 < n) (hi : n < 4) :
    ReachesRet image 0x2059e8 s fun t =>
      t.regs 0 = s.regs 7 ∧ t.regs 1 = BitVec.ofNat 64 n ∧
      t.regs 6 = s.regs 6 ∧ t.regs 7 = 0 ∧ t.regs 4 = s.regs 4 ∧ saved s t ∧ t.mem = s.mem := by
  janus64_run until [0x2059b0,0x205a01,0x2059e8]
  all_goals first | bv_omega | simp [saved,setRegF]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
    Nat.reducePow,Nat.reduceMod,rem4]
  omega

theorem empty (s : State) (pc : s.rip = 0x205990#64) (hn : s.regs 2 = 0) :
    ReachesRet image 0x205a01 s fun t =>
      t.regs 0 = s.regs 7 ∧ t.regs 4 = s.regs 4 ∧ saved s t ∧ t.mem = s.mem := by
  janus64_run until [0x205a01]
  simp [saved,setRegF]

theorem bulkDone (s : State) (pc : s.rip = 0x2059e1#64) (h : s.flags.zf = some true) :
    ReachesRet image 0x2059e3 s fun t => t.regs = s.regs ∧ t.mem = s.mem := by
  janus64_run [h] until [0x2059e3]

theorem trail (s : State) (pc : s.rip = 0x2059e3#64) (n : Nat)
    (hc : s.regs 1 = BitVec.ofNat 64 n) (hn : 0 < n) (hi : n < 4) :
    ReachesRet image 0x2059e8 s fun t => t.regs = s.regs ∧ t.mem = s.mem := by
  janus64_run until [0x2059e8,0x205a01]
  all_goals bv_omega

theorem trailDone (s : State) (pc : s.rip = 0x2059e3#64) (hc : s.regs 1 = 0) :
    ReachesRet image 0x205a01 s fun t => t.regs = s.regs ∧ t.mem = s.mem := by
  janus64_run until [0x205a01]

theorem trailStart (s : State) (pc : s.rip = 0x2059e8#64) (d a i : Nat)
    (h0 : s.regs 0 = BitVec.ofNat 64 d) (h6 : s.regs 6 = BitVec.ofNat 64 a)
    (h7 : s.regs 7 = BitVec.ofNat 64 i) :
    ReachesRet image 0x2059f0 s fun t =>
      t.regs 0 = s.regs 0 ∧ t.regs 1 = s.regs 1 ∧ t.regs 2 = 0 ∧
      t.regs 6 = BitVec.ofNat 64 (a+i) ∧ t.regs 7 = BitVec.ofNat 64 (d+i) ∧
      t.regs 4 = s.regs 4 ∧ saved s t ∧ t.mem = s.mem := by
  janus64_run until [0x2059f0]
  simp [saved,setRegF] <;> bv_omega

/-- A counted machine loop, including the conditional branch on the last pass.
The invariant includes the exact memory transformer and saved registers. -/
theorem counted (body test donePC : W64) (k n : Nat) (hk : 0 < k) (inv : Nat → State → Prop)
    (go : ∀ s : State, s.rip = test → s.flags.zf = some false →
      ReachesRet image body s fun t => t.regs = s.regs ∧ t.mem = s.mem)
    (stop : ∀ s : State, s.rip = test → s.flags.zf = some true →
      ReachesRet image donePC s fun t => t.regs = s.regs ∧ t.mem = s.mem)
    (congr : ∀ (i : Nat) (s t : State), inv i s → t.regs = s.regs → t.mem = s.mem → inv i t)
    (one : ∀ (i : Nat) (s : State), i+k ≤ n → s.rip = body → inv i s →
      ReachesRet image test s fun t => t.flags.zf = some (decide (i+k=n)) ∧ inv (i+k) t)
    (j : Nat) (s : State) (i : Nat) (len : i + k*(j+1) = n)
    (pc : s.rip = body) (init : inv i s) :
    ReachesRet image donePC s (inv n) := by
  induction j generalizing s i with
  | zero =>
    rw [Nat.mul_one] at len
    refine chain (one i s (by omega) pc init) ?_
    rintro t tp ⟨z,ht⟩
    rw [len] at z ht
    exact (stop t tp (by simpa using z)).mono fun u hu => congr n t u ht hu.1 hu.2
  | succ j ih =>
    rw [Nat.mul_succ k (j+1)] at len
    have pos : 0 < k*(j+1) := Nat.mul_pos hk (Nat.succ_pos j)
    refine chain (one i s (by omega) pc init) ?_
    rintro t tp ⟨z,ht⟩
    refine chain (go t tp (by rw [z,decide_eq_false (by omega : i+k ≠ n)])) ?_
    rintro u up ⟨r,m⟩
    exact ih u (i+k) (by omega) up (congr _ t u ht r m)

theorem byte (s : State) (pc : s.rip = 0x2059f0#64) (d a n i : Nat)
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (h6 : s.regs 6 = BitVec.ofNat 64 a)
    (h2 : s.regs 2 = BitVec.ofNat 64 i) (h1 : s.regs 1 = BitVec.ofNat 64 n)
    (hi : i+1 ≤ n) (hd : d+n ≤ 2^47) (ha : a+n ≤ 2^47)
    (hw : s.mem.accessible d n true) (hr : s.mem.accessible a n false) :
    ReachesRet image 0x2059ff s fun t =>
      t.regs 0 = s.regs 0 ∧ t.regs 1 = s.regs 1 ∧ t.regs 2 = BitVec.ofNat 64 (i+1) ∧
      t.regs 6 = s.regs 6 ∧ t.regs 7 = s.regs 7 ∧ t.regs 4 = s.regs 4 ∧ saved s t ∧
      t.flags.zf = some (decide (i+1=n)) ∧ t.mem = copyMem s.mem (d+i) (a+i) 1 := by
  janus64_run until [0x2059ff]
  refine ⟨by simp [saved,setRegF],?_,?_⟩
  · simp;omega
  · refine mem_ext rfl ?_
    intro x
    simp only [writeLE,readLE_one,copyMem]
    split
    · rw [show x=d+i by omega]
      simp
    · rfl

theorem byteMore (s : State) (pc : s.rip = 0x2059ff#64) (h : s.flags.zf = some false) :
    ReachesRet image 0x2059f0 s fun t => t.regs = s.regs ∧ t.mem = s.mem := by
  janus64_run [h] until [0x2059f0]

theorem byteDone (s : State) (pc : s.rip = 0x2059ff#64) (h : s.flags.zf = some true) :
    ReachesRet image 0x205a01 s fun t => t.regs = s.regs ∧ t.mem = s.mem := by
  janus64_run [h] until [0x205a01]

end Memops
end HarnessX86.Process

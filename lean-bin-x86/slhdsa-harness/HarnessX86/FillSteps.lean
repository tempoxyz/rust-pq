import HarnessX86.Memops
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace ZeroFill
open Memops

theorem rem8 (x : Nat) : x &&& 7 = x%8 := Nat.and_two_pow_sub_one_eq_mod x 3

theorem large (s : State) (pc : s.rip = 0x205a10#64) (n : Nat)
    (hn : s.regs 2 = BitVec.ofNat 64 n) (lo : 8 ≤ n) (hi : n < 2^64) :
    ReachesRet image 0x205a30 s fun t =>
      t.regs 0 = s.regs 7 ∧ t.regs 1 = BitVec.ofNat 64 (n%8) ∧
      t.regs 2 = BitVec.ofNat 64 (8 * (n/8)) ∧ t.regs 6 = s.regs 6 ∧
      t.regs 7 = 0 ∧ t.regs 4 = s.regs 4 ∧ saved s t ∧ t.mem = s.mem := by
  janus64_run until [0x205a30,0x205a7c,0x205a65]
  all_goals first | bv_omega | simp [saved,setRegF]
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
      Nat.reducePow,Nat.reduceMod,rem8]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,mask8 _ hi]
    omega

theorem small (s : State) (pc : s.rip = 0x205a10#64) (n : Nat)
    (hn : s.regs 2 = BitVec.ofNat 64 n) (lo : 0 < n) (hi : n < 8) :
    ReachesRet image 0x205a65 s fun t =>
      t.regs 0 = s.regs 7 ∧ t.regs 1 = BitVec.ofNat 64 n ∧
      t.regs 6 = s.regs 6 ∧ t.regs 7 = 0 ∧ t.regs 4 = s.regs 4 ∧ saved s t ∧ t.mem = s.mem := by
  janus64_run until [0x205a30,0x205a7c,0x205a65]
  all_goals first | bv_omega | simp [saved,setRegF]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
    Nat.reducePow,Nat.reduceMod,rem8]
  omega

theorem empty (s : State) (pc : s.rip = 0x205a10#64) (hn : s.regs 2 = 0) :
    ReachesRet image 0x205a7c s fun t =>
      t.regs 0 = s.regs 7 ∧ t.regs 4 = s.regs 4 ∧ saved s t ∧ t.mem = s.mem := by
  janus64_run until [0x205a7c]
  simp [saved,setRegF]

theorem bulkDone (s : State) (pc : s.rip = 0x205a5e#64) (h : s.flags.zf = some true) :
    ReachesRet image 0x205a60 s fun t => t.regs = s.regs ∧ t.mem = s.mem := by
  janus64_run [h] until [0x205a60]

theorem trail (s : State) (pc : s.rip = 0x205a60#64) (n : Nat)
    (hc : s.regs 1 = BitVec.ofNat 64 n) (hn : 0 < n) (hi : n < 8) :
    ReachesRet image 0x205a65 s fun t => t.regs = s.regs ∧ t.mem = s.mem := by
  janus64_run until [0x205a65,0x205a7c]
  all_goals bv_omega

theorem trailDone (s : State) (pc : s.rip = 0x205a60#64) (hc : s.regs 1 = 0) :
    ReachesRet image 0x205a7c s fun t => t.regs = s.regs ∧ t.mem = s.mem := by
  janus64_run until [0x205a7c]

theorem trailStart (s : State) (pc : s.rip = 0x205a65#64) (d i : Nat)
    (h0 : s.regs 0 = BitVec.ofNat 64 d)
    (h7 : s.regs 7 = BitVec.ofNat 64 i) :
    ReachesRet image 0x205a70 s fun t =>
      t.regs 0 = s.regs 0 ∧ t.regs 1 = s.regs 1 ∧ t.regs 2 = 0 ∧
      t.regs 6 = s.regs 6 ∧ t.regs 7 = BitVec.ofNat 64 (d+i) ∧
      t.regs 4 = s.regs 4 ∧ saved s t ∧ t.mem = s.mem := by
  janus64_run until [0x205a70]
  simp [saved,setRegF] <;> bv_omega

theorem more (s : State) (pc : s.rip = 0x205a5e#64) (h : s.flags.zf = some false) :
    ReachesRet image 0x205a30 s fun t => t.regs = s.regs ∧ t.mem = s.mem := by
  janus64_run [h] until [0x205a30]

theorem byteMore (s : State) (pc : s.rip = 0x205a7a#64) (h : s.flags.zf = some false) :
    ReachesRet image 0x205a70 s fun t => t.regs = s.regs ∧ t.mem = s.mem := by
  janus64_run [h] until [0x205a70]

theorem byteDone (s : State) (pc : s.rip = 0x205a7a#64) (h : s.flags.zf = some true) :
    ReachesRet image 0x205a7c s fun t => t.regs = s.regs ∧ t.mem = s.mem := by
  janus64_run [h] until [0x205a7c]

theorem fillRet (s : State) (pc : s.rip = 0x205a7c#64)
    (hu : s.mem.readLE (s.regs 4).toNat 8 < 2 ^ 47)
    (ha : s.mem.accessible (s.regs 4).toNat 8 false) :
    ReachesRet image (retAddrOf s) s fun t =>
      t.regs 0 = s.regs 0 ∧ t.regs 4 = s.regs 4 + 8 ∧ saved s t ∧ t.mem = s.mem := by
  janus64_run
  simp [saved, setRegF]

end ZeroFill
end HarnessX86.Process

import HarnessX86.RLeaf
import HarnessX86.Auth
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}
variable {ptr : Nat} {ds : List Nat} {pk sig msg : Bytes}

def R.buffer (r : R) := if r.n = 32 then r.aa else r.bb
def R.node (r : R) := if r.n = 32 then r.bb else r.aa
def sibling (r : R) (z : Args) (i : Nat) := z.sig+r.count*r.n+i*r.n

def regs (r : R) (z : Args) (s : State) (i : Nat) :=
  if r.n=24 then
    s.regs 3 = BitVec.ofNat 64 (i+1) ∧ s.regs 12 = BitVec.ofNat 64 z.seed ∧
    s.regs 13 = BitVec.ofNat 64 (z.sp+16) ∧ s.regs 14 = BitVec.ofNat 64 (i*24) ∧
    s.regs 15 = BitVec.ofNat 64 (z.hp*24)
  else
    s.regs 3 = BitVec.ofNat 64 z.hp ∧ s.regs 12 = BitVec.ofNat 64 z.hp ∧
    s.regs 13 = BitVec.ofNat 64 i ∧ s.regs 14 = BitVec.ofNat 64 (sibling r z i) ∧
    s.regs 15 = BitVec.ofNat 64 z.seed

def walk (r : R) (z : Args) (s : State) (i j : Nat) :=
  s.regs 4 = BitVec.ofNat 64 z.sp ∧ regs r z s i ∧
  s.regs (if r.n=24 then 1 else 0) = BitVec.ofNat 64 j

def cache (r : R) (m : Memory) (z : Args) :=
  if r.n=24 then m.writeLE (z.sp+48) 8 (z.sig+1224) else m

def Ascend (r : R) : Prop :=
  ∀ (s : State) (z : Args), s.rip = BitVec.ofNat 64 r.path → After r z s → StableSlots r z s.mem →
    0 < z.hp → z.hp ≤ 9 → z.kp < 2^32 → z.sig+r.sigLen z.hp ≤ 2^47 →
    z.sp+r.frame ≤ 2^47 → s.mem.accessible z.sp r.frame true →
    ReachesRet image (BitVec.ofNat 64 r.climb) s fun t =>
      walk r z t 0 z.kp ∧ t.mem = cache r s.mem z

theorem scale24 (x : Nat) (h : x ≤ 9) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x) <<< 3 + BitVec.setWidth 64 (BitVec.ofNat 32 x) <<< 4 =
      BitVec.ofNat 64 (x*24) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (show x<4294967296 by omega)]
  all_goals congr 1 <;> omega

macro "r_ascend " v:term " to " addr:num last:num : tactic => `(tactic| (
  rintro s z pc ⟨r4,hk,hs⟩ ⟨⟨_,ht,hl,hp⟩,_,idx⟩ pos hh kp top hi hw
  simp [$v:term,R.frame,R.sigLen,R.count] at hk hs ht hl hp idx top hi hw
  janus64_run until [$addr,$last]
  all_goals try exact False.elim ((show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 z.hp)) ≠ 0#32 by bv_omega) (by assumption))
  all_goals simp [walk,regs,sibling,R.count,cache,$v:term,setRegF,hk,hs]
  all_goals repeat' apply And.intro
  all_goals first | assumption | exact scale24 _ hh | bv_omega | (split <;> bv_omega) | (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth,Nat.shiftLeft_eq] <;> omega)))
theorem ascend16 : Ascend v16 := by r_ascend v16 to 0x21c132 0x21c195
theorem ascend24 : Ascend v24 := by r_ascend v24 to 0x21f962 0x21f9dd
theorem ascend32 : Ascend v32 := by r_ascend v32 to 0x223212 0x223286

end Recovery
end HarnessX86.Process

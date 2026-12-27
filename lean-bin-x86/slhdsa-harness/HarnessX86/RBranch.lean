import HarnessX86.RLevel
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

theorem parityNat (x : Nat) : x &&& 1 = x%2 := Nat.and_two_pow_sub_one_eq_mod x 1

theorem testEven (j : Nat) : (BitVec.setWidth 8 (BitVec.ofNat 64 j) &&& 1#8 = 0#8) ↔ j%2=0 := by
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,parityNat]
  omega

theorem testEven' (j : Nat) :
    (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 j))) &&& 1#8 = 0#8) ↔ j%2=0 := by
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,parityNat]
  omega

theorem half (j : Nat) (b : j < 2^32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 j) >>> 1 = BitVec.ofNat 64 (j/2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  omega

macro "r_child " v:term " to " dst:num bad:num : tactic => `(tactic| (
  rintro s z i j pc ⟨h4,reg,hj⟩ ⟨ht,hl⟩ len loc hi hh jb ly tr sh lo up hw
  simp [regs,$v:term,R.frame,R.sigLen,R.count,sibling,Nat.add_assoc] at reg hj ht hl len loc sh up hw
  obtain ⟨h3,h12,h13,h14,h15⟩ := reg
  janus64_run until [$dst,$bad]
  all_goals try refine ReachesRet.done rfl ?_
  all_goals simp [pending,regs,R.node,R.buffer,R.count,sibling,$v:term,nodeM,setRegF,h3,h12,h13,h14,h15]
  all_goals
    rename_i parity
    simp only [testEven,testEven'] at parity
    simp only [paired,parity,ite_true,ite_false,half j jb,Nat.shiftRight_eq_div_pow,Nat.add_assoc,
      Nat.mod_eq_of_lt (show j < 4294967296 from jb), Nat.mod_eq_of_lt (show j/2 < 4294967296 by omega),
      Nat.mod_eq_of_lt (show z.layer < 4294967296 from ly),Nat.mod_eq_of_lt (show i+1 < 4294967296 by omega),
      Nat.reducePow,Nat.reduceAdd, true_and,and_true]
    repeat' apply And.intro
    all_goals first | rfl | bv_omega))

theorem child16 : Child v16 := by r_child v16 to 0x21c3e0 0x21c1ec
theorem child24 : Child v24 := by r_child v24 to 0x21fc00 0x21fa05
theorem child32 : Child v32 := by r_child v32 to 0x2234b0 0x2232ae

end Recovery
end HarnessX86.Process

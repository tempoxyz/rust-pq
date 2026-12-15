import HarnessX86.DSchedule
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

theorem step206030 : W32.Step sch206030 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch206030] at pc ix pa ⊢
  janus64_run until [0x206084,0x206030]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 4 + 544 = a + 4 * i by omega,
          show sp + i * 4 + 484 = a + 4 * (i-15) by omega,
          show sp + i * 4 + 536 = a + 4 * (i-2) by omega,
          show sp + i * 4 + 480 = a + 4 * (i-16) by omega,
          show sp + i * 4 + 516 = a + 4 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W32.rol14,W32.rol25,W32.rol13,W32.rol15,W32.mix,Spec.SHA256.ssig1,Spec.SHA256.ssig0,BitVec.toNat_add,Nat.reducePow]
      simp only [Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

theorem step207570 : W32.Step sch207570 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch207570] at pc ix pa ⊢
  janus64_run until [0x2075c4,0x207570]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 4 + 544 = a + 4 * i by omega,
          show sp + i * 4 + 484 = a + 4 * (i-15) by omega,
          show sp + i * 4 + 536 = a + 4 * (i-2) by omega,
          show sp + i * 4 + 480 = a + 4 * (i-16) by omega,
          show sp + i * 4 + 516 = a + 4 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W32.rol14,W32.rol25,W32.rol13,W32.rol15,W32.mix,Spec.SHA256.ssig1,Spec.SHA256.ssig0,BitVec.toNat_add,Nat.reducePow]
      simp only [Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

theorem step207ac0 : W32.Step sch207ac0 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch207ac0] at pc ix pa ⊢
  janus64_run until [0x207b14,0x207ac0]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 4 + 432 = a + 4 * i by omega,
          show sp + i * 4 + 372 = a + 4 * (i-15) by omega,
          show sp + i * 4 + 424 = a + 4 * (i-2) by omega,
          show sp + i * 4 + 368 = a + 4 * (i-16) by omega,
          show sp + i * 4 + 404 = a + 4 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W32.rol14,W32.rol25,W32.rol13,W32.rol15,W32.mix,Spec.SHA256.ssig1,Spec.SHA256.ssig0,BitVec.toNat_add,Nat.reducePow]
      simp only [Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

theorem step207de0 : W32.Step sch207de0 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch207de0] at pc ix pa ⊢
  janus64_run until [0x207e34,0x207de0]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 4 + 688 = a + 4 * i by omega,
          show sp + i * 4 + 628 = a + 4 * (i-15) by omega,
          show sp + i * 4 + 680 = a + 4 * (i-2) by omega,
          show sp + i * 4 + 624 = a + 4 * (i-16) by omega,
          show sp + i * 4 + 660 = a + 4 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W32.rol14,W32.rol25,W32.rol13,W32.rol15,W32.mix,Spec.SHA256.ssig1,Spec.SHA256.ssig0,BitVec.toNat_add,Nat.reducePow]
      simp only [Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

end Sha
end HarnessX86.Process

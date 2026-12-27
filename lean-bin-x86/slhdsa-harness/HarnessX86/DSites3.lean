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

theorem step2083c0 : W32.Step sch2083c0 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch2083c0] at pc ix pa ⊢
  janus64_run until [0x208405,0x2083c0]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 4 + 112 = a + 4 * i by omega,
          show sp + i * 4 + 52 = a + 4 * (i-15) by omega,
          show sp + i * 4 + 104 = a + 4 * (i-2) by omega,
          show sp + i * 4 + 48 = a + 4 * (i-16) by omega,
          show sp + i * 4 + 84 = a + 4 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W32.rol14,W32.rol25,W32.rol13,W32.rol15,W32.mix,Spec.SHA256.ssig1,Spec.SHA256.ssig0,BitVec.toNat_add,Nat.reducePow]
      simp only [Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

theorem step20a750 : W32.Step sch20a750 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch20a750] at pc ix pa ⊢
  janus64_run until [0x20a79b,0x20a750]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 4 + 144 = a + 4 * i by omega,
          show sp + i * 4 + 84 = a + 4 * (i-15) by omega,
          show sp + i * 4 + 136 = a + 4 * (i-2) by omega,
          show sp + i * 4 + 80 = a + 4 * (i-16) by omega,
          show sp + i * 4 + 116 = a + 4 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W32.rol14,W32.rol25,W32.rol13,W32.rol15,W32.mix,Spec.SHA256.ssig1,Spec.SHA256.ssig0,BitVec.toNat_add,Nat.reducePow]
      simp only [Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

theorem step20dc70 : W32.Step sch20dc70 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch20dc70] at pc ix pa ⊢
  janus64_run until [0x20dccc,0x20dc70]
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

theorem step210b30 : W32.Step sch210b30 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch210b30] at pc ix pa ⊢
  janus64_run until [0x210b78,0x210b30]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 4 + 128 = a + 4 * i by omega,
          show sp + i * 4 + 68 = a + 4 * (i-15) by omega,
          show sp + i * 4 + 120 = a + 4 * (i-2) by omega,
          show sp + i * 4 + 64 = a + 4 * (i-16) by omega,
          show sp + i * 4 + 100 = a + 4 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W32.rol14,W32.rol25,W32.rol13,W32.rol15,W32.mix,Spec.SHA256.ssig1,Spec.SHA256.ssig0,BitVec.toNat_add,Nat.reducePow]
      simp only [Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

end Sha
end HarnessX86.Process

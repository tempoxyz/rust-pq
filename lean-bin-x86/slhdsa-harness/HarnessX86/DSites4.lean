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

theorem step20f130 : W64.Step sch20f130 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch20f130] at pc ix pa ⊢
  janus64_run until [0x20f193,0x20f130]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 8 + 1336 = a + 8 * i by omega,
          show sp + i * 8 + 1216 = a + 8 * (i-15) by omega,
          show sp + i * 8 + 1320 = a + 8 * (i-2) by omega,
          show sp + i * 8 + 1208 = a + 8 * (i-16) by omega,
          show sp + i * 8 + 1280 = a + 8 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W64.rol56,W64.rol3,W64.rol45,W64.mix,Spec.SHA512.ssig1,Spec.SHA512.ssig0,BitVec.toNat_add,Nat.reducePow]
      rw [← writeLE_mod s.mem (a+8*i) 8]
      simp only [Nat.reducePow,Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

theorem step2125d0 : W64.Step sch2125d0 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch2125d0] at pc ix pa ⊢
  janus64_run until [0x21262d,0x2125d0]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 8 + 184 = a + 8 * i by omega,
          show sp + i * 8 + 64 = a + 8 * (i-15) by omega,
          show sp + i * 8 + 168 = a + 8 * (i-2) by omega,
          show sp + i * 8 + 56 = a + 8 * (i-16) by omega,
          show sp + i * 8 + 128 = a + 8 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W64.rol56,W64.rol3,W64.rol45,W64.mix,Spec.SHA512.ssig1,Spec.SHA512.ssig0,BitVec.toNat_add,Nat.reducePow]
      rw [← writeLE_mod s.mem (a+8*i) 8]
      simp only [Nat.reducePow,Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

theorem step215810 : W64.Step sch215810 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch215810] at pc ix pa ⊢
  janus64_run until [0x215873,0x215810]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 8 + 512 = a + 8 * i by omega,
          show sp + i * 8 + 392 = a + 8 * (i-15) by omega,
          show sp + i * 8 + 496 = a + 8 * (i-2) by omega,
          show sp + i * 8 + 384 = a + 8 * (i-16) by omega,
          show sp + i * 8 + 456 = a + 8 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W64.rol56,W64.rol3,W64.rol45,W64.mix,Spec.SHA512.ssig1,Spec.SHA512.ssig0,BitVec.toNat_add,Nat.reducePow]
      rw [← writeLE_mod s.mem (a+8*i) 8]
      simp only [Nat.reducePow,Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

theorem step218930 : W64.Step sch218930 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch218930] at pc ix pa ⊢
  janus64_run until [0x21898d,0x218930]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 8 + 184 = a + 8 * i by omega,
          show sp + i * 8 + 64 = a + 8 * (i-15) by omega,
          show sp + i * 8 + 168 = a + 8 * (i-2) by omega,
          show sp + i * 8 + 56 = a + 8 * (i-16) by omega,
          show sp + i * 8 + 128 = a + 8 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W64.rol56,W64.rol3,W64.rol45,W64.mix,Spec.SHA512.ssig1,Spec.SHA512.ssig0,BitVec.toNat_add,Nat.reducePow]
      rw [← writeLE_mod s.mem (a+8*i) 8]
      simp only [Nat.reducePow,Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

end Sha
end HarnessX86.Process

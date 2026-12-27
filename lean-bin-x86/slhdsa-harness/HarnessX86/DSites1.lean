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

theorem step20b590 : W32.Step sch20b590 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch20b590] at pc ix pa ⊢
  janus64_run until [0x20b5d8,0x20b590]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 4 + 8 = a + 4 * i by omega,
          show sp + i * 4 - 52 = a + 4 * (i-15) by omega,
          show sp + i * 4 - 56 = a + 4 * (i-16) by omega,
          show sp + i * 4 - 20 = a + 4 * (i-7) by omega,
          show sp + i * 4 = a + 4 * (i-2) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W32.rol14,W32.rol25,W32.rol13,W32.rol15,W32.mix,Spec.SHA256.ssig1,Spec.SHA256.ssig0,BitVec.toNat_add,Nat.reducePow]
      simp only [Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

theorem step211800 : W64.Step sch211800 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch211800] at pc ix pa ⊢
  janus64_run until [0x211853,0x211800]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 8 + 56 = a + 8 * i by omega,
          show sp + i * 8 - 64 = a + 8 * (i-15) by omega,
          show sp + i * 8 + 40 = a + 8 * (i-2) by omega,
          show sp + i * 8 - 72 = a + 8 * (i-16) by omega,
          show sp + i * 8 = a + 8 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W64.rol56,W64.rol3,W64.rol45,W64.mix,Spec.SHA512.ssig1,Spec.SHA512.ssig0,BitVec.toNat_add,Nat.reducePow]
      rw [← writeLE_mod s.mem (a+8*i) 8]
      simp only [Nat.reducePow,Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

theorem step20b260 : W32.Step sch20b260 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch20b260] at pc ix pa ⊢
  janus64_run until [0x20b2af,0x20b260]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 4 - 80 = a + 4 * i by omega,
          show sp + i * 4 - 140 = a + 4 * (i-15) by omega,
          show sp + i * 4 - 88 = a + 4 * (i-2) by omega,
          show sp + i * 4 - 144 = a + 4 * (i-16) by omega,
          show sp + i * 4 - 108 = a + 4 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W32.rol14,W32.rol25,W32.rol13,W32.rol15,W32.mix,Spec.SHA256.ssig1,Spec.SHA256.ssig0,BitVec.toNat_add,Nat.reducePow]
      simp only [Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

theorem step208010 : W32.Step sch208010 := by
  intro s sp a i x y z u pc h4 ix hi hj pa hs hw vx vy vz vu
  simp only [sch208010] at pc ix pa ⊢
  janus64_run until [0x208064,0x208010]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,?_⟩
    · simp [setRegF,BitVec.ofNat_add]
    · simp [stable,setRegF]
    · dsimp only
      rw [show sp + i * 4 + 176 = a + 4 * i by omega,
          show sp + i * 4 + 116 = a + 4 * (i-15) by omega,
          show sp + i * 4 + 168 = a + 4 * (i-2) by omega,
          show sp + i * 4 + 112 = a + 4 * (i-16) by omega,
          show sp + i * 4 + 148 = a + 4 * (i-7) by omega,vx,vy,vz,vu]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,BitVec.ofNat_toNat,
        W32.rol14,W32.rol25,W32.rol13,W32.rol15,W32.mix,Spec.SHA256.ssig1,Spec.SHA256.ssig0,BitVec.toNat_add,Nat.reducePow]
      simp only [Nat.mod_add_mod,Nat.add_mod_mod,BitVec.xor_comm]
      ac_rfl

end Sha
end HarnessX86.Process
